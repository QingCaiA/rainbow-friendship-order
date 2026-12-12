# Attribution and licensing

QingCaiA, *Rainbow friendship graphs with prescribed colour counts*, 2026. OpenAI Codex contributed to mathematical research, the proofs, the Lean implementation, testing, the literature comparison and the writing. No peer review is claimed.

- Repository code, including the Lean sources and verification scripts, is released under the [MIT License](LICENSE).
- The research note, explanations, verification report and other project prose are © 2026 QingCaiA and licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). [Full legal text](https://creativecommons.org/licenses/by/4.0/legalcode.en). Attribute QingCaiA, link [this work](https://github.com/QingCaiA/rainbow-friendship-order) and the license, and indicate changes.
- The terms above concern the work distributed here. References and external projects remain under their own terms.

## Provenance

The source baseline is QingCaiA's [rainbow-windmill-budgets at 45f0090aa2c9331c2f289942dd245c82855d8043](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043), which in turn uses [rainbow-cycle-budgets at f1f600d2068642ab07b578e3c26c176befe33749](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749). Neither baseline tree contains a separate top-level license file at those revisions. The publisher has authorized reuse of its own code here. No license change is asserted for other repositories.

The following proof modules are new files in this tree.

~~~text
Bands  Cross  Energy  Finish  Loads  Local  MassBound
Medium  Observer  Order  Prune  Rank  Row  Screen
~~~

`Budget.lean` strengthens the earlier arithmetic and retains the earlier interface. `Order.lean` adapts the upper and least-threshold arguments of `FanThreshold.lean` and `Results.lean`. `Screen.lean` adapts the star-leaf calculation in `FanStep.lean`. The other modules under `Rainbow/` are unchanged dependencies from the first baseline. They include general cycle results imported by the graph and realization library. The root import and declaration audit have been regenerated for this library. The verifier, replay driver, Lean toolchain pin and Lake configuration come from the same baseline.

## Dependencies

Lean and Lake packages are external dependencies. No vendored toolchain, dependency source, dependency build cache or third-party formal proof from the literature search is included. [The package manifest](lake-manifest.json) pins all nine package revisions. The package checkouts retain their own license files.

| Dependency | License at the version used |
|---|---|
| Lean 4.19.0 | [Apache 2.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES) |
| mathlib | [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [Apache 2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [Apache 2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [Apache 2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| ProofWidgets | [Apache 2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [Apache 2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [Apache 2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [Apache 2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
