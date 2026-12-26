# Third-party sources and notices

The [toolchain file](lean-toolchain), [Lake configuration](lakefile.toml) and [Lake manifest](lake-manifest.json) identify the Lean version and dependency revisions. Lake fetches the upstream packages separately. This repository contains the TIN sources and verification records. It does not bundle the Lean toolchain, upstream package directories or their compiled libraries.

## Wydaeghe [10]

Robin Wydaeghe (2026), *Sum capacity at every power for symmetric Gaussian interference channels with sufficiently weak interference*, version 1. [Zenodo record](https://doi.org/10.5281/zenodo.25436840) · [Preferred citation](https://github.com/rwydaegh/sum-capacity/blob/99a22b02118beac3b9d047be315c71d2b9b12c79/CITATION.cff) · [Source revision](https://github.com/rwydaegh/sum-capacity/tree/99a22b02118beac3b9d047be315c71d2b9b12c79)

The packages `Six` and `Letters` share revision `99a22b02118beac3b9d047be315c71d2b9b12c79` of `rwydaegh/sum-capacity`. Lake uses `formal/six/lean` for `Six` and resolves `Letters` from `formal/lean` within that checkout.

- [TIN/Wydaeghe.lean](TIN/Wydaeghe.lean) imports [Six.HighTheorem](https://github.com/rwydaegh/sum-capacity/blob/99a22b02118beac3b9d047be315c71d2b9b12c79/formal/six/lean/Six/HighTheorem.lean) and applies `Six.sum_capacity_at_every_power` to identify the first transition at sufficiently small positive gains.
- [TIN/BridgeDecoder.lean](TIN/BridgeDecoder.lean) and [TIN/Users.lean](TIN/Users.lean) import [Letters.Operational](https://github.com/rwydaegh/sum-capacity/blob/99a22b02118beac3b9d047be315c71d2b9b12c79/formal/lean/Letters/Operational.lean). They connect the two code descriptions and transfer the first-branch upper bound to the TIN proof. [Coverage](docs/Coverage.md) describes the power constraints, rate targets and gain conventions.

The pinned checkout provides citation instructions. A local review found no `LICENSE` or `COPYING` file or explicit source-code license for `Six` or `Letters` in that revision. This inventory assigns no license to those sources.

## Lean and mathlib

| Component | Pinned version or revision | Upstream license |
|---|---|---|
| [Lean 4 and Lake](https://github.com/leanprover/lean4/tree/v4.36.0) | `v4.36.0` | [Apache-2.0](https://github.com/leanprover/lean4/blob/v4.36.0/LICENSE) |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `fc4f59e577fe` | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE) |

The TIN proofs import mathlib definitions, lemmas and tactics. The audit tools use Lean APIs, including `Lean.Replay` in [Replay.lean](Replay.lean). The Lean binary distribution includes additional component notices in its `LICENSES` file.

## Other Lake dependencies

The manifest records the following inherited packages. Each source link points to the full revision. The license column refers to the package's top-level `LICENSE` file.

| Package | Revision prefix | Upstream license |
|---|---|---|
| [aesop](https://github.com/leanprover-community/aesop/tree/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a) | `66ff77cf0c4c` | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a/LICENSE) |
| [batteries](https://github.com/leanprover-community/batteries/tree/b4b25a3886a16daacaf6615c2eea7170a6e8f458) | `b4b25a3886a1` | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/b4b25a3886a16daacaf6615c2eea7170a6e8f458/LICENSE) |
| [Cli](https://github.com/leanprover/lean4-cli/tree/50810f72af7618bee62fe9800dc26e806c188703) | `50810f72af76` | [MIT](https://github.com/leanprover/lean4-cli/blob/50810f72af7618bee62fe9800dc26e806c188703/LICENSE) |
| [importGraph](https://github.com/leanprover-community/import-graph/tree/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0) | `8370c640afcd` | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0/LICENSE) |
| [LeanSearchClient](https://github.com/leanprover-community/LeanSearchClient/tree/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9) | `4fb58e749ef3` | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9/LICENSE) |
| [plausible](https://github.com/leanprover-community/plausible/tree/054b228ce0ac61d767c6e71ba73a24728f191b72) | `054b228ce0ac` | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/054b228ce0ac61d767c6e71ba73a24728f191b72/LICENSE) |
| [proofwidgets](https://github.com/leanprover-community/ProofWidgets4/tree/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203) | `2f0f3520daea` | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203/LICENSE) |
| [Qq](https://github.com/leanprover-community/quote4/tree/ff055a2fcc835935e0ae607339b455a5f5896b4b) | `ff055a2fcc83` | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/ff055a2fcc835935e0ae607339b455a5f5896b4b/LICENSE) |

The `importGraph` HTML template also includes separate notices for its [template source](https://github.com/leanprover-community/import-graph/blob/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0/html-template/LICENSE_source), [Graphology](https://github.com/leanprover-community/import-graph/blob/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0/html-template/vendor/graphology-LICENSE) and [Sigma](https://github.com/leanprover-community/import-graph/blob/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0/html-template/vendor/sigma-LICENSE).

## License notices in the pinned sources

- **Apache-2.0.** Section 4 addresses redistribution of the work and derivative works. It calls for a copy of the license, prominent notices on changed files, retention of applicable source notices and inclusion of relevant attribution notices from an upstream `NOTICE` file when applicable.
- **MIT.** The [Cli license](https://github.com/leanprover/lean4-cli/blob/50810f72af7618bee62fe9800dc26e806c188703/LICENSE) credits mhuisi (2021) and requires the copyright and permission notices in copies or substantial portions of the software.

These summaries refer to the linked upstream texts. They do not set licensing terms for the TIN project.
