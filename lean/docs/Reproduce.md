# Reproduce the Lean and certificate checks

Start in a fresh clone with Git, a POSIX shell, Python 3.12 and Lean managed by Elan. The Python scripts use only the standard library. Keep assertions enabled. The first run needs network access to fetch the [pinned toolchain](../lean-toolchain), [dependencies](../lake-manifest.json) and mathlib cache.

From the Lean package directory containing `check.sh` and `lakefile.toml`, run

```sh
lake exe cache get
sh ./check.sh
```

Keep the committed Lake manifest. The verifier checks dependency revisions and rejects tracked changes inside those checkouts. The wrapper prefers `python3.12`, then `python3`. Set `PYTHON` to an interpreter path to override that choice.

## Read the result

A full pass requires exit code zero, a final `PASS` line and `reports/summary.json` with `"status": "passed"` and `"lean_only": false`. Use `reports/` for the current run. The [archived evidence](../evidence/) records a separate run.

| File in `reports/` | What to inspect |
|---|---|
| `summary.json` | Tool versions, dependency revisions, source lock digest and commands with exit codes and log names. |
| `kernel.log`, `kernel-modules.json` | Joint kernel replay of all reachable TIN, Letters and Six modules. The verifier compares source and binary imports and requires `REPLAY_OK` with `matched = unique`. |
| `leanchecker-*.log` | A separate stock LeanChecker process for each of ten selected roots. All ten must succeed alongside joint replay. |
| `Index.html`, `targets.log`, `dependencies.json` | Searchable theorem statements, selected type and axiom probes, and proof dependencies. Open the index locally. |
| `finite.json` | Ten [certificate checks](Certificates.md) with byte-for-byte log comparisons and tampering tests on both witnesses. The full run also compares three regenerated Lean data files byte for byte. |

For Lean checks alone, run `sh ./check.sh --lean-only`. This still uses Python but skips the certificates and data comparisons. Earlier reports can remain on disk. On failure, read `reason` in the latest summary and the corresponding log.

## Scope

The replay checks the combined axiom inventory against `propext`, `Classical.choice` and `Quot.sound`. The Lean toolchain, mathlib and its dependencies remain trusted. See [Coverage](Coverage.md) for the correspondence between formal statements and the paper.

Keep only [SHA256SUMS](../reference/SHA256SUMS) in `reference/`. The verifier checks the three manuscript fingerprints in this manifest. The original manuscript files are stored separately from the Lean package, so `paper_files_verified: false` is expected. See [Coverage](Coverage.md) for the SHA-256 digest of the PDF deposited on Zenodo.
