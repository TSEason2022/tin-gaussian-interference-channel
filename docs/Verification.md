# Verification record for v1.0

## Scope of verification for the long paper

**Curated by Shuo Tan and Syed A. Jafar** · The [long paper](../papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf) includes the full disclaimer after the references on page 26.

Under the authors’ guidance, GPT-6.2 and GPT-6.3 Astra generated the exploratory extensions in [*Treating Interference as Noise Beyond the Quarter Disk in the Two-User Gaussian Interference Channel*](../papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf). The authors have not completed a full manual review of the long paper. This disclosure concerns the extensions beyond the [earlier arXiv paper](https://arxiv.org/abs/2612.33640v1).

**What Lean checked.** Lean 4 checked the proofs of the [formal statements corresponding to Theorems 1–4](../lean/TIN/Theorems.lean#L24-L85) under the definitions and hypotheses encoded in the formalization. Some formal proofs use different intermediate arguments from those in the manuscript.

**What requires human review.** Readers should compare the formal hypotheses and conclusions with the intended mathematical claims. AI-generated arguments can contain subtle logical gaps, unstated assumptions, errors in boundary cases, or invalid algebraic steps. A successful Lean check does not validate each step of the written derivations.

**References and citations.** References and citations in the original AI output have not been independently verified. Before relying on a citation, consult the primary source and check that it supports the specific claim under the stated assumptions.

## Software and evidence

The [Zenodo software archive](https://doi.org/10.5281/zenodo.25643783) passed all 21 verification steps on replay. The GitHub project tag `v1.0` identifies the research record. This project uses [`TIN.Theorems`](../lean/TIN/Theorems.lean) as the main module and preserves the mathematical statements of the deposited formalization. The verification reports below refer to the project sources.

## Which claims were proved?

The model uses independent uniform messages, separate measurable decoders, average power constraints and rates in nats per real channel use. Each cross gain can have either sign. The [model and dependency guide](../lean/docs/Coverage.md) explains the operational definition of sum capacity. Each link below opens a Lean statement.

| Result | Scope of the checked proof |
|---|---|
| [Theorem 1](../lean/TIN/Theorems.lean#L25-L41) | Classifies reduced parameter pairs for which every compatible channel, or at least one compatible channel, achieves sum capacity by treating interference as noise (TIN). Includes both axes and the circular arc. |
| [Theorem 2](../lean/TIN/Theorems.lean#L43-L51) | Proves the symmetric logarithmic sufficient condition and the common leading constant $\sqrt e$ for the two power thresholds scaled by $g^3$ as $g\downarrow 0$. |
| [Lemma 1](../lean/TIN/LemmaOne.lean#L261-L287) | Gives necessary and sufficient scalar conditions for the entropy comparison over square-integrable martingale pairs in each positive dimension. |
| [Theorem 3](../lean/TIN/Theorems.lean#L53-L63) | For positive powers and nonzero cross gains, under the stated ordering, characterizes the existence of comparison weights. Passing the test proves TIN optimality. Failure rules out only this class of weights. |
| [Theorem 4](../lean/TIN/Theorems.lean#L65-L85) | Derives capacity equality from valid comparisons and feasible mixture weights. A separate equivalence reduces feasibility for the specified kernel family to finite checks. |
| Propositions 1–4 | Prove the [Gaussian benchmark](../lean/TIN/GaussianBenchmark.lean#L174), [two-level sufficient condition](../lean/TIN/PhysicalTwo.lean#L251), [unique crossover and threshold bounds](../lean/TIN/TransitionAxes.lean#L270), and [finite-path inequality](../lean/TIN/GeneralPath.lean#L206). |
| Corollary 1 and Table I | Prove optimality on [two asymmetric boxes](../lean/TIN/MatrixBoxes.lean#L370-L386) and a [positive separation width](../lean/TIN/Rectangles.lean#L160). The [five exact gain witnesses](../lean/TIN/TableWitness.lean#L147-L157) establish attainability. They carry no claim of maximality. |

The four main theorems do not invoke Wydaeghe’s small-gain capacity theorem. The [refined identity](../lean/TIN/Wydaeghe.lean#L66-L74) equating the true and Gaussian thresholds for sufficiently small positive gains does use it. The [dependency trace](../lean/evidence/dependencies.json) and [pinned sources](../lean/THIRD_PARTY.md) document this distinction.

## How to reproduce the checks

Start at the root of a clean checkout of `v1.0` with Git, a POSIX shell, Elan and Python 3.12. Keep Python assertions enabled. The first run needs network access. Preserve the [Lake manifest](../lean/lake-manifest.json).

```sh
cd lean
lake exe cache get
sh ./check.sh
```

Require exit code zero, the final `PASS` line and a new `lean/reports/summary.json` with `"status": "passed"` and `"lean_only": false`. Compare the following with the [project verification run](../lean/evidence/summary.json).

- **Proof audit.** Lean 4.36.0 indexed 2,421 named results in 239 TIN source modules and inspected 331 selected statements. The full run checked [280 locked inputs](../lean/source-lock.json).
- **Kernel replay.** All 36,681 distinct logical declarations matched across 1,408 modules, including the TIN aggregate and the reachable Six and Letters modules. [The replay log](../lean/evidence/kernel.log) reports only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms. LeanChecker also checked ten selected roots in separate processes. The Lean toolchain, mathlib and its dependencies remain trusted.
- **Independent arithmetic checks.** Ten deterministic Python programs reproduced their [reference logs](../lean/evidence/finite.json), and three regenerated Lean data files matched byte for byte. The [certificate guide](../lean/docs/Certificates.md) details the two 15-path libraries, each with 66 edges per path. Replay requires no random seed, external solver or floating-point tolerance.

Lean proves the tail bounds and capacity consequences for the embedded integer data. Python checks the correspondence to the external files. The search for paths, figure rendering and the correspondence between mathematical prose and formal statements require separate review. The [paper guide](../lean/docs/Paper.md) identifies alternative proof routes and intermediate steps without individual Lean proofs.

The field `paper_files_verified: false` concerns the [fingerprints of the original manuscript files](../lean/reference/SHA256SUMS). The verifier checks that inventory only. The [PDF digests](Archive.md#reading-copies-and-original-files) distinguish the current GitHub and Zenodo copies from earlier copies. The changes to the acknowledgment and the addition of the disclaimer leave the mathematical statements and proofs unchanged. The [project manifest](../SHA256SUMS) covers both PDFs in this checkout.
