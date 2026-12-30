# Treating Interference as Noise Beyond the Quarter Disk in the Two-User Gaussian Interference Channel

> **Note.** The authors established the universal quarter-disk criterion for TIN optimality in [\[6\]](https://arxiv.org/abs/2612.33640v2). To facilitate further investigation of possible extensions, they curated this AI-generated supplemental material from a series of guided exchanges with GPT-6.2 and GPT-6.3 Astra. The proposed extensions remain unverified by the curators. Lean checks the formal proofs under the definitions and assumptions encoded in the files.

**Lean companion** · Curated by Shuo Tan and Syed A. Jafar · University of California, Irvine

Lean 4.36.0 · [Supplemental material](https://github.com/TSEason2022/tin-gaussian-interference-channel/blob/main/papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf) · [Download the Lean package (v1.0.2 ZIP)](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/download/v1.0.2/TIN-Lean.zip)

[Main results](docs/Results.md) · [Lean statements](TIN/Theorems.lean) · [Guide to Lean proofs](docs/Paper.md) · [Reproduce the checks](docs/Reproduce.md)

## One point, two answers

Can two Gaussian interference channels have the same reduced parameters and disagree on whether treating interference as noise (TIN) achieves sum capacity?

For equal powers $P$ and cross-gain magnitudes $g$, both reduced parameters equal $g(1+g^2P)$. In each row below this number is **one**. Rates are in nats per real channel use.

| Power $P$ | Gain $g$ | TIN sum rate | What decides optimality? |
|---|---|---|---|
| $9/8$ | $2/3$ | $\log(7/4)$ | Time division achieves $\frac12\log(13/4)$, a strictly higher rate. |
| $100$ | $1/5$ | $\log 21$ | The logarithmic test gives a matching upper bound on sum capacity. |

The [Lean proof](TIN/Opening.lean#L121-L155) covers all four choices of the two gain signs. This example separates two questions about a fixed reduced pair. Does TIN achieve sum capacity on **every** compatible channel? Does it do so on **at least one**?

## Theorem 1 · The complete classification in reduced parameters

For positive powers, unit direct gains and unit noise variances, fix the cross-gain signs and let $u_i=|h_{ji}|(1+h_{ij}^2P_j)$, where $j=3-i$ and $h_{ij}$ is the gain from transmitter $j$ to receiver $i$.

<p align="center"><img width="410" src="regions.svg" alt="Every channel in the closed quarter disk, both outcomes in the light region, no channel in the hatched region or beyond either unit intercept on the axes. The point (1,1) lies in the light region."></p>

* **Every** · The dark quarter disk $u_1^2+u_2^2\le 1$ includes its arc. [Tan and Jafar, Theorem 1 in arXiv v2](https://arxiv.org/abs/2612.33640v2) established this universal region.
* **Some** · In the light region, one can find both a TIN-optimal channel and a channel where time division improves the sum rate. The point $(1,1)$ gives the two examples above.
* **None** · The hatched region includes its dashed boundary. On either axis the answer changes directly from every to none just beyond the unit intercept.

For $u_1,u_2>0$, the union of the dark and light regions is exactly

$$
\min(u_1,u_2)<1 \quad\text{or}\quad \max(u_1,u_2)<\sqrt e.
$$

The same pair of weighted entropy comparisons recovers both regions when the weights can depend on the channel. See the [axis and interior statements](TIN/Theorems.lean#L24-L41).

## What if the powers and gains are specified?

| Result | What it establishes |
|---|---|
| [Theorem 2](TIN/Theorems.lean#L43-L51) · Symmetric channels | A single logarithmic inequality certifies TIN optimality. As $g$ decreases to zero, its power threshold and the true TIN threshold both grow as $\sqrt e/g^3$. |
| [Theorem 3](TIN/Theorems.lean#L53-L63) · Unequal powers and gains | A [sharp entropy inequality](TIN/LemmaOne.lean) gives a necessary and sufficient test for the existence of comparison weights when both cross gains are nonzero. Passing the test proves TIN optimality. If the test fails, a different converse may still prove optimality. |
| [Theorem 4](TIN/Theorems.lean#L65-L85) · Mixing comparisons | Nonnegative combined tails certify TIN optimality. [Exact path mixtures](docs/Certificates.md) reach beyond the optimized two-level test at $(P,g)=(1,0.5813)$ and $(10,0.3821)$ and extend to asymmetric channels. |

The four main results have proofs independent of Wydaeghe [10]. The [refined weak-interference identity](TIN/Wydaeghe.lean) uses his pinned result. The [dependency guide](docs/Coverage.md) explains the distinction.

## Read or reproduce the verification

[Download the v1.0.2 proof archive](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/download/v1.0.2/TIN-Lean.zip) and extract it. Open `index.html` locally to explore the diagram, or `evidence/Index.html` to search theorem statements, source locations and axioms. Both pages work offline.

With Git, Elan and Python 3.12 available, run these commands from the project directory.

```sh
lake exe cache get
sh ./check.sh
```

This project edition names the main module `TIN.Theorems`. The [Zenodo deposit](https://doi.org/10.5281/zenodo.25643783) preserves the original package.

The [recorded run](evidence/summary.json) passed all 21 steps. It indexed 2,421 named results in 239 TIN modules and inspected 331 selected statements. [Joint kernel replay](evidence/kernel.log) matched all 36,681 logical declarations across 1,408 TIN, Six and Letters modules. The transitive axiom set was `propext`, `Classical.choice` and `Quot.sound`. The Lean toolchain, mathlib and its dependencies remain trusted.

The [section guide](docs/Paper.md) identifies alternative proof routes and computed figure values. The [arithmetic checks](evidence/finite.json) and interactive diagram are separate from the Lean proofs. Matching the formal statements to the claims in the supplemental material requires mathematical review.

## Citation and reuse

[CITATION.cff](CITATION.cff) identifies the software. The supplemental material has a separate DOI.

| Work | Version DOI | Terms |
|---|---|---|
| Supplemental material | [10.5281/zenodo.25643817](https://doi.org/10.5281/zenodo.25643817) | All rights reserved, including the figures in the PDF |
| Lean companion | [10.5281/zenodo.25643783](https://doi.org/10.5281/zenodo.25643783) | [MIT](LICENSE) for original code · [CC BY 4.0](LICENSE-CC-BY-4.0.txt) for original documentation and diagrams |

See [Copyright and licensing](COPYRIGHT.md) for the scope of each license and an attribution example. [Third-party sources](THIRD_PARTY.md) retain their own terms. The [file inventory](SHA256SUMS) covers this release. The [section guide](docs/Paper.md) distinguishes the original file fingerprints from the deposited PDF.
