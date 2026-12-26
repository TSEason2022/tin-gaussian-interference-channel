# When does treating interference as noise achieve sum capacity?

**Shuo Tan and Syed A. Jafar** · University of California, Irvine  
Two-user Gaussian interference channel · [Results](docs/Results.md) · [Derivations](docs/Derivations.md) · [Lean statements](lean/TIN/Theorems.lean) · [Verification](docs/Verification.md)

Two channels can have the **same reduced parameters** and opposite answers. The earlier paper identifies the pairs for which *every* compatible channel is TIN-optimal. The long paper also determines when *at least one* compatible channel is TIN-optimal. Together these results give a complete classification in reduced parameters.

| Research record | Read or reproduce | Archival identifier |
|---|---|---|
| Universal region · 13 pages | [Earlier paper, PDF](papers/arxiv-2612.33640v1.pdf) | [arXiv:2612.33640v1](https://arxiv.org/abs/2612.33640v1) |
| Beyond the quarter disk · 26 pages | [Long paper PDF](papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf) | [10.5281/zenodo.25643817](https://doi.org/10.5281/zenodo.25643817) |
| Lean 4.36.0 | [Browse the proofs](lean/) · [Download the ZIP](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/download/v1.0/TIN-Lean.zip) | [10.5281/zenodo.25643783](https://doi.org/10.5281/zenodo.25643783) |

## The same point, two different answers

With equal powers $P$ and cross-gain magnitudes $g$, both reduced parameters equal $g(1+g^2P)$. At the marked point $(1,1)$, the [two examples](lean/TIN/Opening.lean#L121-L155) give a strict separation. Rates are in nats per real channel use.

| Power | Gain magnitude | TIN sum rate | What settles the question? |
|---|---|---|---|
| $9/8$ | $2/3$ | $\log(7/4)$ | Time division achieves $\tfrac12\log(13/4)>\log(7/4)$. |
| $100$ | $1/5$ | $\log 21$ | The logarithmic test gives the matching converse. |

<p align="center"><img src="lean/regions.svg" width="420" alt="Every channel is TIN-optimal in the dark quarter disk. The light region has both outcomes, including at (1,1). The hatched region has no TIN-optimal channel."></p>

**Theorem 1.** Fix the cross-gain signs. For unit direct gains, unit noise variances and positive powers, write $u_i=|h_{ji}|(1+h_{ij}^2P_j)$, where $h_{ij}$ is the gain from transmitter $j$ to receiver $i$ and $j=3-i$.

- **Every.** The dark quarter disk $u_1^2+u_2^2\le1$ includes its arc. This is the [earlier universal result](https://doi.org/10.48550/arXiv.2612.33640), reference [6] in the long paper.
- **Some.** For $u_1,u_2>0$, at least one compatible channel is TIN-optimal exactly when $\min(u_1,u_2)<1$ or $\max(u_1,u_2)<\sqrt e$. Outside the disk, the pairs passing this test form the light region. Each admits both outcomes.
- **None.** In the hatched region, including its dashed boundary, no compatible channel is TIN-optimal. On either axis the transition is directly from every to none just beyond the unit intercept.

## When the actual powers and gains are known

**Theorem 2 · A closed-form symmetric test.** Put $B=1+g^2P$. A sufficient condition for sum capacity to equal $\log(1+P/B)$ is

$$
g^2(P+B)\log(1+P/B)\ge 2B\log B-B+1.
$$

This explicit inequality attains the leading term of the true power threshold. As $g\downarrow0$, both $g^3P_{\log}(g)$ and $g^3P_\star(g)$ tend to $\sqrt e$. The [derivation](docs/Derivations.md) connects the lower bound from the test to the geometric upper bound from Theorem 1.

**Theorem 3 · Unequal powers and gains.** A [sharp entropy inequality](lean/TIN/LemmaOne.lean) leads to an exact feasibility criterion for a pair of weighted entropy comparisons with nonzero cross gains. Feasibility proves TIN optimality. Failure leaves open the possibility of a stronger converse.

**Theorem 4 · Mixing comparisons.** A finite mixture certifies TIN optimality when both combined measure tails are nonnegative. For piecewise constant densities with finitely many pieces and atoms, feasibility reduces to a linear program. [Verified mixtures](lean/docs/Certificates.md) go beyond the optimized two-level test at $(P,g)=(1,0.5813)$ and $(10,0.3821)$ and cover asymmetric channels as well.

## What has been checked?

The [four main theorem statements](lean/TIN/Theorems.lean#L24-L85) have Lean proofs. The archived run passed **21 of 21 checks**. It indexed 2,421 named results in 239 TIN modules and inspected 331 selected statements. The [verification record](docs/Verification.md) distinguishes kernel replay, independent arithmetic checks and the mathematical judgment needed to relate each formal statement to the paper. The [paper guide](lean/docs/Paper.md) maps equations to proofs.

From a checkout with Git, Elan and Python 3.12 available, run

```sh
cd lean
lake exe cache get
sh ./check.sh
```

Open `lean/index.html` locally for the interactive diagram or `lean/evidence/Index.html` for the searchable theorem index.

## Citation and rights

[Release v1.0](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/tag/v1.0) identifies this project snapshot. The [archive guide](docs/Archive.md) lists the original deposits, reading copies and checksums. Cite the work used, with [BibTeX](CITATION.bib) or [citation metadata](CITATION.cff).

**Both papers and their figures remain under copyright. All rights reserved.** The earlier PDF is the original arXiv download. The long paper links to its DOI beneath the title. Original code is under [MIT](lean/LICENSE). Original project documentation and companion diagrams are under [CC BY 4.0](lean/LICENSE-CC-BY-4.0.txt). See the [scope of each license](LICENSE.md) and [third-party notices](lean/THIRD_PARTY.md).
