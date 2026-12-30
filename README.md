# When is treating interference as noise optimal?

[Original arXiv article · v2](https://arxiv.org/abs/2612.33640v2) by Shuo Tan and Syed A. Jafar · University of California, Irvine

> [!NOTE]
> **Provenance and disclaimer for the [AI-generated supplemental material](papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf)**
>
> The authors established the universal quarter-disk criterion for TIN optimality in [\[6\]](https://arxiv.org/abs/2612.33640v2). To facilitate further investigation of possible extensions, they curated this AI-generated supplemental material from a series of guided exchanges with GPT-6.2 and GPT-6.3 Astra.
>
> **The curators have not verified the proposed extensions, proof strategies or derivations.** AI-generated arguments may omit assumptions, overlook boundary cases or contain logical or algebraic errors. Please check the claims and citations independently.
>
> Lean 4 checked the proofs of the [formal statements labeled Theorems 1–4](lean/TIN/Theorems.lean#L24-L85) under the assumptions encoded in Lean. The correspondence with the written claims still requires independent review. [Scope of the checks](docs/Verification.md#supplemental-material)

[Theorem statements](docs/Results.md) · [Derivations](docs/Derivations.md) · [Lean proofs](lean/TIN/Theorems.lean) · [Verification record](docs/Verification.md) · [BibTeX](CITATION.bib)

In the real two-user Gaussian interference channel, treating interference as noise (TIN) is optimal when independent full-power Gaussian codebooks and single-user decoding achieve **sum capacity**.

Two channels can have **the same reduced parameters and opposite answers**. The supplemental material proposes a classification of parameter pairs according to whether TIN is optimal on every compatible channel, on some but not all, or on none. It also explores tests for specified powers and gains.

| Work | Read or reproduce | Persistent identifier |
|---|---|---|
| The universal quarter disk | [arXiv v2 PDF · 15 pages](papers/arxiv-2612.33640v2.pdf) | [arXiv:2612.33640v2](https://arxiv.org/abs/2612.33640v2) |
| Beyond the quarter disk | [Supplemental material · 26 pages](papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf) · [Review status](docs/Verification.md) | [10.5281/zenodo.25643817](https://doi.org/10.5281/zenodo.25643817) |
| Lean 4 formalization | [Browse](lean/) · [Download v1.0.2 ZIP](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/download/v1.0.2/TIN-Lean.zip) | [10.5281/zenodo.25643783](https://doi.org/10.5281/zenodo.25643783) |

[Release v1.0.2](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/tag/v1.0.2) includes the 29 December 2026 revision of the original article. Its reference [8] points to the supplemental material. The supplemental PDF, Lean proof sources and recorded checks are unchanged from v1.0.1.

## 1. What do two reduced parameters determine?

For unit direct gains and noise variances, write $Y_i=X_i+h_{ij}X_j+Z_i$ and $u_i=|h_{ji}|(1+h_{ij}^2P_j)$, where $j=3-i$. Fix the cross-gain signs. Vary the positive powers and gain magnitudes while keeping $(u_1,u_2)$ fixed.

![The three regions of TIN optimality and two opposite outcomes at (1,1). At power 9/8 and gain 2/3 time division improves on TIN. At power 100 and gain 1/5 TIN achieves log 21.](figures/regions.svg)

*At the marked point, both channels have equal user powers and equal cross-gain magnitudes. The first admits a higher sum rate by time division. For the second, a matching converse proves optimality. The [two proofs](lean/TIN/Opening.lean#L121-L155) cover either sign of each gain. Rates are in nats per real channel use.*

**[Theorem 1](lean/TIN/Theorems.lean#L24-L41).** For positive $u_1,u_2$, two exact tests determine the three regions.

| TIN is optimal on | Necessary and sufficient condition |
|---|---|
| Every compatible channel | $u_1^2+u_2^2\le 1$ |
| At least one compatible channel | $\min(u_1,u_2)<1$ or $\max(u_1,u_2)<\sqrt e$ |

The [original arXiv article](https://doi.org/10.48550/arXiv.2612.33640) established the dark quarter disk, including its arc. The second row is the proposed extension in the supplemental material. The light region contains both outcomes. The hatched region includes its dashed boundary. On either axis the answer changes directly from **Every** to **None** just beyond the unit intercept.

**Why keep the individual powers and gains?** The weighted comparisons of Theorem 3 already recover both boundaries. A stronger sufficient condition can certify additional channels [only in the mixed region](lean/TIN/ProjectionConsequences.lean#L70-L99).

## 2. How sharp is a single logarithmic test?

**[Theorem 2](lean/TIN/Theorems.lean#L43-L51).** With equal powers $P$ and cross-gain magnitudes $g$, put $B=1+g^2P$. The following inequality suffices for $C_\Sigma=\log(1+P/B)$.

$$
g^2(P+B)\log(1+P/B)\ge 2B\log B-B+1.
$$

Let $P_{\log}$ be the largest power passing this test and $P_\star$ the true TIN power threshold for $0<g<1/\sqrt2$. The explicit test captures the **full leading term** of the operational threshold.

$$
\lim_{g\downarrow0}g^3P_{\log}(g)=\lim_{g\downarrow0}g^3P_\star(g)=\sqrt e.
$$

![Symmetric thresholds in the reduced parameter u. The logarithmic sufficient threshold approaches square root of e, while the earlier sufficient threshold approaches one.](figures/thresholds.svg)

*The shaded band shows the gain over the [earlier sufficient test](https://arxiv.org/abs/2612.33640v2) $u^2+gu\le1$. Both curves are sufficient thresholds. A point above them needs a separate argument. Open circles mark limits. The graph is [computed](figures/README.md). The [asymptotic result](lean/TIN/Theorems.lean#L90-L94) and the two marked examples have Lean proofs.*

## 3. What can the entropy comparisons prove?

**[Theorem 3](lean/TIN/Theorems.lean#L53-L63) · Unequal powers and gains.** Let $E_i$ be the entropy deficit of receiver $i$’s output relative to its white Gaussian reference. Let $F_i$ be the corresponding deficit of user $i$’s interference plus noise at the other receiver. Can one choice of coefficients make both inequalities hold for every block length and every pair of independent, centered, full-power inputs?

$$
E_i+b_i F_j\ge a_i F_i,\qquad a_i\ge 1+b_j,\qquad i=1,2.
$$

For nonzero cross gains, a [sharp relative entropy inequality](lean/TIN/LemmaOne.lean#L261-L287) for martingale pairs yields a [closed-form answer](docs/Results.md). Diagonal Gaussian inputs already impose all necessary constraints. [Allowing the weights to depend on block length](lean/TIN/DimensionWeights.lean#L215-L225) gives the same criterion.

The criterion is **necessary and sufficient for those comparisons** and **sufficient for TIN optimality**. Under symmetry it reduces to the [logarithmic test](lean/TIN/SymmetricRows.lean#L15-L35). A failed test leaves room for stronger converses.

## 4. When does mixing help?

**[Theorem 4](lean/TIN/Theorems.lean#L65-L85).** A convex mixture of valid comparisons at each receiver certifies TIN optimality if both combined signed measures have nonnegative tails. For finitely many constant-density pieces and atoms, feasibility reduces to a linear program.

- **Adding a noise level.** For $0<g<1/\sqrt2$, optimizing a second noise level raises the logarithmic power threshold precisely when $g<g_c$, where $0.4177404<g_c<0.4177405$. The [power gain](lean/TIN/TransitionAxes.lean#L270-L291) satisfies $g^2(P_{\mathrm{two}}-P_{\log})\to1/2$ as $g\downarrow0$.
- **Mixing paths.** At $(P,g)=(1,0.5813)$ and $(10,0.3821)$, mixtures certify TIN optimality while **every two-level choice fails**. The strict improvement extends to [one-sided rectangles](lean/TIN/Rectangles.lean#L112-L163) of positive width. At each point, [all 225 ordered pairs](lean/TIN/RampPure.lean#L143-L162) of unmixed paths in the corresponding 15-path library fail the tail test. The mixtures also [certify asymmetric channels](lean/TIN/MatrixBoxes.lean#L369-L385).

The [derivations](docs/Derivations.md) explain how nonnegative tails replace exact cancellation. The [full statements](docs/Results.md) specify the sharp inequality, coefficient test and asymmetric regions.

## What has been verified?

**Lean 4 checked the formal proofs labeled Theorems 1–4.** The [recorded run](lean/evidence/summary.json) passed 21 of 21 steps. It indexed 2,421 named results in 239 TIN modules and inspected 331 selected statements. [Kernel replay](lean/evidence/kernel.log) matched 36,681 logical declarations across 1,408 modules. The [verification guide](docs/Verification.md) separates Lean proofs, finite arithmetic checks and the mathematical review needed to match the formal statements to the supplemental material.

The four main theorems do not invoke [Wydaeghe’s sum-capacity theorem](https://doi.org/10.5281/zenodo.25436840). A [separate refinement](lean/TIN/Wydaeghe.lean#L66-L89) uses it to identify the true TIN threshold with the Gaussian benchmark for sufficiently small positive symmetric gains.

<details>
<summary><strong>Reproduce the checks and browse the proofs offline</strong></summary>

With Git, Elan and Python 3.12 available, run from the repository root

```sh
cd lean
lake exe cache get
sh ./check.sh
```

Open `lean/index.html` locally for the interactive diagram or `lean/evidence/Index.html` for the searchable theorem index. The [section guide](lean/docs/Paper.md) maps individual statements to the formal proofs. The [reproduction guide](lean/docs/Reproduce.md) explains the reports and the trusted dependencies.

</details>

## Citation and rights

Use the identifier of the work you cite. [BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff) · [Release v1.0.2](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/tag/v1.0.2) · [Archive and checksums](docs/Archive.md)

**The original article, the supplemental material and their figures remain under copyright. All rights reserved.** Original code is under [MIT](lean/LICENSE). Original project documentation and standalone diagrams are under [CC BY 4.0](lean/LICENSE-CC-BY-4.0.txt). See [license scope](LICENSE.md) and [third-party notices](lean/THIRD_PARTY.md).
