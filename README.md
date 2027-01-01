# When does treating interference as noise achieve sum capacity?

Shuo Tan and Syed A. Jafar · University of California, Irvine

For the real two-user Gaussian interference channel, **the universal region is a quarter disk**. Treating interference as noise (TIN) achieves sum capacity on every channel with the same reduced parameters exactly when $u_1^2+u_2^2\le 1$.

[Original article · arXiv v2](https://arxiv.org/abs/2612.33640v2) · [PDF](papers/arxiv-2612.33640v2.pdf) · [Explore the quarter disk](https://tseason2022.github.io/papers/noisy-interference/) · [BibTeX](CITATION.bib)

> [!NOTE]
> **Provenance and disclaimer for the [AI-generated supplemental material](papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf)**
>
> The authors established the universal quarter-disk criterion for TIN optimality in [the original article](https://arxiv.org/abs/2612.33640v2). To facilitate further investigation of possible extensions, they curated this AI-generated supplemental material from a series of guided exchanges with GPT-6.2 and GPT-6.3 Astra.
>
> **The curators have not verified the proposed extensions, proof strategies or derivations.** AI-generated arguments may omit assumptions, overlook boundary cases or contain logical or algebraic errors. The references and citations have not been independently checked. Please verify all claims and sources before relying on them.
>
> Lean 4 checked the proofs of the [formal statements labeled Theorems 1–4](lean/TIN/Theorems.lean#L25-L81) under the assumptions encoded in Lean. The correspondence with the written claims still requires independent review. [Scope of the checks](docs/Verification.md#supplemental-material)

**What changes outside the disk?** At the reduced pair $(1,1)$, [two symmetric channels](https://tseason2022.github.io/projects/tin-beyond-the-quarter-disk/#example) give opposite answers. Time division beats TIN on one, yet TIN achieves sum capacity on the other. The supplement asks which pairs admit both outcomes and how to test a specified channel.

| Resource | Read, explore or reproduce | Persistent identifier |
|---|---|---|
| Original article | [Universal quarter disk · 15 pages](papers/arxiv-2612.33640v2.pdf) | [arXiv:2612.33640v2](https://arxiv.org/abs/2612.33640v2) |
| AI-assisted supplement | [Beyond the quarter disk · 26 pages](papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf) · [Compare the three regions](https://tseason2022.github.io/projects/tin-beyond-the-quarter-disk/) | [10.5281/zenodo.25643817](https://doi.org/10.5281/zenodo.25643817) |
| Lean 4 formalization | [Source](lean/) · [Standalone repository](https://github.com/TSEason2022/tin-beyond-the-quarter-disk) · [Download v1.0.2 ZIP](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/download/v1.0.2/TIN-Lean.zip) | [10.5281/zenodo.25643783](https://doi.org/10.5281/zenodo.25643783) |

[Release v1.0.2](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/tag/v1.0.2) includes the 29 December 2026 revision of the original article. Its reference [8] points to the supplemental material. The supplemental PDF, Lean proof sources and recorded checks are unchanged from v1.0.1.

[Theorem statements](docs/Results.md) · [Derivations](docs/Derivations.md) · [Lean proofs](lean/TIN/Theorems.lean) · [Verification record](docs/Verification.md)

## 1. What do two reduced parameters determine?

For unit direct gains and noise variances, write $Y_i=X_i+h_{ij}X_j+Z_i$, with $j=3-i$. Define $B_i=1+h_{ij}^2P_j$ and $u_i=|h_{ji}|B_i$. Compatible channels share the same reduced pair and cross-gain signs. Their powers and gain magnitudes may differ, with $P_1,P_2>0$. TIN uses independent full-power Gaussian codebooks and single-user decoding.

In the [original article](https://arxiv.org/pdf/2612.33640v2#page=3), Theorem 1 establishes the universal quarter disk. Theorem 2 shows that a specified channel achieves sum capacity with TIN if

$$
\frac{u_1^2}{B_1}+u_2^2\le 1,\qquad u_1^2+\frac{u_2^2}{B_2}\le 1.
$$

**Theorem numbers below refer to the [supplemental material](papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf).**

![The three regions of TIN optimality and two opposite outcomes at (1,1). At power 9/8 and gain 2/3 time division improves on TIN. At power 100 and gain 1/5 TIN achieves log 21.](figures/regions.svg)

*At the marked point, both channels have equal user powers and equal cross-gain magnitudes. The first admits a higher sum rate by time division. For the second, a matching converse proves optimality. The [two proofs](lean/TIN/Opening.lean#L121-L155) cover either sign of each gain. Rates are in nats per real channel use.*

**[Theorem 1](lean/TIN/Theorems.lean#L25-L41).** For positive $u_1,u_2$, two exact tests determine the three regions.

| TIN is optimal on | Necessary and sufficient condition |
|---|---|
| Every compatible channel | $u_1^2+u_2^2\le 1$ |
| At least one compatible channel | $\min(u_1,u_2)<1$ or $\max(u_1,u_2)<\sqrt{e}$ |

The first row is the [original result](https://doi.org/10.48550/arXiv.2612.33640), including the arc. The second is the proposed extension. Outside the disk, pairs passing the second test give **Some but not all**. Pairs failing it give **None**, including the stepped boundary. On either axis the answer changes directly from **Every** to **None** just beyond the unit intercept.

**Why keep the individual powers and gains?** The weighted comparisons of Theorem 3 already recover both boundaries. A stronger sufficient condition can certify additional channels [only in the mixed region](lean/TIN/ProjectionConsequences.lean#L70-L99).

## 2. How sharp is a single logarithmic test?

**[Theorem 2](lean/TIN/Theorems.lean#L43-L51).** For power $P>0$ per user and common cross-gain magnitude $g$, let $B=1+g^2P$. By Theorem 1, TIN optimality requires $u_1=u_2=g+g^3P<\sqrt{e}$. The [logarithmic test](https://tseason2022.github.io/projects/tin-beyond-the-quarter-disk/#symmetric) gives a **sufficient** condition for $C_\Sigma=\log(1+P/B)$, with natural logarithms.

$$
g^2(P+B)\log(1+P/B)\ge 2B\log B-B+1.
$$

For fixed signs and $0<g<1/\sqrt{2}$, let $P_{\log}$ be the largest power passing this test and $P_\star$ the true TIN power threshold. As $g$ tends to zero, **both thresholds are asymptotic to $\sqrt{e}/g^3$**.

$$
\lim_{g\downarrow0}g^3P_{\log}(g)=\lim_{g\downarrow0}g^3P_\star(g)=\sqrt{e}.
$$

![Symmetric thresholds in the reduced parameter u. The logarithmic sufficient threshold approaches square root of e, while the earlier sufficient threshold approaches one.](figures/thresholds.svg)

*The shaded band shows the gain over the [earlier sufficient test](https://arxiv.org/abs/2612.33640v2) $u^2+gu\le1$. Both curves are sufficient thresholds. A point above them needs a separate argument. Open circles mark limits. The graph is [computed](figures/README.md). The [asymptotic result](lean/TIN/Theorems.lean#L91-L94) and the two marked examples have Lean proofs.*

## 3. What can the entropy comparisons prove?

**[Theorem 3](lean/TIN/Theorems.lean#L53-L62) · Unequal powers and gains.** Let $E_i$ be the entropy deficit of receiver $i$’s output relative to its white Gaussian reference. Let $F_i$ be the corresponding deficit of user $i$’s interference plus noise at the other receiver. Can one choice of coefficients satisfy the following inequalities for both $i=1,2$, every block length and every pair of independent, centered, full-power inputs?

$$
E_i+b_i F_j\ge a_i F_i,\qquad a_i\ge 1+b_j.
$$

For nonzero cross gains, a [sharp relative entropy inequality](lean/TIN/LemmaOne.lean#L261-L287) for martingale pairs yields a [closed-form answer](docs/Results.md). Diagonal Gaussian inputs already impose all necessary constraints. [Allowing the weights to depend on block length](lean/TIN/DimensionWeights.lean#L215-L225) gives the same criterion.

The criterion is **necessary and sufficient for those comparisons** and **sufficient for TIN optimality**. Under symmetry it reduces to the [logarithmic test](lean/TIN/SymmetricRows.lean#L15-L35). A failed test leaves room for stronger converses.

## 4. When does mixing help?

**[Theorem 4](lean/TIN/Theorems.lean#L64-L81).** A convex mixture of valid comparisons at each receiver certifies TIN optimality if both combined signed measures have nonnegative tails. For finitely many constant-density pieces and atoms, feasibility reduces to a linear program.

- **Adding a noise level.** For $0<g<1/\sqrt{2}$, optimizing a second noise level raises the logarithmic power threshold precisely when $g<g_c$, where $0.4177404<g_c<0.4177405$. The [power gain](lean/TIN/TransitionAxes.lean#L270-L291) satisfies $g^2(P_{\mathrm{two}}-P_{\log})\to1/2$ as $g\downarrow0$.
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

Cite the original article for the universal quarter disk, the supplemental material for the proposed extensions and the Lean archive for the formalization.

[BibTeX](CITATION.bib) · [Citation metadata](CITATION.cff) · [Release v1.0.2](https://github.com/TSEason2022/tin-gaussian-interference-channel/releases/tag/v1.0.2) · [Archive and checksums](docs/Archive.md)

**The original article, the supplemental material and their figures remain under copyright. All rights reserved.** Original code is under [MIT](lean/LICENSE). Original project documentation and standalone diagrams are under [CC BY 4.0](lean/LICENSE-CC-BY-4.0.txt). See [license scope](LICENSE.md) and [third-party notices](lean/THIRD_PARTY.md).
