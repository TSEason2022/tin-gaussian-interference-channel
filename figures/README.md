# Reading the figures

## Compatible channels

[The first diagram](regions.svg) is a schematic rendering of [Theorem 1](../lean/TIN/Theorems.lean#L24-L41). Positions are set directly from the unit circle and the cutoffs $1$ and $\sqrt e$. The two strict tests for the interior use open boundaries. The same point $(1,1)$ represents both channels, and the [two rate comparisons](../lean/TIN/Opening.lean#L121-L155) are exact.

## Symmetric thresholds

[The second diagram](thresholds.svg) plots two sufficient thresholds in $u=g(1+g^2P)$ for $0<g<1/\sqrt2$. The earlier test in the [original arXiv article](https://arxiv.org/abs/2612.33640v1) is equation (8) of the [supplemental material](../papers/Tan-Jafar-Beyond-the-Quarter-Disk.pdf). The logarithmic test is equation (9). The figure shows where the latter improves the sufficient region. It does not plot the unknown operational threshold at arbitrary gains.

To reproduce the chart from the repository root with Python 3.12, run

```sh
python3 -B figures/thresholds.py
```

**Computed.** The [script](thresholds.py) uses 40-digit decimal arithmetic. It evaluates the earlier positive root directly and brackets the logarithmic root by deterministic bisection at 161 interior gains. Each bracket passed the sign checks with final width at most $10^{-12}$ in $u$. There is no random seed or external solver. At $g=1/5$ the two thresholds in $u$ are approximately 0.9049875621 and 1.1407423123. The SVG connects the samples and marks the endpoint limits with open circles.

**Lean statement.** The logarithmic test and its leading asymptotic term are encoded in [Theorem 2](../lean/TIN/Theorems.lean#L43-L51). TIN optimality at $g=1/5$, $P=100$ follows from the logarithmic test. Failure of TIN at $g=2/3$, $P=9/8$ follows separately from time division.

The diagrams are original project illustrations under [CC BY 4.0](../lean/LICENSE-CC-BY-4.0.txt). The plotting script is under [MIT](../lean/LICENSE). The [figures in the two PDFs](../LICENSE.md) retain their separate copyright.
