# Statements and proof dependencies

The [reference fingerprints](../reference/SHA256SUMS) identify the original PDF, single-file LaTeX source and Overleaf archive used for the [section guide](Paper.md). To verify the three originals, use the filenames listed in the manifest and run `shasum -a 256 -c /path/to/reference/SHA256SUMS` from the directory containing them.

The checksums below refer to copies of the [supplemental material on Zenodo](https://doi.org/10.5281/zenodo.25643817). The revised notice on page 26 distinguishes the original result, the AI-generated extensions and the scope of the Lean checks.

To check the PDF, run `shasum -a 256 /path/to/downloaded.pdf` and compare the result with the appropriate digest.

| Zenodo PDF | SHA-256 |
|---|---|
| Revised provenance and disclaimer on page 26 | `70a8e73b835a484866cce43776b919ac806b1acbb63d0611914e181144dd1620` |
| Earlier copy with the DOI beneath the title | `8fb827de637fbcfa22e23d22030cf0ae46230c9715354b354af2ac74193a3265` |
| Curator names and disclaimer, before the title-page DOI | `70203d1c29cbd8e75be464b5fbd32a29f7a8683d420ac21b35f06080caa42da5` |
| Disclaimer before curator names | `d71ea4d25c208108de0c3918d95ed3c1a91cbffd130ff5468bff3f892089da54` |
| Revised acknowledgment only | `be01232f43d786391e30e8b699ea980f15fb371416b68df7a22e3ca40174333b` |
| Initial deposit, before the acknowledgment correction | `20c900f0e5ea851be7bf94f9a14a8c38624df7f140f7d13b03a10a7fd9ac7a34` |

All names below omit the prefix `TIN.` unless they belong to the cited project. The [searchable index](../evidence/Index.html) shows the elaborated types, defining files, lines and transitive axioms. [Inspect.lean](../evidence/Inspect.lean) contains reproducible statement and axiom probes.

## What equality of rates means

`Operational.sumCapacity a b q₁ q₂ P₁ P₂` takes the supremum over achievable sum rates for the real Gaussian channel. The Booleans choose the two signs independently, with `true` choosing the negative root. The gain index identifies the interfering transmitter. Hence receiver one observes its own signal plus the signal of transmitter two at gain g₂ and standard Gaussian noise. The variant `sSup (Operational.ratesFor c g₁ g₂)` uses explicit signed gains with squared values specified in the channel.

In [PhysicalCode](../TIN/PhysicalCode.lean), a trial has two finite message sets, two encoders and separate measurable decoders. Messages are uniform and independent. The powers are averaged over messages and coordinates. `Encoding.Trial.code` uses the larger of the two marginal average errors. Joint error is bounded by their sum. The criterion permits arbitrarily large blocks, arbitrarily small error and an arbitrarily small loss in sum rate. Rates are in nats per real channel use. `Operational.capacity_is_lub` and `RateBound.physical_capacity` address the real supremum. At zero cross gain on both links all positive symmetric powers are optimal. We use the real-valued power threshold only at positive gain.

The random construction includes a joint choice of codebooks satisfying both budgets, the error estimates and the rate targets. See `BlockBooks.one_shot`, `BlockBudget.budget`, `BlockScore.miss_tendsto`, `BlockCoding.pair` and `BlockCoding.boundary_rate`. The converse uses decoder data processing, Fano bounds, centering, and padding to the full powers. `ThresholdInterval.interval` proves attainment of the finite positive endpoint using independent repetitions and a silent symbol. It does not require a separate concavity theorem for the capacity function.

## Numbered results

| Result | Public entries | Exact scope |
|---|---|---|
| Theorem 1 and Fig. 1 | `Theorems.theorem_one`, `Theorems.axis` | Universal and existential projections of optimality and the weighted method. The quarter-circle arc and unit axis intercepts are included. Both tests in the positive-coordinate existential disjunction are strict. |
| Theorem 2 | `Theorems.theorem_two`, `Theorems.asymptotically_sharp`, `Theorems.symmetric_bounds` | Logarithmic sufficient condition, greatest positive certified power and both leading limits. The sign pair stays fixed. No small-gain result from [10] enters these proofs. |
| Theorem 3 | `Theorems.theorem_three`, `SingleRow.receiver_one`, `SingleRow.receiver_two`, `DimensionWeights.theorem_three`, `SymmetricRows.characterization` | Independent centered full-power inputs and diagonal Gaussian inputs give the same test. The pair is ordered as in the supplemental material. The equivalence concerns existence of comparison coefficients. Its capacity implication is one-way. |
| Theorem 4 | `Theorems.theorem_four`, `Theorems.theorem_four_lp`, `KernelCapacity.capacity_eq_lp`, `KernelEndpoint.no_improvement` | A finite menu of valid inequalities and weights passing both tail tests suffice. `KernelCapacity.Rows` binds the comparisons to the two physical entropy deficits. The LP uses one weight vector per receiver, shared by both columns. |
| Lemma 1 | `LemmaOne.comparison`, `LemmaOne.fixed_dimension`, `LemmaOne.characterization` | General square-integrable martingale pairs, including infinite conditional KL cost. The equivalence holds separately at each positive dimension. |
| Proposition 1 | `GaussianBenchmark.benchmark_iff`, `GaussianBenchmark.threshold`, `Theorems.symmetric_bounds` | Actual KL mutual information for arbitrary independent Gaussian blocks, including singular inputs, subject to upper power constraints. |
| Proposition 2 | `PhysicalTwo.proposition_two`, `PhysicalTwo.lower_endpoint` | Operational sufficiency at the two observation levels, including the single-inversion formulation. |
| Proposition 3 | `TransitionAxes.proposition_three`, `TransitionAxes.contact`, `ProbeBounds.lower_probe`, `SharpBracket.bracket` | Three intervals, uniqueness and location of the transition, two strict crossover equivalences, strict Gaussian gap and the limit 1/2. |
| Proposition 4 | `GeneralPath.proposition4`, `DeficitIdentity.proposition4`, `OneEdge.chord` | Arbitrary admissible finite paths, including constant levels. The second entry uses the standardized entropy deficit directly. |
| Corollary 1 | `MatrixBoxes.corollary_one`, `MatrixBoxes.corollary_ten`, `Rectangles.rectangles` | Both asymmetric boxes, including zero cross gains, and a common positive width of the two separation rectangles. No numerical width is required. |
| Table I | `TableOld.six_decimals`, `TableLogarithmic.roundings`, `TableGaussian.roundings`, `TableWitness.gains`, `TableWitness.logarithmic_margins` | Four columns of rounded roots and five exact achievable points. The latter are witnesses, with no maximality claim. |

## Proof routes and appendices

* **The sharp entropy inequality.** `FiniteCost.measure_minimum`, `Generator.poincare`, `HeatAnalytic.flows`, `ActualScores.scores`, `FiniteEnvelope.envelope_realized` and `ScoreReceiver.envelopes` supply the finite-input analysis. The proof uses an envelope comparison for the optimal value. It needs no smooth choice of the minimizer. `PartitionKL.physical_cost_le` and `LemmaOne.comparison` extend the bound to general laws. Necessity follows from deterministic tests.
* **The two-level transition.** `TwoDown.strict_down`, `TwoOpen.stable`, `TwoCompact.attained` and `TwoGainCompact.greatest` provide interval and endpoint arguments. `Crossover.crossover` uses the algebraic sign function. `TwoGap.strict` separates the two-level and Gaussian thresholds. `TwoTails.embedding` realizes the zero tails in the signed-kernel criterion.
* **Asymptotics.** `Cost.uniform_first` and `Cost.uniform_second` cover compact positive ranges of the leading coefficient, including a vanishing second weight. `Cost.localized`, `Cost.two_level_expansion`, `Cost.power_advantage` and `Cost.parameters_near_optimum_sequence` include arbitrary sequences of gains converging from the right. The scalar Gaussian expansion is independent of [10].
* **Matrix paths.** `MatrixMI.gram_path_within`, `MatrixMono.mono` and `MatrixBoxes.finite_path` establish the calculus for finite positive priors. Exact-power finite approximation, Gaussian-smoothed entropy continuity and convergence of slopes extend the resulting inequality to general priors. See `FullQuantize.exists_family`, `SmoothContinuity.entropy_tendsto`, `ZeroCurve.at_zero` and `GeneralCurve.curve_exists`. The final path theorem has no finite-support hypothesis. A separate arbitrary-prior matrix-gradient formula is not needed for this route.
* **Signed tails.** `PathLP.feasible_iff` tests both traces where appropriate. `PathLP.symmetric_iff` implements the symmetric reduction. `CertifiedTails` and `RampPure` connect the finite integer certificates to the actual path functions. See [Certificates.md](Certificates.md).

## Where the cited theorem enters

R. Wydaeghe, [Sum capacity at every power for symmetric Gaussian interference channels with sufficiently weak interference](https://github.com/rwydaegh/sum-capacity/tree/99a22b02118beac3b9d047be315c71d2b9b12c79), version pinned in [lake-manifest.json](../lake-manifest.json). The source module is [Six.HighTheorem](https://github.com/rwydaegh/sum-capacity/blob/99a22b02118beac3b9d047be315c71d2b9b12c79/formal/six/lean/Six/HighTheorem.lean). Wydaeghe denotes the squared cross gain $q$ by $g$ and uses $q^2P$ in his schedule. The first two physical contacts are $p/q$ and $s/(2q^2)$.

`FirstTransition.CitedFirstBranch` states the required intermediate fact. `Wydaeghe.cited_first_branch` proves it by applying `Six.sum_capacity_at_every_power` and `BridgeSupport.commonSupport`. `Users.mem_sum` reverses the gain indices to use the receiver convention of `Letters.Operational.region`. `RatePair.split` supplies two simultaneous rate targets, and `Expurgate.limit_upper` via `Expurgate.subset_peak_nonneg` handles positive per-codeword power slack. The endpoint argument then yields `Wydaeghe.eventual`, `Wydaeghe.first_branch`, `Wydaeghe.threshold_expansion`, `Wydaeghe.gap_expansion` and `Wydaeghe.gap_limit`. The small-gain cutoff is existential.

## Reproduction and trust boundary

[check.sh](../check.sh) checks the source digests and Git revisions, builds the aggregate, checks transitive axioms, traces explicit dependencies, inspects selected types and replays mathematical declarations. [Replay.lean](../Replay.lean) uses Lean's kernel replay operation on every reachable TIN, Letters and Six module. The starting environment contains no modules from those three projects. Generated theorems with the same name must have identical types and proofs. Compiler-only helpers are logged and excluded from the logical environment. The source and binary import traversals must yield the same set of reachable project modules. The installed Lean toolchain, upstream mathlib and its dependencies remain the trusted base. A second check runs the stock LeanChecker on ten selected modules, in one process per module. These checks complement the joint replay of the entire project closure.

[Trace.lean](../Trace.lean) records references in types and proof bodies. [dependencies.json](../evidence/dependencies.json) lists local named lemmas reachable from selected targets and the first references into the cited project. [Audit.lean](../Audit.lean) separately collects transitive axioms. The replay also walks the constants referenced by the reconstructed declarations in TIN, Six and Letters directly, without consulting the imported axiom cache. This traversal checks the union of the axioms reachable from all replayed roots. Individual axiom lists come from the Lean audit. The statement probes record the printed types and check the axiom lists against the audit. The public count is for explicitly named theorems and lemmas matched to lines. The kernel count includes generated results and private lemmas. Neither count measures the accuracy of the supplemental material.

The curators have not verified the correspondence between the formal statements and the supplemental material. Numerical plotting, historical priority, bibliographic assertions and open questions are outside the formal claims. Some proofs use different intermediate lemmas from those in the supplemental material.
