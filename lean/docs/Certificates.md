# Replaying the finite certificates

The [certificate directory](../certificates/) contains the original verification files for the supplemental material. [The replay driver](../scripts/replay.py) runs the ten original Python programs. Its report records a separate arithmetic check. It produces no Lean proof terms and requires no Lean installation.

## Reproduce the audit

Run these commands from the directory containing `check.sh`. Use Python 3.12 with assertions enabled. The standard library suffices. No downloads, random seed, solver or floating-point tolerance are required.

```sh
python3 -B scripts/replay.py > replay.json
python3 -m json.tool replay.json
```

Check the first command's exit status. Success requires exit code zero, `"status":"pass"`, ten entries in `matched_logs` and two rejection reasons for each JSON file in `rejected_tampering`. On a failed check the driver returns a nonzero exit code and includes `error` in the JSON. The exact release commands and Python version appear in `evidence/summary.json`.

1. The driver checks the pinned SHA-256 of [the manifest](../certificates/SHA256SUMS), its inventory and all 23 listed files. These comprise ten programs, ten reference logs, two integer data files and the original README.
2. Each program runs in its own temporary directory with the two JSON files beside it. The driver compares stdout byte for byte with the archived log and checks that both data files retain their original bytes. The child interpreter uses isolated mode, disables site initialization and bytecode writes, and emits UTF-8 with LF line endings.
3. For each library the driver sets the first vertex's $a_0$ to zero in every copy of the first path, preserving path counts and weights. The changed data exist only in temporary directories. The driver requires rejection at the digest assertion in `independent.py` and separately at the $a_0>0$ assertion in the matching mixture program. An unrelated exception fails the audit.

To inspect the independent path check alone, run `cd certificates` followed by `python3 -B independent.py`. Its expected output is [independent.log](../certificates/independent.log).

## Certified finite bounds

Each JSON file contains 20 weighted lists of 66 integer triples on a $10^{-12}$ grid. Aggregating repeated lists gives 15 distinct paths of 66 edges each. The checker reconstructs each endpoint from the channel. Counts below include the right limit at zero and the endpoint one.

| Corner $(P_0,g_0)$ | Data | Knots | Mixture lower bound (95) | Best single-path pair upper bound (96) |
|---|---|---:|---:|---:|
| $(1,0.5813)$ | [p.5813.json](../certificates/p.5813.json) | 2,524 | $>0.000038$ | $< -0.151$ |
| $(10,0.3821)$ | [p.3821.json](../certificates/p.3821.json) | 2,497 | $>0.000026$ | $< -0.167$ |

The lower bound applies to the minimum of $\overline A(\xi)$ and $\overline A(\xi)+(\xi/v)\overline C(v)$ for $0<\xi\le v\le1$, using the finite reduction in Appendix D. The upper bound concerns the best worst-case tail when each receiver chooses a single path. It covers the 225 ordered pairs at each corner with the specified diagonal bounds. Other path libraries remain outside this comparison.

| Program | Exact arithmetic or finite regression coverage |
|---|---|
| `mix-one.py` and `mix.py` | Check the two corners in table order. Verify matrix inequalities, round signed densities outwards in units of $10^{-36}$ per tick, scan the knots and directly evaluate a failing knot for each ordered pair using rational sums. |
| `independent.py` | Reconstruct both libraries from raw bytes. Evaluate local tails using common integer denominators, interpolate exactly, then round completed tails outwards in units of $10^{-40}$. Recheck both scaled minima and all 450 ordered pairs. |
| `indices.py` | Check 56 configurations from seven channels, four sign pairs and two receiver orders. Test the effect of swapping the gain or disturbance arrays. |
| `scaled_indices.py` | Check endpoint scaling and transmitter indices on two unequal channels, including 16 sampled tail values. The samples serve as regression checks. |
| `table.py` | Bracket four gain thresholds at six powers to check rounding to six decimal places. Check three additional signs and the asymmetric weight example. |
| `separation.py` | Enclose the tangent values and slopes of $\Gamma$ at $s_*=1$ and $s_*=3/2$ for the respective corners in Appendix B. |
| `fixedgain.py` | Verify eight scalar probes bounding the transition in Proposition 3. The supplemental material treats uniqueness and monotonicity separately. |
| `extensions.py` | Recheck four asymmetric slacks, 24 rounded thresholds, the transition signs and the two exclusions using rational logarithm bounds. |
| `twolevel.py` | Verify two strictly positive margins and a negative logarithmic margin at each of $(100,0.20970)$, $(1000,0.10655)$, $(10000,0.05192)$ and $(1230,0.1)$. |

## From the path data to the capacity assertions

The kernel checks the decoded path geometry and the bounds on the associated real tails. `RampData` uses a slope scale of $10^{100}$. `RampSweep` checks the sorted events, including changes of slope and atom conventions, and `RampTables` ties both columns to the payloads. `CertifiedTails.entries5813` and `entries3821` provide 2 × (2,524 + 2,497) = 10,042 column samples. `margin5813` and `margin3821` then give the strict continuum bounds. The right limit at zero can differ from the value including the zero atom.

For the upper witnesses, `RampPure.adjusted` widens **each** stored upper value by one unit of $10^{-40}$. This allows the individual segments to be rounded upward even when the completed sample is exactly on the coarser grid. Lean rechecks the strict failure bounds with the widened entries. The original JSON files, the pair labels, and both stated strict bounds are unchanged.

`MatrixBoxes.corollary_one` and `corollary_ten` conclude equality of the operational sum capacity and the TIN rate. The companion Python programs independently check the archived bytes and reconstruct the three generated data files. Lean proves the statements about the embedded integer data, while the connection to the external JSON file bytes is checked by the reproducible Python comparison. The search used to discover the paths is outside the proof.
