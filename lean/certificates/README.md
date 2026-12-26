# Finite verification for the manuscript

Use Python 3.12 with assertions enabled. The programs use only the standard library. No seed, solver or tolerance is required. From this directory, check the files before running any verifier.

    shasum -a 256 -c SHA256SUMS
    python3 -B indices.py
    python3 -B scaled_indices.py
    python3 -B table.py
    python3 -B independent.py
    python3 -B mix-one.py
    python3 -B mix.py
    python3 -B separation.py
    python3 -B fixedgain.py
    python3 -B extensions.py
    python3 -B twolevel.py

Each archived log contains the expected output. The two JSON files are integer data for the constructions in Corollary 1. Both libraries use 15 distinct paths with 66 edges each, with a vertex grid of 10⁻¹². Appendix D gives the data format and the reduction from (93) to (94).

| File | Knots | Lower bound for (95) | All 225 single-path pairs in (96) |
|---|---:|---:|---:|
| p.5813.json | 2,524 | > 0.000038 | < −0.151 |
| p.3821.json | 2,497 | > 0.000026 | < −0.167 |

The two original verifiers bound signed densities on a 10⁻³⁶ grid. The independent implementation builds exact local sums with common denominators, interpolates to the common knots, then rounds completed tails outwards at 10⁻⁴⁰. It checks both scaled regions, both symmetric corners and every ordered pair within each given library with the specified diagonal bounds. The path proof is independent of how the paths were found.

The scaled_indices program additionally checks two unequal channels for the endpoint ratio a_N/x_i and column indices. The 16 sampled tail values only check the change of units. The all-knot scripts above and Appendix D establish the continuous inequalities.

The remaining programs bound the signs in the exclusion proof in Appendix B, the transition in Proposition 3, 24 threshold roundings including the extra power 0.1, and four explicit two-level examples. These finite checks use the analytic results of the paper. The full reproducibility archive includes both figures' data generators, the numerical search, and symbolic cross-checks.
