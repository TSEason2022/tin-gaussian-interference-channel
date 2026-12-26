#!/usr/bin/env python3
"""Build reports/Index.html from the audit reports. No network or packages."""
import argparse
from collections import Counter
from html import escape
import json
from pathlib import Path
from string import Template
from urllib.parse import quote


# Short subject labels refer to the owning module, which can differ from the
# namespace of a declaration. The theorem text always comes from the audit.
SUBJECTS = {
    "ActualScores": "Conditional and output scores at the finite-input optimum",
    "AdditiveMI": "Mutual information and information density in additive channels",
    "AppendixC": "Two-level power threshold expansion in Appendix C",
    "AsymmetricSlack": "Weights and four margins for the asymmetric example",
    "Asymptotic": "Small-gain limit of the symmetric logarithmic criterion",
    "BalanceMargins": "Balancing the two margins at the logarithmic threshold",
    "Balanced": "Equal interference-plus-noise powers",
    "BlockBooks": "Random coding with two independent codebooks",
    "BlockBudget": "Average power of independently concatenated codewords",
    "BlockCoding": "Achievability for independent input blocks",
    "BlockFlatten": "Concatenation of Euclidean blocks and Gaussian noise",
    "BlockInfo": "Likelihood tests and moment bounds for block inputs",
    "BlockLLN": "Weak law of large numbers for repeated blocks",
    "BlockMean": "Mean information density and block mutual information",
    "BlockScore": "Likelihood tests and missed detections over repeated blocks",
    "Boxes": "Conditional sum capacity on two explicit regions",
    "BridgeDecoder": "Equivalence of the two decoder error formulas",
    "BridgeSupport": "A common supporting line at the two stationary powers",
    "Capacity": "Sum capacity on the axes and necessary conditions for TIN",
    "CapacityTail": "From signed kernel tails to the sum-capacity bound",
    "CertifiedTails": "Certified mixture tails for the two asymmetric regions",
    "ChannelLaw": "Receiver comparisons under the channel input and noise laws",
    "Chord": "The quarter disk and the chord comparison",
    "CodeAchieve": "Random coding for the Gaussian interference channel",
    "CodeBooks": "Joint distribution of the codebooks and noise",
    "CodeBudget": "Concentration of Gaussian codebook energy",
    "CodeConcat": "Concatenation of deterministic two-user codes",
    "CodeMiss": "Missed detections for Gaussian codewords",
    "CodeScore": "Likelihood tests for independent Gaussian codebooks",
    "CodeShare": "Time sharing for arbitrary power allocations",
    "Coercive": "Existence of a minimizer for the finite-support dual",
    "CompactDensity": "Mean-square approximation by smooth functions of compact support",
    "Comparison": "From the optimizing flow to both receiver inequalities",
    "Competitor": "Perturbing the conditional Gaussian mean",
    "Contraction": "Contraction of conditional scores",
    "Controls": "Rejection of altered certificates",
    "Converse": "The normalized criterion and the conditional converse",
    "Coordinates": "Correspondence between reduced parameters and channels",
    "Corner": "Conditional bounds at the two symmetric corners",
    "Cost": "Asymptotic cost of the second observation",
    "CostBase": "Leading-order cancellation in the two-level expansion",
    "CostFirst": "First margin near the two-level power threshold",
    "CostLocal": "Localization of nearly optimal two-level parameters",
    "CostM": "Exact remainder for the scalar comparison",
    "CostMono": "Monotonicity of the first margin numerator",
    "CostScale": "Logarithmic scales in the two-level expansion",
    "CostSecond": "Second margin at small cross gains",
    "CostUniform": "Uniform expansions of the two normalized margins",
    "CostZ": "Logarithmic correction to the first margin",
    "Covariance": "Covariance comparison in Proposition 1",
    "Crossover": "Unique sign change on the logarithmic boundary",
    "DecoderDPI": "Data processing from a Gaussian mixture to the decoded message",
    "DeficitIdentity": "Scalar and matrix representations of the entropy deficit",
    "Deficits": "Entropy deficits and the conditional TIN converse",
    "DeterministicKL": "Deterministic inputs and necessity in the entropy comparison",
    "DiagonalSufficiency": "Sufficiency of both tests for diagonal Gaussian inputs",
    "DimensionWeights": "Uniform weights across block lengths",
    "Dual": "Exponential families and curvature of the dual integrand",
    "Edges": "Matrix path increments and diagonal bounds",
    "Encoding": "Finite codes and achievable sum rates",
    "Endpoint": "Weak limits of input laws and endpoint costs",
    "EntropyKL": "Differential entropy and divergence from a Gaussian reference",
    "Envelope": "Monotonicity of the minimum cost from pointwise bounds",
    "EnvelopeCost": "Continuity of the minimum Gaussian cost for finite inputs",
    "EnvelopeReceiver": "Receiver comparison from the finite-input envelope",
    "Examples": "Symmetric channels with identical reduced parameters",
    "Exclusion": "Exclusion beyond the reduced-parameter boundary",
    "Expurgate": "From average power to per-codeword power constraints",
    "Fano": "Fano’s inequality and the two-receiver converse",
    "Fibres": "Invariance of the two projections under stronger comparisons",
    "FiniteCost": "The Gaussian variational minimum for finite inputs",
    "FiniteEnvelope": "An envelope path from the minimizing input law",
    "FiniteInput": "Finite priors and conditional observation laws",
    "FiniteKernel": "Joint and reference laws for the finite-input problem",
    "FinitePadding": "Reduction of the channel converse to finite inputs",
    "FiniteReceiver": "Receiver comparison by finite-input approximation",
    "FirstTransition": "The first transition in the weak-interference regime",
    "FixedPower": "Logarithmic and Gaussian gain thresholds at fixed power",
    "FullQuantize": "Finite-support approximation with exact power preservation",
    "Gaussian": "Gaussian benchmark for diagonal power allocations",
    "GaussianBenchmark": "Independent Gaussian inputs in Proposition 1",
    "GaussianDet": "Differential entropy and determinants of Gaussian blocks",
    "GaussianTest": "Gaussian averages and integration by parts for smooth tests",
    "GeneralCurve": "Entropy deficit curves for arbitrary centered inputs",
    "GeneralMixture": "Capacity criterion for a finite family of paths",
    "GeneralPath": "Matrix path comparisons for general input laws",
    "Generator": "Range of the reversible generator and the Poincaré inequality",
    "Gram": "Matrix reparameterization and differentiation in Appendix D",
    "GridCoverage": "Coverage of all breakpoints in the two path libraries",
    "Heat": "Heat-flow integration and monotonicity of the minimum cost",
    "HeatAnalytic": "Heat identities at the finite-input optimum",
    "HeatBoundary": "Endpoint terms in de Bruijn’s identity",
    "HeatBounds": "Locally uniform estimates for the Gaussian heat kernel",
    "HeatEstimates": "Local bounds on the time derivative of relative entropy",
    "HeatFlow": "Relative entropy along the heat flow in finite dimensions",
    "HeatFlux": "Integrability of the heat flux",
    "HeatLimit": "Endpoint limits of the Gaussian heat flow",
    "HeatPrediction": "Posterior scores and conditional projections along the heat flow",
    "Hessian": "Strict convexity and uniqueness of the dual minimizer",
    "InteriorCurve": "Differentiability of the deficit at positive signal strength",
    "Interpolation": "Piecewise affine representation of the mixture tails",
    "KernelCapacity": "The signed kernel criterion for operational sum capacity",
    "KernelDPI": "Data processing for relative entropy",
    "KernelEndpoint": "Endpoint cancellation in the signed kernel comparison",
    "KernelLP": "Finite linear tests for piecewise constant densities and atoms",
    "KnotData": "Integer certificates at the breakpoints",
    "Knots": "Finite tests for piecewise affine signed tails",
    "LemmaOne": "Sharp receiver comparison for square-integrable inputs",
    "LocalData": "Derivatives with respect to the Gaussian reference variance",
    "LocalReceiver": "From local optimality to the full-power receiver bound",
    "LogCoordinates": "Critical coordinates at fixed gain and fixed power",
    "LogRoot": "Power threshold for the logarithmic criterion",
    "Logarithmic": "The logarithmic criterion under symmetry",
    "LowerSC": "Joint weak lower semicontinuity of relative entropy",
    "MainResults": "From the receiver comparison to the main capacity results",
    "Martingale": "Conditional covariance and monotonicity of the gradient",
    "MatrixBoxes": "Two asymmetric regions certified by matrix paths",
    "MatrixContinuity": "Continuity of the joint deficit at singular signal matrices",
    "MatrixCurve": "Mutual information and deficit derivatives along matrix paths",
    "MatrixDiagonal": "Diagonal decomposition for independent finite inputs",
    "MatrixKL": "Relative entropy and mutual information of Gaussian mixtures",
    "MatrixMI": "Matrix derivatives of Gaussian channel mutual information",
    "MatrixMono": "Monotonicity of the joint deficit gradient in the Loewner order",
    "MatrixProductLaw": "Convolution of independent finite input laws",
    "MatrixTerminal": "Mutual information and deficit at a rank-one observation",
    "MeasureTails": "Nonnegativity of upper tails of measures",
    "MessageCount": "Integer message counts and rate loss",
    "Mixture": "From path vertices to normalized mixtures",
    "Model": "Abstract sum-rate regions",
    "Mollify": "Simultaneous smoothing of two local mean-square errors",
    "Necessity": "Necessity of the diagonal Gaussian tests",
    "NormMoments": "Moments of the squared norm of white Gaussian noise",
    "Observation": "Coupling of ordered Gaussian observations",
    "OneEdge": "The chord comparison as a single matrix path edge",
    "Opening": "Reduced parameters and the two introductory examples",
    "Operational": "Coding and sum capacity for arbitrary cross-gain signs",
    "Padding": "Full-power reduction for independent centered inputs",
    "PartitionKL": "Relative entropy under finite conditional-mean approximation",
    "PathCheck": "Geometry of the two libraries of 66-edge paths",
    "PathData": "Integer vertices and weights of the two path libraries",
    "PathIntegral": "Integrating the deficit along matrix path edges",
    "PathLP": "Finite breakpoint tests and symmetrization of path mixtures",
    "PhysicalCode": "Encoding and decoding on the Gaussian interference channel",
    "PhysicalDiagonal": "Realization of diagonal Gaussian channel inputs",
    "PhysicalTwo": "The converse with two noise levels",
    "Pinsker": "Bounds on expectations of bounded functions via relative entropy",
    "Posterior": "Sufficiency and estimation error for Gaussian increments",
    "ProbeBounds": "Quantitative margins on either side of the transition",
    "Profiles": "Edge averages and signed measures in the path comparison",
    "Projection": "Universal and existential projections in Theorem 1",
    "ProjectionConsequences": "The triangle criterion and both projection boundaries",
    "PsiEndpoint": "Endpoint limits and the unique root at fixed interference power",
    "PurePairs": "Witnesses against every ordered pair of individual paths",
    "Quantize": "Mean-square approximation by finite conditional means",
    "RampData": "Integer representation of signed ramp functions",
    "RampEntries": "From integer ramp bounds to normalized breakpoint values",
    "RampLibrary": "Integer lower bounds for mixture tails",
    "RampPath": "Directed rounding of individual path tails",
    "RampPure": "Upper bounds excluding every pair of individual paths",
    "RampSegment": "Signed rounding bounds on a single affine segment",
    "RampSort": "Merge sorting the breakpoints in descending order",
    "RampSweep": "Evaluation of signed ramp sums at successive breakpoints",
    "RampTables": "Verification of both tables of tail lower bounds",
    "RandomCode": "Selection of a deterministic two-user code",
    "RankOne": "Matrix and channel representations of the rank-one endpoint",
    "RateBound": "Finite upper bounds on code rates and sum capacity",
    "RatePair": "Simultaneous achievability of a fixed rate pair",
    "RatioStrict": "Strict decrease of the ratio used to eliminate weights",
    "RealKnots": "From integer breakpoints to the continuous triangular region",
    "Rectangles": "Open regions beyond the two-level criterion",
    "Refinement": "Higher-order terms in the logarithmic and Gaussian thresholds",
    "Regions": "Geometry and quantifiers in the reduced-parameter plane",
    "Rescale": "Rescaled feasible interval for the two-level criterion",
    "ResidualGram": "Gram matrix of the posterior estimation errors",
    "RestrictDecoder": "Measurable decoding on a restricted message set",
    "Reveal": "Prediction bounds after revealing a mixture component",
    "ScalarMMSE": "The scalar Gaussian I–MMSE identity",
    "ScalarNormalize": "Normalization of diagonal observations and entropy deficits",
    "Scaling": "From a symmetric corner to an asymmetric region",
    "Score": "Conditional curvature and weighted Poincaré estimates",
    "ScoreAlgebra": "Coordinate identities for the relative scores",
    "ScoreEnergy": "Orthogonality and energy decomposition of the score identities",
    "ScoreReceiver": "Receiver comparison from score estimates at the optimum",
    "ScoreStationary": "Relative scores at a stationary finite-support kernel",
    "Separation": "Exclusion of all two-level choices at the two corners",
    "Sharp": "Scalar conditions for the sharp entropy comparison",
    "SharpBracket": "Rational bounds on the critical power and gain",
    "SingleRow": "Necessary and sufficient conditions for one receiver",
    "Smooth": "Smoothness of the constant-intercept interpolation",
    "SmoothContinuity": "Continuity of differential entropy after Gaussian smoothing",
    "Smoothing": "Gaussian smoothing and convexity of deficit profiles",
    "Spectrum": "Determinant bounds for arbitrary covariance matrices",
    "StabilitySequence": "Stability of nearly optimal two-level comparisons",
    "Stationary": "Moment constraints at the dual minimum",
    "Stein": "Integration by parts under white Gaussian measure",
    "StrictIntegral": "Strict increase of the rescaled comparison integral",
    "Subcode": "Error amplification and rate loss under expurgation",
    "Suffix": "Suffix minima for ordered breakpoint inequalities",
    "Support": "Supporting planes on the coordinate axes",
    "Symmetric": "The symmetric channel model in Theorem 2",
    "SymmetricRows": "Equivalence of the weighted and logarithmic criteria under symmetry",
    "TableGaussian": "Six-decimal bounds for the Gaussian column of Table I",
    "TableLog": "Rational enclosures for the logarithms in Table I",
    "TableLogarithmic": "Six-decimal logarithmic thresholds in Table I",
    "TableOld": "The quarter-disk and previous thresholds in Table I",
    "TableWitness": "Five exact cross gains certified in Table I",
    "Tails": "Tail comparisons for finite atomic measures",
    "Tangent": "Inflection point of the two-level upper bound",
    "TestDensity": "Gaussian estimation under a uniform curvature bound",
    "Threshold": "Logarithmic and Gaussian power thresholds",
    "ThresholdDecoder": "Deterministic threshold decoding",
    "ThresholdInterval": "The interval of TIN-optimal powers and its endpoint",
    "ThresholdShift": "Strict improvement at higher symmetric powers",
    "TimeDivision": "Time division and the quarter disk",
    "Transition": "An upper bound independent of the two-level coefficient",
    "TransitionAxes": "The two-level transition at fixed power or gain",
    "TwoCompact": "Attainment of the two-level power threshold",
    "TwoComparison": "Two-level entropy comparison and capacity consequences",
    "TwoDown": "Strict comparison under changes in power and gain",
    "TwoGainCompact": "Attainment of the two-level gain threshold",
    "TwoGap": "Strict separation from the Gaussian power benchmark",
    "TwoLevels": "Two noise levels for a symmetric channel",
    "TwoOpen": "Local stability of strict two-level witnesses",
    "TwoOutput": "Deficit profile of a finite signal in white Gaussian noise",
    "TwoTails": "Exact cancellation of the two-level tails",
    "Unbalanced": "Construction when one reduced parameter is below one",
    "UniformFirst": "Uniform expansion of the first margin",
    "UniformSecond": "Uniform expansion of the second logarithmic margin",
    "Users": "Achievable rate pairs under per-codeword power constraints",
    "Theorems": "Theorems 1–4 on the sum capacity of the Gaussian interference channel",
    "VarianceKL": "Relative entropy under changes of reference variance",
    "Variational": "Variational sufficiency for a finite input law",
    "WeakConstant": "Almost everywhere constancy from vanishing weak derivatives",
    "WeakLaplacian": "Smooth approximation of a weak Laplace equation",
    "Weighted": "Equivalent conditions for weighted entropy comparisons",
    "Weights": "Elimination of the normalized weights",
    "Wydaeghe": "Refined asymptotics from Wydaeghe’s theorem [10]",
    "ZeroCurve": "Right derivative of the deficit at zero signal strength",
    "ZeroSplit": "Gaussian decomposition of relative entropy at low signal strength",
}


def subject(module):
    return SUBJECTS.get(module.removeprefix("TIN."), "")


def entry(d, target, first):
    module = d["module"]
    name = escape(d["name"])
    source = module.replace(".", "/") + ".lean"
    badge = '<span class="tag">Audit target</span>' if target else ""
    axioms = ", ".join(escape(a) for a in d["axioms"]) or "None"
    return (
        f'<details id="{name}" data-module="{escape(module)}" data-target="{int(target)}"'
        + (" open" if first else "") + ">"
        f'<summary><span class="name"><code>{name}</code>{badge}</span>'
        f'<span class="meta"><code>{escape(module)}</code> · {escape(subject(module))}</span></summary>'
        f'<div class="body"><pre>{escape(d["type"])}</pre>'
        f'<div class="notes"><span>Source <code>{escape(source)}</code> · line {d["line"]}</span>'
        f'<span>Axioms <code>{axioms}</code></span>'
        f'<a href="#{quote(d["name"], safe="._-")}" aria-label="Permalink to {name}">Permalink</a>'
        f'</div></div></details>'
    )


PAGE = Template(r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light">
<title>Theorem index · TIN beyond the quarter disk</title>
<style>
:root{--paper:#f8f7f2;--ink:#102c40;--teal:#006b64;--muted:#4b6170;--rule:#cbd4d3;--wash:#e5f1ed;
  --serif:Georgia,"Times New Roman",serif;--mono:ui-monospace,"SFMono-Regular",Consolas,"DejaVu Sans Mono",monospace}
[hidden]{display:none!important}*{box-sizing:border-box}
body{margin:0;background:var(--paper);color:var(--ink);font:16px/1.55 system-ui,sans-serif;border-top:5px solid var(--ink)}
main,.wrap{width:min(1120px,100% - 56px);margin:auto}
header{border-bottom:1px solid var(--rule)}
.wrap{padding:20px 0 25px}
.mast,.intro,.stats,.toolbar,.name,.notes,nav,.status{display:flex;align-items:center;flex-wrap:wrap}
.mast,.intro{justify-content:space-between;gap:10px 30px}
.mast{font-size:13px;color:var(--muted)}
.mast strong,nav span{font-size:12px;letter-spacing:.1em;text-transform:uppercase;color:var(--teal)}
.status{gap:8px;font-weight:550}
.status:before{content:"";width:8px;height:8px;background:#a9581b;border-radius:50%}
.status.passed:before{background:var(--teal)}
.intro{margin-top:18px}
h1{font:normal clamp(40px,5vw,62px)/1.1 var(--serif);letter-spacing:-.035em;margin:0}
.stats{gap:10px 26px;margin:0}
.stats div{display:flex;flex-direction:column-reverse}
.stats dt{font-size:13px;color:var(--muted)}
.stats dd{font:normal 30px/1.15 var(--serif);font-variant-numeric:tabular-nums;margin:0}
header p{max-width:74ch;margin:13px 0 0;font-size:15px;color:var(--muted)}
a{color:var(--teal);text-underline-offset:3px}
a:hover{text-decoration-thickness:2px}
main{padding:23px 0 52px}
form{display:grid;grid-template-columns:minmax(0,1.4fr) minmax(0,1fr) auto;align-items:end;gap:17px}
label{display:block;min-width:0;font-weight:600;font-size:14px}
input,select,button{font:inherit;color:var(--ink);background:white;border:1px solid #83969a;border-radius:5px;min-height:44px}
input[type=search],select{display:block;width:100%;padding:8px 11px;margin-top:6px;font-size:16px;font-weight:400;text-overflow:ellipsis}
.tick{display:flex;align-items:center;gap:8px;min-height:44px;cursor:pointer}
input[type=checkbox]{margin:0;width:18px;height:18px;min-height:18px;accent-color:var(--teal)}
button{cursor:pointer;min-height:36px;padding:5px 11px;color:var(--teal);font-size:14px;font-weight:550}
button:disabled{opacity:.55;cursor:default}
button:enabled:hover,summary:hover{background:var(--wash)}
:focus-visible{outline:3px solid #a65b17;outline-offset:3px}
nav{gap:4px 5px;margin:13px 0 15px;border-bottom:1px solid var(--rule);padding-bottom:14px}
nav span{margin-right:5px;color:var(--muted)}
nav button{border:0;background:transparent;font-size:13px;min-height:34px;padding:4px 8px}
nav button[aria-pressed=true],nav button[aria-pressed=true]:hover{background:var(--teal);color:white}
.toolbar{margin:0 0 10px;gap:8px}
#result{font-size:14px;color:var(--muted);font-weight:550;margin-right:auto;font-variant-numeric:tabular-nums}
details{border:1px solid var(--rule);border-radius:6px;background:#fff;margin-bottom:9px;scroll-margin-top:18px}
summary{display:block;cursor:pointer;position:relative;padding:15px 49px 14px 20px;border-radius:6px;list-style:none}
summary::-webkit-details-marker{display:none}
summary:after{content:"";position:absolute;right:22px;top:calc(50% - 6px);width:9px;height:9px;
  border:solid var(--teal);border-width:0 2px 2px 0;transform:rotate(45deg)}
details[open] summary:after{transform:rotate(225deg);top:calc(50% - 2px)}
details[open]{border-color:#74a8a1}
details:target{border-color:var(--teal);box-shadow:inset 4px 0 var(--teal)}
.name{font-size:16px;font-weight:650;gap:6px 15px}
.meta{display:block;margin-top:3px}
.meta,.notes,footer,#empty{color:var(--muted);font-size:13px;overflow-wrap:anywhere}
code,pre{font-family:var(--mono);overflow-wrap:anywhere}
code{min-width:0}
.tag{background:var(--wash);color:#005a53;font-size:12px;font-weight:600;padding:2px 9px;border-radius:4px}
.body{padding:0 20px 16px}
pre{margin:0 0 13px;padding:15px 18px;background:#f1f5f4;border-left:3px solid var(--teal);
  white-space:pre-wrap;font-size:14px;line-height:1.7;tab-size:2}
.notes{gap:6px 22px}
.notes code{color:var(--ink)}
.notes a{margin-left:auto;font-weight:600}
#empty{text-align:center;padding:36px 10px;font-size:16px}
footer{margin-top:26px;border-top:1px solid var(--rule);padding-top:14px}
footer p{max-width:94ch;margin:0 0 8px}
@media(max-width:820px){
  main,.wrap{width:calc(100% - 32px)}
  .intro{align-items:start;flex-direction:column;gap:15px}.stats{gap:8px 19px}.stats dd{font-size:24px}
  form{grid-template-columns:minmax(0,1fr) auto;gap:9px}
  form label:first-child{grid-column:1/-1}
  .name{font-size:15px}summary{padding:12px 35px 12px 14px}summary:after{right:15px}
  .body{padding:0 13px 12px}pre{padding:10px;font-size:13px}button{padding:5px 8px}
  .notes a{margin-left:0}.notes{align-items:start;flex-direction:column}
}
@media(max-width:510px){
  .wrap{padding:15px 0 18px}.mast strong{letter-spacing:.06em}.stats{gap:8px 14px}
  .stats dt{font-size:12px}form{grid-template-columns:minmax(0,1fr)}.tick{min-height:34px}
  nav{gap:4px 3px;margin-top:7px}#result{width:100%}nav span{width:100%}
}
</style>
</head>
<body>
<header><div class="wrap">
<div class="mast"><strong>TIN beyond the quarter disk</strong><span class="status $state">$status</span></div>
<div class="intro"><h1>Theorem index</h1>
<dl class="stats"><div><dt>Named results</dt><dd>$total</dd></div>
<div><dt>Audit targets</dt><dd>$selected</dd></div><div><dt>Modules</dt><dd>$modules</dd></div></dl></div>
<p>Start with <a href="#TIN.Theorems.theorem_one">Theorems 1–4</a> on treating interference as noise.
Each entry gives the statement checked by Lean, including its hypotheses.
Theorem 4 requires the chosen kernels to satisfy the row inequalities and the nonnegative tail conditions.</p>
</div></header>
<main>
<form id="filters" role="search" aria-label="Search the theorem index" hidden>
<label>Search by name, topic or formula<input type="search" id="query" autocomplete="off" spellcheck="false"
  placeholder="Try cross gain, theorem_one or Real.log" aria-controls="results"></label>
<label>Defining module<select id="module" aria-controls="results"><option value="">All modules</option>$options</select></label>
<label class="tick"><input id="target" type="checkbox" aria-controls="results">Audit targets only</label>
</form>
<nav id="jump" hidden aria-label="Filter by paper section"><span>Browse</span>
<button type="button" data-go="Theorems">Main theorems</button>
<button type="button" data-go="LemmaOne">Lemma 1</button>
<button type="button" data-go="GaussianBenchmark">Proposition 1</button>
<button type="button" data-go="PhysicalTwo">Proposition 2</button>
<button type="button" data-go="TransitionAxes">Proposition 3</button>
<button type="button" data-go="GeneralPath">Proposition 4</button>
<button type="button" data-go="MatrixBoxes">Corollary 1</button>
<button type="button" data-go="TableWitness">Table I</button>
<button type="button" data-go="AppendixC">Appendix C</button>
<button type="button" data-go="Wydaeghe">Reference [10]</button>
</nav>
<div class="toolbar" id="tools" hidden>
<span id="result" role="status" aria-live="polite" aria-atomic="true"></span>
<button id="toggle" type="button" aria-controls="results">Expand results</button>
<button id="clear" type="button">Reset filters</button>
</div>
<noscript>Search requires JavaScript. You can still expand each entry to read its statement.</noscript>
<p id="empty" hidden>No matches. Try fewer search terms or reset the filters.</p>
<section id="results" aria-label="Theorems and lemmas">$items</section>
<footer><p>This offline index includes public theorems and lemmas matched to source lines.
The defining module recorded by Lean may differ from the declaration’s namespace.
Statements and transitive axiom dependencies come from the audit.
The audit targets are the declarations selected for individual checks.</p>
<code>$version</code></footer>
</main>
<script>
"use strict";
const get = id => document.getElementById(id);
const form = get("filters"), q = get("query"), mod = get("module");
const target = get("target"), toggle = get("toggle");
const shortcuts = get("jump").querySelectorAll("button");
const norm = s => s.normalize("NFC").toLowerCase().replace(/\s+/g," ").trim();
const rows = Array.from(get("results").querySelectorAll("details"), el => ({
  el, module:el.dataset.module, target:el.dataset.target==="1",
  text:norm([el.id,el.querySelector(".meta").textContent,el.querySelector("pre").textContent].join(" "))
}));
const count = n => n.toLocaleString("en-US");
let active = [], frame = 0;
function refresh(){
  frame = 0;
  const all = active.length > 0 && active.every(r => r.el.open);
  toggle.textContent = all ? "Collapse results" : "Expand results";
  toggle.disabled = !active.length;
}
function filter(){
  const words = norm(q.value).split(" ");
  active = rows.filter(r => {
    const hit = (!target.checked || r.target) && (!mod.value || r.module===mod.value)
      && words.every(w => r.text.includes(w));
    if(r.el.hidden===hit) r.el.hidden = !hit;
    return hit;
  });
  get("result").textContent = count(active.length)+" of "+count(rows.length)+" results";
  get("empty").hidden = !!active.length;
  for(const b of shortcuts) b.setAttribute("aria-pressed", String(mod.value==="TIN."+b.dataset.go));
  refresh();
}
for(const r of rows) r.el.addEventListener("toggle",() => {
  if(!frame) frame = requestAnimationFrame(refresh);
});
form.addEventListener("submit",ev => ev.preventDefault());
form.addEventListener("input",filter);
form.addEventListener("change",filter);
get("clear").onclick = () => {form.reset(); filter(); q.focus()};
toggle.onclick = () => {
  const open = active.some(r => !r.el.open);
  for(const r of active) r.el.open = open;
  refresh();
};
for(const b of shortcuts){
  const name = "TIN."+b.dataset.go;
  b.hidden = !rows.some(r => r.module===name);
  b.onclick = () => {
    const on = mod.value===name;
    form.reset();
    if(!on) mod.value = name;
    filter();
    if(active.length) active[0].el.open = true;
  };
}
function reveal(){
  if(!location.hash) return;
  let name;
  try {name = decodeURIComponent(location.hash.slice(1))} catch {return}
  const el = get(name);
  if(!el || el.tagName!=="DETAILS") return;
  if(el.hidden){form.reset(); filter()}
  el.open = true;
  el.querySelector("summary").focus({preventScroll:true});
  requestAnimationFrame(() => el.scrollIntoView({block:"start"}));
}
form.hidden = get("tools").hidden = get("jump").hidden = false;
filter();
window.addEventListener("hashchange",reveal);
window.addEventListener("load",reveal);
document.addEventListener("click",event => {
  const link = event.target.closest("a[href^='#']");
  if(link && link.hash===location.hash) reveal();
});
</script>
</body></html>
""")


def build(root):
    reports = root / "reports"
    def read(path):
        return json.loads(path.read_text(encoding="utf-8"))

    summary = read(reports / "summary.json")
    manifest = read(root / "verification.json")
    declarations = read(reports / "declarations.json")
    targets = {(d["module"], d["name"]) for d in manifest["targets"]}
    entries = [d for d in declarations if d.get("public") is True and "line" in d]
    first = ["Theorems.theorem_one","Theorems.axis","Theorems.theorem_two","Theorems.theorem_three","Theorems.theorem_four",
             "Theorems.theorem_four_lp","LemmaOne.characterization","GaussianBenchmark.benchmark_iff",
             "PhysicalTwo.proposition_two","TransitionAxes.proposition_three","GeneralPath.proposition4",
             "MatrixBoxes.corollary_one","MatrixBoxes.corollary_ten","Rectangles.rectangles",
             "TableWitness.gains","Wydaeghe.eventual","Wydaeghe.gap_limit"]
    rank = {"TIN."+n:i for i,n in enumerate(first)}
    entries.sort(key=lambda d: (rank.get(d["name"],len(first)),d["module"],d["line"],d["name"]))
    if any(not subject(d["module"]) for d in entries):
        raise ValueError("Missing module label")
    if not entries or any(type(d["line"]) is not int or d["line"] < 1 or not d["type"] for d in entries):
        raise ValueError("Expected public declarations with positive line numbers and types")
    if len({d["name"] for d in entries}) != len(entries):
        raise ValueError("Duplicate declaration name")
    counts = Counter(d["module"] for d in entries)
    items, selected = [], 0
    for i, d in enumerate(entries):
        target = (d["module"], d["name"]) in targets
        selected += int(target)
        items.append(entry(d, target, i == 0))
    if summary["status"] in ("passed","indexing"):
        if (len(entries) != summary["matched_named_theorems"]
                or selected != len(targets) or selected != summary["targets"]):
            raise ValueError("The report counts and the displayed declarations disagree")
        status = "Lean checks passed" if summary.get("lean_only") else "Project checks passed"
    else:
        status = "Checks failed" if summary["status"] == "failed" else "Checks in progress"
    options = [
        f'<option value="{escape(m)}">{escape(m)} · {escape(subject(m))} ({n})</option>'
        for m, n in sorted(counts.items())
    ]
    html = PAGE.substitute(
        status=status, state="passed" if summary["status"] in ("passed","indexing") else "pending",
        total=f"{len(entries):,}", selected=f"{selected:,}", modules=f"{len(counts):,}",
        items="\n".join(items), options="\n".join(options),
        version=escape(summary.get("lean", "")),
    )
    path = reports / "Index.html"
    path.write_text(html, encoding="utf-8")
    return path


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    build(parser.parse_args().root)
    print("reports/Index.html")
