# When does treating interference as noise achieve sum capacity?

Shuo Tan and Syed A. Jafar study this question in *Treating Interference as Noise Beyond the Quarter Disk in the Two-User Gaussian Interference Channel*. [Theorems.lean](../TIN/Theorems.lean) collects the formal statements of Theorems 1–4 in the order they appear in the paper. The [paper guide](Paper.md) and [proof map](Coverage.md) locate the supporting results.

For $j=3-i$, receiver $i$ observes $Y_i=X_i+h_{ij}X_j+Z_i$, where the noises are independent standard Gaussians, independent of the inputs. Write

$$
q_i=h_{ji}^2,\qquad B_i=1+q_jP_j,\qquad S_i=P_i+B_i.
$$

Thus $q_i$ indexes the **transmitting** user. Both cross-gain signs can be chosen independently. The [coding model](../TIN/PhysicalCode.lean) uses independent uniform messages, separate deterministic encoders without feedback, and vanishing average error at each decoder. Each power constraint $P_i>0$ averages over messages and channel uses.

TIN is optimal when independent full-power Gaussian codebooks and single-user decoding achieve the operational sum capacity in nats per real channel use,

$$
C_\Sigma=R_{\mathrm{TIN}}=\frac12\sum_{i=1}^2\log\frac{S_i}{B_i}.
$$

## 1. What the reduced parameters determine

Fix the signs and consider all channels with the same $u_i=\sqrt{q_i}B_i$. For $u_1,u_2>0$, Theorem 1 answers two questions.

* **Every compatible channel.** TIN is optimal on all of them exactly when $u_1^2+u_2^2\le 1$. Tan and Jafar established this closed quarter disk in their earlier work [6].
* **At least one compatible channel.** TIN is optimal on some channel exactly when $\min(u_1,u_2)<1$ or $\max(u_1,u_2)<\sqrt e$.

On either axis both answers are affirmative exactly when $\max(u_1,u_2)\le 1$. The weighted comparison method recovers both regions with coefficients chosen separately for each channel.

For example, [two symmetric channels](../TIN/Opening.lean) have $(u_1,u_2)=(1,1)$. At power $P=9/8$ and cross-gain magnitude $g=2/3$, time division strictly improves on TIN. At $P=100$ and $g=1/5$, TIN achieves $\log 21$.

## 2. A symmetric test that attains the leading term of the optimal threshold

Let both powers equal $P$ and both cross-gain magnitudes equal $g\ge 0$. With $B=1+g^2P$, Theorem 2 gives $C_\Sigma=\log(1+P/B)$ whenever

$$
g^2(P+B)\log(1+P/B)\ge 2B\log B-B+1.
$$

For $g>0$ the [optimal positive powers](../TIN/ThresholdInterval.lean) form $(0,P_\star(g)]$, with $P_\star=0$ for $g^2\ge 1/2$. At $g=0$ all positive powers are optimal. For $0<g<1/\sqrt 2$, let $P_{\log}$ denote the greatest power passing the displayed test (`Asymptotic.P_W` in Lean). The explicit test captures the full leading term of the operational threshold,

$$
\lim_{g\downarrow0}g^3P_{\log}(g)
=\lim_{g\downarrow0}g^3P_\star(g)=\sqrt e,
\qquad
\lim_{g\downarrow0}\frac{P_{\log}(g)}{P_\star(g)}=1.
$$

The [optimized two-level comparison](../TIN/PhysicalTwo.lean) and the [Gaussian benchmark](../TIN/GaussianBenchmark.lean) give [finer bounds](../TIN/TwoGap.lean) on the same gain interval,

$$
P_{\log}\le P_{\mathrm{two}}\le P_\star\le P_G,
\qquad P_{\mathrm{two}}<P_G.
$$

The benchmark allows independent Gaussian blocks with arbitrary covariance matrices under the power constraints. [Appendix C](../TIN/AppendixC.lean) proves $g^2(P_{\mathrm{two}}-P_{\log})\to 1/2$ as $g\downarrow0$.

**Relation to [10].** Robin Wydaeghe characterizes symmetric sum capacity at all powers for sufficiently small positive gains. Applying the first branch of his result in the [average-power model](../TIN/Wydaeghe.lean) yields $P_\star=P_G$ for all sufficiently small $g>0$ and $g^2(P_\star-P_{\log})-\log(1/g)\to-1/2$. This argument gives no numerical gain cutoff. The four main theorems stand independently of [10].

## 3. An exact test for weighted entropy comparisons

Let $E_i$ be the entropy deficit of $Y_i$ relative to a white Gaussian of variance $S_i$. Let $F_i$ be the deficit of $h_{ji}X_i+Z_j$ at the **other** receiver relative to variance $B_j$. Theorem 3 asks whether one real coefficient vector satisfies

$$
E_i+b_iF_j\ge a_iF_i,\qquad a_i\ge 1+b_j,\qquad i=1,2
$$

for all independent, centered, full-power input blocks of every positive length. For $q_i>0$, set $p_i=P_i/S_i$ and $z_i=q_iS_i/B_j$. Order the users so that $p_1\ge p_2$. The [closed-form test](../TIN/Weights.lean) first requires $z_1,z_2<1$. With

$$
\phi(v)=-\frac{\log(1-v)}{v}-1,\qquad
L=\min\left(1,\frac{\phi(p_2)-\phi(z_1p_2)}{\phi(z_2p_2)}\right),
$$

the remaining conditions are $L>z_2$ and $\phi(z_2p_1/L)+\phi(z_1p_1)\le\phi(p_1)$.

These conditions are necessary and sufficient for the comparisons, and sufficient for TIN optimality. Restricting the inputs to diagonal Gaussian blocks or [allowing coefficients to vary with block length](../TIN/DimensionWeights.lean) gives the same test. The underlying [sharp entropy inequality](../TIN/LemmaOne.lean) applies to square-integrable martingale pairs in every positive dimension, including cases with infinite conditional relative entropy.

## 4. Certifying a channel by mixing comparisons

Theorem 4 allows each receiver to combine a finite list of entropy inequalities valid for all independent, centered, full-power input blocks. Each [comparison](../TIN/KernelCapacity.lean) bounds $E_i-F_i$ from below by $\sum_r\int D'_r\,dK_{ir}^{\ell}$, where $D_r$ is the entropy deficit of a standardized Gaussian observation of input $r$ as a function of observation strength. The signed measures are supported on $[0,c]$ for some common $c<1$.

Receiver $i$ uses the same convex weights $w_{i\ell}$ for both inputs. TIN achieves sum capacity if both weighted tails satisfy

$$
\sum_{i,\ell} w_{i\ell} K_{ir}^{\ell}([\tau,1))\ge 0
\qquad (r=1,2,\quad 0<\tau<1).
$$

For finitely many constant-density pieces and atoms, [finite linear inequalities](../TIN/KernelLP.lean) characterize tail feasibility exactly. Check the right limit at zero and both the inclusive value and right limit at each interior breakpoint, including every atom.

[Path mixtures](../TIN/GeneralPath.lean) certify $(P_0,g_0)=(1,0.5813)$ and $(10,0.3821)$. At each point all 225 ordered pairs of pure paths in the corresponding [15-path library](Certificates.md) fail the tail test. Each mixture also certifies [asymmetric channels](../TIN/MatrixBoxes.lean), including zero cross gains, whenever both users satisfy

$$
q_iP_i\le P_0g_0^2,\qquad q_iB_i/B_j\le g_0^2.
$$

For some common $\varepsilon>0$, the mixtures certify TIN and the optimized two-level test fails throughout [both rectangles](../TIN/Rectangles.lean) $(P_0-\varepsilon,P_0]\times(g_0-\varepsilon,g_0]$. The proof establishes existence of $\varepsilon$ without assigning it a numerical value.
