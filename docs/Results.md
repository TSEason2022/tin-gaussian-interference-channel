# When does treating interference as noise achieve sum capacity?

Shuo Tan and Syed A. Jafar · [Original arXiv article](https://arxiv.org/abs/2612.33640v2) · [Supplemental material](https://doi.org/10.5281/zenodo.25643817) · [Lean archive](https://doi.org/10.5281/zenodo.25643783)

[AI-generated supplemental material · Disclaimer and scope of the Lean checks](Verification.md#supplemental-material)

**What can two numbers tell us about an entire family of channels?** Theorem 1 determines whether treating interference as noise (TIN) achieves sum capacity on all, some or none of the channels with a given pair of reduced parameters. For a specified channel, Theorem 2 gives a single logarithmic test under symmetry, Theorem 3 characterizes the weighted entropy comparisons for general powers and gains, and Theorem 4 extends the converse by mixing comparisons.

[Worked derivations](Derivations.md) · [Verification record](Verification.md) · [Formal statements](../lean/TIN/Theorems.lean)

## Channel and rate

For $i=1,2$ and $j=3-i$, let $Y_i=X_i+h_{ij}X_j+Z_i$. The noises are independent standard real Gaussians, independent of the inputs and across uses. Each transmitter has an average power constraint $P_i>0$. The [operational model](../lean/TIN/PhysicalCode.lean) uses independent messages, separate encoders without feedback and vanishing average error at each receiver. The signs of the cross gains may differ.

Write $q_i=h_{ji}^2$, $B_i=1+q_jP_j$, $S_i=P_i+B_i$ and $u_i=\sqrt{q_i}B_i$. The index of $q_i$ identifies the **transmitter**. TIN is optimal when independent full-power Gaussian codebooks and single-user decoding attain the sum capacity in nats per real channel use,

$$
C_\Sigma=R_{\mathrm{TIN}}=\frac12\sum_{i=1}^2\log\frac{S_i}{B_i}.
$$

## Theorem 1 · Every, some or no compatible channels

Fix the cross-gain signs and vary the powers and gain magnitudes while keeping $(u_1,u_2)$ fixed. For **positive** $u_1,u_2$, two equivalences determine the classification.

| TIN achieves sum capacity on | Necessary and sufficient condition |
|---|---|
| Every compatible channel | $u_1^2+u_2^2\le 1$ |
| At least one compatible channel | $\min(u_1,u_2)<1$ or $\max(u_1,u_2)<\sqrt e$ |

[Theorem 1 of the original article](https://arxiv.org/abs/2612.33640v2) established the closed quarter disk. The supplemental material proposes the second criterion. Where only the second test passes, TIN is optimal on one channel and time division strictly improves on TIN on another. Where both fail, TIN is optimal on none. On either axis, both answers are affirmative exactly up to and including the unit intercept. The two weighted comparisons of Theorem 3 recover the same regions when the weights may depend on the channel.

**Why the distinction matters.** Under symmetry, $P_i=P$ and $|h_{ij}|=g$. Both rows below have $u_1=u_2=g(1+g^2P)=1$.

| $P$ | $g$ | $R_{\mathrm{TIN}}$ | Conclusion |
|---|---|---|---|
| $9/8$ | $2/3$ | $\log(7/4)$ | Equal time division achieves $\tfrac12\log(13/4)>\log(7/4)$. |
| $100$ | $1/5$ | $\log 21$ | Theorem 2 gives $C_\Sigma=\log 21$. |

[Lean proof of the classification](../lean/TIN/Theorems.lean#L24-L41) · [Both examples for every choice of signs](../lean/TIN/Opening.lean#L121-L155)

## Theorem 2 · A closed-form symmetric test

Set $B=1+g^2P$. For $g\ge0$, the following condition suffices for $C_\Sigma=\log(1+P/B)$.

$$
g^2(P+B)\log(1+P/B)\ge 2B\log B-B+1.
$$

At $(P,g)=(100,1/5)$, the earlier sufficient condition $g^2B(B+1)\le1$ fails since its left side equals $6/5$. The logarithmic test passes since $(21/5)\log21\ge10\log5-4$.

For $0<g<1/\sqrt2$, let $P_{\log}(g)$ be the greatest power passing the test and $P_\star(g)$ the supremum of TIN-optimal powers for fixed signs. The explicit test captures the **full leading term of the operational threshold**.

$$
\lim_{g\downarrow0}g^3P_{\log}(g)
=\lim_{g\downarrow0}g^3P_\star(g)=\sqrt e,
\qquad
\lim_{g\downarrow0}\frac{P_{\log}(g)}{P_\star(g)}=1.
$$

The upper bound has a geometric explanation. On the diagonal, Theorem 1 requires $g+g^3P<\sqrt e$. The logarithmic test approaches this boundary as $g$ decreases to zero.

**When does a second level help?** For $0<g<1/\sqrt2$, optimizing a second noise level raises the certified power threshold strictly above $P_{\log}$ exactly when $g<g_c$, with $0.4177404<g_c<0.4177405$. The improvement satisfies $g^2(P_{\mathrm{two}}-P_{\log})\to1/2$ as $g\downarrow0$. See [Proposition 3](../lean/TIN/TransitionAxes.lean#L270-L291).

[Lean statement](../lean/TIN/Theorems.lean#L43-L51) · [Threshold ratio](../lean/TIN/Theorems.lean#L91-L94) · [Optimal power interval](../lean/TIN/ThresholdInterval.lean)

## Theorem 3 · An exact test for the comparison coefficients

Consider independent centered length-$n$ inputs with $\mathbb E\lVert X_i\rVert^2=nP_i$. Let $\gamma_v=\mathcal N(0,vI_n)$, $V_i=h_{ij}X_j+Z_i$, $E_i=D(P_{Y_i}\Vert\gamma_{S_i})$ and $F_i=D(P_{V_j}\Vert\gamma_{B_j})$. Each pair $(E_i,F_i)$ refers to observations of the same input. Regrouping by transmitter gives

$$
nR_{\mathrm{TIN}}-\sum_i I(X_i;Y_i)=\sum_i(E_i-F_i).
$$

One way to make this sum nonnegative is to find real coefficients that work simultaneously for every block length and every such input pair,

$$
E_i+b_iF_j\ge a_iF_i,\qquad a_i\ge1+b_j,\qquad i=1,2.
$$

Assume both cross gains are nonzero. Put $p_i=P_i/S_i$, $z_i=q_iS_i/B_j$ and relabel so that $p_1\ge p_2$. Set $\phi(v)=-\log(1-v)/v-1$ for $0<v<1$. First require $z_1,z_2<1$. Then form

$$
\bar r_2=\min\left\{1,\frac{\phi(p_2)-\phi(z_1p_2)}{\phi(z_2p_2)}\right\}.
$$

The coefficients exist exactly when this first requirement holds and the next two tests pass, in order,

$$
\bar r_2>z_2,\qquad \phi(z_2p_1/\bar r_2)+\phi(z_1p_1)\le\phi(p_1).
$$

**The equivalence concerns the two comparisons.** Passing the test proves TIN optimality. When it fails, a different converse may still establish optimality. For equal powers and equal positive cross-gain magnitudes, the test reduces to Theorem 2’s inequality.

### Why diagonal Gaussian blocks suffice

Diagonal Gaussian blocks already impose every necessary restriction on the coefficients. A [sharp relative entropy inequality](../lean/TIN/LemmaOne.lean#L271-L286) proves sufficiency for general inputs. To see its scope, let $X,Y$ be any square-integrable pair in $\mathbb R^n$ with $\mathbb E[Y\mid X]=X$ and take independent $Z\sim\gamma_1$. The noise $Y-X$ may depend on $X$.

For $m>0$, $0<t<1$, $k>0$ and $\lambda\ge1$, Lemma 1 gives the sharp range of

$$
D(P_Y\Vert\gamma_{m+t})+k\,\mathbb E_X D(P_{Y-X\mid X}\Vert\gamma_t)
\ge \lambda D(P_{X+Z}\Vert\gamma_{1+m}).
$$

In each positive dimension the inequality holds for every such pair exactly when

$$
\lambda\le\frac{1+m}{m+t},\qquad
\int_0^m\frac{v\,dv}{(v+t)(v+t+t/k)}
\ge\lambda\left(\log(1+m)-\frac{m}{1+m}\right).
$$

At receiver $i$, take $(X,Y)=h_{ji}(X_i,Y_i)$, $m=q_iP_i$ and $t=q_iB_i$. The requirement $t<1$ is equivalent to $z_i<1$. The three divergences become $E_i$, $F_j$ and $F_i$, respectively.

[Lean statement](../lean/TIN/Theorems.lean#L53-L63) · [Elimination of the weights](../lean/TIN/Weights.lean) · [Symmetric reduction](../lean/TIN/SymmetricRows.lean)

## Theorem 4 · A finite certificate from mixtures

For $0\le\eta<1$, let $D_r(\eta)$ be the entropy deficit of $\sqrt\eta\,X_r/\sqrt{P_r}+\sqrt{1-\eta}\,Z$ relative to $\gamma_1$, with fresh independent $Z\sim\gamma_1$. At receiver $i$, start from a finite list of inequalities valid for all the input blocks above,

$$
E_i-F_i\ge\sum_{r=1}^2\int D_r'(\eta)\,K_{ir}^{(\ell)}(d\eta).
$$

The kernels are fixed independently of the input laws and block length. They are finite signed measures supported on a common $[0,c]$ with $c<1$. Choose convex weights $\alpha_{i\ell}$ at each receiver, shared across the two input columns. TIN is optimal if

$$
\sum_{i,\ell}\alpha_{i\ell} K_{ir}^{(\ell)}([\tau,1))\ge0
\qquad (r=1,2,\quad 0<\tau<1).
$$

Because $D_r'$ is nondecreasing and starts at zero, a positive coefficient at a stronger observation can offset a negative one at a weaker observation. For a fixed list with finitely many constant-density pieces and atoms, feasibility is a linear program. Test the right limit at zero and both the inclusive value and the right limit at each interior breakpoint.

**Strict improvement.** Choose one common pair $(P_0,g_0)$ from $(1,0.5813)$ and $(10,0.3821)$. Corollary 1 certifies every channel satisfying

$$
q_iP_i\le P_0g_0^2,\qquad q_iB_i/B_j\le g_0^2,\qquad i=1,2.
$$

This includes asymmetric channels and zero cross gains. At both symmetric corners, and throughout a one-sided rectangle of positive width at each, path mixtures certify TIN while every choice in the optimized two-level test fails. The two gains are exact witnesses. Their maximality remains undetermined.

[Lean statements and linear test](../lean/TIN/Theorems.lean#L64-L81) · [Asymmetric regions](../lean/TIN/MatrixBoxes.lean) · [Strict separation](../lean/TIN/Rectangles.lean) · [Finite certificates](../lean/docs/Certificates.md)

## Verification scope

The [recorded check](../lean/evidence/summary.json) covers the formal statements of Theorems 1–4. None uses Wydaeghe’s small-gain capacity theorem. A [separate refinement](../lean/TIN/Wydaeghe.lean) uses that theorem to identify the Gaussian benchmark with $P_\star$ for sufficiently small positive gains, without specifying a numerical cutoff. The [proof map](../lean/docs/Paper.md) separates formal proofs, auxiliary calculations and plotted values. Whether the Lean statements match the claims in the supplemental material requires independent review.
