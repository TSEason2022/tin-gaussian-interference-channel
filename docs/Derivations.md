# From a rate comparison to a sum-capacity proof

[AI-generated supplemental material · Disclaimer and scope of the Lean checks](Verification.md#supplemental-material)

Two channels can have identical reduced parameters and opposite answers to the TIN question. A better achievable rate settles the negative case. The positive case requires an upper bound valid for every admissible code.

Equation numbers refer to the [supplemental material](https://doi.org/10.5281/zenodo.25643817). The links below identify formal statements and supporting proofs. The [proof map](../lean/docs/Paper.md) records differences between the written and formal arguments.

## 1. Two channels at the same point

In the symmetric real channel, each user has average power $P>0$, the direct gains and noise variances are one, and the cross gains have magnitude $g$. Their signs can differ. Put $q=g^2$, $B=1+qP$ and $S=P+B$. Both reduced parameters equal $u=gB$. Independent Gaussian codebooks with single-user decoding achieve $R_{\mathrm{TIN}}=\log(S/B)$ nats per channel use.

Fix $u=1$. Every $0<g<1$ gives a compatible power $P=(1-g)/g^3$. Consider the two choices in (6).

**A strict improvement.** For $g=2/3$, we have $P=9/8$ and $B=3/2$. Give each transmitter half the channel uses at active power $2P$. Each earns $\tfrac14\log(1+2P)$ per channel use. The sum is strictly higher than TIN because

$$
\frac{13}{4}=1+2P>\left(\frac{7}{4}\right)^2=\left(\frac{S}{B}\right)^2.
$$

**A matching converse.** For $g=1/5$, we have $P=100$ and $B=5$. The earlier condition (8) fails since $qB(B+1)=6/5$. The margin in the logarithmic test (9) is nevertheless strictly positive. Use $21>20$, $\log(5/4)<1/4$ and $\log 2<3/4$. The last bound follows by integrating the chord above $1/x$ on $[1,2]$. Then

$$
\begin{aligned}
\frac{21}{5}\log 21-10\log 5+4
&>4-\frac{16}{5}\log 2-\frac{29}{5}\log(5/4)\\
&>\frac{3}{20}.
\end{aligned}
$$

Theorem 2 therefore gives $C_\Sigma=\log 21$. The [formal proof of both examples](../lean/TIN/Opening.lean#L120-L155) uses [its own logarithm bounds](../lean/TIN/Examples.lean#L83-L90).

## 2. Where the logarithmic test comes from

Allow unequal positive powers and arbitrary real cross gains. For $j=3-i$, write $Y_i=X_i+V_i$, $V_i=h_{ij}X_j+Z_i$, $q_i=h_{ji}^2$, $B_i=1+q_jP_j$ and $S_i=P_i+B_i$. The independent standard Gaussian noise blocks are independent of both inputs. The subscript of $q_i$ identifies the transmitter.

Take independent centered inputs of length $n$ with $\mathbb E\lVert X_i\rVert^2=nP_i$. Write $\gamma_v=\mathcal N(0,vI_n)$ and define the relative entropies $E_i=D(P_{Y_i}\Vert\gamma_{S_i})$ and $F_i=D(P_{V_j}\Vert\gamma_{B_j})$. Thus $F_i$ follows input $i$ to the other receiver. The full-power assumption makes each divergence a difference of differential entropies. Since $I(X_i;Y_i)=h(Y_i)-h(V_i)$, (12) gives

$$
nR_{\mathrm{TIN}}-\sum_i I(X_i;Y_i)
=(E_1-F_2)+(E_2-F_1)=(E_1-F_1)+(E_2-F_2),
\qquad
R_{\mathrm{TIN}}=\frac12\sum_i\log\frac{S_i}{B_i}.
$$

A nonnegative sum for every such pair and every $n$ gives the converse. Centering preserves the mutual informations. For blocks below full power, repeat the blocks independently and append one Gaussian coordinate per transmitter to use the remaining energy. The appended mutual informations are nonnegative and the additional fraction of channel uses tends to zero. Fano’s inequality and data processing then bound the operational sum rate.

One route to the desired sign is to prove $E_i+b_iF_j\ge a_iF_i$ with $a_i\ge1+b_j$ for both users. Summing leaves a lower bound $\sum_i(a_i-1-b_j)F_i\ge0$. For nonzero cross gains, [Theorem 3](../lean/TIN/Theorems.lean#L53-L63) characterizes exactly when one choice of coefficients works for all input laws in this class and all block lengths. The sharp one-receiver inequality in [Lemma 1](../lean/TIN/LemmaOne.lean) supplies sufficiency. Diagonal Gaussian inputs already force the coefficient bounds in (28).

Under symmetry with $g>0$, put $p=P/S$, $\pi=qP/B$, $z=\pi/p$ and $\phi(v)=-\log(1-v)/v-1$ for $0<v<1$. Since $\phi$ is strictly increasing and the cap $\bar r_2$ in (16) is at most one, (17) requires $2\phi(\pi)\le\phi(p)$. Conversely, that inequality forces $\pi<p$ and gives $\bar r_2=1$, so (17) holds. Substituting $1-p=B/S$ and $1-\pi=1/B$ into the definition of $\phi$ gives (18).

$$
\mathcal F(P,q)=qP\big[\phi(p)-2\phi(\pi)\big]
=qS\log(S/B)-2B\log B+B-1.
$$

Thus $\mathcal F\ge0$ is exact for the two weighted comparisons and sufficient for TIN optimality. Section 4 below gives examples where a stronger converse succeeds.

## 3. Why the leading constant is $\sqrt e$

For $0<g<1/\sqrt2$, let $P_{\log}(g)$ be the largest power passing (9) and $P_\star(g)$ the supremum of TIN-optimal powers at fixed signs. Section IV-A bounds these thresholds using the explicit test and the existential boundary.

**Lower bound.** Fix $c>0$ and set $P=c/g^3$. Then $B=1+c/g$, $qS=B-1+qB$ and $S/B^3\to1/c^2$. Regroup the logarithms before taking the limit.

$$
\frac{\mathcal F(P,q)}{qS}
=\log\frac{S}{B^3}+2\left(1-\frac{B}{qS}\right)\log B+\frac{B-1}{qS}
\longrightarrow 1-2\log c.
$$

The middle term is $O(g\log(1/g))$. Every fixed $c<\sqrt e$ with $c>0$ therefore gives a feasible power for all sufficiently small positive gains.

**Upper bound.** The symmetric point has $u=g+g^3P$. If TIN is optimal on this channel, at least one compatible channel is optimal. The existential boundary (5b) forces $u<\sqrt e$. Taking suprema and combining the bounds gives, for each such $c$ and all sufficiently small $g$,

$$
c\le g^3P_{\log}(g)\le g^3P_\star(g)\le\sqrt e-g.
$$

Letting $c$ increase to $\sqrt e$ proves (10). The [scaled margin](../lean/TIN/Asymptotic.lean#L36-L102) and [threshold limits](../lean/TIN/Theorems.lean#L43-L51) require no small-gain capacity formula from reference [10].

## 4. From exact cancellation to nonnegative tails

For each input, (39) follows its entropy deficit as the signal fraction $\eta$ varies. With fresh independent standard Gaussian noise $Z$, write

$$
D_i(\eta)=h(Z)-h\left(\sqrt\eta\,X_i/\sqrt{P_i}+\sqrt{1-\eta}\,Z\right),
\qquad 0\le\eta<1.
$$

**Two noise levels under symmetry.** In (44)–(49), take $P,g>0$, $m=qP$, $R=m+qB$, $x=B/R$ and $G_i(\theta)=(m+\theta)D_i(m/(m+\theta))/R$. In particular, $G_i(1)=xF_i$. Choose $s\ge1$ with $\tau_s=q(m+s)<1$, $0<L_2<1$ and $L_1=(x-1)(1-L_2)$. Put $(\theta_1,\theta_2)=(1,s)$ and $M(v)=(m+v)\log(1+m/v)-m$. The two scalar tests are

$$
M(\tau_s)\ge M\big((q+L_\ell)(m+s)\big)+M(\theta_\ell),
\qquad \ell=1,2.
$$

Smoothing and Lemma 1 then give $E_i\ge G_i(\theta_\ell)-L_\ell G_j(s)$. Since $qB\le\tau_s<1$, we have $x>1$. With $\alpha=1-1/x$, the weights $1-\alpha$ and $\alpha$ satisfy $(1-\alpha)L_1+\alpha L_2=\alpha$. Averaging yields

$$
E_i-F_i\ge\alpha\big[G_i(s)-G_j(s)\big].
$$

The right sides cancel upon addition. At $s=1$, $L_2=\alpha$ recovers (9). For given $s$, increasing $L_2$ relaxes the second scalar test and tightens the first because $M$ decreases. This explains the [one-dimensional search](../lean/TIN/PhysicalTwo.lean#L250-L283) in (51).

**Mixtures for general channels.** Exact cancellation is sufficient. Theorem 4 allows a positive contribution at larger observation strength to compensate for a negative one at smaller strength. By (40), $D_r'(0)=0$ and $D_r'$ is nondecreasing. Suppose a finite list of valid comparisons at receiver $i$ bounds $E_i-F_i$ below by $\sum_r\int D_r'\,dK_{ir}^{(\ell)}$ for every admissible centered full-power input pair and every block length. The kernels are finite signed measures independent of the inputs, supported in a common $[0,c]$ with $c<1$.

Choose nonnegative weights $\alpha_{i\ell}$ summing to one at each receiver, using the same weights for both input columns. Define $K_r=\sum_{i,\ell}\alpha_{i\ell}K_{ir}^{(\ell)}$. Interchanging the integrals in the representation $D_r'(\eta)=\int_{(0,\eta]}dD_r'(\tau)$ yields

$$
\sum_i(E_i-F_i)\ge\sum_r\int_{(0,1)}K_r([\tau,1))\,dD_r'(\tau).
$$

Each integrating measure is nonnegative. Thus nonnegative tails for both columns suffice. For finite piecewise constant densities and finitely many atoms, each tail is affine between breakpoints. Check the right limit at zero and both the inclusive value and right limit at every interior breakpoint. These [finite linear constraints](../lean/TIN/Theorems.lean#L65-L85) account for the jumps at atoms.

At $(P,g)=(1,0.5813)$ and $(10,0.3821)$, [matrix-path mixtures](../lean/docs/Certificates.md) certify optimality while [every two-level choice fails](../lean/TIN/Separation.lean). The decimal gains denote exact rationals. The [extension to unequal gains and powers](../lean/TIN/MatrixBoxes.lean) is (62). Failure of every pure path pair in the supplied libraries leaves open what a path outside those libraries could prove.
