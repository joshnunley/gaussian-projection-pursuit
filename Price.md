# Recovering the supporting price from the three-replica identity

Supplement to the tangent equation and the supporting price argument. The proof uses ordinary integrals and preserves the order of every matrix product. The first part is checked in Lean. The second part is a written deduction from the finite-step support lemma. No numerical input occurs.

## From the conditional identity to the price

Write $a,q$ for bounded, right-continuous increasing real symmetric matrix paths on $[0,1)$ with $a\succeq0$ and $0\preceq q\preceq I$. Write $a_*,q_*$ for their left limits at one. The sole equation used as input is the following equality almost everywhere, in the notation of the four genealogy cases in tree3.

$$
\begin{aligned}
 q_s={}&a_s(I-q_s^2)-\int_0^s a_v(q_v-q_v q_s)\,dv
 -s a_s(q_s-q_s^2)\\
 &-\int_s^1\{a_v(q_s-q_v q_s)+a_s(q_v-q_s^2)\}\,dv .
\end{aligned}
$$

The statistical identity upstream of this equation is a separate dependency. For clarity, if the tests in the tangent calculation only observe $(q_s,\rho^0(s))$, then the scalar $\operatorname{tr}q_s+\rho^0(s)$ orders this pair. A level set of that scalar is an interval on which both components are constant. Under the plateau conclusion of the observation lemma, $a$ is constant there too. On an interval with values $u=q_s$, $v=a_s$, the expressions $s a_s+\int_s^1a$, $s q_s+\int_s^1 q$ and $a_s(I-\int_s^1 q)-\int_0^s a q$ are constant. In the last expression, moving the cut by $h$ contributes $hvu-hvu$. Hence the residual below is a function of the observed pair, up to null sets. One can use the generalized inverse of the scalar on singleton fibers and assign the common value on each of the countably many nontrivial plateaus. Continuous tests now imply equality almost everywhere. This explanation of the statistical interface is written.

Define $A_s=\int_s^1a$, $Q_s=\int_s^1q$, $J_s=\int_0^saq$, $D=I-J_1$, $B_s=D+A_s+s a_s$, and $C_s=I-Q_s-s q_s$. The capital letter $A_s$ here denotes a tail, distinct from the cost $A(q)$. Collecting terms gives
$$
 B_s q_s=a_s(I-Q_s)-J_s .
$$
Right continuity extends this to every $s\in[0,1)$. Expand as $D q_s+A_s q_s+a_sQ_s+J_s+s a_s q_s=a_s$. Integrate from $s$ to one. Splitting a square along the diagonal gives $\int_s^1(A_v q_v+a_v Q_v)\,dv=A_s Q_s$. Interchanging integration in the remaining term gives $\int_s^1(J_v+v a_v q_v)\,dv=J_1-sJ_s$. Thus
$$
 (D+A_s)Q_s=A_s-J_1+sJ_s.
$$
Substitute this and the ordered equation in $B_s C_s$ to obtain $I$. This step holds at jumps. The bound $q\preceq I$ makes $C_s$ positive semidefinite. Its left inverse forces positive definiteness. Consequently $\ell=B_0\succ0$ and
$$
 B_s=\ell+s a_s-\int_0^s a,\qquad B_s C_s=I,\qquad q_0=\ell^{-1}a_0\ell^{-1}.
$$
Taking the left limit in the product gives $I-q_*\succ0$ and
$(I-q_*)^{-1}=I+a_*-\int_0^1 a q$.

The checked statement is [price_certificate](lean/PriceCertificate.lean). It uses the displayed almost-everywhere equality, explicit integrability of $a,q,aq$, the right-continuity clauses, the upper bound $q\preceq I$ on $[0,1)$ and the two left limits. It returns the three identities, positivity and the endpoint. It does not need path monotonicity in this direction. The path integrals use $(0,1]$ with Lebesgue measure and arbitrary endpoint values. See [PriceOrder](lean/PriceOrder.lean) and [PriceEndpoint](lean/PriceEndpoint.lean).

## Written passage to support and uniqueness

Assume the finite-step results in spinsupport.tex on common refinements. In particular for each strictly interior terminal step path $u$ the supporting slope $b$ starts at $D_0 u_0 D_0$ with $\Delta b_s=\Delta D_s/s$ for $D_s=C_s(u)^{-1}$. It satisfies $A(u)=S(b)+\langle b,u\rangle/2$. Use the definition $A(q)=\sup_{p\ {\rm step}}(S(p)+\langle p,q\rangle/2)$ for general paths. I give the extension explicitly because attempting to differentiate matrix products at a jump can obscure which side is evaluated there.

1. On equal cells of width $1/J$ let $u^J$ sample $q$ at left endpoints. Then $u^J_*\preceq q_*\prec I$ and $u^J\to q$ at continuity points and in $L^1$. The matrices $D^J_s=C_s(u^J)^{-1}$ are uniformly bounded by $K=\|(I-q_*)^{-1}\|_{\rm op}$ in norm. They converge to $B_s$ at continuity points and at zero. Put $b^J$ equal to the finite supporting slope. Its jumps are positive semidefinite and satisfy
$$
 \Delta b^J_s=D^J_s\,\Delta u^J_s\,D^J_{s-},
 \qquad \operatorname{tr}\Delta b^J_s\le K^2\operatorname{tr}\Delta u^J_s.
$$
The first equality follows by the difference of inverses. For the second use cyclicity and $|\operatorname{tr}(MX)|\le\|M\|_{\rm op}\operatorname{tr}X$ for $X\succeq0$. No sign assumption on the product of the two inverse matrices is used.

2. The slopes are uniformly bounded. Also $b^J_0\to B_0 q_0 B_0=a_0$ and $\operatorname{tr}(b^J_\delta-b^J_0)\le K^2\operatorname{tr}(q_\delta-q_0)$. Extract a Helly limit $b$ on quadratic forms with the right-continuous representative. The estimate near zero ensures $b_0=a_0$. Passing in the finite identity $D^J_s-D^J_0=s b^J_s-\int_0^s b^J$ at continuity points, then by right limits, gives $s(b_s-a_s)=\int_0^s(b-a)$. The average $s^{-1}\int_0^s(b-a)$ has zero derivative almost everywhere and is absolutely continuous away from zero. Its right limit at zero is zero, so $b=a$. Every subsequence therefore gives the same $L^1$ limit.

3. On steps $S$ is Lipschitz for the $L^1$ trace norm with constant $1/2$, by its infimum formula and $0\preceq u\preceq I$. Its continuous extension agrees with the root minimization in spinsupport.tex. For left step approximations to $a$, the root minimizers lie in a common compact subset of the positive cone by coercivity and bounded values at $\ell=I$. The weighted log difference over $(0,\delta)$ is bounded by $\|\ell^{-1}\|_{\rm op}\operatorname{tr}(a_\delta-a_0)$ using $\log\det(\ell+E)-\log\det\ell\le\operatorname{tr}(\ell^{-1}E)$ and integrating the increments. Away from zero bounded convergence applies uniformly on that compact set. Thus $S(b^J)\to S(a)$. For any step price $p$, pass to the limit in
$$
 S(p)+\langle p,u^J\rangle/2
 \ \le\ A(u^J)=S(b^J)+\langle b^J,u^J\rangle/2 .
$$
Taking the supremum in $p$ gives one inequality. For the other, test the definition of $A(q)$ at $p=b^J$ and pass to the limit. This proves $A(q)=S(a)+\langle a,q\rangle/2$. Adding the two supporting inequalities at any two such pairs yields $\langle q-q',a-a'\rangle\ge0$, the sign needed for interpolation.

4. To identify the root, the derivative of the objective for $2S(a)$ in $\ell$ is represented by
$$
 I-\ell^{-1}-\ell^{-1}a_0\ell^{-1}
 +\int_0^1(B_s^{-1}-\ell^{-1})\,ds/s^2 .
$$
The difference of inverses bounds the last integrand in norm by a locally uniform constant times $\operatorname{tr}(B_s-\ell)/s^2$, which is integrable. At the recovered root the integral is $q_0-\bar q$ by the scalar summation identity on each quadratic form of $q$ (integrate $C_s-C_0=-\int_{(0,s]}v\,dq_v$). Therefore the derivative is zero. Strict convexity of the root problem selects this unique $\ell$. Indeed $-\log\det\ell$ is strictly convex, and the inverse term and the log difference are convex by integrating positive trace pairings with the matrix inverse along a positive increment. Finally $C_s$ fixes $q$ uniquely. For two solutions with the same $C$ the difference $f$ satisfies $s f_s+\int_s^1 f=0$. The absolutely continuous function $s^{-1}\int_s^1 f$ has zero derivative on intervals away from zero and is zero at one. Right continuity fixes the value at zero too. Thus $q=\widehat q(a)$.

This completes the deterministic argument conditional on the scalar and finite-step support ingredients and the statistical response. Only the first part, starting at the four-piece equation, has a Lean replay in this bundle.
