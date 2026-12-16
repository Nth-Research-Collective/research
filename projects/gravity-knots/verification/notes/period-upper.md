Fix three positive masses. For a classical collision-free labeled periodic solution, use the center-of-mass frame. Normalize total mass, gravitational constant, and the magnitude of the negative energy to one. Write \(T\) for the normalized period and \(j\) for the magnitude of the normalized angular momentum. In physical units the conversions are

\[
T=\frac{T_{\rm phys}|E|^{3/2}}{G M^{5/2}},\qquad
j=\frac{|J_{\rm phys}|\sqrt{|E|}}{G M^{5/2}}.
\]

Suppose the trace of one body is a regular embedding on this period circle. If \(j>0\), its knot type \(K\) satisfies

\[
2g(K)\le c(K)\le C_m\bigl[1+T(1+\log^+(1/j))\bigr]^2.\tag{1}
\]

Here \(C_m\) is finite and depends only on the masses. There is no lower cutoff on binary separation. At zero momentum an alternative bound of order \((1+T)^2\) holds when the minimum centered root inertia has a fixed positive lower bound. The argument does not compute \(C_m\).
## 1. Bound the number of regularized arcs

This step audits §3 of Round 3. Use \(D\) for the largest pair distance, \(L=\sqrt I\), \(U\) for the positive potential, and \(\mu\) for the least mass fraction. The centered identities give

\[
\mu D\le L\le D,\quad U\ge\mu^3/L,\quad I''=2U-4,\quad (I')^2\le8I(U-1).
\]

Periodicity gives \(\langle U\rangle=2\). To use these identities near a binary, select a shortest pair. Use its separation \(s\), and write \(R,V\) for the position and velocity of the third body relative to that pair's center of mass. Let \(\alpha,\beta\) be the two reduced masses. The kinetic energy is \(\alpha |v|^2/2+\beta |V|^2/2\). In particular \(\alpha s|v|^2\le2\).

If \(A=|V(0)|>16/\sqrt{\beta D_0}\), choose the time direction where \(R(0)\cdot V(0)\ge0\). Then \(U\le1/s\) gives \(s(0)<D_0/10\) and \(|R(0)|\ge0.9D_0\). Under the temporary bounds \(s<D_0/10\) and \(|V-V(0)|<A/4\), integration gives

\[
|R(t)|\ge\sqrt{(0.9D_0)^2+A^2t^2}-At/4>0.45(D_0+At).
\]

The two outer distances exceed \((D_0+At)/3\). The outer force gives a velocity change at most \(9/(AD_0)<A/4\). Energy gives \(1/s\ge\beta |V|^2/2-U_o>69/D_0\), where \(U_o\) is the outer potential. These strict bounds continue for the full time direction of a periodic orbit. This contradicts escape. Thus \(|V|\le16/\sqrt{\beta D}\) at each shortest-pair time. The angular momentum formula then gives \(j\le18\sqrt D\).

Put \(X=I^{-1/4}\), \(\ell=\min(1,D)\), and choose \(A_0\ge\sup X\). The refined virial estimate in §3 uses \(\phi=2+2\log(A_0/X)\):

\[
\frac{d}{dt}(XI'\phi)=X\left[(2U-4)\phi-(\phi-2)\frac{(I')^2}{4I}\right]
\ge 4X[U-2-\log(A_0/X)].
\]

Integrate over the period. Use concavity and monotonicity of \(x[2+\log(A_0/x)]\) on \(0<x\le A_0\). Since \(\langle X\rangle\le u_0=\sqrt{2/\mu^3}\), this gives

\[
\int_0^T\frac{U}{\sqrt\ell}\,dt\le T[2+u_0(2+\log^+(A_0/u_0))].\tag{2}
\]

Here \(1/\sqrt\ell\le1+X\). Use \(A_0=18/(\sqrt\mu j)\) when \(j>0\). If \(L\ge b_*>0\) instead, use \(A_0=b_*^{-1/2}\). Equation (2) does not use the inverse-cube theorem.

For the arcs, freeze the shortest pair and the length scale \(l=\ell\) at the start of each arc. Use local time units \(l^{3/2}\). The regularized time satisfies \(dt_l=s\,d\tau\), with \(s\) now in local units. Put \(H=256/\mu^2\), \(B=2^{18}H^6\), and \(z=B\tau\). The 27-state polynomial field in §3 has degree at most seven and coefficient sums at most 128 before scaling. The Round 3 replay checks the polynomial identities and bounds. The start state in scaled coordinates lies in the unit cube. To see the sensitive bounds, use \(s|v|^2\le 2/\alpha\) and \(s\le1\) in local units. The outer distances start at least \(1/2\). The binary energy satisfies \(\alpha |h|\le l+\beta |V|^2/2+U_o\le131\). The largest potentially singular initial derivative is \(u'=pv-mx/s+s^2F\) in the archive's notation. It has norm at most \(2/\alpha+1+8\). The remaining components fit the same \(H\).

After scaling, the coefficient sums are at most \(1/256\). Picard iteration on complex \(|z|\le2\) and state radius \(4/3\) gives displacement less than \(1/3\) and a contraction factor less than one. These strict inequalities persist for initial data in a neighborhood of the unit cube. The time output and position outputs are therefore jointly analytic near the real cube times \([0,1/2]\). Decoding agrees with Newton's equation while \(s>0\), and the given periodic trajectory stays collision-free.

Run an arc to \(z=1/2\) or to the end of the period. The state bounds imply that each distance varies by less than \(1/32\) in the frozen length units. Thus \(\ell(t)\le2l\) on the arc. A complete arc contributes at least \(\mu^2/(2\sqrt2 B)\) to the left side of (2): the factor \(s\) from \(dt_l\) cancels the binary's potential factor \(s^{-1}\). It follows that the number \(n\) of arcs is at most one plus \(3B/\mu^2\) times that integral. No incomplete arc other than the last one enters the cost bound. This proves \(n=O_m(1+T(1+\log^+(1/j)))\).

## 2. Count transverse intersections in one definable family

Use the structure \(\mathbb R_{\rm an}\) of restricted real analytic functions. The flow on the compact scaled cube and time interval is a restricted analytic function. Projection matrices, length scales and outer translations enter as affine parameters. They need not be bounded since addition and multiplication are definable. Taken over the finitely many choices of the inner pair and observed body, all projected arcs therefore belong to one definable family. Allow shorter final intervals by a definable time restriction.

A regular diagram can also be obtained without asserting a generic-projection theorem for a fixed trajectory. Fix a projection onto a plane. Perturb the spatial curve by adding, in that plane, \(a\cos(2\pi t/T)+b\sin(2\pi t/T)\), with \(a,b\in\mathbb R^2\). Use arbitrarily small \(a,b\). The perturbation is periodic and small in \(C^1\) for the fixed orbit. Thus it preserves its knot type. The projected derivative can be varied onto the entire plane at every instant. Differences of projected values at two distinct times can also be varied onto the plane. At three distinct times the two differences can be varied onto \(\mathbb R^4\) because three distinct points on a unit circle are not collinear. Parametric transversality gives an immersion, transverse double points, and no triple points. It suffices to use a countable exhaustion of the parameter tuples away from coincident times.

This perturbation preserves definability of the family of arcs. On each arc, normalized physical time \(t/T\) has the form \(p+q\mathcal T(z)\), where \(\mathcal T\) is the time output of the analytic flow. The trigonometric arguments on the arc lie in \([0,2\pi]\), so the functions there are restricted analytic. The parameters \(p,q,a,b\) can enter the same definable family. This argument does not need uniform perturbation sizes for different physical orbits.

For each pair of arcs use the set of pairs of arc times with equal projected positions and nonzero determinant of their two planar tangent vectors. Include two times on the same arc. This is a definable family. Each point of a time fiber is isolated by the inverse function theorem, also at an endpoint using the analytic extension. A discrete definable set is finite. Uniform finiteness bounds the count by one constant for all parameter fibers. Omitting the determinant condition would fail even for an overlapping pair of projected line arcs. Chart times increase strictly with physical time, so transversality is unchanged by this reparametrization.

The regular diagram has at most this constant times \(n^2\) crossings. Boundary duplicates only increase the estimate. The Seifert algorithm gives \(2g(K)\le c(K)\). This proves (1) without evaluating the full polynomial recursion in Round 3 §5. See [Denef and van den Dries](https://annals.math.princeton.edu/1988/128-1/p04) and [Edmundo, §2](https://arxiv.org/html/math/0012051) for the definability and uniform finiteness statements.
