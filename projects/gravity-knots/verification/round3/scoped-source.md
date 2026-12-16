## Energy, angular momentum and the whole distribution of scales

**PROVED.** Take any $n\ge2$ positive masses in a plane or in three-dimensional space. Use the center of mass as origin, total mass one and $G=1$. This is a choice of units. Let $m_i$ be the mass fractions. Use the positive potential, energy, moment of inertia and angular momentum
$$
 U_0=\sum_{i<k}\frac{m_i m_k}{|q_i-q_k|},\qquad
 E=\tfrac12\sum_i m_i|\dot q_i|^2-U_0,\qquad
 I=\sum_i m_i|q_i|^2,\qquad
 J=\sum_i m_i q_i\times\dot q_i.
$$
For a planar motion take the normal component for angular momentum. Assume $E<0$ and $|J|>0$. Put
$$
 C=\min_{I=1}U_0,\qquad a=\frac C{2|E|},\qquad
 \rho=\frac{\sqrt I}{a},\quad \tau=t\sqrt{C/a^3},\quad
 j=\frac{|J|}{\sqrt{aC}}.
$$
The minimum is over centered configurations in the chosen ambient space. It exists since this sphere is compact and the potential diverges at collisions. For three bodies $C=W^{3/2}$ with $W=\sum_{i<k}m_i m_k$. Indeed $I=\sum_{i<k}m_i m_k|q_i-q_k|^2$. Jensen's inequality applied to the strictly convex inverse square root gives $U_0\sqrt I\ge W^{3/2}$, with equality precisely for all distances equal. Such a triangle exists for every mass triple. In particular $C=1/(3\sqrt3)$ for equal mass fractions.

For every collision-free periodic solution, or any motion for which the inertia and its first derivative repeat at the endpoints of a collision-free interval, let brackets denote the time average on that interval. Write $S=\tau_1-\tau_0>0$ for its length in the normalized clock. For every real $1\le p\le3$,
$$
 \boxed{\displaystyle
 \left\langle \rho^{-p}\right\rangle\le
 \begin{cases}
 M_p(j)=\dfrac1\pi\displaystyle\int_0^\pi
 (1-\sqrt{1-j^2}\cos u)^{1-p}\,du,&0<j\le1,\\[5pt]
 j^{-p},& j\ge1 .
 \end{cases}}
$$
All statements in this section refer to centered motion. Here and below the formulas in $\rho,\tau,j$ are dimensionless. The comparison extends to the upper limit of forward time averages on any bounded, forward-complete collision-free motion. It does not require uniform separation of the bodies. A finite-interval remainder will be given in the proof.

For $0<j<1$ and $1\le p<3$, equality on a repeating interval holds exactly for a homographic Kepler ellipse of a planar minimizing configuration. Thus for three bodies, including unequal masses, these are exactly the Lagrange ellipses. In the spatial problem with $n\ge4$ equality in this range is impossible. For $j\ge1$ and $1\le p<3$ equality holds exactly for a circular planar relative equilibrium with $U_0\sqrt I=jC$. This last bound need not be attained at every prescribed $j>1$. These equality characterizations concern repeating intervals, not limits of averages.

A separate comparison below gives $\langle\rho^{-3}\rangle\le j^{-3}$ for every $j>0$ on a repeating interval. For $j\ge1$ this proves the second branch of the displayed bound all the way to $p=3$. Circularity in that branch holds for equality at $p<3$, while at $p=3$ the full family of homographic Kepler motions is allowed, including noncircular ones. For $0<j<1$ the cubic bound is also $M_3(j)$.

In particular $\langle\rho^{-2}\rangle\le 1/j$ for $0<j\le1$. The moment controlling the number of local gravitational time scales satisfies
$$
 M_{3/2}(j)=\frac{\sqrt2}{\pi}\log(1/j)+O(1)
 \quad(j\downarrow0).
$$
Consequently a logarithm cannot be removed from a uniform estimate of that moment for the three-body problem, even on collision-free periodic solutions. This alone does not imply a lower bound on the knot complexity of the extremizing motions. The Lagrange ellipses trace unknots.

## Equality and sharpness

**PROVED.** Assume equality for $1<p\le5/2$ and $0<j<1$ on a repeating interval. The strict exterior inequality excludes any excursion outside the comparison interval. If $\rho$ were identically an endpoint, $U=1$ and the equality $U=1/\rho$ forced by the second sign would require that endpoint to equal one. This is impossible. The motion therefore visits the interior. Equality there forces $U=1/\rho$ and the radial-angular decomposition of velocity from the reduction, by both strict signs. At one such time the shape is a planar minimizer and the velocity is exactly a common dilation plus axial rotation.

At a centered unit minimizer $s=(s_i)$, the mass gradient of the potential is $-Cs$ by the Lagrange multiplier rule and homogeneity. The translation multiplier vanishes by translation invariance. Thus the ansatz $Q_i=\rho\,\mathcal{R}_{\theta}s_i$ with rotation in its plane solves the normalized equations precisely when
$$
 \rho^2\theta'=j,\qquad \rho''=j^2/\rho^3-1/\rho^2 .
$$
The initial data above match this ansatz, so uniqueness gives the entire motion. Conversely its energy $-1/2$ yields $\rho'^2=2/\rho-1-j^2/\rho^2$. A full radial cycle uses $\rho=1-e\cos u,\ d\tau=\rho\,du$ over $0\le u\le2\pi$. The angle advances by $2\pi$ by the reciprocal integral, and the time average of $\rho^{-p}$ is precisely $M_p(j)$. For three bodies the minimizing equilateral shape gives these motions for every prescribed $0<j\le1$.

For a spatial problem a planar minimizer would have to satisfy the second-variation inequality in each vertical direction. At a unit planar shape write $d_{ik}=|s_i-s_k|$. Take vertical displacements $z_i$ and subtract their mass-weighted mean, which does not change differences. Expand $U_0\sqrt I$ at that shape. The second derivative must be nonnegative, giving
$$
 \sum_{i<k}m_i m_k(C-d_{ik}^{-3})(z_i-z_k)^2\ge0.
$$
Average over independent signs $z_i=\pm1$. It follows that $\sum m_i m_k d_{ik}^{-3}\le CW$. But with weights $m_i m_k/W$, the covariance of $d^2$ and $d^{-3}$ is nonpositive, strictly negative unless all distances are equal. This follows by averaging the product of their differences over two independent draws. Since the weighted means of $d^2$ and $d^{-1}$ are $1/W$ and $C/W$, respectively, the reverse inequality follows, strictly unless all distances coincide. Four or more distinct points cannot be equidistant in a plane, by the rank of the Gram matrix of differences from one point. This proves the spatial exclusion.

**PROVED · Rigidity at the first moment.** Take $0<j<1$ and assume equality at $p=1$ on a repeating interval. Integration of $(\rho\rho')'=U-1$ gives $\langle U\rangle=1$. Since $\langle1/\rho\rangle=M_1(j)=1$, continuity gives $U=1/\rho$ throughout. Every unit shape $s=Q/\rho$ therefore minimizes the potential. The gradient identity at a minimizer now gives $Q''=-Q/\rho^3$.

Let $d\chi=\rho^{-2}d\tau$. Since $Q''=\rho''s+\rho^{-3}s_{\chi\chi}$, $s_{\chi\chi}$ is parallel to $s$. Differentiating $\|s\|_m^2=1$ twice in the mass norm gives $s_{\chi\chi}=-\|s_\chi\|_m^2s$, so the speed $\kappa=\|s_\chi\|_m$ is constant. It is nonzero since $j>0$. Thus for two centered, mass-orthonormal configurations $A,B$,
$$
 s=A\cos\theta+B\sin\theta,\qquad\theta=\kappa\chi.
$$
We show all its pair distances are constant. Every squared distance is of the form
$$
 D_{ik}(\theta)=a_{ik}+b_{ik}\cos(2\theta)+c_{ik}\sin(2\theta),\qquad
 t_{ik}=\sqrt{b_{ik}^2+c_{ik}^2}.
$$
The sum $\sum_{i<k}m_i m_k D_{ik}^{-1/2}$ is constant on an open real interval. By real analyticity it remains constant on the maximal collision-free real interval. A finite endpoint would make some positive term diverge. Thus $a_{ik}>t_{ik}$ for every pair. If any $t_{ik}>0$, choose a pair maximizing $t_{ik}/a_{ik}$, write this ratio as $\eta$, and let $\theta_0$ minimize its squared distance. On the complex segment $\theta=\theta_0+iy$ with $y\ge0$ and $\cosh(2y)<1/\eta$, each squared distance has real part at least $a_{ik}(1-\eta\cosh(2y))>0$. The principal inverse square roots are analytic near the segment and have positive real parts. Their weighted sum stays constant by the identity theorem. Yet the chosen term is positive real and tends to infinity as $\cosh(2y)$ tends to $1/\eta$, a contradiction.

Regard $A,B$ as matrices with the bodies as columns in three-space, embedding the plane if needed. The centered Gram matrix of $s$ is fixed by the distances. Indeed $\sum_k m_k D_{ik}=|s_i|^2+1$, and polarization recovers every inner product. Comparing coefficients gives
$$
 A^TA=B^TB,\qquad A^TB+B^TA=0.
$$
Hence $A_i\mapsto B_i$ extends to a linear isometry $T$ from the span $V$ of the $A_i$ to three-space. Its orthogonal projection $L$ onto $V$ is skew-adjoint on $V$. If $\dim V=3$ this would give an invertible odd-dimensional skew matrix, which is impossible. For $\dim V=2$, $L^TL=\lambda^2\operatorname{Id}_V$ for some real $\lambda$. Then $(T-L)^T(T-L)=(1-\lambda^2)\operatorname{Id}_V$ has rank at most one since $T-L$ maps into the normal line. Thus $T=L$ is a quarter turn in $V$. In dimension one $T$ carries a unit generator to a perpendicular unit vector. In every possible case $s$ rotates in a fixed plane with unit angular speed in $\theta$. Consequently $\kappa=j$ and the preceding minimizing Kepler argument applies also at $p=1$.

**PROVED · Logarithmic endpoint.** As $j\downarrow0$, uniformly on $0\le u\le1$,
$$
 1-\sqrt{1-j^2}\cos u=\tfrac12(j^2+u^2)+O((j^2+u^2)^2).
$$
Both positive quantities in this comparison are bounded below by a constant times $j^2+u^2$, using $1-\cos u\ge2u^2/\pi^2$. Their inverse square roots differ by $O(\sqrt{j^2+u^2})$. On $[1,\pi]$ the integral is uniformly bounded. Integrating the comparison on $[0,1]$ gives $\sqrt2\,\operatorname{arsinh}(1/j)/\pi+O(1)$ as asserted. No numerical quadrature is required.

## A second sharp endpoint at the inverse cube

**PROVED.** On any repeating interval as above, for **all** $j>0$,
$$
 \boxed{\displaystyle \left\langle \rho^{-3}\right\rangle\le j^{-3}.}
$$
Equality holds precisely for homographic Kepler motions of planar central configurations. The upper bound also holds for the upper limit of forward time averages on bounded forward-complete motions.

To prove it, introduce a new clock and a log-radius. In this subsection use a dot for differentiation in $\sigma$ and retain the prime for $\tau$.
$$
 d\sigma=\rho^{-3/2}d\tau,\qquad x=\log(\rho/j),\qquad
 \Delta=\rho^2\big(2U-1-(\rho')^2\big)-j^2\ge0.
$$
By the reduction,
$$
 \dot x=\sqrt{\rho}\rho',\qquad
 \ddot x=-j\sinh x+\frac{\Delta}{2\rho},\qquad
 B=\tfrac12\dot x^2+j\cosh x,\qquad
 \dot B=\dot x\frac{\Delta}{2\rho}.
$$
On a repeating interval identify its endpoints for $x,\dot x$. This produces a $C^1$ function with at most a seam in the second derivative, sufficient for integration. Unless constant, it has finitely many stationary points by analyticity on the original compact interval. If it is constant, the equation gives $x\ge0$, with equality exactly when $\Delta=0$.

Cut a nonconstant function at consecutive stationary points. On each resulting monotone piece orient time to make $x$ increasing, reversing if necessary. The second-order equation survives that reversal. The integral of $\sinh x$ in $\sigma$ on each such piece equals $\int\Delta/(2j\rho)\,d\sigma\ge0$ by the stationary endpoints. If $x\ge0$ on a whole piece the desired inequality for $\sinh(3x/2)$ is immediate. Otherwise the starting point is $-d<0$. The terminal value $f$ is positive by the integral inequality and satisfies $f\ge d$ because $B$ is nondecreasing as $x$ increases and both endpoint speeds vanish.

For $0<u<d$ the speed $|\dot x|$ at $+u$ is at least the speed at $-u$, since the potential $j\cosh x$ takes equal values. In the integral of $\sinh x$ the combined signed density in $u=|x|$ on $(0,d)$ is therefore
$$
 \sinh u\left(\frac1{|\dot x|_{+u}}-\frac1{|\dot x|_{-u}}\right)\le0.
$$
On $(d,f)$ there is only the positive contribution. The change of variables is valid by monotonicity, with improper integrals at the endpoints. Multiplying by
$$
 R(u)=\frac{\sinh(3u/2)}{\sinh u}
      =2\cosh(u/2)-\frac1{2\cosh(u/2)}
$$
therefore yields an integral at least $R(d)$ times the original one, since $R$ is increasing. We have shown on each piece that
$$
 \int \sinh(3x/2)\,d\sigma\ \ge\
 0,\qquad
 \int (\rho^{-3}-j^{-3})\,d\tau
 =-2j^{-3/2}\int \sinh(3x/2)\,d\sigma .
$$
This proves the bound. It also yields $\langle\rho^{-p}\rangle\le j^{-p}$ by Jensen for $0<p\le3$. If $p<3$, equality in this last bound requires constant radius.

For bounded forward-complete motion the same estimate is valid on all complete monotone pieces. The first and last incomplete pieces have uniformly bounded negative contribution to the $\sigma$ integral. Indeed $x,\dot x$ are bounded by the reduction. On $x<0$ one has $j|\sinh x|\le\ddot x$, so the integral of $|\sinh x|$ over the negative part of an incomplete monotone piece is at most $2\sup|\dot x|/j$. The ratio $R$ is bounded on the attained range. Dividing by elapsed $\tau$ proves the upper limit statement.

**PROVED · Quantitative rigidity.** The same argument on a repeating interval gives a deficit estimate. Since $R(u)\ge3/2$, on every complete monotone piece the integral of $\sinh(3x/2)$ is at least $3/2$ times that of $\sinh x$. This is also true at constant radius by $x\ge0$. Consequently
$$
 \boxed{\displaystyle
 j^{-3}-\left\langle\rho^{-3}\right\rangle
 \ \ge\ \frac{3}{2j^{5/2}}
 \left\langle\frac{\Delta}{\rho^{5/2}}\right\rangle.}
$$
Indeed $\int\sinh x\,d\sigma=\int\Delta/(2j\rho)\,d\sigma$ by integrating the equation for $\ddot x$ once, and $d\sigma=\rho^{-3/2}d\tau$. The nonnegative quantity on the right measures both departures from dilation plus axial rotation and departures from the plane perpendicular to $J$. Expanding squares using the radial and angular inner products gives the exact identity
$$
 \frac{\Delta}{\rho^2}
 =\sum_i m_i\left|Q_i'-\frac{\rho'}{\rho}Q_i
   -\frac{j}{\rho^2}n_J\times Q_i\right|^2
 +\frac{j^2}{\rho^4}\sum_i m_i(n_J\cdot Q_i)^2.
$$
In the original coordinates with $G=1$ and total mass one, the inverse-cube bound by itself reads
$$
 \left\langle I^{-3/2}\right\rangle\le
 \left(\frac{\sqrt{2|E|}}{|J|}\right)^3 .
$$
The shape constant cancels. The deficit controls a weighted mean square, with no assertion of uniform-in-time closeness.

**PROVED · Equality.** Equality forces $\Delta=0$ everywhere by the piecewise argument, the stationary-endpoint identity and continuity. The equality case of the angular inequality gives
$$
 Q_i'=\frac{\rho'}{\rho}Q_i+\frac{j}{\rho^2}n_J\times Q_i,\qquad
 Q_i\cdot n_J=0 .
$$
Hence $Q_i=\rho\mathcal{R}_\theta s_i$ with $\theta'=j/\rho^2$ for a fixed centered shape of unit inertia. In the Newtonian equations its tangential acceleration vanishes, so its mass gradient of the positive potential is proportional to the shape. This is precisely the central configuration condition. With $c=U_0(s)/C$, the radial energy law is $\rho'^2=2c/\rho-1-j^2/\rho^2$. It gives the circular solution or a Kepler ellipse with $\rho=c(1-e_c\cos u)$, $e_c=\sqrt{1-j^2/c^2}$, $d\tau=\rho\,du$. Conversely these motions have inverse-cube average $c^{-3}M_3(j/c)=j^{-3}$, by the reciprocal-square identity already proved. The equality calculation applies on every repeating interval since the nonconstant radial state returns only after an integral number of radial cycles.

# Period, close approaches and the cost of following an orbit

**PROVED · Units and scope.** Take any three positive masses. Work in inertial center-of-mass coordinates with total momentum zero. A periodic solution has negative energy by the virial identity below. Use the total mass $M$ as mass unit, $d_0=GM^2/|E|$ as length unit and $t_0=\sqrt{d_0^3/(GM)}$ as time unit. Thus $G=M=1$, $E=-1$. Below $T$ is the period in these time units, $m_i$ are mass fractions and $J$ is angular momentum in units $M d_0^2/t_0$. In particular $T$ here is the physical period multiplied by $|E|^{3/2}/(GM^{5/2})$. Put
$$
 \mu=\min m_i,\quad j_0=|J|,\quad
 D=\max_{i<k}|q_i-q_k|,\quad
 I=\sum_i m_i|q_i|^2=\sum_{i<k}m_i m_k|q_i-q_k|^2,\quad L=\sqrt I .
$$
Here $j_0$ differs by a constant factor from the angular parameter of the sharp comparison. All orbits in this section are classical collision-free solutions. Use $U=\sum m_i m_k/|q_i-q_k|$ with the sum over $i<k$. Then
$$
 \mu D\le L\le D,\qquad U\ge\mu^3/L,\qquad
 I''=2U-4,\qquad (I')^2\le8 I(U-1).
$$
The potential estimate follows from the term for a longest pair, and the other identities from center of mass, homogeneity and Cauchy–Schwarz. Before normalizing the energy, $I''=4E+2U$. Hence periodicity gives $E<0$ and $\langle U\rangle=2$ in the normalized units, where brackets are time means.

## A pointwise escape test in both time directions

**PROVED.** At any instant relabel a shortest pair as 1,2, and use the same labels for the following local argument. Write
$$
 \begin{aligned}
 m&=m_1+m_2,\qquad \alpha=m_1m_2/m,\quad \beta=mm_3,\\
 x&=q_2-q_1,\qquad R=q_3-(m_1q_1+m_2q_2)/m,\qquad
 v=\dot x,\quad V=\dot R,\quad s=|x|,\\
 c_+&=m_2/m,\quad c_-=-m_1/m,\quad d_\pm=R+c_\pm x,\\
 U_o&=m_3(m_1/|d_+|+m_2/|d_-|).
 \end{aligned}
$$
The kinetic energy and momentum are $\alpha |v|^2/2+\beta |V|^2/2$ and $\alpha x\times v+\beta R\times V$ (angular). The equation for the outer vector is
$$
 \ddot R=-\frac{m_1}{m}\frac{d_+}{|d_+|^3}
         -\frac{m_2}{m}\frac{d_-}{|d_-|^3}.
$$
At a shortest-pair time each other distance is at least $D/2$ by the triangle inequality. On every periodic orbit,
$$
 |V|\le16/\sqrt{\beta D},\qquad |J|\le18\sqrt{D}.
$$

To prove the first inequality assume $A=|V(0)|>16/\sqrt{\beta D_0}$, where $D_0=D(0)$. Choose the direction of time with $R(0)\cdot V(0)\ge0$. Since $1/s\ge U\ge\beta A^2/2$, initially $s<D_0/10$ and $|R(0)|\ge0.9D_0$. While $s<D_0/10$ and $|V-V(0)|<A/4$, integration gives
$$
 |R(t)|\ge\sqrt{(0.9 D_0)^2+A^2t^2}-At/4
 >0.45(D_0+At).
$$
Both other distances exceed $(D_0+At)/3$. Consequently
$$
 \frac1s\ge\frac{\beta |V|^2}{2}-U_o
 >\frac{69}{D_0},\qquad
 |V-V(0)|\le \int_0^t\frac9{(D_0+Au)^2}\,du<\frac9{AD_0}<A/4 .
$$
The strict bootstrap continues as long as the orbit exists. This proves escape in the selected direction if complete, contradicting periodicity. Since $\alpha |v|^2/2\le 1/s$ and $|R|\le D$, the angular estimate follows. The argument also applies on any complete orbit with neither end escaping to infinity.

## An integrated clock with no binary cutoff

**PROVED.** Set $\ell(t)=\min(1,D(t))$ and put
$$
 \mathcal{A}=\int_0^T U(t)/\sqrt{\ell(t)}\,dt,\quad
 X=L^{-1/2},\quad X_*=\max_{[0,T]} X.
$$
Although the integrand may be large, the following bound depends on no minimum binary separation. Let $A\ge X_*$, $u_0=\sqrt{2/\mu^3}$, and $\log^+ x=\max(0,\log x)$. Then
$$
 \mathcal{A}\le T\,\mathcal{D}(A),\qquad
 \mathcal{D}(A)=2+u_0[2+\log^+(A/u_0)] .
$$
One may take $A=18/(\sqrt\mu\,j_0)$ whenever $j_0>0$. At zero angular momentum take $A=X_*$, which involves the overall system size only.

Indeed put $\phi=2+2\log(A/X)$. Ordinary differentiation gives
$$
 \frac{d}{dt}(X I'\phi)
 = X\left[(2U-4)\phi-(\phi-2)\frac{(I')^2}{4I}\right]
 \ge4X[U-2-\log(A/X)].
$$
We used $\phi\ge2$. Integration gives $\langle XU\rangle\le\langle X(2+\log(A/X))\rangle$. The latter integrand as a function of $X$ is concave and increasing for $0<X\le A$. By the potential bound and virial identity, $\langle X\rangle\le u_0$. Apply Jensen at $\min(A,u_0)$, and use $1/\sqrt\ell\le1+X$ to obtain the claim. Thus even a sequence with arbitrarily close binaries need not incur an unbounded number of regularized time intervals.

## The polynomial equations at a binary approach

**PROVED.** At the start of a new piece choose the shortest pair as above, using increasing label order to orient it. Freeze the length unit $l=\min(1,D_{\rm start})$ on this piece and the time unit $l^{3/2}$ relative to the normalized problem. The following local equations use these new units. Thus positions divide by $l$, velocities multiply by $\sqrt l$ and the energy becomes $-l$. Denote local physical time by $t_l$. Use a Sundman parameter $\tau$ with $dt_l=s\,d\tau$, prime denoting $d/d\tau$. Define
$$
 \begin{aligned}
 u&=s v,\quad p=x\cdot v,\quad h=|v|^2/2-m/s,\quad a=x'',\\
 b_\pm&=1/|d_\pm|,\quad Q_\pm=d_\pm/|d_\pm|^2,\quad
 F=m_3(b_-Q_--b_+Q_+),\\
 W&=R-R_{\rm start},\qquad D_\pm=sV+c_\pm u .
 \end{aligned}
$$
Use the 27 real state coordinates $Y=(x,s,u,p,h,a,W,V,b_+,Q_+,b_-,Q_-,t_l)$, with $t_l=0$ at the start. Their equations are
$$
 \begin{aligned}
 x'&=u,&s'&=p,&u'&=a,\\
 p'&=2hs+m+s\,x\cdot F,& h'&=u\cdot F,&t_l'&=s,\\
 a'&=(2h+x\cdot F)u+3spF+s^2 F',\qquad
 &W'&=sV,&
 V'&=-s\sum_{\pm}\gamma_\pm b_\pm Q_\pm,\\
 b_\pm'&=-b_\pm Q_\pm\cdot D_\pm,&
 Q_\pm'&=b_\pm^2 D_\pm-2Q_\pm(Q_\pm\cdot D_\pm).
 \end{aligned}
$$
Here $\gamma_+=m_1/m,\ \gamma_-=m_2/m$ and each derivative $(bQ)'$ in $F'$ is replaced by $b^3 D-3bQ(Q\cdot D)$ with the corresponding subscript. These equations are polynomial even at $s=0$. We only identify solutions on $s>0$ with the original system. Indeed $\dot v=-mx/s^3+F$ in local physical time. Differentiating $u$ gives
$$
 a=pv-m x/s+s^2F .
$$
Differentiating again cancels $mpx/s^2$ and $mv$ terms, giving the displayed regular equation. The $p,h$ and exterior equations follow by the product rule. The force is the exact tidal force, without truncation. The original positions are affine outputs of $x,W$, since $q_{1,2}=-m_3R-c_\pm x$ and $q_3=mR$ in local units.

Set
$$
 H=256/\mu^2,\qquad K=2^{18}H^6,\qquad y=Y/H,\qquad z=K\tau.
$$
At the initial point $s\le1$ because the original shortest separation is at most $1$ by $U\ge1$ and $U\le1/s$ in the original units. Also $b_\pm,|Q_\pm|\le2$, $|V|\le16/\sqrt\beta$, $s|v|^2\le2/\alpha$ and
$$
 \alpha |h|\le l+\beta |V|^2/2+U_o\le131
$$
where $U_o$ now uses the local length unit. Since $\alpha,\beta\ge\mu^2$, the initial state has $|Y|_\infty\le H$. In particular $|a|\le2/\alpha+1+8$ even when $s$ is tiny.

Each polynomial component before scaling has degree at most seven and sum of absolute coefficients at most 128. For example the coefficient sum per $D$ component is at most two, per $bQ$ derivative at most $2+3\cdot3\cdot2=20$, per $F'$ component at most 40, and per $a'$ component at most $2+6+6+40=54$. Coefficients are estimated at fixed mass fractions. Hence in $z,y$ the component coefficient sums are at most $128 H^6/K\le1/256$. On $|z|\le2$ the complex flow exists in $|y|_\infty\le4/3$ by the Picard estimate in the two-arc lemma below, with all derivatives analytic on smaller neighborhoods. Nothing here requires that the binary distance stay uniformly above zero.

## Paying for every piece

**PROVED.** Stop a piece after $z=1/2$ or at the final time, whichever comes first. On this interval $|Y|_\infty\le2H$, and integrating $x'=u,s'=p$ bounds their changes in maximum norm by $H/K$. Thus $|s|\le1+H/K<2$, so integrating $W'=sV$ bounds the change of $W$ by $2H/K$. Thus each of the three separations changes by less than $1/32$ in these length units, by the Euclidean triangle inequality. Each outer distance stays above $1/2-1/32$. In original units $D$ stays between $D_{\rm start}/2$ and $2D_{\rm start}$, and $\ell$ between $l/2$ and $2l$. To justify continuation, the physical solution being covered has a positive minimum distance on its compact time interval. The increasing Sundman time is consequently well defined throughout. The estimates apply until the desired endpoints by uniqueness.

On a complete piece, in the original normalized units,
$$
 \int \frac{U}{\sqrt\ell}\,dt
 \ \ge\ \int_0^{1/(2K)}\frac{\mu^2}{l s\sqrt{2l}}\ l^{3/2}s\,d\tau
 \ =\ \frac{\mu^2}{2\sqrt2 K}.
$$
This proves that the pieces exhaust the period, with number $n$ bounded by
$$
 \boxed{n\le \mathcal{N}:=1+\frac{3K}{\mu^2}\mathcal{A}
 \le 1+\frac{3K}{\mu^2}\,T\mathcal{D}(A).}
$$
One can equivalently replace the first bound by the smaller of it and any independently certified subdivision count. All terms in this inequality are dimensionless.

# Every forward-complete three-body motion

**PROVED.** Here the number of bodies is three and the masses are arbitrary positive numbers. The nonzero-angular-momentum comparison for $1\le p\le3$ holds for the **upper limit of forward time averages on every forward-complete classical solution of negative energy**, bounded or unbounded. At zero angular momentum, for $1\le p<3/2$ use
$$
 M_p(0)=\frac1\pi\int_0^\pi (1-\cos u)^{1-p}\,du .
$$
Then $\langle \rho^{-p}\rangle\le M_p(0)$ on repeating radial intervals and in the same upper-limit sense. For $0<p<1$ the universal upper bound is one, by the $p=1$ estimate and concavity. Thus there is a finite mass-scaled bound independent of angular momentum for every $0<p<3/2$. There is none for $p\ge3/2$, even among periodic solutions, by taking Lagrange ellipses with $j\downarrow0$. This last assertion varies angular momentum.

**Proof at zero angular momentum.** In the first comparison take $b=0$, $r_-=0$, $r_+=2$. The integral is finite by the quadratic zero at $u=0$. On each compact subinterval of $0<r<2$ the multiplier $h$ and its first derivative are limits as $b\downarrow0$ of the previous ones. Indeed the defining integrands converge with a common integrable majorant, using $1-e\cos u\ge 1-\cos u$ on $[0,\pi/2]$ and $\ge1$ beyond. The inverse angle varies smoothly there and the first differential identity gives derivative convergence. At $2$ use the integral from the upper endpoint, with the same analytic division as before and smooth local dependence on $b$ except for the continuous scalar $M$. Above 2 use the exterior extension. The signs $h_r\le0$ and $h+2rh_r\ge0$ in the interior and the exterior inequality pass to the limit. Thus the integrated inequality with boundary term $h(\rho)\rho\rho'$ holds even for $J=0$. At the lower end $h(r)=O(r^{1-p})$ since the numerator is $O(u^{3-2p})$ and the denominator is $\sin u$. For other angular momenta the uniform estimate follows because the mean of $(1-e\cos u)^{1-p}$ is nondecreasing in $e$ by pairing $u$ and $\pi-u$ and using convexity. For $p\ge3/2$ Fatou's lemma gives divergence in the elliptic limit.

**Proof on all forward-complete negative-energy motions.** Use the units of the period budget temporarily. If $D(t)\to\infty$, then $L(t)\to\infty$ and every positive inverse moment has time average tending to zero. Otherwise there are arbitrarily late bounded diameters. Whenever the pointwise outer velocity estimate fails, the escape proof must therefore choose **backward** time, since a forward escape is impossible. Its strict bootstrap holds all the way to time zero, giving
$$
 D(0)\ge |R(0)|\ge (9/20)(D(t)+|V(t)|t)
$$
for the labels chosen at $t$. Since then $|V(t)|>16/\sqrt{\beta D(t)}$, all such failures have bounded $t$. For example none can occur for $t>(20D(0)/9)^{3/2}/16$, since $\beta\le1$. Thus eventually
$$
 |J|\le18\sqrt D,\qquad
 \sqrt L\,|dL/dt|\le18/\sqrt\mu .
$$
The second estimate follows from $L\,dL/dt=\alpha x\cdot v+\beta R\cdot V$, $\alpha s|v|^2\le2$ and $\mu D\le L$. In the sharp comparison units these imply a positive lower bound for $\rho$ when $j>0$, and a bound on $\sqrt\rho\,|\rho'|$ even when $j=0$.

To take an average through time $t$, fix a radius cutoff $R_c>\max(2,j)$ large enough that $R_c^{-p}$ lies below the proposed bound and that the initial radius is smaller. End the estimate at the last time through $t$ with $\rho\le R_c$. The omitted tail contributes nonpositive excess over the proposed mean. At the retained endpoint every multiplier boundary value used above is bounded independently of $t$. For $j>0$ the retained radial states are in a compact set. For $j=0$ the only concern is small radius, where $|h(\rho)\rho\rho'|=O(\rho^{3/2-p})$. In the cubic proof the two incomplete monotone pieces require control only on $x<0$, where $\dot x=\sqrt\rho\,\rho'$ is bounded and $\rho$ is bounded below. The initial finite interval is harmless by collision freedom. Division by the original elapsed time proves the assertion, including the bounds for $j\ge1$ obtained from the cubic estimate.

**PROVED · All remaining energy signs.** Return to centered units $G=M=1$ with arbitrary energy. If $E\ge0$ and a classical solution is forward complete, $I''=4E+2U_0\ge 4E+2C/\sqrt I>0$. The derivative must eventually be positive, for otherwise $I$ is bounded above and its second derivative stays uniformly positive. Choose $t_1$ with $I'(t_1)>0$. If $E>0$ then $I\ge I(t_1)+2E(t-t_1)^2$ thereafter. If $E=0$, multiply the differential inequality by $2I'$ and integrate to get
$$
 I'(t)^2\ge I'(t_1)^2+8C(\sqrt{I(t)}-\sqrt{I(t_1)}).
$$
Once $I\ge4I(t_1)$ this gives $d(I^{3/4})/dt\ge 3\sqrt C/2$. Thus every positive inverse moment of the physical size $\sqrt I$ has mean tending to zero. All forward-complete solutions are covered for the ranges stated. A solution ending at finite positive time has no such long-time average. These conclusions concern size, and do not classify shape or individual outcomes of the three bodies.
