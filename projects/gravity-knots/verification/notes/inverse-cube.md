For three positive masses in the centered Newtonian problem, let $E<0$ and $J\ne0$ be the physical energy and angular momentum. On every forward-complete classical collision-free solution,
\[
\limsup_{T\to\infty}\frac1T\int_0^T I(t)^{-3/2}\,dt\le\frac{(2|E|)^{3/2}}{|J|^3}.
\]
The same bound holds on an interval with repeated $(I,\dot I)$. Equality on such an interval holds exactly for planar homographic Kepler solutions. These are Euler and Lagrange motions for three bodies, subject to their feasible integrals. There is no equality classification for a limiting average.

## Audit of the inverse-cube proof

The Lagrange–Jacobi identity gives $(\rho\rho')'=U-1$ in the archive's units. Remove the radial velocity before applying Cauchy–Schwarz to angular momentum. This gives $\Delta=\rho^2(2U-1-(\rho')^2)-j^2\ge0$ without a minimum binary separation.

The clock $d\sigma=\rho^{-3/2}d\tau$ and $x=\log(\rho/j)$ give $\ddot x=-j\sinh x+\Delta/(2\rho)$. Thus the radial energy $B=\dot x^2/2+j\cosh x$ increases with $x$ on each monotone piece. Reverse a decreasing piece to prove that statement in increasing order. At a radial repeat, $x$ and $\dot x$ match across the join. No jump in the second derivative adds a boundary term.

On a complete piece, the integral of $\sinh x$ is nonnegative by the equation and its two stationary endpoints. If the piece starts at $-d<0$, it ends at $f\ge d$. This follows from the increase of $B$ and the even potential. For $0<u<d$ the reciprocal speed at $+u$ is no larger than at $-u$. The signed density in $|x|$ is nonpositive there and nonnegative on $(d,f)$. Multiplying by the increasing ratio $\sinh(3u/2)/\sinh u$ therefore preserves nonnegativity. Its value at zero is $3/2$, which gives the stated deficit. Zero mean of $\sinh x$ alone does not imply this result.

For a forward-complete history with diameter tending to infinity, the integrand tends to zero. Otherwise the shortest-pair estimate in §3 bounds the late outer velocity. A violation gives escape in one time direction. It cannot give forward escape in this case. The backward bootstrap then bounds the elapsed time of any violation in terms of the initial diameter. The late estimates bound $\sqrt\rho|\rho'|$ and keep $\rho$ away from zero for $j>0$. End the average at the last visit below a fixed radius greater than $j$. The omitted tail has nonpositive excess. The negative integral on any partial monotone piece is uniformly bounded since $\ddot x\ge j|\sinh x|$ for $x<0$ and $\dot x$ is bounded. These are the only incomplete-piece contributions that need an upper error bound.

On radial repeats the deficit vanishes only when $\Delta=0$ everywhere. Equality in the angular inequality gives common dilation plus rotation in the plane normal to $J$. Substituting that form into Newton's equation forces a central configuration. For a homographic Kepler solution of normalized shape constant $c$, the average is $c^{-3}M_3(j/c)=j^{-3}$. The factors of total mass and the gravitational constant cancel when this bound is converted to physical variables.

## A second proof of the inverse-cube step

The scoped referee derived a single boundary primitive that does not need the monotone partition. Set $r=\sqrt I$, $H=\sqrt{2|E|}$, $\ell=|J|/H$, and $\Delta_{\rm phys}=r^2(2K-\dot r^2)-|J|^2$, where $K$ is the centered kinetic energy. Write $x=\log(r/\ell)$, $w=\sqrt{r/\ell}\,\dot r/H$, and $z=2\cosh(x/2)$. Define
\[
F=\frac{wz}{2}+\left(\frac{w^2+z^2}{2}-1\right)\arctan(w/z).
\]
In the clock $ds=H\sqrt\ell\,r^{-3/2}dt$ one has $x_s=w$ and $w_s=-\sinh x+\Delta_{\rm phys}/(2H^2\ell r)$. These identities follow from $(r\dot r)'=U_0-H^2$ in physical time. Differentiation gives
\[
\ell^{-3}-r^{-3}=-\frac{2}{H\ell^2}\frac{dF}{dt}+
\frac{\Delta_{\rm phys} F_w}{H^2(\ell r)^{5/2}},\qquad
F_w=z-\frac{z}{z^2+w^2}+w\arctan(w/z)\ge\frac32.
\]
Here $z\ge2$ and $w\arctan(w/z)\ge0$. The bound is an identity plus a pointwise inequality, not a numerical integration. The derivative term cancels on a radial repeat. The same escape estimates bound $F$ at the last retained radius for forward-complete motion. The proof then gives the sharp bound and deficit directly.
