## Quantitative result

Use equal unit masses and energy \(-1\). Write \(x,y,p,u\) for the Round 5 Jacobi coordinates, \(r=|y|\), \(\rho=|x|\), \(j_b=x\times p\), and \(\ell=y\times u\). Keep only outgoing crossings on a classical collision-free finite returning excursion with \(\rho<2\) and \(|\ell|\le K\) throughout it. The finite-return momentum estimate supplies such a fixed \(K\) at its stated section scope. For \(R\ge32+2K^2\), the flux at the outward crossing of \(r=R\) with \(|j_b|\le a\) is at most
\[
168\pi^5 K^2 a^2/R
\]
per channel. This is uniform through binary close approaches and through zero binary momentum. The bound is for unnormalized flux. No change to the incoming measure or restriction on the knot label is required.

## Binary energy thickness

For \(r\ge R\) large enough the radial acceleration of the outer body lies between \(-9/(2r^2)\) and \(-3/(2r^2)\), by the monopole term and the bound on \(\ell\). On the outward leg integrate to its maximum. This gives \(0<\dot r^2\le9/R\) at the crossing. Also \(3|u_\perp|^2/4\le 3K^2/(4R^2)\) and \(0<W\le 2/(R-1)\). For \(R\ge\max(K^2,6)\), the binary energy \(H_b=|p|^2-1/\rho\) therefore lies in
\[
-1-4/R\le H_b\le-1+3/R .
\]
This bound does not depend on the binary state or on the outer orientation. It includes the part of the band where \(p\) is arbitrarily small. A pointwise angular-cap estimate for \(p\) alone would lose uniformity there.

## Exact joint binary density

Let \(B=-H_b>0\), \(z=|j_b|\). At fixed binary direction write the momentum as radial component \(p_r\) and a transverse vector of norm \(z/\rho\). The position and transverse-momentum Jacobians cancel. Integrating the two angles gives \(8\pi^2 z\,dz\,d\rho\,dp_r\). The binary energy delta becomes \(\delta(p_r^2-B_0)\), where \(B_0=-B+1/\rho-z^2/\rho^2\). Integrate both radial signs to get \(B_0^{-1/2}\) where positive. Put \(D_B=1/(2\sqrt B)\). For \(0<z<D_B\), let \(\rho_-,\rho_+\) be the positive roots of \(B\rho^2-\rho+z^2=0\). Then
\[
\int_{\rho_-}^{\rho_+}\frac{d\rho}{\sqrt{-B+1/\rho-z^2/\rho^2}}
=\frac{1}{\sqrt B}\int_{\rho_-}^{\rho_+}
  \frac{\rho\,d\rho}{\sqrt{(\rho_+-\rho)(\rho-\rho_-)}}
=\frac{\pi}{2B^{3/2}} .
\]
Use a cosine substitution and \(\rho_++\rho_-=1/B\). The radial-position integral is empty for \(z>D_B\). Endpoints in \(z\) have zero ordinary coarea mass. Dropping the original restriction \(\rho<2\) can only increase the bound. The exact full-binary density in \(B\) with \(z\le a\) is
\[
2\pi^3 B^{-3/2}\min(a,D_B)^2 .
\]
This also gives the correct zero mass at \(a=0\). On \(B\ge1/2\), the density is at most \(6\pi^3 a^2\). Multiply by the energy-band width \(7/R\), the outer solid angle \(4\pi\), and the transverse \(\ell\)-disc area \(\pi K^2\). In the section flux, the positive radial momentum was eliminated and the remaining \(R^2\) factor cancels in \(u_\perp\mapsto\ell\). This gives the stated constant.

## Consequence at a fixed matching section

Take a fixed matching radius \(A\ge32+2K^2\). For a complete visit above \(A\) with maximum \(M\), integrate \(|\dot j_b|\le32/r^3\) on the outward leg using \(\dot r^2\ge3(1/r-1/M)\). The force bound follows by differencing the tidal accelerations at \(y\pm x/2\), using \(\rho<2\). The integral of \(r^{-3}(1/r-1/M)^{-1/2}\) from \(A\) to \(M\) is
\[
2M^{-3/2}(v+v^3/3)\le2 A^{-3/2},\qquad v=\sqrt{M/A-1}.
\]
Thus the binary angular momentum changes by less than \(40 A^{-3/2}\). The visit time is less than \(2M^{3/2}\) by integrating both radial legs. If its duration exceeds \(t\ge 2A^{3/2}\), it crosses \(R=(t/2)^{2/3}\) outward. If it had \(|j_b|\le a\) at the outward crossing of \(A\), the band estimate at \(R\) applies with \(a+40A^{-3/2}\). Transport from the first incoming section preserves flux and resolves the source history and visit number. Hence for the event that an incoming history has **any such deep visit**, the unnormalized flux is at most
\[
C_K (a+40A^{-3/2})^2 t^{-2/3} .
\]
The constant is independent of \(A,a,t\). This bounds the error from discarding nearly radial binaries in a remote-excursion coefficient calculation. It is not a tail asymptotic for a sum of durations over all visits.

## A separate barrier: the knot tag needs a boundary trace

In the local coefficient chart, let \(q=e_c(z)-e_0\). If the measurable history tag \(g(z,q)\in[0,1]\) has a one-sided averaged trace \(g_*(z)=\lim_{h\downarrow0}h^{-1}\int_0^h g(z,q)dq\) almost everywhere, the uniform clock squeeze gives the local tagged coefficient. Multiply the existing local integrand by \(g_*(z)\). This follows by bounded convergence on the compact base. Without a trace or an equivalent integral argument, local clock estimates do not give that conclusion.

Openness alone does not give the trace. In one energy coordinate take the open union of intervals \((4^{-(2n+1)},4^{-2n})\), \(n\ge0\). Its averaged tag at a shrinking boundary layer alternates between \(4/5\) and \(1/5\) along the respective endpoint sequences. The untagged clock can still have an exact Kepler coefficient. This is a control on the measure inference, not an example of a Newtonian knot tag. For the real history tag the issue is whether the boundary of the past-entry or knot condition has zero **parabolic-layer measure**, not only zero bulk flux. Discarding nearly radial binaries does not settle that issue.
