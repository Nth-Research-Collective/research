## Preserve past escape at the input

Use equal unit masses, energy \(-1\), and the Round 5 Jacobi coordinates. At incoming radius nine fix \(y=(9,0,0)\) and the second component of the outer velocity. The candidate coordinates \((x,v,V_2)\), in units of \(10^{-12}\), are the exact integers

```text
268784020074 302273912440 478541509362 868835318653
703455923754 -901803191204 154806208661
```

Set \(V_3=0\) and solve energy for the negative radial component. The screening code uses a rational upper bound on \(|x|\) and the lower potential bound \(W\ge2/(9+|x|/2)\). Its strict radial kinetic margin above \(3/8\) exceeds \(1/50\). In backward time the outward speed thus stays above \(1/5\), by the radial acceleration bound \(r''\ge-3/(r-1)^2\) and integration from nine. The energy excludes the binary wall \(\rho=2\). The binary torque integral is at most \(2/((9-1)^2/5)=5/32\) since \(|j_b'|\le4/(r-1)^3\) in physical time. The initial binary angular momentum exceeds that loss by a strict rational check. Hence the binary cannot collide on this backward leg. The radial escape and regular continuation estimates select the past history without using forward numerical output.
The replay pins the exact archived source before making a scratch copy. It relaxes the original geometric floors to fit this trajectory, but preserves the defect closure check \(16\Delta^2<r_{\rm min}^3\). The endpoint wrapper reconstructs the rational incoming data and advances 7,072 steps. At elapsed time 55.25 it gives
\[
\begin{aligned}
20.00832102&<r<20.00832731,\\
0.33860658&<\dot r<0.33860687,\\
-0.08974878&<e<-0.08974863.
\end{aligned}
\]
The lower separation enclosure stays above 0.29862 on the entire interval. The upper binary separation stays below 1.20299. The strict assertions in the wrapper cover the wider stated guard boxes. These are endpoint and full-flight distance checks. They do not isolate the first entrance and exit or enclose a moving-chord diagram.

The exact initial data give \(|J|<17/10\) since the radial outer speed cancels in \(J\). The exterior energy bound at \(r\ge8\) gives \(|j_b|<0.6\), so \(|h|=|y\times V|<\sqrt{12}\). On this region the radial comparison from the Round 5 theorem gives \(r''\le-3/r^2+12/r^3+16/r^4\le-1/r^2\). At the certified endpoint \(\dot r^2/2<0.35^2/2\). To escape would require at least \(3/r-6/r^2-16/(3r^3)>0.13\) in radial kinetic energy there. Thus a complete future must turn and cross eight inward. The inequalities persist on an open set of the finite-section input. This gives a finite returning neighborhood off the known flux-null incomplete histories. It does not identify which chord label that neighborhood realizes until the visit times and topology are certified.
