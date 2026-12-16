## Result and scope

The case-3 finite flight now has a certified first-visit interval and a moving-chord isotopy. Its body-1 chord has knot determinant 5. This proves a nontrivial knot distinct from a trefoil or its mirror, which have determinant 3. It does not identify the exact determinant-five knot. In particular it does not claim the figure-eight.

The strict geometric and dynamical tests give positive incoming flux with this determinant and a finite first return. There is no verified late-return band for this type. No numerical lower bound on the flux of the neighborhood is claimed.

The wrapper keeps the pinned archived Taylor integrator and the previously recorded three geometric threshold changes. It preserves the defect test. It reconstructs the exact incoming data, repeats 7,072 steps, and emits 3,865 enclosed nodes through the first-visit hit bracket in the same run. The independent geometry script checks the node table in that scratch directory before it is removed. The binary separation stays below 1.23 and all mutual separations exceed 0.29. The endpoint still passes the strict finite-return test.

The printed node coordinate radii are below \(4.40\cdot10^{-7}\) for body-1 position, \(3.50\cdot10^{-7}\) for the outer position, and \(2.50\cdot10^{-7}\) for the outer velocity. The wrapper asserts these bounds, and the exact checker converts them to Euclidean norm bounds. This geometry certificate is not inferred from the sampled DOP853 path.

## First visit with two strict hits

At the start the only exterior single is body 3. The outer radius has two transverse crossings of eight in the recorded interval. The inward hit is between nodes 133 and 134, and the outward hit is between nodes 3863 and 3864. The mesh period is \(1/128\). The exact tests keep \(y\cdot V\) negative through the entry window and positive through the exit window. Elsewhere inside the visit the entire interpolated position tube is strictly below radius eight.

For these tests the outer acceleration norm is at most 36 and the outer speed is below 6, by the certified mutual separation and energy. Interpolation on each step stays within \(36/(8\cdot128^2)\) of the chord of the exact node positions. The certified position tube stays below radius 10. Hence \(|(y\cdot V)'|\le36+10\cdot36\). Propagate the sign to the nearest node using half the step and its certified position and velocity errors. Throughout this interval the other two Jacobi radii are bounded by \(|y|/2+3|x|/4<8\), so no other channel can end or start the visit. The exact past-escape test at nine excludes an earlier incoming visit. The binary separation is below two throughout. This identifies the actual first core visit, not just two selected chord endpoints.

## Both chord endpoints move

Center the polygon at the same origin as the trajectory. Let \(A\) be its entrance segment from node 133 to 134 and \(B\) its exit segment from 3863 to 3864. The reference polygon uses nodes 134 through 3863. Slide its two cuts to the actual hit times and then interpolate to the physical trace. In this homotopy each end stays within \(G\) of its endpoint segment, where \(G=800\cdot10^{-9}+\lceil 24\cdot10^9/(8\cdot128^2)\rceil\cdot10^{-9}\). The whole swept chord stays within \(G\) of the convex hull of the four endpoint vertices. The proof uses that four-vertex hull, not the triangle for a fixed initial endpoint. The body acceleration bound 24 and the node error give the global velocity margin through the homotopy.

The verifier checks strict joins by one monotone height on the chord and each nearby arc. For the other segments it checks separation from the whole swept hull with both tubes inflated. It also checks the full arc against itself. There are 3,730 monotone near pairs, one additional separating axis test, join ranges of 59 and 13 segments, and 3,659 strict middle-hull separations. This gives the chord isotopy by smoothing in the local graph directions and extending by ambient isotopy, as in the earlier accepted Round 5 transfer.

The exact projected reference diagram has eight crossings. The integer reduced Fox matrix has absolute determinant 5 by fraction-free elimination. Its entries come from the exact underpass order and the overpass heights. This determinant is invariant under isotopy and mirror reflection. The previously certified trefoil has determinant 3, and an unknot has determinant 1. This yields the stated distinction, not an exact type.

## Positive flux and remaining gap

The two hit conditions, finite interval separation bounds, embedded chord type, and backward escape inequalities persist under small changes in a full incoming section chart. The interval endpoint with strict returning margin persists too. If the trajectory returns earlier than this endpoint it already has a finite first return. If it has not returned, the endpoint's radial inequality forces a finite inward crossing on the complete-flow locus. The Round 5 proof removes incomplete orbits from the incoming flux. Transport from radius nine to the first entry at eight is injective and preserves flux, so the open patch has positive radius-8 incoming probability. This is a second nontrivial determinant class at **finite** return. An energy band for arbitrarily late returns and exact recognition of the determinant-five type remain open.
