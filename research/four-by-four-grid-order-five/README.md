# A four by four universal grid for order five

Take the five integer sites $(0,0)$, $(0,2)$, $(1,1)$, $(2,1)$ and $(3,1)$. Join every pair except $(1,1)$ and $(3,1)$. The vertex $(2,1)$ lies on that omitted segment. The strict drawing check treats that segment as absent and verifies that every drawn edge meets another only at a shared vertex and contains no further vertex.

Every planar graph of order five has a missing edge. The companion proof reduces a hypothetical complete drawing to four sites ordered around an extreme pivot, where the orientation signs force disjoint edges to cross. Relabel the missing edge to the omitted pair in the five-site configuration. The pinned grid definition includes all five sites as soon as its side is at least four.

## Coordinate bounds for the contour construction

After $s$ insertions the contour width is $4+8s$. For a contour point, the inequalities $0\le x-y$, $x+y\le 4+8s$ and $y\ge 0$ give the bounds on both coordinates. A point that leaves the contour keeps its height and shifts right by at most eight units per later insertion. Summing the shifts keeps it inside the final rectangle. Lean converts the resulting integer coordinates into zero-based grid indices of type `Fin (8*n)` when $s=n-2$. The checked examples use the first inserted point $(6,2)$ and its position $(18,2)$ after later shifts of four and eight units. [Lean bounds](ContourGridBounds.lean) · [Contour construction](https://github.com/lean4human/L4H-20261216-162240-84EB-LinearSideUniversalSquareGrid/issues/2#issuecomment-7936064989)

Lean 4.35.0 verifies `OrderFive.square_grid_universal_order_five` at the admitted Mathlib revision, with only `propext`, `Classical.choice` and `Quot.sound`. From this directory, use the pinned environment on `LEAN_PATH` and place the topic's frozen `Target.lean` in the current directory.

```sh
for module in Target CrossingSoundness NoCollinearTriple RadialOrder OrderedFanObstruction FiveSites NonedgeDrawing OrderFive GridOrderFive ContourGridBounds
do
  LEAN_PATH="$PWD:$LEAN_PATH" lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
done
```

The general linear-grid result is due to de Fraysseix, Pach and Pollack. The current branch verifies order five and reuses the crossing and relabeling arguments from the companion topics. [Original grid theorem](https://doi.org/10.1007/BF02122694) · [Companion order-five proof](https://github.com/lean4human/L4H-20261216-162240-84ED-AvoidingSuperpatternsGiveUniversalPointSets/pull/3)

The original Lean proof and explanation are offered under CC BY 4.0.
