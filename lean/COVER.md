# Why a color failure forces a real hole

[Overview](README.md) · [Definitions of the tests](COLOR.md) · [Printed Lean output](records/statements.txt) · [Diagnostics](records/cover.txt) · [Open work](NEXT.md)

The main results are in the namespace `Kagome.Cover`. The source is written against the [bulk guide](https://github.com/DiscreteAlias/kagome-plateau/blob/f704d4e65b9dfcbbed92cc1976deb43da0c0ddc2/paper/kagome-bulk-guide.pdf), especially pages 7–8. Every theorem in the table can be located by searching [the declaration record](records/statements.txt).

| Entry point | Inputs | Conclusion |
|---|---|---|
| [rigidity](Kagome/Cover/Rigidity.lean) | Full coverage of both face orientations throughout a ball | One color passes on the whole ball and forces the assignments of its occupied anchors. |
| [physical_rectangle](Kagome/Cover/Result.lean) | Embedded rectangle, centered sender region with four steps of margin, any plan of genuine routes | Exact load interpretation plus coverage for arbitrary radii. |
| [torus_cover](Kagome/Cover/Result.lean) | Finite quotient by a color-preserving subgroup of $\mathbb Z^2$, $s\ge100R$, measured word | A single plan with real loads and the first field of `ActiveBounds` for every shell. |
| [physical_active](Kagome/Cover/Compare.lean) | Any embedding of the centered guide square and any valid plan | Both `ActiveBounds.cover` and `ActiveBounds.compare`. |
| [word_D and physical_D](Kagome/Cover/Counting.lean) | Compatible torus in the bulk regime, word or normalized vector in sector $k$ | Inequality (D) without additional geometric or quantum bounds. |
| [energy_if_Q](Kagome/Cover/Counting.lean) | Same physical state plus `Qbound` | Positive common rate and sector energy estimate conditional on (Q). |

## 1. Follow the route through a measured spin

The existing [rectangular support equivalence](Kagome/Projection/Rectangle.lean) identifies $I_x=0$ with the existence of disjoint ordered dual paths or cycles on the grid. The list of marked spins is exactly the occupied subset restricted to the embedded chart. Each chain contains its own mark, and two chains cannot use the same face. The proof concerns the measured subset, independently of how the state produced it.

[Plan](Kagome/Cover/Physical.lean) chooses a routing for each successful center $x$ before a shell index is introduced. On an unsuccessful patch the hole set is defined to be empty and the earlier inactive-case estimate applies. [Embed](Kagome/Cover/Embed.lean) transports the crossed spin labels, face incidences, pairing and connectedness of every chain to the physical torus. Only faces in the chart enter these transported rules. No test outside the chart is assumed.

A paid mark has its up anchor in $B_l(x)$, where $l=R+10\tau$ in the guide. A `Ring` crosses exactly the six spin labels touching a center $z$ and has all six incident faces in the chart. [Tracks](Kagome/Cover/Tracks.lean) proves that its mark is the unique occupied spin touching $z$. Any occupied side of any of these faces must be that same mark. Otherwise two distinct routes would meet on a face. This also proves uniqueness of the covering center on a full face.

## 2. Verify the numerical load rule

Every paid mark sends six units. A ring pays one to each of the six surrounding faces. Every other route pays $3/4$ to eight consecutive faces, four on each side of its marked crossing.

Lean checks the short-loop argument directly in the dual lattice.

1. [Directions](Kagome/Cover/Directions.lean) encodes a spin by the displacement of its up anchor from its down anchor, one of $v,u,0$. The lifted displacement of a short closed walk must vanish. For this step it suffices to exclude nonzero periods of length below four.
2. [Hex](Kagome/Cover/Hex.lean) rules out a four-step return and proves a six-step return crosses exactly a star. The finite direction lemma checks the three species in Lean. The geometry is symbolic in the torus.
3. [Closure](Kagome/Cover/Closure.lean) uses two crossed sides per visited face and chain connectivity to exclude any extra tail attached to that star. [Strip](Kagome/Cover/Strip.lean) extends from the actual mark in both directions. [Eight](Kagome/Cover/Eight.lean) proves that absent a ring, the resulting eight labeled faces are distinct.
4. [Margin](Kagome/Cover/Margin.lean) derives the short-period exclusion from the embedded grid and checks the rim explicitly. With rectangle side lengths $m,n$, center offsets $i,j$ and sender radius $l$, the required margins are $l+4\le i,j$, $i+l+4<m$ and $j+l+4<n$. The strict upper inequalities reflect the face anchors. Vertices have an extra row and column.

[Loads](Kagome/Cover/Loads.lean) constructs a flow. [Shortfall](Kagome/Cover/Shortfall.lean) proves that a face receives exactly one of $0,3/4,1$. The hole set is precisely the faces receiving less than one. Every hole costs at least $1/4$. This set is determined by the rings before choosing any shell. It is unchanged by choices of the eight-face segments.

## 3. Propagate the color and count holes

Two full adjacent faces have covering centers of the same color. If either center is an endpoint of the shared edge, it covers both faces. Otherwise both centers have the third color, since each triangle is a rainbow. This is [agree](Kagome/Cover/Packing.lean).

For neighboring up anchors, [hinge](Kagome/Cover/Rigidity.lean) supplies a common intervening down face. On a path of length at most $r$, its anchor is at most one step beyond the preceding point, hence still within $B_r$. Induction along the path proves that all up faces in a full ball have a common covering color. The unique-mark and occupied-side statements in step 1 give both color tests. They also force the particular routing assignment for every occupied spin anchored in the ball.

Thus if $y\in F_t$ there is a hole with anchor in $B_t(y)$. The guide allows $t+10$. No extra margin is needed for this implication with these label conventions. It is essential that **both orientations** be tested for fullness.

Let $H_b(x)$ count hole faces with anchors in $B_b(x)$. For $m+t\le b$ the witness lies in this ball whenever $y\in B_m(x)$. Counting distinct possible anchors and using the upper bound for a triangular ball gives

$$
|F_t\cap B_m(x)|\le |B_t| H_b(x)\le (1+3t(t+1)) H_b(x).
$$

[Count](Kagome/Cover/Count.lean) allows the balls to wrap and does not assume all holes have distinct anchors. At $t=\tau$, $m=R/4$, $b=b_i=R/2+4\tau i$, the coefficient is at most $9\tau^2$. This proves the requested first obligation for every active patch, simultaneously in $i$.

## 4. Compare the two assignments

Write $a_i=b_i+2\tau$ and let the receiving window consist of both orientations over $B_{a_i}(x)$. For each occupied spin define its charge to be the global color load in the window minus its routed load there. [Bill](Kagome/Cover/Bill.lean) checks the sign by interchanging sums.

$$
d(B_{a_i})=\sum_{f\text{ in window}}(1-L_{\rm route}(f))
               -\sum_{e\in w}\mathrm{charge}(e).
$$

Only positive charges can reduce the lower bound. Each is at most six. Its up anchor $y$ is within $a_i+2$ and outside $a_i-4$. The first follows from the global assignment's range. For the second, a paid sender further inside would already have all six routed units in the window.

[Collar](Kagome/Cover/Collar.lean) proves the following alternatives.

- A hole within $\tau$ of $y$ belongs to the shell $(b_i,b_{i+1}]$. The endpoints and the strict inner exclusion are checked explicitly.
- Without such a hole the common passing color forces the route at $y$. The global maximizing color also passes. Equality of the colors would give zero charge, so they are distinct. The failure near an active center gives $y\in F_{3R}$ and thus the required two-color event.

[Cost](Kagome/Cover/Cost.lean) counts at most three marked spins per up anchor. A shell hole can account for at most $9\tau^2$ anchors. This yields $6\cdot3\cdot9\tau^2=162\tau^2$ per shell hole. The two-color contribution costs at most 18 per anchor and fits the guide's $2^{17}Z_x$. [Compare](Kagome/Cover/Compare.lean) proves

$$
d(B_{a_i})\ge H_{x,i}/4-162\tau^2(H_{x,i+1}-H_{x,i})-2^{17}Z_x.
$$

Here $Z_x$ is the switch plus ambiguity count in the outer window. Nesting of the actual cropped hole sets justifies the difference. A new routing at each radius would not justify this argument.

## 5. Recover (D) and apply the physical estimates

[Counting](Kagome/Cover/Counting.lean) feeds both physical estimates to the [earlier local argument](Kagome/Color/Data.lean), the [common-shell summation](Kagome/Counting.lean) and the [sector average](Kagome/Color/State.lean). With $\tau=2^{20}$, $R=2^{100}$ and $s\ge100R$, this proves $6(q-k)\ge 2^{-52}F-2^{21}Z-2^{11}I$ for each word. The identical counts in expectation give, for a single extra flip,

$$
6+2^{-52}\mathbb E F\le 2^{21}\mathbb E Z+2^{11}\mathbb E I.
$$

This inequality has no energy premise. The earlier projection estimate (P) pays for $\mathbb E I$. The separate `Qbound` premise controls $\mathbb E Z$. [The quantum proof](QUANTUM.md) supplies that premise. [The combined result](Kagome/Quantum/Bulk.lean) gives a positive uniform bulk energy rate. Short periods and the thermodynamic limit are separate tasks.

## Reproduce and challenge

After [the full build](README.md), run the three commands below.

```sh
python3 cover_check.py
lake env lean -DwarningAsError=true CoverExamples.lean
python3 cover_mutations.py
```

[The finite check](cover_check.py) enumerates 192 nonbacktracking seven-crossing walks, then constructs actual cut components on 26 small chart examples. Exact quarter-unit arithmetic checks loads, holes and the signed comparison. Both types of positive charge occur. These small radii exercise the local arguments. Lean proves the full scales symbolically. [The standalone example](CoverExamples.lean) constructs a compatible torus of side $102R$ and a normalized state at $k=q+1$. [The negative controls](cover_mutations.py) alter a long-route payment, the comparison sign and the one-flip constant in temporary copies. See [recorded finite output](records/cover.txt).
