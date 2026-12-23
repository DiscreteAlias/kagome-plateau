# Why disjoint cuts span

[Overview](README.md) · [Printed Lean statements](records/statements.txt) · [Disk routes](DISK.md) · [Next milestones](NEXT.md)

**Start with [polynomialSpanning](Kagome/Span/Polynomial.lean).** The theorem takes an ordinary Mathlib polynomial, a symmetry proof for graph adjacency, a connectivity proof, homogeneity and the directional degree bounds. The finite sum of products is the output. The last two sections below explain the application and give small tests.

## 1. The statement in §3.2

Fix a finite undirected graph with vertex set $V$, a terminal set $D\subseteq V$ and a degree $n\ge 0$. Work over $\mathbb C$ on

$$
U_D=\left\{z\in\mathbb C^V:\sum_v z_v=0,\quad z_v=0\text{ for }v\notin D\right\}.
$$

Let $P$ be homogeneous of degree $n$. For **every** pair $u,v\in D$ and **every** base point $z\in U_D$, suppose the polynomial in $t$ given by $P(z+t(\mathbf e_v-\mathbf e_u))$ has degree at most the shortest walk length from $u$ to $v$. Lean uses natural degree, which assigns the zero polynomial degree zero.

Then on $U_D$ there is a finite expression

$$
P(z)=\sum_j c_j\prod_{i=1}^n L_{A_{ji}}(z),\qquad L_A(z)=\sum_{v\in A}z_v.
$$

In a fixed summand, each graph edge crosses **at most one** cut. A cut is a Boolean function on *all* vertices, including nonterminals. Different summands may reuse the same edges. Different factors may agree on $U_D$. The empty product is allowed in degree zero.

[Graph.lean](Kagome/Span/Graph.lean) defines `Formula`, `DisjointCuts` and `distance`. Edges are represented by symmetric adjacency. A loop never crosses. Parallel unit edges with identical endpoints repeat the same constraint and do not change the walk metric. The code does not assign identities to parallel edges in the graph theorem. In the disk application, the original edge type remains intact.

**The space is specified without cut generators.** [Basis.lean](Kagome/Span/Basis.lean) defines `allowed` as a submodule of functions on $U_D$. The theorem `allowed_iff` identifies its members exactly with restrictions of homogeneous Mathlib polynomials obeying the displayed bounds for a connected graph. `cutBasis` selects one finite `Module.Basis` for the entire space, with every member a disjoint cut product. Independence holds after restriction. This is an existence proof using classical choice. It does not compute the basis, select the particular lifts in the manuscript or prove the dimension recurrence.

## 2. Descent through the boundary

Write $\partial e=\mathbf e_{\mathrm{dst}(e)}-\mathbf e_{\mathrm{src}(e)}$. For a multilinear form $B$ on edge vectors, [descent_iff](Kagome/Span/Descent.lean) proves

$$
 B(x_1,\ldots,x_k)=C(\partial x_1,\ldots,\partial x_k)
 \quad\text{for some multilinear }C
$$

exactly when $B$ vanishes if any slot is in $\ker\partial$. One direction follows by inserting zero. In the other, multilinearly expand a change of lifts. Every term containing a difference of two lifts vanishes. Choose a linear section of the boundary on its image and extend it to all vertex coordinates. The extension is auxiliary. On actual boundaries the value is fixed.

`ExactFaces` says that the kernel of the boundary is contained in the span of the oriented face vectors. `boundaryFace` proves the reverse inclusion on every oriented patch. Under `ExactFaces`, triangle cancellation therefore gives the required vanishing in each slot. [Bridge.lean](Kagome/Span/Bridge.lean) proves that one edge gives directional degree at most one because a term containing that edge in two slots vanishes. It then adds these bounds along walks and applies the general spanning theorem to the diagonal.

The intermediate result `routeOfCycles` also works on a regular patch with holes **if the given form kills cycles**. The proof does not infer that property from local face equations on an annulus. The positive-period alternative remains separate.

## 3. The spanning argument

The proof in [Spanning.lean](Kagome/Span/Spanning.lean) uses three decreasing quantities in order. First comes degree, then the number of terminals, then the number of subsets on which the restriction is nonzero. This last count avoids a fixed tie-breaking order.

| Step | What to check |
|---|---|
| [Represent polynomials](Kagome/Span/Space.lean) | `Hom` builds homogeneous functions using constants, addition and multiplication by linear forms. `fromMv` and `toMv` prove compatibility with Mathlib in both directions. |
| [Compose directions](Kagome/Span/Lines.lean) | `Cap.join` interpolates in one of two directions. A bound of $b$ in that direction needs $b+1$ samples. On the diagonal each term is a degree-$a$ function times a degree-$b$ weight. |
| [Find a minimal support](Kagome/Span/Spanning.lean) | `minimalSupport` gives $S$ of smallest cardinality with nonzero restriction. On $U_S$, setting any coordinate of $S$ to zero kills the polynomial. |
| [Divide out the marked coordinates](Kagome/Span/Division.lean) | `splitAlong` subtracts the restriction to an explicit projection. `keepVanishing` preserves the other hyperplane zeros. With two marks the coordinates are opposite. The degree condition ensures the second factor still divides. |
| [Spend two degrees](Kagome/Span/Drop.lean) | `spendPair` proves each walk between distinct marks has cost at least two and bounds the quotient by its cost minus two. The proof covers exceptional base points. |
| [Propagate to the new metric](Kagome/Span/Walk.lean) | `prefixBound` and `reducedAdmits` check walks with repeated vertices and returns to a mark, including zero-cost segments. |
| [Lift each product](Kagome/Span/Products.lean) | `liftBuilt` adds back the marked factors. `blockAdmits` proves the converse bound by counting edge crossings along any walk. |
| [Handle merged terminals](Kagome/Span/Reduction.lean) | `merge` transfers one coordinate to another at zero cost, erases the unused terminal and lifts back. The constant and linear cases also live here. |
| [Subtract and repeat](Kagome/Span/Spanning.lean) | `fewerSupports` proves that a correction kills the chosen restriction and cannot revive an earlier zero restriction. The resulting count strictly decreases. |

### Two places where the formal argument matters

**A zero along a line can hide the degree.** On $U_S$ write $P=(\prod_{i\in S}z_i)Q$. At a base point with $P(z)\ne0$, the line polynomial is nonzero and degrees add. Both endpoint factors vary, accounting for two degrees. At an arbitrary $z$ the entire line could vanish. Choose a point $y$ with $P(y)\ne0$. Only finitely many parameters $a$ on $z+a(y-z)$ are roots. Interpolate $Q$ back to $a=0$ from sufficiently many good base points. The weights in this interpolation are constant in the original line parameter $t$. This is `denseCap`.

**A walk can return to the same mark.** The weighted proof keeps the vertex set fixed. Edges initially cost one. Charging a cut subtracts one from each crossing edge. A zero-cost walk represents an identification. Each mark denotes its entire current zero-cost component. Before peeling factors the induction merges any already identified terminals.

During a walk, the proof tracks a bound to the last marked component and the original cost of the unfinished segment. Their sum is at most the new cost so far plus one while outside all marked components. Hitting a different mark pays for two crossings using `spendPair`. Returning to the same mark discards the excursion. The extra one disappears at a marked endpoint. This proves the inequality needed for induction without constructing a quotient graph or asserting a general equality of two metric formulas.

## 4. The disk application

[Grid.lean](Kagome/Span/Grid.lean) builds the entire $m$ by $n$ array of triangulated cells, including all rim edges. Horizontal edges point right, verticals down and diagonals up and left. The square of §4.1 has this combinatorial shape with $m=n=6R$ after translation. Embedding it in a periodic quotient remains a separate theorem.

1. **Exactness.** A linear functional zero on each face vector must be a gradient. Integrate along the bottom row and then each column. The two triangles in a cell give the horizontal increment in the next row and the diagonal increment. A functional separating any cycle from the face span would now be a gradient nonzero on a cycle, a contradiction.
2. **Forward direction.** For $m,n>0$, Lean proves the incidence rules as well as exactness. The old [routing theorem](Kagome/Disk/Routes.lean) receives its expansion from `gridExpansion`. A nonzero evaluation implies an ordered simple path or cycle per occupied edge with no shared face.
3. **Reverse direction.** A visited face has exactly two route edges. [Converse.lean](Kagome/Span/Converse.lean) integrates each route's edge indicator modulo two using the same grid lemma. The resulting Boolean cut crosses exactly the route. Face disjointness gives separated cuts. Their symmetrized product is a nonzero witness on the word.
4. **Coefficient formulation.** [Coefficients.lean](Kagome/Span/Coefficients.lean) extends an array on indexed words multilinearly and proves the three coefficient equations equivalent to the corresponding form conditions. `gridWordSupport` says that some such array is nonzero on a specified word exactly when a routing exists.

Here the three equations are permutation invariance, vanishing on a repeated edge, and vanishing of the sum over three replacements at any one slot by the three sides of a given triangle. This is an existential support result. A particular solution can still vanish on a routable word. The [physical kernel identification](PHYSICS.md) identifies the entire fixed-number kernel with these arrays by a complex-linear equivalence.

## 5. Falsification checks

Read [Tests.lean](Kagome/Span/Tests.lean) for the propositions, including the negative cases.

- On the path $0,1,2,3,4$ with only endpoints marked, four disjoint threshold cuts all give $z_4$. Their product is nonzero and has degree four. `threeTooFew` rules out a bound of three.
- With $0,2,4$ marked instead, both two-step comparisons have zero residual cost. `middleMark` proves every residual function satisfying these bounds is constant on that terminal space.
- On a single cell, a word occupying the two horizontal sides is possible. A word occupying the lower horizontal and the diagonal is impossible.

To inspect the statements locally, run `lake env lean Inspect.lean` after the build. To compare both stored records, run `python3 verify.py --records`. The tests and kernel replay concern the Lean declarations. The correctness of the translation from the manuscript is a separate review question.
