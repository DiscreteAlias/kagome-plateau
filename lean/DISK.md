# From cut products to disjoint routes

[Overview](README.md) · [Statement in Lean](Kagome/Disk/Routes.lean) · [Printed statements](records/statements.txt) · [Remaining work](NEXT.md)

This is the part of page 3 of the ten-page guide and §§3.1–3.3 of the main paper that follows from a cut expansion. All results in this directory are finite mathematical statements over arbitrary index types. The examples specialize them to particular patches.

## Read the theorem first

`Kagome.Disk.routeFromExpansion` takes a regular oriented triangular patch, a list of occupied edges indexed by a finite set, and a symmetric complex multilinear form. The form must be nonzero on those edges. Its diagonal must have a finite expansion of the following kind.

Write $\partial e=\mathbf e_{\mathrm{dst}(e)}-\mathbf e_{\mathrm{src}(e)}$ and $L_A(z)=\sum_{v\in A}z_v$. With $k$ occupied slots, require

$$
B(x,\ldots,x)=\sum_{t\in J} c_t\prod_{i=1}^k L_{A_{t,i}}(\partial x)
$$

for every edge vector $x$. Within each product, no edge may cross two of its cuts. Across different products the same edges may reappear. Neither independence nor uniqueness of the expansion is required.

**Lean concludes** that each occupied edge has an ordered simple dual route. The route is a cycle or a path ending at two boundary edges. It contains precisely its own occupied edge. No triangular face belongs to two retained routes.

**Where the expansion comes from.** The [spanning proof](SPANNING.md) supplies it for a form satisfying the face equations on any rectangular triangular grid. The more general `routeOfCycles` uses the additional condition that the form vanishes with a cycle in any slot. Local incidence alone does not imply this condition. The [physical theorem](PHYSICS.md) now supplies these equations from the spin Hamiltonian and constructs physical witnesses in the converse direction.

## What to inspect

| Step | Main declarations | Reason for the test |
|---|---|---|
| [Triangle parity](Kagome/Disk/Patch.lean) | `twoSides`, `mate`, `exclusive` | If one side crosses, exactly one other side crosses. Two disjoint cuts would need four distinct sides to visit a single face. |
| [Polarization](Kagome/Disk/Polarization.lean) | `exactImageZero`, `polarize`, `selectPermutation` | From equality on subset sums, group expansion terms by the exact set of indices used. Only permutations use every index. This accounts for $k!$ even if vectors repeat. |
| [Signed evaluations](Kagome/Disk/Matching.lean) | `entry`, `assignFromExpansion` | Each matrix entry is a difference of two membership indicators. The matching is extracted from a nonzero summand, so cancellations between other terms are harmless. |
| [Components](Kagome/Disk/Chain.lean) | `longestThrough`, `chainClosed`, `chainOrder`, `endCriterion` | A longest simple chain through the assigned edge is closed under taking neighbors. Interior nodes admit no additional links. A two-node chain is open. |
| [Routes](Kagome/Disk/Routes.lean) | `rimCriterion`, `routeCut`, `routeFromExpansion` | Translate one-neighbor endpoints to actual boundary edges. The longest-chain argument discards disconnected pieces of the same cut. |
| [Explicit witnesses](Kagome/Disk/Witness.lean) | `witnessNonzero`, `witnessCancels`, `witnessExcludesPair` | Symmetrizing assigned cut forms gives a nonzero coefficient on the word, cancellation in each face slot and zero for pairs on a face. |
| [Degree bound](Kagome/Disk/Degree.lean) | `tooManySlots`, `degreeCap`, `singleProductSuffices` | More occupied slots than edge terms force a repetition. The diagonal expansion in a scalar variable is truncated at the number of terms. A single product can witness the same word, even if it changes other coefficients. |

A node in `Chain` records a crossed spin edge, and a consecutive link records passage through a triangular face. The indexing function is used only on $0,\ldots,n$. Injectivity on this interval prevents repeated spins. The pair and order conditions on `Route` ensure that the two crossed sides of any visited face are adjacent along the route, allowing the closing link. There is no common exterior vertex identifying distinct rim endpoints.

## Concrete checks

Read [Examples.lean](Kagome/Disk/Examples.lean) alongside the definitions.

- `singleOpen` constructs the one-triangle case from a nonzero witness and proves the route is open.
- `twoRoutes` constructs two disjoint routes on two triangles sharing an edge. The occupied edges are on the outer rim.
- `throughMiddle` assigns the shared spin and forces its two neighboring crossings.
- `impossiblePair` rules out every routing for a word with two occupied edges on one triangle.
- `sixSpokes` uses six triangles around a center. The retained route closes and contains all six spokes and no rim edges.

Run `python3 verify.py --fetch` once. To focus on this argument later, run

```sh
lake --wfail build Kagome.Disk.Examples Kagome.Disk.Degree
lake env lean Inspect.lean
```

The full `python3 verify.py` additionally checks the axiom reports. Its inventory includes the nested disk directory. The [projection chapter](PROJECTION.md) and [local counting chapter](COVER.md) apply these results to the physical model. See [the combined result](QUANTUM.md).
