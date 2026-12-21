# The 7/9 magnetization plateau on kagome

**Can one extra spin flip cost a positive amount of energy even as the lattice grows without bound?** We propose a proof for the nearest-neighbor spin-1/2 kagome Heisenberg antiferromagnet. The same bound covers any number of extra flips, including bound groups.

[Start here, 10 pages](paper/kagome-bulk-guide.pdf) · [Main paper, 36 pages](paper/kagome-79.pdf) · [Proof guide](docs/guide.md) · [Clarifications](docs/clarifications.md) · [Reproduce the work](docs/testing.md)

**Status** · Research drafts for independent review. The arguments, software and writing used AI assistance. Internal audits and separate AI reviews have informed the project. There is no independent human validation or formal proof certificate. The short guide and the two crystal notes introduce arguments written after the AI reviews of the main paper. Corrections and relevant earlier work are welcome.

## First check for readers

Open [page 9 of the bulk guide](paper/kagome-bulk-guide.pdf#page=9). With one extra flip, the counting deficit is exactly −6 at every size. Can any of the three estimates on that page lose an amount that grows with the lattice?

The guide gives a shorter proposed argument for tori with sufficiently large shortest period and for the bulk plateau. It shares the disk argument with the main paper and uses a weighted triangle estimate and one radius for the whole lattice. The main paper also treats thin and small tori.

[Check the three estimates](docs/bulk.md) · [Guide source](paper/kagome-bulk-guide.tex) · [Run the tests](docs/testing.md)

![One of three colors of kagome hexagons is occupied. Signs alternate around each highlighted hexagon.](docs/crystal.svg)

One highlighted hexagon carries **one** spin flip distributed over six sites. Its amplitudes cancel in each adjacent triangle. Filling one color gives $q=N/9$ flips on $N$ sites. The magnetization is then $1-2q/N=7/9$ of saturation.

## Three questions for reviewers

| Question | Proposed answer | Where to start |
|---|---|---|
| Is there a plateau of positive width? | A common energetic penalty per excess flip. | [Main paper](paper/kagome-79.pdf) · [TeX](paper/kagome-79.tex). Try to break the fixed-exterior count in (11) or the signed sum leading to (22). The large-square case suffices for the bulk claim. |
| Which periodic states reach maximum density at zero energy? | On the infinite plane, precisely the mixtures of the three crystals. Full translation invariance selects the equal mixture. | [Periodic states, 6 pages](paper/crystals.pdf) · [TeX](paper/crystals.tex). Check the disk argument on pp. 2–3 and conditioning on p. 4. The classification uses no plateau bound. |
| Are there any more close-packed states on a finite torus? | A computer-assisted argument gives dimension three in the $k=q$ kernel for every compatible torus with $s\ge5$. Other sectors behave differently. | [Finite tori, 6 pages](paper/tori.pdf) · [TeX](paper/tori.tex). Check the equality case on p. 3, the finite reduction on pp. 4–5 or the independent witnesses on p. 6. |

## The proposed energy bound

Let $J>0$ be the exchange and $E_k(h)$ the minimum energy with $k$ down spins. At the saturation field $3J$, the all-up energy is $E_{\rm pol}(3J)$. The main paper proposes one constant $c_*>0$ such that

$$
E_k(3J)-E_{\rm pol}(3J)\ \ge\ c_* J(k-q)\quad\text{for every }k>q.
$$

The periods in the triangular lattice of hexagon centers must preserve $x-y$ modulo three. Their shortest nonzero graph length $s$ must be at least five. The same constant must work for every allowed shape and size. For $k=q+1$ a fixed error per site would swamp the entire proposed bound. This is why the error estimates in Sections 5–6 matter.

The bound would pin the bulk magnetization for $(3-c_*)J<h<3J$. The constant is far too small to estimate the physical width. At $3J$ there are also zero modes with fewer flips. Statements about the full ground space inside the plateau require an additional argument within the $q$ sector.

## Run the checks

Python 3.10 or newer, standard library only. Run from the repository root. The first command tests the short guide, the second runs eight groups, and the last runs all fifteen. Each checks the release manifest.

```sh
python3 reproduce.py --only bulk --verbose
python3 reproduce.py --quick
python3 reproduce.py
```

The tests verify finite calculations and conditional implications. The analytic inputs still need review.

For a short, independent test, run `python3 checks/extensions/certificate.py`. This checks two explicit zero modes and an obstruction to writing each as a sum of products of vertex-disjoint simple loop states. It reads the vectors directly and needs no rank calculation. [Instructions and limits](docs/testing.md) · [Data](checks/extensions/records)

### Why the shape matters even at 72 spins

Here $q=8$. All entries are exact dimensions from integer calculations. The two shapes agree at close packing.

| Period basis | $s$ | Flips | Full zero-energy space | Disjoint-loop span |
|---|---:|---:|---:|---:|
| $(12,0),(2,2)$ | 4 | 6 | 1,077 | 954 |
| Same | 4 | 7 | **85** | **84** |
| $(24,0),(4,1)$ | 5 | 6 | **253** | **188** |
| Same | 5 | 7 | 24 | 24 |

The first shape matches the hard-hexagon counts in [Schnack et al., Table VI](https://arxiv.org/pdf/1910.10448#page=13) under the conventions in the finite note. It lies outside the shortest-period hypothesis. The second lies inside. Both examples concern fewer than eight flips.

## Context and feedback

[Schulenburg et al.](https://arxiv.org/abs/cond-mat/0108498) described localized magnons and the saturation jump. [Capponi et al.](https://arxiv.org/abs/1307.0975) studied the threefold crystal and estimated a plateau width of order $0.1J$. [Motruk and Mielke](https://arxiv.org/abs/1112.0131) developed related planar line-graph methods. Establishing exactly how much of the equality case follows from prior work is a review question. We make no priority claim.

Please [open an issue](https://github.com/DiscreteAlias/kagome-plateau/issues/new/choose) with a disputed implication, a counterexample, a reproducibility failure or a relevant reference. A check of a single page is useful. Please identify the paper, page or equation and commit so later readers can follow the discussion.
