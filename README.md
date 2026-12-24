# The 7/9 magnetization plateau on kagome

**How much energy does it cost to add one spin flip to a close-packed magnon crystal?** For the nearest-neighbor spin-1/2 kagome Heisenberg antiferromagnet, a Lean proof gives a positive lower bound independent of the system size in the bulk regime. It applies even when many extra flips bind together.

[Read the 10-page guide](paper/kagome-bulk-guide.pdf) · [Follow the Lean proof](lean/PLATEAU.md) · [Check the physical theorem](lean/Kagome/Plateau/Pauli.lean) · [Reproduce the results](docs/testing.md)

## What Lean proves

[`Kagome.Plateau.seven_ninths`](lean/Kagome/Plateau/Result.lean) gives one $c>0$ such that for every $J>0$ and every field $(3-c)J<h<3J$ the magnetization is $7/9$ of saturation in the following sense.

| System | Conclusion |
|---|---|
| Periodic tori preserving the three-coloring with shortest center-lattice period $s\ge 100\cdot 2^{100}$ | Every ground state has exactly $N/9$ down spins. Three explicit, linearly independent crystals attain the minimum. |
| Open rectangles of primitive cells as both sides grow | Every choice of ground states has limiting magnetization $7/9$ of saturation and energy per spin $J/6-7h/18$. The sides need no divisibility or aspect-ratio restriction. |

**Scope of the formal proof.** The certified width is very conservative. The stronger finite-size claim down to $s=5$, exact three-dimensionality, the gap at fixed magnetization and classification of infinite-volume states remain separate manuscript claims. The Lean proof follows the bulk route and uses a direct boundary comparison for open rectangles.

**Review status.** Development used AI assistance. Independent expert review is welcome, especially of the correspondence between the physical model and the Lean definitions. [Review checklist](lean/NEXT.md) · [Main manuscript, 36 pages](paper/kagome-79.pdf) · [Reading guide](docs/guide.md) · [Clarifications](docs/clarifications.md)

## The 29-site upper bound

[Physical reduction](lean/VARIATIONAL.md) · [Heisenberg certificate](lean/HEISENBERG.md) · [XXZ certificate](lean/CERTIFICATE.md) · [Theorems](lean/Kagome/Heisenberg/Result.lean) · [Original note and vectors](https://github.com/DiscreteAlias/kagome-plateau/releases/tag/width-29-v1)

**Lean proves the Heisenberg width is at most $5080458695/24209798462 < 0.210$** in units of the exchange. This applies to each square torus of period $9,12,15,\ldots$ and to bulk energy-density agreement along that sequence. The proof checks the indexing and all three sums for the 118,755-entry vector. The two upper bounds have no outstanding numerical assumptions.

For XXZ with transverse exchange one, the same vector gives a bound below $0.210$ throughout $-1/2\le\Delta\le1$. The 32,425-entry nonadjacent vector gives a bound below $0.308$ for all $\Delta\ge-1/2$. These are upper bounds. The bulk lower bound above uses neither vector.

## Verify the formal proof

From the repository root on Linux with [Elan](https://lean-lang.org/install/manual/), Git, curl and Python 3.10 or newer, run

```sh
cd lean
sha256sum -c SHA256SUMS
python3 verify.py --fetch --records --jobs 4
```

The [verifier](lean/verify.py) builds the pinned Lean 4.24.0 project, replays 4,690 declarations across 220 modules in a fresh kernel environment, audits dependencies and compares the recorded results. Use `--jobs 1` for lower memory use. [Setup and tests](lean/README.md) · [Printed statements](lean/records/statements.txt) · [Axiom report](lean/records/axioms.txt)

## The single extra flip

Open [page 9 of the bulk guide](paper/kagome-bulk-guide.pdf#page=9). The signed deficit for one extra flip is exactly $-6$ at every size. Even a tiny fixed error per site would eventually overwhelm it. Follow [the three estimates](docs/bulk.md) to [the size-independent bound](lean/Kagome/Quantum/Bulk.lean), then inspect [the comparison across all sectors](lean/Kagome/Plateau/Pinning.lean).

![One of three colors of kagome hexagons is occupied. Signs alternate around each highlighted hexagon.](docs/crystal.svg)

One highlighted hexagon carries **one** spin flip distributed over six sites. Its amplitudes cancel in each adjacent triangle. Filling one color gives $q=N/9$ flips on $N$ sites. The magnetization is then $1-2q/N=7/9$ of saturation.

## Three questions for reviewers

| Question | Proposed answer | Where to start |
|---|---|---|
| Is there a plateau of positive width? | Lean proves the bulk result. The manuscript also proposes an extension to shorter tori. | [Physical theorem](lean/Kagome/Plateau/Pauli.lean) · [Main paper](paper/kagome-79.pdf) · [TeX](paper/kagome-79.tex). Check the thin and small regimes separately. |
| Which periodic states reach maximum density at zero energy? | On the infinite plane, precisely the mixtures of the three crystals. Full translation invariance selects the equal mixture. | [Periodic states, 6 pages](paper/crystals.pdf) · [TeX](paper/crystals.tex). Check the disk argument on pp. 2–3 and conditioning on p. 4. The classification uses no plateau bound. |
| Are there any more close-packed states on a finite torus? | A computer-assisted argument gives dimension three in the $k=q$ kernel for every compatible torus with $s\ge5$. Other sectors behave differently. | [Finite tori, 6 pages](paper/tori.pdf) · [TeX](paper/tori.tex). Check the equality case on p. 3, the finite reduction on pp. 4–5 or the independent witnesses on p. 6. |

## The proposed extension to shorter tori

Let $J>0$ be the exchange and $E_k(h)$ the minimum energy with $k$ down spins. At the saturation field $3J$, the all-up energy is $E_{\rm pol}(3J)$. The main paper proposes one constant $c_*>0$ such that

$$
E_k(3J)-E_{\rm pol}(3J)\ \ge\ c_* J(k-q)\quad\text{for every }k>q.
$$

The periods in the triangular lattice of hexagon centers must preserve $x-y$ modulo three. Their shortest nonzero graph length $s$ must be at least five. The same constant must work for every allowed shape and size. For $k=q+1$ a fixed error per site would swamp the entire proposed bound. This is why the error estimates in Sections 5–6 matter.

The bound down to $s=5$ would extend the periodic result to smaller and thinner systems. The [formal bulk argument](lean/PLATEAU.md) already gives the plateau in the two-dimensional limit. At $3J$ there are also zero modes with fewer flips. Statements about the full ground space inside the plateau require an additional argument within the $q$ sector.

## Run the manuscript calculations

Python 3.10 or newer, standard library only. Run from the repository root. The first command tests the short guide, the second runs eight groups, and the last runs all fifteen. Each checks the release manifest.

```sh
python3 reproduce.py --only bulk --verbose
python3 reproduce.py --quick
python3 reproduce.py
```

This Python suite checks finite calculations and conditional implications. The [Lean verifier](lean/README.md) checks the general bulk argument separately.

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

Please [open an issue](https://github.com/DiscreteAlias/kagome-plateau/issues/new/choose) with a disputed implication, a counterexample, a reproducibility failure or a relevant reference. A check of a single page is useful. Please identify the paper and page or the Lean declaration, along with the commit so later readers can follow the discussion.
