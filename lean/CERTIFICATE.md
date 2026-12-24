# The 32,425-entry XXZ certificate

[Theorem](Kagome/Certificate/Result.lean) · [Coefficient order](Kagome/Certificate/Order.lean) · [Numerical checks](Kagome/Certificate/Checks.lean) · [Physical reduction](VARIATIONAL.md) · [Examples](CertificateExamples.lean)

**One five-flip state suffices for every anisotropy in the stated range.** Its nonzero amplitudes never place two flips on a common bond. The longitudinal pair term therefore vanishes. Lean proves the three integer identities for the same explicit state and uses them to bound both widths.

## Statement and limits

Write $J_{xy}=1$ and $h=1+2\Delta-\mu$. For $\Delta>-1/2$, `Kagome.Local29.xxz_upper` proves

$$
\max\{w_{L}(\Delta),w_{\mathrm{bulk}}(\Delta)\}
 \leq \frac{5D+T+\Delta P}{D}
 = \frac{5\,967\,139\,367}{19\,423\,135\,533}
 < 0.308,\qquad L=3(n+3),\ n\in\mathbb N.
$$

The [width definitions](Kagome/Variational/Width.lean) compare the minimum over the full spin space with the close-packed energy line. The finite width is the supremum of nonnegative offsets giving equality on that torus. The bulk width uses offsets at which the difference **per spin** tends to zero along the entire sequence of square periods $L=9,12,15,\ldots$. At every larger offset the trial beats the line in finite volume. On even sides the difference per spin is at most $(5\,967\,139\,367/19\,423\,135\,533-\mu)/36$. One infinite subsequence suffices to rule out convergence to zero. [Lean examples](CertificateExamples.lean) check both comparisons directly.

`xxz_closed` also gives the rational upper inequality at $\Delta=-1/2$. Equality at $\mu=0$ suffices for the supremum argument. There is no claim here that the plateau has positive width at that endpoint or throughout the XXZ family. The separate [Heisenberg bulk lower bound](PLATEAU.md) uses different size hypotheses. At $\Delta=1$ the present estimate still applies. The [full five-flip vector](HEISENBERG.md) proves the tighter $0.210$ estimate.

## What the kernel checks

| Step | File and declaration | Check |
|---|---|---|
| Coordinates | [Sites](Kagome/Certificate/Sites.lean), `ordering` and `face_order` | The 29 labels and 24 incident triangles have no repetitions and equal the physical sets. |
| Data | [Vector](Kagome/Certificate/Vector.lean), `witness` | A closed tree of integer constructors. The elaborator expands a prefix encoding. No numerical identity is an input to the elaborator. |
| Admissibility | [Neighbours](Kagome/Certificate/Neighbours.lean), `encodes` and [ShapeCheck](Kagome/Certificate/ShapeCheck.lean), `shape` | Each mask bit agrees with an actual bond, then every possible completion is checked against the tree. |
| Indexing | [Coverage](Kagome/Certificate/Coverage.lean) and [Order](Kagome/Certificate/Order.lean) | `numbering` is a bijection from independent five-subsets of `patch29` to `Fin 32425`. `lexicographic` proves the order, `lookup` identifies each entry and `outside_table` gives zero elsewhere. |
| Algebra | [Semantics](Kagome/Certificate/Semantics.lean), `contraction` and [Physical](Kagome/Certificate/Physical.lean) | The sparse recursion equals the original powerset sums. Forced endpoints, particle number and the vanishing exterior are proved. |
| Geometry | [Codes](Kagome/Certificate/Codes.lean), `geometry` | All 72 directed terms of the physical face sum appear in order. Each of the 28 exterior terms vanishes. |
| Computation | [Checks](Kagome/Certificate/Checks.lean) and [Rows0](Kagome/Certificate/Rows0.lean) through [Rows7](Kagome/Certificate/Rows7.lean) | The kernel reduces the norm, 44 swaps and 44 pair terms using `decide +kernel` and exact integers. |
| Assembly | [Batch](Kagome/Certificate/Batch.lean), `Batch.physical` and [Result](Kagome/Certificate/Result.lean), `sums` | Each summand is tied to its gate lists. Another row with the same numerical answer cannot replace it. `certified` discharges the hypothesis of [`xxz_if`](Kagome/Variational/Result.lean). |

The energy proof needs only one witness. The separate coverage proof identifies every index including the zero entries. It is possible to inspect the energy argument without reading the shape calculation.

### How one row works

The order is the six ring sites at each of $(0,0),(1,1),(-1,2),(0,3)$ followed by five bridges, exactly as listed in `positions`. Starting at site zero, traverse the occupied branch first. An occupied site takes the high child. An unoccupied site skips the whole high subtree and adds its leaf count to the index. This orders the increasing five-tuples lexicographically. A leaf with value zero still counts. A missing branch contributes no index.

| Index | Occupied labels | Amplitude |
|---:|---|---:|
| 0 | 0, 2, 4, 6, 8 | 0 |
| 1 | 0, 2, 4, 6, 9 | 1 |
| 999 | 0, 3, 6, 8, 13 | −1 |
| 1,961 | 0, 4, 6, 8, 13 | 3 |
| 32,424 | 24, 25, 26, 27, 28 | −265 |

For the bond $(3,4)$, the spectators $\{0,6,8,13\}$ contribute $(-1)\cdot3=-3$ once. The `left` gate puts site 3 only in the first word, `right` puts site 4 only in the second, and `free` sums equal choices on both sides. This is the four-spectator formula in [Integer](Kagome/Variational/Integer.lean). With `both` at each endpoint, each word would have to occupy both sites. The [computed hopping row](Kagome/Certificate/Checks.lean) is $-4\,042\,608\,662$ and the [pair row](Kagome/Certificate/Rows0.lean) is zero.

### Exact arithmetic

| Quantity | Value |
|---|---:|
| Allowed words | 32,425 |
| Zero entries in the distributed stream | 704 |
| Norm $D$ | 19,423,135,533 |
| Hopping sum $T$ | −91,148,538,298 |
| Pair sum $P$ | 0 |
| $5D+T$ | 5,967,139,367 |
| $308D-1000(5D+T)$ | 15,186,377,164 |

## Reproduction

From `lean/` on Linux with the pinned toolchain, run the following. For a populated cache omit `--fetch`. Use `--jobs 1` to limit concurrent axiom-report processes. The large reductions and subsequent kernel replay may stay quiet for several minutes.

```sh
sha256sum -c --quiet SHA256SUMS
python3 certificate_check.py
python3 verify.py --fetch --records --jobs 2
lake env lean -DwarningAsError=true CertificateExamples.lean
python3 certificate_mutations.py
```

The first Python command compares the source masks and values with the original signed little-endian 16-bit stream, then recomputes every bond by flipping two bits of five-site words. `verify.py --records` also runs `python3 certificate_check.py --compiled`. [DumpWitness](DumpWitness.lean) reads the compiled constructor expression directly, and [the comparison program](certificate_check.py) checks every mask and signed value in order against [the compressed vector](width29/nonadjacent.i16.gz). This file-provenance check is external. The kernel theorem uses the closed integer tree and requires no Python, decompressor, digest, native decision procedure or oracle as a mathematical premise.

[The five sensitivity tests](certificate_mutations.py) work in temporary copies. They remove a zero leaf, change its amplitude, reverse the order comparison, substitute a different zero pair row and demand a bound below 0.307. Each unmodified source must compile before the changed proof is tested. See the [comparison output](records/certificate.txt), [mutation output](records/certificate-mutations.txt), [axioms](records/axioms.txt) and [statements](records/statements.txt).
