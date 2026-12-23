# Reproducing and challenging the calculations

[Overview](../README.md) · [Proof guide](guide.md) · [Manuscript](../paper/kagome-79.pdf)

## Check the bulk theorem in Lean

Use the [pinned project and instructions](../lean/README.md). From the repository root, run

```sh
(cd lean && sha256sum -c SHA256SUMS && python3 verify.py --fetch --records --jobs 4)
```

The first run needs network access, Elan and several GB of disk space. Use one worker if memory is tight. After a successful build, run `(cd lean && python3 quantum_mutations.py && python3 plateau_mutations.py)` to challenge eight specific proof steps in temporary copies. The [scope statement](../lean/PLATEAU.md) explains how the formal result relates to the papers.

## Reproduce the manuscript calculations

The default runner uses Python 3.10+ with the standard library, checks every listed digest, executes each group in its own process and compares the actual output with the corresponding UTF-8 record. It compares the three historical finite tables and the two new period ledgers to their distributed copies. The two witness files are inputs checked by direct substitution. It needs a writable temporary directory. The full 63-spin neutral check stores several large sets, so allow a few hundred MB of memory. Runtime depends on the computer. The full suite takes roughly one to several minutes on a typical workstation.

## Check the short guide

Run `python3 reproduce.py --only bulk --verbose` from the root. This verifies the repository manifest and compares the output with [the bulk record](../records/bulk.txt). For just the scalar implications and the local triangle inequality, use `python3 checks/bulk/verify.py --algebra`. The [review instructions](bulk.md) map those hypotheses to the corresponding formal arguments.

## Choose a group

Replace NAME in `python3 reproduce.py --only NAME --verbose` with a name below. Each group has a matching output file under [records](../records). The first eight groups are included in `--quick`.

| Name | Code | What it checks |
|---|---|---|
| physics | [physics.py](../checks/physics/physics.py) | All columns of the local operator, the three 72-spin crystals, a changed sign and the two-flip trial matrix. |
| assembly | [assembly.py](../checks/assembly.py) | Selected constants and references in the TeX, exact final absorption, the outside-weight constant and a volume-error control. |
| filter | [filter.py](../checks/energy/filter.py) | Rank-one inverse estimate through 128 occupied triangles and a counterexample to placing the conditioning event on the same spins. |
| energy | [check.py](../checks/energy/check.py) | Hermitian amplitude inequality, exterior restrictions on seven triangles, 65,536 radial patterns, scalar inequalities at both patch sizes, and single excess words through 442,368 spins. |
| small | [small.py](../checks/finite/small.py) | All compatible tori with 7 through 24 close-packed flips. Uses all primitive lines through length 3q without reading the published lists or the older code. |
| certificate | [certificate.py](../checks/extensions/certificate.py) | Two integer vectors, all their zero-mode equations and a coordinate with no disjoint-loop cover for each. |
| crystals | [crystals.py](../checks/extensions/crystals.py) | Short cycles, one finite covering example, the boundary count, the one-type probability bound and correlations. |
| bulk | [verify.py](../checks/bulk/verify.py) | Conditional implications for both proofs, triangle amplitudes, exterior weights, scales and a counterexample to summing separately selected radii without correction. |
| shapes | [shapes.py](../checks/extensions/shapes.py) | Independent-set counts on the triangular lattice that identify the 63- and 72-spin geometries. |
| torus | [torus.py](../checks/extensions/torus.py) | The excess ledger, two constructions of the 211-row neutral ledger and modular upper bounds covering the 12 small lattice labels. |
| exact | [exact.py](../checks/extensions/exact.py) | Signed integer elimination of the full kernel equations in chord coordinates, including two bases on the 72-spin comparison shape. |
| loops | [loops.py](../checks/extensions/loops.py) | Disjoint simple cycles, products, and exact ranks of the product spans. |
| finite | [verify.py](../checks/finite/verify.py) | The printed 14 rows, exact endpoint and slope checks, independent lattice descriptions through q = 127, rooted mark placements, a direct algebra test and comparison with the earlier verifier. |
| geometry | [verify.py](../checks/geometry/verify.py) | Cut ranks and metrics, triangle kernel support vs. routes, walk thresholds, local color tests, annular loss and small quotient calculations. |
| neutral | [verify_neutral.py](../checks/neutral/verify_neutral.py) | Shared matchings and graph detours on 18 lattices and all 5,878,656 color views of physical equations on one 63-spin example. |

The spectral determinant lower bound uses only integrality, positivity and dimension. No test attempts to construct the enormous matrices occurring at the analytic patch scales. A large spin count in the energy examples refers to a basis word. It is not an exact diagonalization at that size.

## Keep regenerated tables

From the package root, with new destination names, run

```sh
python3 -B checks/finite/small.py --csv short-cases.csv
python3 -B checks/finite/verify.py --full --output fresh-tables
diff -u checks/finite/records/ledger.csv fresh-tables/ledger.csv
diff -u checks/finite/records/placements.csv fresh-tables/placements.csv
diff -u checks/finite/records/trace.csv fresh-tables/trace.csv
```

An empty diff means that the two files match. The handwritten proof is checked directly by [hand.py](../checks/finite/hand.py), which reads all six columns of the table in §A.7 from the TeX. The archive does not use the expected text to compute the mathematics. The original reference CSV is used only after reconstructing the candidate data. Some scripts also check explicit known counts internally.

### Reading the finite tables

Every lattice label uses bases (a,0) and (c,b), with ab = 3q. Distinct primitive lines count separately even when their lengths and axial flags match. The [small record](../records/small.txt) belongs to the consolidated reduction. It lists four labels reaching a diameter check. Three are related by lattice symmetries.

The longer enumeration is a cross-check of the earlier method. Its 70 pre-final rows and seven strict cases are different intermediate populations. Its reference to Appendix B.3 in earlier releases concerns the old manuscript.

- [ledger.csv](../checks/finite/records/ledger.csv) gives lattice labels, cyclic quotient parameters, deficits and the first rejection rule for each of the 70. Equality of the budget and deficit is allowed.
- [placements.csv](../checks/finite/records/placements.csv) counts placements with a mark at the origin. These are rooted placements, and may include translates. They are not quantum state counts.
- [trace.csv](../checks/finite/records/trace.csv) is a regenerated table in the original ordering convention. [reference](../checks/finite/reference) holds the archived inputs.
- [direct.py](../checks/finite/direct.py) eliminates monomials using triangle and square relations for 63, 72 and 81 spins. A product that survives an intermediate step may still vanish later. Intermediate totals need not be kernel dimensions.

## Check the companion notes

For a small test read [page 6 of the finite note](../paper/tori.pdf#page=6) and run `python3 checks/extensions/certificate.py`. On each geometry the selected chord word has amplitude −1 and no disjoint-loop cover. A discrepancy here can be investigated independently of the reported kernel dimension. To recompute the two dimensions for comparison use `--only exact --verbose` and `--only loops --verbose` with `python3 reproduce.py`.

To regenerate the inputs and ledgers from the root, use a fresh directory. Witness generation solves the linear systems again and is optional.

```sh
mkdir fresh-extension
python3 -B checks/extensions/walks.py fresh-extension
python3 -B checks/extensions/charts.py fresh-extension/neutral.csv
python3 -B checks/extensions/witness.py fresh-extension
diff -ru checks/extensions/records fresh-extension
```

The ledgers test different statements. The excess file covers $k=q+1$ for $7\le q\le24$. The neutral file covers $k=q$ for $10\le q\le45$. It has 211 rows, of which 141 are removed by the tiling condition and 70 by a fixed pair. [chords.py](../checks/extensions/chords.py) covers $q=7,8,9$. The infinite tail needs the analytic proof in the note.

For the periodic-state argument try `python3 reproduce.py --only crystals --verbose`. The occupation calculation assumes the one-flip projection on disjoint up triangles. Check the use of conditioning and the passage to all local density matrices on [page 4](../paper/crystals.pdf#page=4) separately.

## Build and modification policy

`python3 paper/rebuild.py` uses a standard TeX Live installation with pdfLaTeX, Latin Modern, TikZ, AMS packages, mathtools, booktabs, enumitem, fancyhdr, microtype and hyperref. It compiles three passes in a private temporary directory with shell escape disabled, writes the local rebuild to `paper/build/kagome-79.pdf` only after success and compares its digest with the distributed PDF. Fonts, engine and package versions can affect the digest. Use `python3 paper/rebuild.py kagome-bulk-guide` for the short guide. Use `python3 paper/rebuild.py crystals` and `python3 paper/rebuild.py tori` for the two notes. Each writes a separate PDF in the same build directory. All drawings are in the sources. The optional rebuild is independent of all computational tests.

For experiments edit a separate copy, then run `python3 reproduce.py --working-copy --verbose`. This skips the release manifest and retains the numerical comparisons. A changed TeX equation can require a corresponding update to a check that reads the source. Inspect discrepancies before changing a recorded answer. The manifest detects accidental file changes. It is not an author signature or a mathematical certificate.

### Preparing a subsequent revision

With the intended tracked changes reviewed and staged in Git, first run the working-copy tests. Once the changes to sources, data and documentation are intentional, the release maintainer can rebuild the manifest on Linux. It records the working-tree bytes of every tracked file except itself. When files inside `lean/` change, update the nested manifest first and stage it before updating the root manifest. Check for unstaged edits first.

```sh
git diff --exit-code
(cd lean && git ls-files -z -- . ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS)
git add lean/SHA256SUMS
git ls-files -z -- . ':!SHA256SUMS' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
python3 reproduce.py
git add SHA256SUMS
```

Review the final staged diff. Each manifest update should have a corresponding change to tracked files. The distributed test runner itself never rewrites the manifest or expected records.
