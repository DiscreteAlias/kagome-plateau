# How to check the kagome bulk argument

[Overview](../README.md) · [Short guide](../paper/kagome-bulk-guide.pdf) · [Main manuscript](../paper/kagome-79.pdf) · [Testing guide](testing.md)

The ten-page guide gives a route to the bulk plateau. It shares the disk spanning argument and triangle Hamiltonian with the 36-page paper. The [Lean proof](../lean/PLATEAU.md) covers the large-period regime and open-box limit. The claims for small tori, thin tori and the gap at fixed magnetization remain outside that formal theorem.

## Start with the one-flip test

Open [page 9 of the guide](../paper/kagome-bulk-guide.pdf#page=9). Set the number of flips to one more than the number of occupied hexagons at close packing. The left side of the counting inequality becomes −6 for every system size. Now inspect the three estimates needed to keep that number from being lost.

| Input | Pages of guide | Longer manuscript | What could invalidate the calculation |
|---|---|---|---|
| P, local impossibility | 2 | (6), §2.2 | Patch size or positive eigenvalue depends on the torus. A forbidden basis word has overlap with the kernel. |
| Q, probability of ambiguous colors | 4–6 | (11), §§5.1–5.3 | Two groups use the same exterior. Changing a triangle can remove a necessary distant failure. The energy can be charged too often. |
| D, deterministic counting | 3, 7–8 | (21), §§3–4 and 6.1–6.3 | A specified word has no routing. Hidden boundary senders change the count. Hole counts use different routes at different radii. |
| Conclusion, including a single extra flip | 9 | (22)–(23), §6.4 | A leftover error depends on volume or has the wrong sign. |

The shared disk spanning argument on page 3 deserves a separate expert reading. Agreement between the two routes does not independently check their common assumptions. The guide uses its own scales, so neither paper's constants should be substituted into the other.

## Run the checks

Use Python 3.10 or newer with the standard library. From the repository root run

```sh
python3 checks/bulk/verify.py --algebra
python3 reproduce.py --only bulk --verbose
```

The first command checks the conditional implications and the triangle inequality. The second also runs the small-block tests, radial profiles, scale arithmetic and signed-sum examples. The repository runner checks the release manifest and compares the calculation with [the recorded output](../records/bulk.txt). The [standalone verifier](../checks/bulk/verify.py) checks the five guide files against that same manifest. To experiment with intentional edits, use `python3 reproduce.py --only bulk --working-copy --verbose`.

## An algebraic check for arbitrarily large systems

Write the six unknowns in the order `(D, f, z, i, E, X)`, where D is the signed total 6(q−k), i is the expected number of inadmissible patches, E is total energy in units of J and X is the energy multiplied by the patch factor. The first three hypotheses have nonnegative slacks

- D − a f + b z + c i
- ε f − (1−ε) z + C E
- X − i

Also f, z and E are nonnegative and X ≥ λ E. The output slack D − r f + B X has the following exact decomposition.

| Input slack | Multiplier |
|---|---:|
| Counting | 1 |
| Quantum | 2b |
| Patch | c |
| f | a − 2bε − r |
| z | b(1 − 2ε) |
| X − λ E | B − c |
| E | (B − c)λ − 2bC |

The program verifies every multiplier is nonnegative and checks equality in each of the six coordinates using integers and fractions. Anyone can independently expand this table on paper. This implication applies to all real inputs satisfying the hypotheses, including arbitrarily small energies. It establishes no geometric or probabilistic premise by itself. Constants are transcribed from the two texts. Checking the transcription is a separate task.

- The guide uses λ=1, r=2⁻⁵³ and B=2⁴¹.
- The original (22) uses λ=2⁴⁷, r=α/32 and B=2¹³. The code checks its disk and annulus values of α separately. For this version the positive factor multiplying E is L/g in the manuscript.

## What the other checks mean

- **Local amplitudes.** Coefficient comparison proves the complex triangle inequality by a sum of squares. The vector (1,−1,0) exhibits how conditioning on the charged triangle can destroy cancellation.
- **Exterior weights.** Enumerating eight up triangles checks every occupation pattern with at least two occupied triangles and all allowed assignments after reserving one. The code constructs the weighted diagonal from the exterior and compares with an enumeration from the inside. It checks bookkeeping on finite blocks without testing spatial realizability.
- **Scales.** The sixteen-scale experiment covers all subsets of sixteen possible radial distances. It does not exhaust physical tori. The general bound uses separation of earlier witnesses on page 6. Integer arithmetic checks the constants and endpoint inequalities.
- **Signed sums.** A five-site ring reverses the sign if radii are chosen separately and the overlap correction is dropped. This control addresses a false shortcut. The 36-page paper explicitly makes a correction. The guide uses one radius after summing.
- **Volume error.** A weakened scalar hypothesis admits D=−6 and E=0. The example is a countermodel to that weakened implication. It is not a quantum state.

## How to use this in an independent review

Give a first reader page 9 and definitions only. Ask them to derive one of the three inputs before they see the corresponding argument. Give a second reader the full note and request the earliest implication they cannot justify. Ask each to record which hypotheses they used and whether they proved the step, found a gap or checked examples only. Neither a test pass nor an absence of objections is a proof of an unchecked step.

## Locate the formal arguments

| Step | Lean entry points |
|---|---|
| P | [Physical projection and square estimate](../lean/Kagome/Projection/Bulk.lean) and [local support](../lean/PHYSICS.md) |
| Q | [Physical ambiguity](../lean/Kagome/Quantum/Ambiguity.lean) and [exterior row accounting](../lean/QUANTUM.md) |
| D | [Routing and holes](../lean/COVER.md) and [signed counting](../lean/Kagome/Cover/Counting.lean) |
| Uniform cost | [Energy estimate and one extra flip](../lean/Kagome/Quantum/Bulk.lean) |
| Bulk plateau | [Periodic theorem](../lean/Kagome/Plateau/Result.lean), [Pauli formulation](../lean/Kagome/Plateau/Pauli.lean) and [open rectangles](../lean/Kagome/Plateau/Limit.lean) |

[The review checklist](../lean/NEXT.md) focuses on the model, the observable and the boundary conditions. Some intermediate arguments differ from the guide, especially the use of padded rectangles to compare open and periodic systems.

## Rebuild the guide

The [editable source](../paper/kagome-bulk-guide.tex) includes every drawing. Run `python3 paper/rebuild.py kagome-bulk-guide` to generate a separate local PDF. See [the build instructions](testing.md#build-and-modification-policy) for TeX dependencies and version differences.
