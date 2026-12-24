# The bulk kagome 7/9 plateau in Lean

**For the spin-1/2 nearest-neighbor kagome Heisenberg antiferromagnet, Lean proves a nonempty field interval on which the bulk magnetization is exactly 7/9 of saturation.** This project uses Lean 4.24.0 and pinned Mathlib. It was developed with AI assistance. Review of the formulation and physical interpretation is welcome.

[Read the argument](PLATEAU.md) · [Main theorem](Kagome/Plateau/Result.lean) · [Pauli operators](Kagome/Plateau/Pauli.lean) · [Printed declarations](records/statements.txt) · [Axioms](records/axioms.txt) · [Test summary](records/verification.txt) · [Scope and further work](NEXT.md)

## New variational results

[Physical reduction](VARIATIONAL.md) · [Heisenberg certificate](HEISENBERG.md) · [XXZ certificate](CERTIFICATE.md) · [Endpoint theorems](Kagome/Heisenberg/Result.lean) · [Full coefficient indexing](Kagome/Heisenberg/Index.lean)

The 29-site work is separate from the bulk lower bound. For square periods $L=9,12,15,\ldots$, `Kagome.Isotropic.heisenberg_upper` proves the finite and bulk widths at $\Delta=1$ are at most $5080458695/24209798462<0.210$. The bulk width uses agreement of the energy density with the close-packed line along that sequence. Both integer certificates are proved in Lean. Their combination gives an upper bound below $0.210$ throughout $-1/2\le\Delta\le1$ and below $0.308$ for every $\Delta\ge-1/2$.

## What is proved?

`Kagome.Plateau.seven_ninths` produces one $c>0$ such that for every $J>0$ and every field

$$
(3-c)J<h<3J
$$

both conclusions below hold. It takes no energy estimate or ground-state existence assumption as input.

| System | Conclusion |
|---|---|
| Periodic, color compatible, shortest center-lattice period $s\ge100\cdot2^{100}$ | A ground state exists. Every normalized minimizer lies entirely in sector $k=N/9$, has total $S^z=7N/18$ and is an eigenvector with energy $N(J/6-7h/18)$. Three explicit periodic magnon crystals are linearly independent ground states. |
| Open $x$ by $y$ rectangles of primitive cells, both sides tending to infinity | At each interior field, energy per spin tends to $J/6-7h/18$ and magnetization divided by saturation tends to $7/9$. The estimate holds for every choice of finite-volume ground states. There is no divisibility or aspect-ratio restriction on $x,y$. |

The periodic result is exact above the stated threshold. A long torus with a short winding period can fall outside this domain even at very large $N$. Open boxes are induced subsystems in padded hosts, with the inactive spins completely decoupled. The proof gives a limit for these boxes, without requiring exact pinning on any finite open box. The certified width is extremely conservative.

The result leaves the dimension of the full periodic ground space, the gap inside the $N/9$ sector, and the all-sizes extension to short tori open in Lean.

## Run the verification

Use Linux with Git, curl, [Elan](https://lean-lang.org/install/manual/) and Python 3.10 or later. Start in the directory containing `lean-toolchain`. Allow several GB for the toolchain, dependencies and Mathlib cache. The first build, fresh kernel replay and transitive axiom audit can each take several minutes. The integer reductions can stay quiet for long stretches.

```sh
sha256sum -c SHA256SUMS
python3 verify.py --fetch --records
```

The cache option is for initial setup. To reproduce the faster parallel audit on a machine with enough memory, run

```sh
python3 verify.py --records --jobs 4
```

The default axiom check uses one process and gives Lean the complete [Audit.lean](Audit.lean). The parallel option partitions exactly those requests into fresh Lean processes and preserves the output order. The build itself uses Lake's normal scheduling. Both modes require the same recorded answers. The verifier performs these checks.

1. Check the pinned Lean and Mathlib versions and build `Kagome` with warnings fatal.
2. [Replay](Replay.lean) reads the compiled project declarations and checks them in a fresh environment containing only external imports. It rejects project axioms, incomplete proofs, partial and unsafe declarations. One shared generated helper is accepted only after its type and proof match exactly. This uses the same Lean kernel as the build.
3. Request transitive dependencies for 1,701 named theorems and 518 supporting declarations. The allowed logical axioms are `propext`, `Classical.choice` and `Quot.sound`. Replay covers 4,690 declarations from 220 modules, including generated declarations.
4. With `--records`, compare Lean output byte for byte, run ten Python control suites including entry-by-entry comparisons with both compiled integer witnesses and compile the quantum, exterior and plateau applications. The proof has no dependency on these Python calculations.

### A short review path

| Question | Start here |
|---|---|
| Is the physical Hamiltonian the one intended? | Read [the Pauli formulation](Kagome/Plateau/Pauli.lean) and [the spin matrices](Kagome/Spin/Sites.lean). The statement `spin_half_plateau` expands minimization over all complex competitors. |
| Is the width positive before the volume is chosen? | [Result](Kagome/Plateau/Result.lean), [Bulk](Kagome/Quantum/Bulk.lean) and [Closing](Kagome/Closing.lean). |
| Could a superposition evade the sector bound? | [Forms](Kagome/Plateau/Forms.lean), [Minimum](Kagome/Plateau/Minimum.lean) and [Pinning](Kagome/Plateau/Pinning.lean). |
| Is the infinite-size assertion vacuous or sensitive to the seam? | [Existence](Kagome/Plateau/Existence.lean), [Seam](Kagome/Plateau/Seam.lean), [Squeeze](Kagome/Plateau/Squeeze.lean) and [Limit](Kagome/Plateau/Limit.lean). |
| What does three independent crystals tell us? | [Independent](Kagome/Plateau/Independent.lean) supplies a lower bound. [Eigenspace](Kagome/Plateau/Eigenspace.lean) identifies the space that still needs classifying. |

After the build, these standalone checks target the new material.

```sh
lake env lean -DwarningAsError=true PlateauExamples.lean
lake env lean -DwarningAsError=true QuantumExamples.lean
lake env lean -DwarningAsError=true ExteriorExamples.lean
python3 plateau_check.py
python3 quantum_check.py
python3 exterior_check.py
python3 plateau_mutations.py
python3 quantum_mutations.py
lake env lean -DwarningAsError=true CertificateExamples.lean
python3 certificate_check.py --compiled
python3 width_mutations.py
python3 certificate_mutations.py
lake env lean -DwarningAsError=true HeisenbergExamples.lean
python3 heisenberg_check.py --compiled
python3 heisenberg_rebuild.py
python3 heisenberg_mutations.py
```

The mutation scripts alter temporary copies. Each original must elaborate and each change must fail at the intended theorem. The finite calculations test formulas and conventions on small examples outside the large-period regime. They do not test the large-period conclusion by extrapolation.

## Proof map

1. [Cut products](SPANNING.md), [disk routes](DISK.md) and [the physical kernel](PHYSICS.md) give the local support criterion.
2. [The projection estimate (P)](PROJECTION.md) controls inadmissible patch probability by physical energy.
3. [Color geometry](COLOR.md) and [routing rigidity (D)](COVER.md) relate the signed deficit to failures, switches and inadmissible patches.
4. [Quantum ambiguity (Q)](QUANTUM.md) charges the switch and ambiguity terms to physical triangle rows and a summable residual. This closes the uniform sector bound.
5. [The plateau argument](PLATEAU.md) constructs normalized crystals, proves the field shift and sector decomposition, and controls open boundaries.
6. The [variational reduction](VARIATIONAL.md) and the [nonadjacent](CERTIFICATE.md) and [full-sector](HEISENBERG.md) integer certificates give upper bounds for the square-period family.

## Provenance

The base release v0.9.1 integrates the 0.8.0 quantum work and the 0.9.0 plateau work. This branch leaves the original modules under `Kagome/` and the kernel replay code unchanged. The upper-bound proofs are in `Kagome/Variational/`, `Kagome/Certificate/` and `Kagome/Heisenberg/`. The [additional quantum examples](ExteriorExamples.lean), [exterior test](exterior_check.py) and [its recorded output](records/exterior.txt) are the original 0.8.0 files under new names.

The two distributions differ in the internal quantum proofs. During integration we also built the 0.9.0 project with all 16 files under `Kagome/Quantum/` replaced by their 0.8.0 versions. This alternate build passed kernel replay and the plateau applications. The quantum bound, the main theorem and the Pauli formulation all reported only the three allowed axioms. The distributed records refer to the primary build. This comparison tests compatibility of implementations that share much of their reasoning.

The mathematical references are the [bulk guide](../paper/kagome-bulk-guide.pdf) and the [long manuscript](../paper/kagome-79.pdf). The formalization follows the bulk route. Its scope is narrower than the collection of results proposed in those manuscripts. We make no publication priority claim.
