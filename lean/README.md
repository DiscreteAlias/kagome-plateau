# Kagome in Lean · A uniform bulk energy bound

**One extra spin flip costs a positive amount of energy independent of the torus size in the bulk regime.** The same rate applies to any number of excess flips. This cumulative Lean 4 project formalizes the physical quantum ambiguity estimate (Q) and combines it with the physical projection (P) and counting (D) estimates.

[Read the proof of (Q)](QUANTUM.md) · [Check the final theorem](Kagome/Quantum/Bulk.lean) · [Inspect the statements](records/statements.txt) · [Audit axioms](records/axioms.txt) · [See open work](NEXT.md)

## What the theorem says

Set $\tau=2^{20}$ and $R=\tau^5=2^{100}$. Consider a finite triangular quotient with the kagome spins on its edges. Every period $(a,b)$ must satisfy $3\mid a-b$. The shortest nonzero period in the triangular metric $\max(|a|,|b|,|a+b|)$ must have length at least $100R$. Skew period lattices are allowed.

For $N=9q$ spins, any normalized state $\psi$ with exactly $k$ flipped spins and exchange $J>0$, [`Kagome.Quantum.uniform_bulk`](Kagome/Quantum/Bulk.lean) gives

$$
\langle \psi,(H(3J)-E_{\rm pol}(3J))\psi\rangle
\ \ge\ J\,c\,(k-q),\qquad c=\frac{6}{2^{41}\Gamma}>0.
$$

Lean chooses $c$ before the torus, the sector, the state and $J$. The constant $\Gamma$ comes from one fixed open square of side $6R$ in lattice cells. The theorem uses the physical uniform-field operator. At $k=q+1$ the lower bound is $Jc$, with no error growing with the number of sites. The coefficient is much too conservative for a numerical prediction.

**Scope.** The quantum estimate itself has no shortest-period condition and holds for arbitrary complex amplitudes. The bulk energy theorem needs the size condition above. The construction of the periodic crystal states, the full comparison at shifted fields, short periods and the thermodynamic limit remain separate tasks. This is a formalization of the bulk energy argument in the review manuscript. It has no independent expert certification.

## Start with the claims

| Question | Lean entry point | Result |
|---|---|---|
| Where is the original (Q)? | [Ambiguity](Kagome/Quantum/Ambiguity.lean) | `physical_Q` proves the exact existing `Cover.Qbound`. `sharp_Q` gives smaller coefficients. |
| Which quantum states enter the groups? | [Reserve](Kagome/Quantum/Reserve.lean), [Embed](Kagome/Quantum/Embed.lean), [Mass](Kagome/Quantum/Mass.lean) | Each target contributes a group including every choice on the free triangles. All words keep the sector and the large failure. |
| How is the energy charged? | [Exterior](Kagome/Quantum/Exterior.lean), [Annuli](Kagome/Quantum/Annuli.lean), [Account](Kagome/Quantum/Account.lean) | All three amplitudes at fixed exterior enter the physical row. Earlier active scales force distinct changes. |
| Which estimates are left as hypotheses? | [Bulk](Kagome/Quantum/Bulk.lean) | `uniform_bulk` takes only the physical host and state conditions. `lattice_energy` specializes to $\mathbb Z^2/\Lambda$. |
| Does the bound persist for one extra flip? | [Extra energy](Kagome/Quantum/Bulk.lean), [worked family](QuantumExamples.lean) | `extra_energy` proves a positive common floor. The client constructs a normalized state at that filling for arbitrarily large sides. |
| Why does a failed color test force a hole? | [Rigidity](Kagome/Cover/Rigidity.lean), [Count](Kagome/Cover/Count.lean) | A fully covered ball has a common color. A failure at radius $r$ forces a hole within $r$. |
| Are the holes real load shortfalls? | [Result](Kagome/Cover/Result.lean), [Shortfall](Kagome/Cover/Shortfall.lean) | Every paid spin sends six units. The possible receipts are $0,3/4,1$. |
| What controls a change of assignment? | [Collar](Kagome/Cover/Collar.lean), [Cost](Kagome/Cover/Cost.lean) | Every positive charge is near a shell hole or at a two-color event. |
| Where is physical (D)? | [Counting](Kagome/Cover/Counting.lean) | `word_D`, `physical_D` and `one_flip_D`. None takes a quantum ambiguity bound as input. |
| Can the period lattice be skew? | [Quotient](Kagome/Color/Quotient.lean), [Periods](Kagome/Color/Periods.lean) | The criterion $3\mid a-b$ for every period is necessary and sufficient for the specified coloring. |
| Where does the factor six come from? | [Faces](Kagome/Color/Faces.lean), [Balance](Kagome/Color/Balance.lean) | Each occupied spin contributes to six labeled faces. Summing gives $2M-6k$. |
| Where can a nonzero deficit occur? | [Assignment](Kagome/Color/Assignment.lean), [Windows](Kagome/Color/Windows.lean) | Within two steps of a failure or switch. The total absolute deficit is at most $646(\#F+\#S)$. |
| How does it apply to a quantum state? | [State](Kagome/Color/State.lean) | The exact expectation in each sector and the averaging interface now used by physical (D). |
| Can the state be entangled? | [Split](Kagome/Projection/Split.lean), [Terms](Kagome/Projection/Terms.lean) | Arbitrary complex amplitudes. The selected face sum acts in every exterior slice. |
| Is the gap assumed? | [Gap](Kagome/Projection/Gap.lean), [Embedded](Kagome/Projection/Embedded.lean) | Positivity, attainment, minimality and invariance under adjoining spectator spins. |
| Is this an orthogonal projection? | [Embedded](Kagome/Projection/Embedded.lean), [Sector](Kagome/Projection/Sector.lean) | Self-adjoint, idempotent, exact kernel range, orthogonal residual, total flip number preserved. |
| What is the forbidden event? | [Rectangle](Kagome/Projection/Rectangle.lean), [Event](Kagome/Projection/Event.lean) | Failure of simultaneous routing is exactly exclusion from all local kernel supports. The forbidden-word projector is bounded by the residual projector in quadratic form. |
| Can we charge a sum of patches? | [Host](Kagome/Projection/Host.lean), [Family](Kagome/Projection/Family.lean) | Physical `SpectralData` from unordered face matching and a multiplicity bound. |
| Does this cover the guide's square? | [Bulk](Kagome/Projection/Bulk.lean), [Translate](Kagome/Projection/Translate.lean) | The exact translated bound and the guide's centered square for $s\ge100R$. |
| How about §2.2 of the long manuscript? | [Explicit](Kagome/Projection/Explicit.lean), [Sized](Kagome/Projection/Sized.lean) | Integer eigenvalue estimate and a common bound for families of different shapes. |
| How are spin operators defined? | [Sites](Kagome/Spin/Sites.lean), [Hamiltonian](Kagome/Spin/Hamiltonian.lean) | Explicit spin-half operators and the identity between Cartesian exchange at the allocated field and the positive triangle expression. |
| What is the entire kernel in each sector? | [kernelEquiv](Kagome/Spin/Equivalence.lean) | A complex-linear equivalence with the coefficient solution space, valid on any finite oriented triangular patch. |
| Which configurations have positive probability? | [gridPhysical and gridEnergy](Kagome/Spin/Support.lean) | Equivalence with a routing on each positive rectangle. A normalized witness exists at the measured flip number. |
| Is it a ground state of the unshifted operator? | [gridGround](Kagome/Spin/Ground.lean) | Yes. The variational minimum is attained by the all-up state. The energy comparison is proved for every vector. |
| Can some spins be held up? | [gridBlocked and gridUniformGround](Kagome/Spin/Avoiding.lean) | Every route avoids the specified sites. Holding the entire rim up gives the closed-cycle criterion. |
| Where does the cut expansion come from? | [Spanning](SPANNING.md), [routing](DISK.md) | The general basis theorem supplies the expansion, with grid exactness checked for all side lengths. |

This release retains all 828 earlier theorems and adds 100 theorems in 16 modules under `Kagome/Quantum/`. The earlier proof modules and kernel replay code are unchanged.

The reference is [DiscreteAlias/kagome-plateau at f704d4e](https://github.com/DiscreteAlias/kagome-plateau/tree/f704d4e65b9dfcbbed92cc1976deb43da0c0ddc2). The primary route is the [ten-page guide](https://github.com/DiscreteAlias/kagome-plateau/blob/f704d4e65b9dfcbbed92cc1976deb43da0c0ddc2/paper/kagome-bulk-guide.pdf). A separate calculation covers §6.4 of the [longer paper](https://github.com/DiscreteAlias/kagome-plateau/blob/f704d4e65b9dfcbbed92cc1976deb43da0c0ddc2/paper/kagome-79.pdf). This project was written with AI assistance.

## Reproduce

Use Linux with Git, curl, Python 3.10+ and [Elan](https://lean-lang.org/install/manual/). Start in this directory, alongside `lean-toolchain`. Allow several GB of disk space and network access for the initial toolchain, packages and Mathlib cache.

```sh
sha256sum -c SHA256SUMS
python3 verify.py --fetch --records
```

The first command compares the distributed source and records with the bundled hashes. Run it on an unmodified extraction. It checks file integrity only. The second command fetches precompiled dependencies for the imported modules, builds with warnings treated as errors, replays the project declarations in a fresh kernel environment and checks the axiom reports. The `--records` option compares the Lean statements and axiom reports, then runs the independent Pauli, route, projection, overlap, color, deficit, routing, shell and quantum checks against their reference output. It also checks the symbolic family in [QuantumExamples.lean](QuantumExamples.lean). The axiom pass can take several minutes. The wrapper prints elapsed time every 30 seconds while it runs. Git and the package downloads use public sources. No GitHub token is needed.

For later runs and for edits use

```sh
python3 verify.py --verbose
lake env lean Inspect.lean
```

The replay pass reports 2,670 declarations in 129 modules. With `--records` the final checks include

```text
PASS  928 theorems and 280 supporting definitions audited.
PASS  Only allowed axioms found (Classical.choice, Quot.sound, propext).
PASS  Axiom and statement records match Lean output.
PASS  Exact Pauli and support checks match records/spin.txt.
PASS  Exact projection and overlap checks match records/projection.txt.
PASS  Three-color and signed deficit checks match records/color.txt.
PASS  Routing, hole coverage and shell checks match records/cover.txt.
PASS  Physical groups and multiscale checks match records/quantum.txt.
PASS  One-extra-flip example on an unbounded family of compatible tori.
Scope  Physical (Q) proved. Uniform bulk energy proved for systole >= 100 * 2^100.
       Full plateau and thin-torus results remain outside this verification.
```

For a focused review after building, run

```sh
python3 quantum_check.py
lake env lean -DwarningAsError=true QuantumExamples.lean
python3 quantum_mutations.py
```

The [finite controls](records/quantum.txt) use exact arithmetic and deliberately small radii for enumeration. The [negative tests](quantum_mutations.py) compile original and altered copies in a temporary directory. They check whether the existing proofs still work after each change. A failed proof alone never rules out a stronger theorem. Earlier independent tests remain available in the [routing](COVER.md), [color](COLOR.md), [projection](PROJECTION.md) and [spin](PHYSICS.md) chapters.

To use Lean directly after fetching the dependencies

```sh
lake --wfail build Kagome
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true Inspect.lean
```

Lean 4.24.0 and Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` are pinned. Keep the supplied manifest for reproduction. `lake update` changes dependency resolution. If a cache download fails, retry `python3 verify.py --fetch`. With all dependency sources available, `python3 verify.py` can instead build missing imports from source. That can take considerably longer.

## What to review

Start with the [proof map](QUANTUM.md) and inspect the physical definitions against the paper. In particular, check that each row uses the same exterior for all three amplitudes, that both event indicators contribute when they overlap, and that $\Gamma$ depends only on the fixed square. The auxiliary [abstract group theorem](Kagome/Groups.lean) is available for comparison. The physical proof applies [the group inequality](Kagome/Tail.lean) directly and proves each sum on the actual word space.

## Controls and limitations

[Controls](Kagome/Controls.lean) constructs a one-word model at $k=q+1$ with every patch forbidden. This proves the abstract assumptions are jointly satisfiable for an excess sector. The example has no ambiguous events and represents no physical lattice. A second theorem uses $M=3q$ to show that replacing the failure-dependent remainder with a volume term can admit zero energy at one extra flip in the scalar system.

[Kernel replay](Replay.lean) reads the project's compiled modules. It loads only their external dependencies, then asks Lean's kernel to recheck the project declarations. It rejects project postulates, unfinished proofs and unsafe or partial declarations. One generated helper, `Pi.uniqueOfIsEmpty.congr_simp`, is shared with the imports. Its type, level parameters and proof must agree. The replay and build use the same Lean kernel. Neither revalidates the whole of Mathlib.

[Axiom audit](Audit.lean) lists every named theorem in this milestone and 280 supporting definitions. [The wrapper](verify.py) requires a matching response for each declaration and rejects dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The source inventory assumes one namespace per file and top-level `theorem` declarations. The trust boundary includes the pinned compiler, its kernel and imported libraries. See [Lean's validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

The most important review is whether the definitions and quantified premises express the intended physics. No proof of the all-size plateau, thermodynamic limit, gap at fixed magnetization or three-crystal classification is included. See [the next milestones](NEXT.md) for the remaining work.
