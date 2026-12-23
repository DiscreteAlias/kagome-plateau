# Next milestones

[Bulk theorem](Kagome/Quantum/Bulk.lean) · [Physical (Q)](QUANTUM.md) · [Physical (D)](COVER.md) · [Physical (P)](PROJECTION.md) · [Printed statements](records/statements.txt)

## 1. Close the sector comparison at a physical field

The physical bulk sector energy estimate is now proved for $s\ge100\cdot2^{100}$. [`uniform_bulk`](Kagome/Quantum/Bulk.lean) quantifies over finite generated, compatible hosts and uses the physical Hamiltonian at saturation. [`shifted_scalar`](Kagome/Quantum/Bulk.lean) compares the numbers $E-\mu(k-q)$ for $0<\mu<c$ and $k\ne q$.

The most direct next step is a periodic close-packed state and an exact operator comparison. One crystal suffices for the variational upper bound. Classifying the entire ground space is a separate question.

1. Choose one color. Take the product of alternating one-flip states on its hexagons. Prove that its support is in the $q$ sector, it is nonzero, and its physical relative energy at saturation is zero.
2. Formalize the physical Hamiltonian at $h=(3-\mu)J$. Check the sign of the shift on every $k$ sector relative to the crystal energy.
3. Prove the decomposition of an arbitrary state into orthogonal sectors and the absence of cross terms. Deduce that every minimizing state at such a field is supported in sector $q$, hence has magnetization $7/9$ of saturation.

## 2. Pass to the two-dimensional limit

Prove the appropriate boundary energy estimates and compare finite-volume energy densities. Control magnetization using the two neighboring fields on either side of each interior field. State the limiting boundary conditions and the meaning of the infinite-volume claim explicitly.

## Independent branches

- The positive-period alternative for an annulus still requires control of the leading period term. Kernel projection and the integer estimate alone give no such topological statement.
- The explicit eigenvalue bound can be applied to a small whole torus after establishing exclusion of zero modes in the relevant sectors. The finite exclusion argument is a separate proof obligation.
- The cut basis theorem proves spanning and selects an independent subfamily. The full dimension recurrence is separate.
- The fixed-magnetization gap and classification by the three crystals are different questions from the cost of changing sectors.

## Review discipline

Read the quantified statements in [the Lean output](records/statements.txt). Check each physical definition, its boundary convention and the order of the quantifiers. Run `python3 verify.py --fetch --records` on a clean copy. When extending the development, update the source inventory, axiom list and printed statements. Try a false strengthening in a scratch copy. The number of accepted lemmas does not measure the fraction of the plateau proof completed.
