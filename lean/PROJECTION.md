# A measured patch failure costs energy

[Overview](README.md) · [Printed declarations](records/statements.txt) · [Finite checks](records/projection.txt) · [Remaining claims](NEXT.md)

The question is local even when the state is entangled across the boundary. A measurement on the rectangle could give a word that is absent from every local zero-energy state. How often can that happen?

## Read the main result first

A rectangle with $m,n>0$ cells has $3mn+m+n$ spin edges and $2mn$ triangles, including the rim. Let $i$ inject its spin labels into any finite host. The selected operator $K_i$ is the sum of its actual triangle terms on the host, relative to polarization and in units of $J$. Define

- $g_{m,n}$ as the smallest strictly positive eigenvalue of the isolated triangle sum.
- $\Pi_i$ as the orthogonal projection onto $\ker K_i$ in the **full** spin space.
- $D_i$ as the diagonal projection onto measured words with no simultaneous disjoint dual routing on the rectangle.

For every complex amplitude vector $\psi$, [operator_order](Kagome/Projection/Event.lean) proves the quadratic-form inequalities

$$
\langle\psi,D_i\psi\rangle
\le \langle\psi,(1-\Pi_i)\psi\rangle
=\|\psi-\Pi_i\psi\|_2^2
\le \frac{\langle\psi,K_i\psi\rangle}{g_{m,n}}.
$$

The left side is `failureMass i ψ`. When $\sum_w|\psi(w)|^2=1$ it is exactly the Born probability of the failed test. For unnormalized vectors every term scales by the same squared modulus. The statement covers all fixed flip numbers and their superpositions.

[physical_rectangle](Kagome/Projection/Rectangle.lean) gives the last bound directly in terms of the **Cartesian** spin Hamiltonian. Each face contributes its three exchange bonds and $-3J/2$ times its three $S^z$ operators. Its polarized reference energy is $-3J/2$. An interior spin receives the field twice and a rim spin once. Replacing this local sum with a uniform-field isolated rectangle would change the kernel. The distinction is checked in [PHYSICS.md](PHYSICS.md).

### Where the assumptions enter

| Claim | Inputs |
|---|---|
| [physical_rectangle](Kagome/Projection/Rectangle.lean) | $m,n>0$, any spin injection into a finite set, $J>0$, any state. No surrounding Hamiltonian needed. |
| [inside_host](Kagome/Projection/Event.lean) | A `Chart` also embeds the faces into a finite triangular host and preserves their unordered spin triples. The total energy dominates the selected sum. |
| [physical_family](Kagome/Projection/Family.lean) | A finite family of such charts and a bound on the number of times any face occurs. Overlaps are allowed. |
| [Periodic.physical_P](Kagome/Projection/Bulk.lean) | Finite additive abelian group, two triangular steps, injective rectangle vertices, all translations, $J>0$ and a normalized state. Lean proves the face count. |
| [Periodic.centered_P](Kagome/Projection/Bulk.lean) | $R>0$ and no nonzero period of triangular length below $100R$. The chart, its fit and all translations are constructed. |
| [mixed_rectangles](Kagome/Projection/Sized.lean) | A finite family of possibly different positive dimensions with $3m_xn_x+m_x+n_x\le L$ and face multiplicities at most $L$, where $L>0$. |

In Lean the first group of results is in `Kagome.Projection`. The torus results are in `Kagome.Projection.Periodic`. The spectral gap is a definition accompanied by proofs of all the properties used below.

## 1. Keep every exterior configuration

[Split](Kagome/Projection/Split.lean) proves a bijection between a global down-spin set and a pair $(t,s)$, with $t$ disjoint from the image of $i$ and $s$ a local subset. The inverse sends $(t,s)$ to $t\cup i(s)$. Put $\psi_t(s)=\psi(t\cup i(s))$.

Both inner products and squared norms split into sums over $t$. The raising, lowering and number operators on the selected sites commute with taking this slice. [Terms](Kagome/Projection/Terms.lean) proves the operator identity and its quadratic form

$$
(K_i\psi)_t=K_\Omega\psi_t,\qquad
\langle\psi,K_i\psi\rangle=\sum_t\langle\psi_t,K_\Omega\psi_t\rangle.
$$

No slice is normalized and a slice may vanish. Conditioning on an interior spin would invalidate this argument since that spin can be flipped by the operator.

## 2. Obtain the gap and projection

[Local](Kagome/Projection/Local.lean) identifies the original complex amplitudes with a Euclidean space whose inner product equals `Spin.bra`. This step makes the norm convention explicit. Orthogonal projection there gives `kernelProj` in the original coordinates.

[Gap](Kagome/Projection/Gap.lean) restricts the Hermitian matrix to the orthogonal complement of its full kernel. Its Rayleigh quotient has an infimum that is an eigenvalue by the finite-dimensional Rayleigh theorem. A zero expectation forces the vector into the kernel by the positive triangle identity. An eigenvector on the complement is nonzero, so the infimum is positive. Every positive eigenvector lies on this complement. For positive rectangles a single down-spin basis vector witnesses that the operator is nonzero. See `grid_active`, `gap_first` and `grid_first`.

[Embedded](Kagome/Projection/Embedded.lean) applies the projection separately to each exterior slice. Lean checks its range, idempotence and Hermiticity. Taking a nonzero slice of an eigenvector and, conversely, repeating a local eigenvector over exterior configurations prove equality of the eigenvalue sets. Multiplicities may change. The first positive eigenvalue is unchanged. This concerns the **selected** Hamiltonian. The host may have low-energy modes at any scale. [Sector](Kagome/Projection/Sector.lean) proves that the embedded projector commutes with every total-flip projection.

## 3. Identify the measurement

The [spin support theorem](Kagome/Spin/Support.lean) equates kernel support with a single simultaneous family of dual paths or cycles. Every occupied spin has a route and no face is visited by two routes. [Rectangle](Kagome/Projection/Rectangle.lean) transports this equivalence to the whole host. A witnessing state can be chosen in the global flip sector of the measured word.

On a failed word $w$, the amplitude $(\Pi_i\psi)(w)$ is zero. Thus the residual has exactly amplitude $\psi(w)$ there. Summing over just those words costs at most the squared norm of the entire residual. On allowed words the residual can still be nonzero. The [Lean controls](Kagome/Projection/Tests.lean) exhibit this on a single cell with **arbitrary exterior**. The bottom rim spin alone is allowed but its basis vector has positive energy. The bottom spin together with the diagonal is forbidden with probability one.

## 4. Sum over the physical torus

Write the two steps of the finite quotient as $u,v$. [Periodic](Kagome/Projection/Periodic.lean) assigns an anchor and one of three directions to each spin. Its up triangle is anchored at that site. The other triangle is identified in [Bonds](Kagome/Projection/Bonds.lean). Every spin occurs twice, and no pair of distinct spins occurs together in two different faces. [Translate](Kagome/Projection/Translate.lean) proves that summing the face Hamiltonians gives the uniform $3J$ field.

Fix a host face and a local face. If their orientations agree, exactly one translation maps one to the other. Otherwise no translation does. There are $mn$ local faces in each orientation. Hence

$$
\sum_x\langle K_x\rangle=mn\langle K\rangle,\qquad
\sum_x\Pr(I_x=1)\le\frac{mn}{g_{m,n}}\,
\frac{\langle H(3J)\rangle-E_{\rm pol}}{J}.
$$

The equality is a count of occurrences. It does not require translation invariance of the state. The [bulk statements](Kagome/Projection/Bulk.lean) include `uniform_rectangle`, whose constant precedes all host quantifiers, and `guide_P`, with the guide's conservative $\Gamma=\max(1,2mn/g_{m,n})$. For the square $x+[-3R,3R]^2$ the side lengths are $6R$. Any two vertex lifts differ by triangular length at most $12R$. The stated period hypothesis therefore implies injectivity. Three-color compatibility plays no role in this estimate.

## 5. A common explicit constant

The long paper uses $g_L=(100L)^{-2^L}$. The [integer calculation](Kagome/Projection/Integral.lean) bounds the coordinate maximum norm of $2K$ by $15L$. The three raises and three lowers contribute at most nine per face and the doubled number pairs contribute at most six. The matrix maps integer-valued vectors to integer-valued vectors, so its characteristic polynomial has integer coefficients.

[Roots](Kagome/Projection/Roots.lean) uses the **lowest nonzero coefficient**. In the product of linear factors a zero root contributes a factor $X$ with trailing coefficient one. Each nonzero root contributes its negative. The absolute value of the product is at least one, even for a degenerate kernel. [Explicit](Kagome/Projection/Explicit.lean) shows that for an eigenvalue $\mu>0$ of $K$ on $e\le L$ spins with at most $L$ faces,

$$
1\le 2\mu(15L)^{2^e-1},\qquad g_L\le\mu .
$$

[Sized](Kagome/Projection/Sized.lean) handles even a zero operator separately. With the size and occurrence bounds, `paper_patch` constructs the manuscript's estimate $\sum_x\mathbb E I_x\le(L/g_L)\langle K\rangle$. For general patches $I_x$ is defined by absence from all kernel supports. `rectangular_event` proves agreement with the route test on rectangles. The explicit constant is extremely small. There is no claim of a common positive spectral gap as the patch dimensions grow without bound.

## Checks a reader can run

Run `python3 projection_check.py` for [the exact controls](records/projection.txt). Starting from the Pauli columns in [spin_check.py](spin_check.py), the script constructs rational orthogonal projectors for a five-spin cell. Exact Schur complements bracket its first positive eigenvalue. The script checks all 128 embedded columns with two spectators and evaluates a two-flip state with complex amplitudes and three different local flip numbers. It also checks translated rectangles on two cyclic quotients by building faces from their endpoints.

For a broader overlap test run `python3 hnf_check.py`. This optional [integer-period check](hnf_check.py) forms triangles as unordered triples of quotient vertices. It enumerates the 458 color-preserving Hermite labels for $7\le q\le24$ and keeps the 296 with shortest period at least five. Of the side pairs $1\le m,n\le4$, [4,503 label and size combinations](records/hnf.txt) embed. Every one gives multiplicity $mn$ across its translates.

Run `python3 verify.py --fetch --records` for the full Lean audit and the finite control suites. The finite examples are separate controls. The Lean theorem makes no appeal to their output.

**Boundary of the result.** Failure here means an inadmissible patch word, the indicator $I_x$ of (P). The classical failure count $F$ and ambiguity count $Z$ now have [separate physical definitions](COLOR.md). The [routing and counting proof](COVER.md) uses this same indicator. [The quantum proof](QUANTUM.md) supplies the ambiguity estimate.
