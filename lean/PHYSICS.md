# From a spin measurement to disjoint dual routes

[Overview](README.md) · [Exact statements](records/statements.txt) · [Support theorem](Kagome/Spin/Support.lean) · [Boundary fields](Kagome/Spin/Uniform.lean) · [Examples](Kagome/Spin/Tests.lean)

## The theorem to review

Let $\Omega$ be an $m$ by $n$ array of cells in the triangular lattice, $m,n>0$. Keep both triangles of every cell and every side, including the rim. A spin sits on each side. Let $s$ be any subset of the spins and $J>0$.

**For the patch operator used in the paper**, the following statements are equivalent.

1. Some normalized ground state yields exactly $s$ as its down-spin set with positive probability.
2. There is such a state in the sector with exactly $|s|$ flips.
3. It is possible to put one simultaneous dual route through each edge of $s$. A route is a simple cycle or a simple path with both ends on the rim. No route contains another chosen edge, and no triangular face is visited by two routes.

**For the isolated open sample in a uniform field of $3J$**, the ground-state support criterion requires all the routes to be cycles. The difference already appears on one cell.

The result concerns support of the whole ground space. A specific state can give zero amplitude to a routable configuration. The basis ket $|s\rangle$ itself has zero patch energy relative to the all-up state exactly when $s$ is empty. This last distinction is [ket_kernel](Kagome/Spin/Ground.lean).

### How to read the Lean statements

All names below are in the `Kagome.Spin` namespace. The final statements quantify over arbitrary natural side lengths and finite subsets. None takes a cut expansion, amplitude equation, basis theorem, routing hypothesis for the forward direction, or a spectral-gap assumption as input.

| Declaration | What the left side says |
|---|---|
| [gridKernel](Kagome/Spin/Support.lean) | A vector in the kernel of $K_\Omega$ has nonzero amplitude on $s$. |
| [gridEnergy](Kagome/Spin/Support.lean) | A normalized vector has zero relative expectation and positive probability on $s$. |
| [gridPhysical](Kagome/Spin/Support.lean) | A normalized eigenvector of the Cartesian spin Hamiltonian has the polarized energy, flip number $|s|$ and positive probability on $s$. |
| [gridGround](Kagome/Spin/Ground.lean) | A normalized vector minimizing the unshifted energy over all normalized vectors gives $s$ positive probability. |
| [gridBlocked](Kagome/Spin/Avoiding.lean) | A patch kernel vector is nonzero on $s$ and has no amplitude on any set meeting the forbidden spins $D$. The right side requires every route to avoid $D$. |
| [gridUniformGround](Kagome/Spin/Avoiding.lean) | The variational ground-state statement uses uniform field on all spins. The right side requires every route to close. |

The list `listed s` is the inclusion of the subtype of members of $s$ into the spin set. It has one slot per occupied edge. The right side uses the ordered paths and cycles of [Routing](Kagome/Disk/Routes.lean).

## 1. The physical operator

In [Sites.lean](Kagome/Spin/Sites.lean), a vector is a complex function of the down-spin subset. [Inner.lean](Kagome/Spin/Inner.lean) uses the orthonormal computational basis with inner product $\sum_s\overline{\psi(s)}\phi(s)$. The squared norm is `mass`. This representation works directly with amplitudes. It requires no abstract tensor-product library.

A raising operator reads the coefficient with the extra down spin inserted,

$$
(S_e^+\psi)(t)=
\begin{cases}
0 & e\in t,\\
\psi(t\cup\{e\}) & e\notin t .
\end{cases}
$$

Lowering reads the coefficient after removing $e$ when present. The proof reindexes the finite sum to show adjointness. It checks $S^-S^+=n$, $(S^+)^2=0$, the two $S^z$ eigenvalues, and the conversion of $S^xS^x+S^yS^y$ to the two hopping terms.

[Hamiltonian.lean](Kagome/Spin/Hamiltonian.lean) starts from the unshifted operator

$$
H_\Omega=J\sum_{f}\left(
\sum_{\{a,b\}\subset f}\mathbf S_a\cdot\mathbf S_b
-\frac32\sum_{a\in f}S_a^z
\right).
$$

The polarized eigenvalue is $E_{\rm pol}=-3Jmn$. There are $2mn$ triangles, each contributing $-3J/2$. Lean proves the operator identity

$$
H_\Omega-E_{\rm pol}I=J K_\Omega,\qquad
K_\Omega=\sum_f\left(\tfrac12 Q_f^\dagger Q_f+
\sum_{\{a,b\}\subset f}n_a n_b\right),\qquad Q_f=\sum_{a\in f}S_a^+.
$$

[Operators.lean](Kagome/Spin/Operators.lean) proves self-adjointness and commutation with every sector projection. For the uniform-field comparison, [Uniform.lean](Kagome/Spin/Uniform.lean) counts the incident faces of each spin. An interior spin receives two half fields, and a rim spin receives one. Subtracting the **respective** polarized eigenvalues gives

$$
\frac{H_{\rm uniform}-E_{\rm pol,uniform}I}{J}
=K_\Omega+\frac32\sum_{e\in\partial\Omega}n_e .
$$

The patch inside the bulk proof uses $K_\Omega$. An extra rim term would change its allowed configurations.

## 2. Kernel identification

[Kernel.lean](Kagome/Spin/Kernel.lean) proves the expectation identity with all constants

$$
\langle\psi,K_\Omega\psi\rangle
=\sum_f\left(\tfrac12\|Q_f\psi\|^2+
\sum_{\{a,b\}\subset f}\|n_a n_b\psi\|^2\right).
$$

The forward implication follows by nonnegativity. Conversely, suppose $Q_f\psi=0$ on a triangle with sides $a,b,c$. Put $u=S_a^+S_b^+\psi$, $v=S_a^+S_c^+\psi$, $w=S_b^+S_c^+\psi$. Applying each raising operator to the equation gives $u+v=u+w=v+w=0$. Hence $u=v=w=0$. Applying the corresponding lowering operators kills the pair projections. The full local operator annihilates the vector. This argument works on any finite oriented triangular patch, including patches with holes.

[Words.lean](Kagome/Spin/Words.lean) and [Rows.lean](Kagome/Spin/Rows.lean) handle the change of coordinates. Give a repeated word amplitude zero. Otherwise use the amplitude of its occupied subset, once. If the retained slots after deleting slot $i$ already repeat, all three replacement terms vanish. Otherwise each replacement equals the corresponding raising entry on the retained set. Every physical row of the correct size has such a listing. Rows in the wrong sector vanish directly. This includes the vacuum and full sectors.

[Equivalence.lean](Kagome/Spin/Equivalence.lean) packages these two maps into `kernelEquiv`, an actual complex-linear equivalence between the fixed-number kernel and the coefficient space. [States.lean](Kagome/Spin/States.lean) identifies sector membership with the number eigenvalue and normalizes the witness. Projection preserves the coefficient on $s$ when the chosen sector is $|s|$.

## 3. Turning coefficients into routes and back

The previous [cut-product proof](SPANNING.md) supplies the geometric equivalence `gridWordSupport`. The new [Support.lean](Kagome/Spin/Support.lean) composes it with the operator identification. The two directions transport a nonzero coefficient, including its complex phase, through the subset and word representations. The route itself records no phase information.

For forbidden spins, [Forbidden.lean](Kagome/Spin/Forbidden.lean) adds cost-zero constraints across those edges. The multilinear extension ignores coordinates on forbidden spins. The descended polynomial is consequently constant along the corresponding differences. The weighted spanning theorem yields cut products in which no factor crosses such an edge. Polarization retains that property. In the other direction, integrating a route modulo two yields a cut with exactly those crossing edges. Its symmetrized witness has zero amplitude on every configuration containing a forbidden spin. Choosing the rim as the forbidden set excludes precisely the open paths.

## 4. Independent finite comparisons

Run `python3 spin_check.py` or inspect [the recorded output](records/spin.txt). The program builds its own triangulation, uses the three Pauli products on each exchange bond, and works in integer units of $4H/J$. It compares every matrix column against the raising and number decomposition under both fields. It also constructs all routable words by choosing edge subsets with zero or two sides per face, splitting into connected components and marking one edge on each.

| Cells | Spins | Shifted columns checked across both fields | Patch one-flip dimension | Uniform one-flip dimension |
|---|---:|---:|---:|---:|
| $1\times1$ | 5 | 64 | 3 | 0 |
| $1\times2$ | 9 | 1,024 | 5 | 0 |
| $2\times2$ | 16 | 131,072 | 8 | 1 |

Rational elimination on the raising rows after pair exclusion checks every sector and compares the exact support with enumerated routes. A separate direct nullspace calculation on the Pauli matrices and a raising-only calculation without pair exclusion cover all sectors through nine spins and $k\le2$ at sixteen spins. On the $2\times2$ grid the single uniform one-flip mode has support on six spins. The same script also checks an interior site fixed up. These finite comparisons are independent of the Lean code and do not serve as proof premises.

## Scope

The rectangular results use positive integer lengths, all triangles and all their sides, isotropic nearest-neighbor exchange with $J>0$, and the two stated field conventions. No numerical tolerance, large-size assumption or external solver enters the Lean proof. The topology used to pass from the algebra to routing is specific to the grid. The [projection chapter](PROJECTION.md) extends the rectangular support theorem to ambient systems and proves the failure-probability bound. The [bulk energy proof](QUANTUM.md) uses these physical operators. [Open work](NEXT.md) includes the annular alternative for thin tori.
