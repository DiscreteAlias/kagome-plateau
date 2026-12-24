# The 29-site upper bound in Lean

**Status.** Lean proves both upper bounds without numerical assumptions. The [full five-flip witness](HEISENBERG.md) gives the Heisenberg bound below $0.210$. The [nonadjacent witness](CERTIFICATE.md) gives the XXZ bound below $0.308$. External programs check the provenance of both compiled vectors and reproduce both sets of integer sums.

The starting point is the [four-page note and original vectors](https://github.com/DiscreteAlias/kagome-plateau/releases/tag/width-29-v1). The 29-site trial was motivated by [Kou Misaki’s suggestion in Section 9](https://hexagonmath.org/pdf/2612.06198v1#page=33). The [bulk existence proof](https://github.com/DiscreteAlias/kagome-plateau/releases/tag/v0.9.1) is unchanged. This branch uses the same Lean 4.24.0 toolchain and Mathlib revision. Development used AI assistance.

## Fast review

Start with [the Heisenberg and combined bounds](Kagome/Heisenberg/Result.lean) and [the nonadjacent XXZ theorem](Kagome/Certificate/Result.lean). The [general reduction](Kagome/Variational/Result.lean) accepts a certificate for either vector. [Integer.lean](Kagome/Variational/Integer.lean) defines the three sums. Read [Width.lean](Kagome/Variational/Width.lean) to check the ground energy, reference line, supremum, and sequence of sizes.

Run these commands in `lean/`. The standalone integer calculation uses Python 3.10+ and the standard library.

```sh
python3 width_check.py
sha256sum -c --quiet SHA256SUMS
python3 verify.py --fetch --records --jobs 4
python3 width_mutations.py
```

For a populated cache omit `--fetch`. Reduce `--jobs` to 1 for smaller memory use. The ordinary verifier includes the new modules in the build, fresh kernel replay and dependency audit. The last command makes temporary copies, accepts the originals, then requires six targeted changes to fail at their intended theorems. It never edits the sources. [Statements](records/statements.txt) · [Axioms](records/axioms.txt) · [Integer output](records/width.txt) · [Mutation output](records/width-mutations.txt)

## 1. A shared frozen spin

For a complex state $\psi$, `Frozen f ψ` means $\psi(w)=0$ whenever $f\in w$. In [Frozen.lean](Kagome/Variational/Frozen.lean), take any two such states $\psi,\phi$ and distinct sites $f,j$. Then

$$
\langle\psi|(S_f^xS_j^x+S_f^yS_j^y)|\phi\rangle=0,\qquad
\langle\psi|S_f^z S_j^z|\phi\rangle=\tfrac12\langle\psi|S_j^z|\phi\rangle .
$$

The transverse operator may produce a nonzero vector with a down spin at $f$. Its overlap with the original frozen subspace vanishes. The field at $f$ contributes $-h/2$ to the energy of a normalized state, exactly as in the polarized reference. No factorization of the rest of the wave function is needed.

[Star.lean](Kagome/Variational/Star.lean) filters the actual full periodic exchange by incidence. For the diagonal spin joining $x+u$ to $x+v$, `star_bonds` extracts two bonds from each incident triangle and `frozen_star` evaluates all four. For nonzero steps the four neighbours are distinct. The direct incidence proof requires no large-period hypothesis.

[Square.lean](Kagome/Variational/Square.lean) specializes to $L=12$, the blocks at $(0,0)$ and $(2,2)$, and the midpoint of $(1,2)$ and $(2,1)$. The shared spin is outside both supports. Its four neighbours belong two to each support. `missing_bond12` proves that discarding the fourth bond at $\Delta=1$ changes the vacuum expectation by exactly $1/4$. The omission is detectable even on a state with zero transverse exchange.

[width_check.py](width_check.py) also evaluates all 864 bonds of this torus for a product of two complex, internally correlated two-spin factors, using exact integer arithmetic and rational normalization. Three different parameter choices give the predicted sum. A negative control assigns two occupied sites on a common bond to separate factors. Their supports are disjoint, yet ignoring the connecting bond gives an error of exactly 2 when $\Delta=2$.

## 2. Energy accounting

Transverse exchange is one. For $V$ spins, $n_i=1/2-S_i^z$, and $h=1+2\Delta-\mu$, write $H=E_{\uparrow} I+R$ with

$$
E_{\uparrow}=V(\Delta-h)/2,\qquad
R=\sum_{\langle i,j\rangle}(S_i^x S_j^x+S_i^y S_j^y+\Delta n_i n_j)+(h-2\Delta)\sum_i n_i.
$$

[XXZ.lean](Kagome/Variational/XXZ.lean) proves the operator identity before any site is frozen and identifies $H(1,h)$ with the released Heisenberg operator at $J=1$. Each spin is counted in two triangles. This is where all longitudinal boundary shifts enter, including on bonds from an active site to an up spin. At saturation the linear term is one per down spin.

[Product.lean](Kagome/Variational/Product.lean) constructs the global state in the down-spin basis. For disjoint active sets $X,Y$ the inputs are extended by the up state elsewhere and

$$
(\psi\otimes\phi)(w)=\psi(w\cap X)\phi(w\setminus X).
$$

A bijection on subsets proves inner-product factorization. [Factor.lean](Kagome/Variational/Factor.lean) and [Add.lean](Kagome/Variational/Add.lean) use the hypothesis `Apart` that no triangle meets both active sets. For arbitrary, possibly unnormalized, inputs the relative quadratic form obeys

$$
R[\psi\otimes\phi]=R[\psi]\|\phi\|^2+R[\phi]\|\psi\|^2 .
$$

In particular the absolute energy of two normalized factors is $H[\psi]+H[\phi]-E_{\uparrow}$. A bond between two active factors would invalidate the argument. Frozen neighbours may be shared freely. [Assembly.lean](Kagome/Variational/Assembly.lean) proves the product amplitudes, support, unit norm, flip sector and energy for an arbitrary finite family, including the empty family.

## 3. The very same finite patch on every torus

Use the triangular steps $u=(1,0),v=(0,1)$ and center steps $a=u+v$, $b=2v-u$. The four centers are $0,a,b,a+b$. In [Blocks.lean](Kagome/Variational/Blocks.lean) each of the six ring sites and each of the five internal bridges can only touch faces with an assigned center in its own block. A triangle has at most one center of the chosen color. Thus disjoint monochromatic center sets imply `Apart`, including across seams.

[Plane.lean](Kagome/Variational/Plane.lean) computes the patch on $\mathbb Z^2$ using kernel reduction. It has 29 active spins, 24 incident triangles, 72 distinct oriented bond entries, 44 internal bonds, 28 outward bonds and 14 exterior neighbours. [Chart.lean](Kagome/Variational/Chart.lean) proves injectivity on the patch and every neighbour and on its incident faces when $L\ge9$. The offset may be arbitrary. [Lift.lean](Kagome/Variational/Lift.lean) transports amplitudes and matrix elements. [Transfer.lean](Kagome/Variational/Transfer.lean) proves that all other triangles have zero relative interaction and recovers the isolated cost from the fixed finite sums.

For comparison with [Misaki’s conventions](https://github.com/takkyu2/kagome-plateau-lean/blob/dda57e77aa796949feee1fa971b6af60c2a04d8b/Challenge.lean), the coordinate correspondence is below. The two projects use different Lean representations of the vector space. This correspondence is an interpretation guide. A cross-project equivalence theorem has not been checked.

| Here | Directed endpoints | Site in the comparison convention |
|---|---|---|
| `east z` | $z\to z+u$ | $(z,0)$ |
| `north z` | $z+v\to z$ | $(z+v,1)$ |
| `diag z` | $z+u\to z+v$ | $(z+u,2)$ |

Our triangle $(z,\mathrm{false})$ corresponds to $(z,\mathrm{true})$ there. Our triangle $(z,\mathrm{true})$ corresponds to $(z+v,\mathrm{false})$ there.

## 4. Why the finite input gives a thermodynamic statement

[Local.lean](Kagome/Variational/Local.lean) and [Positive.lean](Kagome/Variational/Positive.lean) derive positivity at saturation down to $\Delta=-1/2$. The extremal triangle is a sum of squared norms using the raising operator for zero or one flip and the lowering operator for two or three. This supplies agreement at $\mu=0$, so the sets used in the suprema are nonempty.

[Rings.lean](Kagome/Variational/Rings.lean) proves that any collection of remaining color-zero rings supplies one flip per ring at zero saturation cost. [Packing.lean](Kagome/Variational/Packing.lean) combines them with $m$ five-flip blocks of isolated cost $\varepsilon$. Replacing four ordinary magnons by five gives $q+m$ down spins, where $q=V/9$. The exact field-shift identity is

$$
H[\Psi]-\left(E_\uparrow-\mu q\right)=m(\varepsilon-\mu).
$$

[Width.lean](Kagome/Variational/Width.lean) takes the minimum over the full normalized complex spin space and proves it agrees with the supremum of all quadratic lower bounds. For every $L=3(n+3)$, one block excludes finite agreement at any $\mu>\varepsilon$. On even sides [Tile.lean](Kagome/Variational/Tile.lean) uses the four distinct parity classes of the center offsets to tile with $m=V/36$ blocks. The ground energy minus the reference, divided by $V$, is then at most $(\varepsilon-\mu)/36<0$ on arbitrarily large sides. Convergence to zero along the full sequence is impossible. No assumption about convexity, sector gaps or existence of a limit at other offsets is needed.

## 5. The two integer witnesses

The reduction needs one integer coefficient function with all three indicated sums. The support and five-flip restriction are built into `coeff5`. All 72 bond terms are represented, including the terms that vanish outside the patch. $D$ sums squared amplitudes over five-site subsets. $T$ uses four spectators and the two possible occupied endpoints of a bond, counting the swap once. $P$ sums squared amplitudes over occupied pairs. The quotient is $(5D+T+\Delta P)/D$.

| Original witness | $D$ | $T$ | $P$ | Conclusion and Lean status |
|---|---:|---:|---:|---|
| Heisenberg (proved) | 24,209,798,462 | −117,005,909,084 | 1,037,375,469 | $\max(w_L(1),w(1))\le5080458695/24209798462<0.210$ |
| No adjacent pair (proved) | 19,423,135,533 | −91,148,538,298 | 0 | $\max(w_L(\Delta),w(\Delta))\le5967139367/19423135533<0.308$ for $\Delta\ge-1/2$ |

[width_check.py](width_check.py) verifies the two compressed input digests and evaluates these sums directly. Files under [width29](width29/) are byte copies of the two `original/` files in `width-29-v1`. The order consists of the centers $0,a,b,a+b$, each with the six entries in `ring` order, then the five entries in `bridges` order. Signed little-endian 16-bit amplitudes follow lexicographic five-subsets. The second file omits adjacent pairs, whose coefficients are zero.

For the full vector, [Index](Kagome/Heisenberg/Index.lean) proves the indexing of all 118,755 five-subsets and [Assembly](Kagome/Heisenberg/Assembly.lean) supplies the signed sums. The [guide](HEISENBERG.md) explains the exact residue calculation, the positive pair term and the combined estimate for XXZ.

For the nonadjacent vector, [Order](Kagome/Certificate/Order.lean) proves the indexing bijection and [Result](Kagome/Certificate/Result.lean) supplies the certificate. The [walkthrough](CERTIFICATE.md) explains the high-first traversal, the four-spectator identity and the relation to the distributed bytes. The sharper alternative vectors in the note are outside this package.
