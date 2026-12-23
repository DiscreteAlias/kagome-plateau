# A 29-site trial state for the kagome 7/9 plateau

[Read the four-page note](kagome-29-audit-r2.pdf) for the argument. This AI-assisted rederivation checks two proposed upper bounds and provides two extra trial vectors. Independent human review is invited. None of these four inequalities is certified in Lean. This package makes no claim of priority.

**Revision 2 · 23 December 2026.** The opening now credits [Misaki’s §9](https://hexagonmath.org/pdf/2612.06198v1#page=33) directly. Page 3 clarifies the four bonds at a frozen spin shared between clusters. Each of the two triangles contributes two bonds. Each longitudinal term is counted once. A transverse swap annihilates the spin configuration or takes the frozen spin outside the support of the trial state. The frozen spin remains up in both the crystal and the trial product, so its field contribution cancels. The vectors, energy evaluation programs and all four bounds are unchanged. The earlier [v0.9.1 Lean release](https://github.com/DiscreteAlias/kagome-plateau/releases/tag/v0.9.1) concerns the existence of a plateau.

With transverse exchange one, both the finite and bulk widths in [Kou Misaki's conventions](https://github.com/takkyu2/kagome-plateau-lean/blob/dda57e77aa796949feee1fa971b6af60c2a04d8b/Challenge.lean#L115-L130) are bounded above by the smaller of the available trial quotients. Here $L=9,12,15,\ldots$ and $\Delta>-1/2$. Multiply by the positive transverse exchange for field widths in energy units.

| Vector | Constant numerator | Coefficient of Δ | Denominator | Quotient at Δ = 1 |
|---|---:|---:|---:|---:|
| Original, all words | 4043083226 | 1037375469 | 24209798462 | 0.209851341926 |
| Original, no occupied bond | 5967139367 | 0 | 19423135533 | 0.307218129476 |
| Fresh, all words | 241584518004723 | 61997416477268 | 1446782072715343 | 0.209832524336 |
| Fresh, no occupied bond | 355663624979393 | 0 | 1157702278275485 | 0.307215103273 |

The exact bound in each row is (constant numerator + coefficient × Δ) / denominator. The last column is rounded. No eigenvalue approximation enters the inequalities. The second and fourth rows each work throughout the anisotropy range with one constant because their amplitudes vanish on adjacent occupied pairs.

## Run offline

Use Python 3.10 or newer in this directory. No packages are needed for these checks. Run the first one alone for a quick inspection. All four should exit with code zero.

```sh
sha256sum -c SHA256SUMS
python3 small.py
python3 shared.py
python3 audit.py
python3 rebuild.py
```

- [small.py](small.py) stands on its own with the two original amplitude files. It enumerates spin pairs at unit distance in doubled coordinates and visits each exchange once. Compare [small.txt](small.txt).
- [shared.py](shared.py) tests the page 3 boundary count directly from distances. On the 12 × 12 torus the spin at the midpoint between (1,2) and (2,1) has two bonds to A and two to its translate by (2,2). Across the 11 exact tilings with L = 12, 18, …, 72, the check covers 13,629 shared frozen spins. Compare [shared.txt](shared.txt).
- [audit.py](audit.py) evaluates all four vectors, including absolute expectations of the full Hamiltonian on periodic lattices. Compare [expected.txt](expected.txt).
- [rebuild.py](rebuild.py) recreates the two original vectors with integer arithmetic and checks their decompressed bytes. Compare [rebuilt.txt](rebuilt.txt). This step can take several minutes.

The short script treats the diagonal cost per flip as one at saturation after counting four incident bonds. For a separate check of that step, [exact.py](exact.py) keeps the longitudinal field and all unlike bonds, including the 28 outward bonds. It computes the transverse spin swaps, then checks an independent sum of squared triangle amplitudes. The entry labeled “boundary row sum of squares” is the part of that sum on the 14 two-site intersections. It need not vanish. A trial state can hop out of the chosen support.

### From a patch to a torus

[lattice.py](lattice.py) constructs Misaki's oriented triangles on the full torus, maps sites to doubled midpoints, checks the nearest-neighbor graph and extracts the active cluster at L = 9. [periodic.py](periodic.py) recomputes the spin blocks on a triangle. For each tested torus it checks every triangle and bond of the product, then builds the absolute energy from the one- and two-spin expectations. It subtracts the crystal line only after that sum. The tests use single clusters, greedy packings and perfect tilings. They include rotations, translations crossing seams, anisotropy near −1/2 and very large positive anisotropy.

For m copies, the trial energy minus the crystal line is exactly $m(\varepsilon-\mu)$ with $\mu=1+2\Delta-h$. The product has $q+m$ down spins, where $q=L^2/3$. Only the ground energy inequality uses the variational principle. Page 3 gives two arguments for a strictly negative energy density difference at each fixed $\mu>\varepsilon$. The general proof needs the geometry and counting arguments even when the programs pass.

**Controls.** Dropping the exterior longitudinal terms, stripping the signs or counting both swap directions with weight one changes the result. One misplaced bridge makes a triangle touch two factors. Changing a sign in the background ring spoils cancellation. The checker requires each of these deliberate errors to be detected.

## Vector conventions

The two files under `original/` are the exact compressed inputs from `kagome-width-check.zip` with archive SHA-256 `bdf2c63929db73b2c69273339020f42e28eb6464819073c91fe41e947c3797cf`. No program from that archive is called. All four vector files are gzip streams containing signed little-endian integers, 16 bits in `original/` and 32 bits in `fresh/`.

**Original order.** The ring centers are (0,0), (1,1), (−1,2), (0,3). At twice each center add the offsets (1,0), (0,1), (−1,1), (−1,0), (0,−1), (1,−1) in that order. Append bridges (1,1), (−1,2), (1,4), (0,3), (−1,5) in doubled coordinates. Number the sites 0 to 28. Take lexicographically ordered increasing five-tuples, dropping tuples with an occupied bond for the restricted vector. The space sizes are 118,755 and 32,425.

**Original recipe.** Let B be twice the compression at Δ = 1 above polarization at saturation, with the exterior up. Its diagonal is 30 minus the number of unlike bonds, and a legal hop contributes one. Start with the unit vector at (0,3,7,13,19), apply $16I-B$ once and iterate $y_{j+1}=2(16I-B)y_j-225y_{j-1}$. Take $y_{120}$ in the full space or $y_{80}$ in the restricted one. Rescale to maximum absolute value 4096 and round to nearest, with ties toward positive infinity. The filter is just a recipe for producing integers.

**Fresh order.** Sort sites lexicographically by doubled coordinates. A subset has mask equal to the sum of $2^i$ over its new zero-based site indices. Sort by increasing mask, keeping the same restriction for the hard vector. These vectors use a separate search that discovers the five connecting sites by a metric test on a 12 by 12 torus. It builds a real sparse matrix directly from the field and the counts of all unlike bonds. Its random initial vector is unrelated to the polynomial seed.

## Optional search and typesetting

The included fresh vectors suffice. To generate replacements with NumPy and SciPy, choose a new output directory, then check those integers directly.

```sh
python3 search.py my-vectors
python3 audit.py --fresh my-vectors
```

The recorded [search log](search.txt) is for Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. Floating-point output can vary across systems. The alternate-input check enforces the rational thresholds even if the new vectors differ. The Ritz values and residuals are diagnostics. They give no certification of optimality.

To retypeset the PDF, `python3 note.py` uses ReportLab 4.4.10 and the DejaVu Sans, Sans Bold, Sans Mono and Serif TrueType fonts in the Linux system font directory. It writes `rebuilt-note.pdf`.

## Context

- [Misaki, §§7.1 and 9](https://hexagonmath.org/pdf/2612.06198v1) gives the common upper comparison $2-\sqrt{2}$ and explicitly suggests using interstitial sites. This suggestion motivated the 29-site calculation.
- [DiscreteAlias, v0.9.1, main paper §1.3](https://github.com/DiscreteAlias/kagome-plateau/blob/23e2c056ea747e08abacb4cf7a9205afa84a0c19/paper/kagome-79.tex#L168-L175) gives the earlier Heisenberg single-ring comparison $(3-\sqrt5)/2$.
- [Pudleiner and Mielke, §4.2](https://arxiv.org/pdf/1505.03912) and [Drescher and Mielke, §4.1](https://arxiv.org/pdf/1704.03905) discuss interstitial trial states in the related hard-core boson problem. The latter highlights the risk of a decorated cluster touching occupied rings. The five bridges here were chosen to avoid that issue.

These estimates leave open the exact width, the nature of the instability and whether a single-defect energy tends to the edge.
