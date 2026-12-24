# How the 118,755 amplitudes give a width below 0.210

[Endpoint](Kagome/Heisenberg/Result.lean) · [Physical reduction](VARIATIONAL.md) · [Width definitions](Kagome/Variational/Width.lean) · [Worked examples](HeisenbergExamples.lean) · [All 44 bonds](records/heisenberg.csv)

**`Kagome.Isotropic.heisenberg_upper` has only one argument, the nonnegative size index $n$.** In units of transverse exchange, with $L=3(n+3)$ periods in each primitive direction, Lean proves

$$
\max\{w_L(1), w_{\rm bulk}(1)\}
\le r = \frac{5080458695}{24209798462}
\approx 0.20985134192564 < 0.210 .
$$

Here $\Delta=1$ is the spin-1/2 nearest-neighbor Heisenberg model. The field is $h=3-\mu$. The finite width is the supremum of nonnegative $\mu$ for which the ground energy equals the close-packed line. The bulk width takes the supremum of offsets for which the difference **per spin** tends to zero on $L=9,12,15,\ldots$. The result bounds these two quantities from above. It leaves their exact values and the behavior at $\mu=r$ open. Other torus shapes require a separate argument.

## Why a single local vector suffices

The normalized five-flip state replaces four localized magnons. The change in spin-flip number is exactly one. At saturation the trial costs $r$ and lowering the field by $\mu$ changes that cost to $r-\mu$. This already makes the finite ground energy strictly lower than the reference line whenever $\mu>r$ (`finite_gain`).

A single insertion gives a vanishing improvement per spin in the large-volume limit. On even sides, [the tiling proof](Kagome/Variational/Tile.lean) fits one block per 36 spins. The [energy accounting](VARIATIONAL.md) includes all bonds incident to frozen sites. Thus `density_gain` proves

$$
\frac{E_{\min}-(E_\uparrow-\mu N/9)}{N}
\le \frac{r-\mu}{36},\qquad N=3L^2.
$$

For a fixed $\mu>r$ the right-hand side is strictly negative on this unbounded subsequence. The full sequence cannot converge to zero. This is the step that turns a finite trial into a bulk upper bound.

## What the integer certificate says

For a five-subset $S$, write its real integer amplitude as $v_S$. The kinetic sum counts one product for each allowed swap on each internal bond. The coefficient $1/2$ of transverse exchange cancels the two directions of that swap. The pair sum counts one square for each occupied internal bond, including multiple bonds in the same word.

| Quantity | Rule | Value |
|---|---|---:|
| $D$ | Sum of $v_S^2$ | 24,209,798,462 |
| $T$ | Sum of $v_{A\cup\{i\}}v_{A\cup\{j\}}$ with four spectators $A$ off bond $ij$ | −117,005,909,084 |
| $P$ | Sum of $v_S^2$ over $ij\subset S$ | 1,037,375,469 |
| $5D+T+P$ | Saturation numerator at $\Delta=1$ | 5,080,458,695 |

The strict comparison uses $210D-1000(5D+T+P)=3\,598\,982\,020>0$. The [assembled proof](Kagome/Heisenberg/Assembly.lean) gives all three equalities for **the same amplitude function**. Its theorem `certified` supplies the premise of [`heisenberg_if`](Kagome/Variational/Result.lean).

### Check one bond by hand

Use the zero-based site order in [the chart](Kagome/Certificate/Sites.lean) and zero-based lexicographic indices. For sites 0 and 1, the word $\{0,1,6,8,18\}$ has rank 1,184 and amplitude 133. It contributes $133^2=17\,689$ to $P$. For the spectators $\{2,3,6,13\}$, inserting site 0 or 1 gives ranks 2,978 and 20,528 with amplitudes 5 and 2. This contributes $10$ to $T$.

[HeisenbergExamples.lean](HeisenbergExamples.lean) checks these lookups and the zero amplitude at rank 0. The [first row of the bond ledger](records/heisenberg.csv) sums all $\binom{27}{4}=17\,550$ swaps and $\binom{27}{3}=2\,925$ double occupations on this bond. It gives $T_{01}=-2\,211\,318\,042$ and $P_{01}=18\,819\,762$.

## Follow the kernel proof

1. **Data.** [Vector](Kagome/Heisenberg/Vector.lean) builds a closed tree of signed integers. The prefix text stores the occupied branch first. A `B` introduces two branches and a `Z` marks an absent subtree. The integer `0` is a present leaf. All 14,296 zero amplitudes retain their indices.
2. **Coverage.** When $k$ sites are chosen and $m$ are unread, [Scan](Kagome/Heisenberg/Scan.lean) allows omission only if $k>5$ or $k+m<5$. A leaf requires $m=0$, $k=5$ and $|v|\le4096$. [Chunks](Kagome/Heisenberg/Chunks.lean) checks 50 prefixes and joins them in 49 steps, including the count and squared norm.
3. **Indexing.** [Index](Kagome/Heisenberg/Index.lean) proves the present words are precisely the five-subsets of the physical chart. `numbering` is an equivalence with `Fin 118755`. `lexicographic` proves ordering and `lookup` identifies each indexed amplitude with the physical coefficient. In particular, neighboring sites may both be occupied.
4. **Contractions.** [Fast](Kagome/Heisenberg/Fast.lean) traverses a common prefix once. For a swap it splits into two paths at the first endpoint where occupancy differs. [Residue](Kagome/Heisenberg/Residue.lean) proves this evaluation agrees modulo $2^{64}$ with the original signed contraction. [Rows0](Kagome/Heisenberg/Rows0.lean) through [Rows10](Kagome/Heisenberg/Rows10.lean) reduce all 44 hopping and 44 pair targets with `decide +kernel`.
5. **Exact signs.** [Exact](Kagome/Heisenberg/Exact.lean) bounds the absolute value of any length-29 contraction by $2^{29}\cdot4096^2=2^{53}$. Each proposed signed answer satisfies the same bound, so the absolute difference is at most $2^{54}<2^{64}$. Equal residues force exact equality. Lean uses arbitrary-precision naturals for the evaluation. There is no assumption about machine overflow or floating-point error.
6. **Assembly.** [Assembly](Kagome/Heisenberg/Assembly.lean) applies the signed lift to every internal row and the [physical bond schedule](Kagome/Certificate/Batch.lean) to all 72 terms of the 24 incident triangles. The remaining 28 terms meet frozen exterior spins. Their relative hopping and pair terms vanish after the field and longitudinal contributions have been accounted for.

## A consequence for XXZ

For every $\Delta\ge -1/2$, `two_witnesses` combines this vector with the [nonadjacent vector](CERTIFICATE.md). The maximum of the two widths is at most

$$
\min\left\{\frac{4043083226+1037375469\Delta}{24209798462},
           \frac{5967139367}{19423135533}\right\}.
$$

The first expression increases with $\Delta$. Thus `easy_plane` gives the same strict $0.210$ upper bound on the entire closed interval $[-1/2,1]$. This does not assert positive width throughout that interval. The [bulk plateau lower bound](PLATEAU.md) has its own model and size hypotheses.

## Reproduce and challenge the calculation

Run in `lean/` with Python 3.10 or later. The first three commands need no Lean installation.

```sh
sha256sum -c --quiet SHA256SUMS
python3 heisenberg_check.py
python3 heisenberg_rebuild.py
python3 verify.py --fetch --records --jobs 4
lake env lean -DwarningAsError=true HeisenbergExamples.lean
python3 heisenberg_mutations.py
```

Omit `--fetch` with an existing Mathlib cache. Use `--jobs 1` for a lower-memory axiom audit. Large reductions and fresh kernel replay can each take many minutes. The [verifier](verify.py) reports progress during replay.

[heisenberg_rebuild.py](heisenberg_rebuild.py) reconstructs the data literal and the 99 prefix and 88 bond proof blocks using the published file and the non-numerical source templates. It compares all 13 reconstructed files byte for byte. To inspect copies, use `python3 heisenberg_rebuild.py --output ../rebuilt` with a new directory.

[heisenberg_check.py](heisenberg_check.py) enumerates five-subsets directly, flips endpoint bits and compares the resulting ledger with the Lean targets. It also sums the doubled local Hamiltonian on all 24 triangles. Grouping by the occupied sites outside each triangle leaves a fixed number $s$ of flips inside. For $s>0$ each group contributes $(\sum v)^2+(s^2-1)\sum v^2$. The diagonal is $s^2$ in doubled units and distinct local patterns in a group differ by one exchange. The total is **10,160,917,390**, exactly twice the numerator. [Recorded output](records/heisenberg.txt)

With `--records` the verifier also runs `python3 heisenberg_check.py --compiled`. This extracts the compiled constructor data via [DumpWitness](DumpWitness.lean) and compares every mask and amplitude with the original [signed little-endian file](width29/heisenberg.i16.gz). File identity is checked externally. The mathematical theorem depends only on the internal witness and its checked properties.

[Seven deliberate changes](records/heisenberg-mutations.txt) target the coefficient table, a missing adjacent word, modular ambiguity, a sign error, a missing pair term, a tighter cutoff and the anisotropy term. [The test script](heisenberg_mutations.py) uses temporary copies. These are sensitivity tests. Physical interpretation of the Hamiltonian and the width definitions still merits independent review.
