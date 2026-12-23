# How ambiguity is paid for by physical energy

[Main proof](Kagome/Quantum/Ambiguity.lean) · [Sector theorem](Kagome/Quantum/Bulk.lean) · [Counting](COVER.md) · [Plateau](PLATEAU.md)

Write $f,z$ for the sums of the failure and ambiguity counts with weights $|\psi(w)|^2$. Use the [physical color tests](COLOR.md). In particular $Z$ is the sum of two indicators, so both contributions must be covered even when they overlap. Write $E=\langle\psi,K\psi\rangle$, in exchange units. On a finite generated torus with the specified coloring, `Kagome.Quantum.sharp_Q` proves

$$
z\le 46656 E + \frac{27}{2^{110}}(f+z).
$$

This inequality is homogeneous. The vector need not be normalized or supported in one sector. `physical_Q` weakens the two coefficients to $2^{18}$ and $2^{-100}$ to discharge the exact `Kagome.Cover.Qbound` used by the counting argument.

## 1. What is summed?

For a fixed center $y$, ordered pair $a,b$, scale $t$ and radius $r$, a target word passes both colors on the ball of radius $t/2$ and fails to admit a single passing color throughout the larger ball of radius $r$. The two colors are distinct. [Reserve](Kagome/Quantum/Reserve.lean) fixes one occupied up triangle as a reserve and chooses an ordering of the other monitored occupied anchors within $t/4$. The number $n$ of free anchors satisfies $48n\ge t$ and $6n\ge |B_{t/8}|$.

[Embed](Kagome/Quantum/Embed.lean) varies one spin over the three sides of each free triangle. The old side has label 0. Every coordinate outside these triangles, including the reserve, stays fixed. The all-zero ternary word recovers the target. The amplitudes are read from the original state with their complex phases intact.

The two injectivity checks have different domains.

* [Disjoint](Kagome/Quantum/Disjoint.lean) recovers the target word and the ternary labels from the resulting spin word at fixed center, pair and scale. The reserve ensures that failure persists. Thus [leakage](Kagome/Quantum/Mass.lean) bounds the entire group mass by the failed mass at the larger radius.
* [Exterior](Kagome/Quantum/Exterior.lean) recovers an entry charged to a particular up triangle and its erased exterior word. This prevents multiple charges to the same physical row at a fixed center, pair and scale.

[Matrices on the actual triangle](Kagome/Quantum/Modes.lean) identify that row with $\tfrac12|\psi_0+\psi_1+\psi_2|^2$. The three amplitudes are taken with exactly the same exterior. Summing all such up rows is bounded by $E$ since the other local terms are positive.

## 2. Where do the constants come from?

For $t_j=2^{20+j}$ the [ternary estimate](Kagome/Tail.lean) supplies an energy coefficient $6/n$ and a residual coefficient $t_j^{-64}$. [Mass](Kagome/Quantum/Mass.lean) applies it to the physical groups. A row at a fixed up triangle can be reached from several centers. [Volume](Kagome/Quantum/Volume.lean) uses a sixteen-translate cover on the quotient, valid even when large balls wrap. It gives

$$
\frac{6}{n}|B_{t/4}|\le 36\frac{|B_{t/4}|}{|B_{t/8}|}\le576.
$$

The scale sum must also be independent of the system size. [Annuli](Kagome/Quantum/Annuli.lean) records an alert using the erased exterior alone. Scales in the same residue class modulo four are separated by a factor of at least sixteen. Earlier alerts in that class force distinct changed coordinates in the current ternary word. [Budget](Kagome/Quantum/Budget.lean) bounds the row weight by $2^{-p}$, where $p$ counts those earlier alerts. [Rank](Kagome/Quantum/Rank.lean) proves a bound of eight for every finite set of levels by summing four geometric series, allowing missing alerts.

The ordinary scales therefore cost $8\cdot576$ per ordered pair. The additional event with $t=2^{20}$ and $r=3R$ is charged once at weight one. Summing over nine ordered pairs costs $9(8+1)576=46656$.

## 3. Why leakage does not grow with the sample

[Incidence](Kagome/Quantum/Incidence.lean) bounds the total failed mass at radius $r$ by $(2r+1)^2(f+z)$. This is the point to check for a state with just one extra flip. Charging the residual against the whole norm at every center would introduce a volume factor.

[Loss](Kagome/Quantum/Loss.lean) bounds the ordinary loss by $2^{-110-j}$ at $r=2t_j$. The extra event costs at most $2^{-110}$. The sum over each pair therefore costs at most $3\cdot 2^{-110}$. [Account](Kagome/Quantum/Account.lean) sums this over the nine pairs. [Switches](Kagome/Quantum/Switches.lean) proves existence of a finite cutoff covering every switch for a given torus. The constants work at every cutoff. [Ambiguity](Kagome/Quantum/Ambiguity.lean) takes the weighted sum.

## 4. How this feeds the plateau

[Bulk](Kagome/Quantum/Bulk.lean) supplies the quantum input to [Counting](Kagome/Cover/Counting.lean). On a compatible host with shortest period at least $100R$, $R=2^{100}$, the projection and counting bounds apply to the very same state. For every normalized fixed-sector vector,

$$
E\ge \frac{6}{2^{41}\Gamma}(k-q).
$$

Here $\Gamma\ge 1$ is the [fixed square factor](Kagome/Projection/Family.lean) used by `Cover.gamma`. At $k=q+1$, `one_flip` retains the additional nonnegative failure contribution on the left. `extra_energy` converts the bound to $H(3J)-E_{\rm pol}$. The [standalone application](QuantumExamples.lean) works at arbitrary sufficiently large multiples of three in each direction.

## Finite controls

The [small-radius check](quantum_check.py) uses $t=8$ to keep the ternary enumeration inexpensive. This exercises the grouping and row labels below the analytic threshold. It also enumerates all length-16 alert masks, and checks coefficients and a finite prefix of the tail comparison. [Mutation tests](quantum_mutations.py) challenge the row formula, the four residue classes, the volume bound and the one-extra-flip claim. Rejection shows sensitivity of the particular proofs. It does not establish optimality of any constant.

[The exterior check](exterior_check.py) evaluates the weighted inequality on complex amplitudes with integer real and imaginary parts. It checks that each reserved triangle preserves the needed failures. A 52,272-spin example with a single excess flip distinguishes an alert caused by a changed triangle from one caused by erasing the central flip alone. [The Lean applications](ExteriorExamples.lean) restate the ambiguity estimate using actual cardinalities and exhibit a normalized one-extra-flip state on every sufficiently large compatible square.
