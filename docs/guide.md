# A guide to the argument

[Overview](../README.md) · [Paper](../paper/kagome-plateau-review.pdf) · [Verification](testing.md)

There are two logical routes through the paper. Sections 1–12 establish the slope for sufficiently large tori, including long thin ones. Large compatible squares already give the two-dimensional bulk statement. Appendices A and B extend the same constant to the remaining finite tori. If the enumeration failed, that would put the all-sizes extension in question. The argument on large squares would still need to be assessed on its own merits.

## The energy comparison

Let $J>0$ denote the exchange, $h$ the magnetic field and $k$ the number of down spins. The saturated state has magnetization $N/2$. At $q=N/9$ the magnetization is $N/2-N/9=7N/18$. Divide by $N/2$ to obtain $7/9$.

The key dimensionless quantity is the minimum energy per additional spin flip,

$$
\inf_{T,\ k>q(T)}
\frac{E_k(3J)-E_{\rm pol}(3J)}{J(k-q(T))}.
$$

Theorem 1 asserts this infimum is strictly positive. Even if every individual finite system has a positive cost, the infimum could in principle vanish as the size grows. And even a bound for the first added flip would leave open the possibility of binding many of them.

Write $\delta=3J-h$. Relative to a filled crystal, a state with fewer flips costs at least $\delta(q-k)$. The proposed theorem gives a cost at least $(cJ-\delta)(k-q)$ for more flips. Both margins are positive for $0<\delta<cJ$. The thermodynamic step in [Section 1.1](../paper/kagome-plateau-review.pdf#page=2) passes to the energy density and takes its field derivative inside this open interval.

## Four questions for a referee

| Question | Argument to inspect | What would invalidate it? |
|---|---|---|
| Can an allowed word avoid a six-vertex cost? | [Sections 3–6, pp. 4–7](../paper/kagome-plateau-review.pdf#page=4) | A polynomial obeying the distance constraints outside the cut span, a failure of the walk bound, or an annulus escaping both alternatives. |
| How can a word pass every local test and still be overfilled? | [Example 7.2 and Lemma 7.3, pp. 8–9](../paper/kagome-plateau-review.pdf#page=8) | No contradiction arises from multiple colors passing. The lemma needs at least one color agreeing with the routing. |
| Does the quantum estimate survive conditioning? | [Lemma 8.1 and Proposition 8.2, pp. 9–10](../paper/kagome-plateau-review.pdf#page=9) | Using an exterior event that reads even one spin in the chosen block voids the argument. Check each fixed event before taking the union. |
| Can a small boundary error hide one extra magnon? | [Sections 9–12, pp. 11–15](../paper/kagome-plateau-review.pdf#page=11) | Any uncompensated positive error per unit volume can overwhelm a single excess flip. Check the factors in (18), (27), (30) and (31). |

### 1. Convert amplitudes into disjoint curves

At saturation the energy relative to the polarized state is a sum of positive triangle terms. Their zero-energy conditions are linear cancellation and absence of double occupancy on a triangle. Square-zero edge variables encode these constraints. A disk has no periods. Lemma 4.1 expresses the relevant polynomials as sums of products of disjoint cuts. For each nonzero word, at least one product supplies curves through all its occupied spins. This allows interference between the quantum amplitudes.

A cylinder can carry a winding term. The walk bound and the marked-star count imply a loss of available vertices in that case. The argument needs a quantitative loss including the ends of the cylinder.

### 2. Try the counterexample

Start with a matching of two center colors A and B. Switch the occupied edges along an alternating path and leave one extra edge. Only an A center at one end and a B center at the other end see a double occupation. Separate the ends enough and any fixed ball can be completed to a legal crystal of at least one color. The third color never occurs on an occupied edge.

This defeats any proof relying only on forbidden finite words. An actual quantum state must also satisfy the triangle cancellation equations. In a fixed flip-count block on disjoint up triangles, the single-type event selects at most one local basis word. The inverse-operator estimate in Lemma 8.1 gives the factor $2(2/3)^m$ for at least $m$ flips. Four predetermined balls allow three witnesses of color failure to remain outside at least one of them.

### 3. Account for every unit of mass

Each flip sends six units to nearby honeycomb vertices. There are $6q$ such vertices, so one excess flip gives six more units than capacity. The local routings may disagree on overlaps. The proof assigns one common reference to the measured word, then compares each local choice with it.

The reference **can depend on distant spins**. Only the reach of each contribution is bounded. Summing the weighted deficit over all translations gives exactly $-6W(k-q)$ for a fixed word. A word with one excess flip has mean deficit per center $-6W/M$, which tends to zero as $M$ increases at fixed patch size. This explains the need for two controls.

- Near a failure, the exponentially small error carries the probability of a failure. The patch energy controls inadmissible words.
- Far away, a change of color weights costs a factor proportional to $R/d$ at distance scale $d$. Across $d=8R,16R,32R,\ldots$, these factors sum to $1/4$.

The result is an error proportional to the energy after a positive failure term absorbs the residual exponential losses.

### 4. Separate the finite calculation

For tori outside the analytic size regimes the number of spins is bounded by an absolute constant. A nonzero kernel form above $q+1$ contracts to a nonzero one at $q+1$. Thus it suffices to exclude a zero mode at $q+1$. Integrality gives a positive lower bound for the remaining bounded matrices. This is where the extremely small explicit constant enters.

Appendix A derives necessary inequalities for a hypothetical form on any compatible torus. All $q\ge128$ are excluded analytically. The remaining calculation enumerates **lattices and polynomial degree data**. It never diagonalizes the many-body Hamiltonian. The [worked example](testing.md#walk-through-one-case) shows how a single candidate fails.

## Scope and provenance

The proof concerns a zero-temperature field interval in the ideal spin-1/2 nearest-neighbor model. It does not give a neutral spectral gap inside the crystal sector, count all crystal ground states, address finite-temperature order or resolve the low-field kagome problem. The paper's [references](../paper/kagome-plateau-review.pdf#page=22) distinguish the earlier localized-magnon, loop-gas and numerical results from the present claim. The supporting checks use the same mathematical reductions as the manuscript. A successful run cannot replace independent review of those reductions.
