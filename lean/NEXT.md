# What to audit next

[Main theorem](Kagome/Plateau/Result.lean) · [Pauli statement](Kagome/Plateau/Pauli.lean) · [Guide](PLATEAU.md)

## Independent interpretation review

The most useful checks involve the meaning of the hypotheses and observables. A reader can start with the last theorem of [Pauli](Kagome/Plateau/Pauli.lean), then unfold the definitions used by [Result](Kagome/Plateau/Result.lean).

1. Derive the kagome nearest-neighbor bond set from the two triangle lists in [Honeycomb](Kagome/Plateau/Honeycomb.lean). Check the three labels, directions, and the relation between the lattice period norm and the physical length convention.
2. Compare [the local matrices](Kagome/Spin/Sites.lean), [the full Hamiltonian](Kagome/Plateau/Pauli.lean) and the convention $S^z=+1/2$ on an empty site. Verify the sign of the field in the all-up, one-flip and fully reversed states.
3. Check the quantifiers of [the thermodynamic statement](Kagome/Plateau/Limit.lean). Verify the induced free boundary, the inactive coordinates and the normalization by $3xy/2$. The limit requires both sides to diverge.
4. Compare the geometry and constants in [the bulk guide](https://github.com/DiscreteAlias/kagome-plateau/blob/f704d4e65b9dfcbbed92cc1976deb43da0c0ddc2/paper/kagome-bulk-guide.pdf) with the Lean proof. The exterior accounting and the padding argument are alternate derivations. A discrepancy with an intermediate line of the guide requires tracing the actual dependency in Lean.

## Next step for the 29-site upper bound

The [nonadjacent certificate](CERTIFICATE.md) is complete. Next, discharge `heisenberg_if` in [Result](Kagome/Variational/Result.lean) using the [118,755-entry Heisenberg vector](width29/heisenberg.i16.gz). Its table contains every five-subset. The general contraction theorem, site ordering, exterior proof and bond schedule apply unchanged. The pair sum is positive for this vector, so all three sums must be recomputed. Split the large tree into smaller prefix subtrees if needed to limit memory, keeping the prefix cross terms in the hopping calculation.

## Separate question about the ground space

In the same periodic regime, prove the reverse inclusion

$$
\ker K\cap\mathcal H_{N/9}
\subseteq \operatorname{span}_{\mathbb C}\{\Phi_0,\Phi_1,\Phi_2\}.
$$

The vectors $\Phi_a$ are `periodicState`. [The crystal proof](Kagome/Plateau/Crystal.lean) gives the forward construction and [independence](Kagome/Plateau/Independent.lean) gives a lower bound of three. An upper bound of three would finish the classification in that regime. A volume-independent spectral gap on the orthogonal complement is stronger and requires a quantitative argument. A classification of infinite-volume states has its own hypotheses.

Other branches include the positive-period annular argument, finite exclusion for shorter compatible tori, and a useful numerical lower bound on the width. None is required for the present bulk result.

For a discrepancy, report the theorem name, the definition under dispute and a minimal failing calculation or mathematical counterexample. Include the Lean version and exact command for build failures.
