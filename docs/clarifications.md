# Clarifications for the main manuscript

[Main paper](../paper/kagome-79.pdf) · [Proof guide](guide.md) · [Tests](testing.md)

The PDF and TeX of the 36-page paper are frozen at the version used for the AI-assisted review. These supplemental arguments address places where a reader may need more detail. They should be evaluated with the paper. The two companion notes were written later.

## 1. From tori to the magnetization of boxes (§1.3)

A compatible periodic square of side $l$ divisible by three, $l\ge6$, has ground energy per spin $J/6-7h/18$ in the claimed interval, assuming the square version of Theorem 1. Cutting seams alters $O(l)$ exchanges, each of norm $3J/4$. The resulting difference of the two minimum energies is bounded by the norm of the change in Hamiltonian.

Tile a large box with disjoint free squares of fixed side $l$. Delete interactions between squares and bound residual sites and bonds by their individual norms. The boundary remainder has vanishing relative volume at fixed $l$. The total cost per spin of inter-square cuts is $O(1/l)$. Take the box limit first and then let $l$ increase through multiples of three. A boundary perturbation of subextensive norm leaves the limit unchanged.

For any finite-box ground state at $h$ let $m_V$ denote its mean longitudinal spin and $e_V$ the minimum energy per spin. By using the same state as a trial state at both nearby fields,

$$
\frac{e_V(h-\epsilon)-e_V(h)}{\epsilon}\le m_V \le \frac{e_V(h)-e_V(h+\epsilon)}{\epsilon}.
$$

Keep both comparison fields inside the interval. Both bounds tend to $7/18$, giving $7/9$ of saturation. This avoids exchanging a derivative and a limit.

## 2. The cut induction (§§3.1–3.3)

Use the degree in $t$ of $P(z+tv)$ with $z$ variable. For a subspace, use total degree in simultaneous translations. Degree zero along a direction implies invariance. Constants have dimension one. Linear forms have dimension $|D|-1$ for nonempty distinct terminal images. A single terminal supports no positive-degree forms.

At the first nonzero restriction to marks $S$, divide out their coordinate product. For two marks their coordinates are opposite, so homogeneity gives the divisibility directly. Discounting the two endpoint edges reduces each pair cap by two. Splitting paths at internal marks and using commuting directional derivatives imposes the shortest-path closure of those reduced caps. Conversely, discounting an original geodesic bounds the new distance by the original distance minus two. When free edges are contracted, differences within each merged group span the kernel of coordinate summation. Invariance along these differences gives descent to the merged terminals. Lift each residual cut by preimage, avoiding every reserved edge. Multiplying by the removed singleton factors restores the restriction and kills earlier supports. This gives the spanning step. See also [the disk version](../paper/crystals.pdf#page=2).

## 3. Consecutive empty faces (§4.2)

The detour argument must first give at least one empty face on **each** side of the strip. A fully covered side would yield a winding walk among edges incident to marks. Removing backtracking and splitting repeated vertices leaves a winding cycle there, contrary to the period cap. Thus if exactly two empties are adjacent, they are on opposite sides. Alternating sides through every staircase turn would be an unjustified shortcut. The remaining connected covered arc has one color. At every row vertex at least one of its two own-row faces survives, so every row vertex of the covering color is marked. This would cover the alleged empty faces.

## 4. Rim counting (§4.3)

Each rim vertex belongs to two staircase cells and meets one or two triangles in each. Thus the range is two to four. Each triangle has exactly one row edge, so different rim edges account for different faces. A cut meeting a rim crosses its cycle at least twice. These facts are what justify the boundary allowance in (8).

## 5. Event choice, local cases and the signed correction (§§5–6)

Fix the exterior of an up triangle and fill its three spins once, independently of the event center and scale. The sparse interior and the occupied outer annulus used in the scale count must be statements about that same completion. In each residue class of dyadic exponents modulo four, earlier disjoint annuli lie in the last interior. This limits the number of charges before taking an expectation. The exterior projector commutes with the charged triangle. Conditioning on the triangle itself would require a different argument.

In §6.2 one can take the cases in order. Without a seed use the shorter radius and the switch estimate. With a seed and an inadmissible patch use the full radius and the indicator penalty. Otherwise fix a kernel witness with nonzero coefficient on this word. Zero period degree gives a routing. Keep it fixed as the radius varies. Positive period degree in the annulus gives the alternative loss estimate. It is immaterial whether a different witness would also have supplied routes.

Write $n_y$ for the number of selected balls covering $y$ and $\delta_R$ for the maximum fractional shortfall. The exact correction to the normalized ball sum is

$$
\sum_y(1-n_y/V(R))d(y)\ \ge\ -\delta_R\sum_y \max(0,-d(y)).
$$

The deficit vanishes outside the four-step neighborhood of failures and switches. Charging that support preserves the dependence on failures in (22). A fixed error per site would destroy the estimate at $k=q+1$.

## 6. Comparing the finite envelopes (§A.5)

For $Z(q)=2q/3+13q/(9q-24)$ the derivative $2/3-312/(9q-24)^2$ is increasing in this range. Each upper slope below is already smaller than the derivative at its listed start. Use the endpoint inequalities in the paper, with the separate tie for $(7,1)$ at $q=20$.

| Short vector | First $q$ | Upper slope |
|---|---:|---:|
| $(4,4)$ | 16 | $3/8$ |
| $(7,1)$ | 21 | $3/8$ |
| $(5,2)$ | 19 | $3/7$ |
| $(3,3)$ | 18 | $1/2$ |
| $(6,0)$ | 16 | $1/2$ |
| $(4,1)$ | 21 | $3/5$ |

## Dependencies worth distinguishing

The within-sector estimate (25) does not alone give a neutral gap. The outside weight estimate (29) needs (22) **at** $k=q$, including the failure term. Merely assuming the excess-sector statement of Theorem 1 does not supply that term. The main paper addresses the neutral gap in the two large regimes. Extending it to every admissible torus additionally uses the [finite note](../paper/tori.pdf). The plateau argument can stand without either this extension or Appendix B. Appendix C gives another local filter. It is optional for the main proof.
