# Reading and revision guide

[Overview](../README.md) · [Manuscript](../paper/kagome-79.pdf) · [Source](../paper/kagome-79.tex) · [Checks](testing.md)

## Formal verification

Start with the [precise scope](../lean/README.md) and the [physical Pauli statement](../lean/Kagome/Plateau/Pauli.lean). [The formal proof guide](../lean/PLATEAU.md) follows the crystal construction, sector decomposition and open-boundary comparison. The notes below also discuss results beyond that scope.

## A shorter route to the bulk question

Start with the [ten-page bulk guide](../paper/kagome-bulk-guide.pdf) and [its three estimates](bulk.md). Page 3 shares the disk argument with the manuscript. Pages 5–6 weight changes on disjoint triangles. Page 8 sums over centers before choosing a single shell. The guide uses its own constants and a large shortest-period hypothesis. It leaves the thin and bounded cases to the paper.

## What the plateau proof needs

Theorem 1 is on page 1. Section 1.3 derives the bulk consequence, assuming the theorem. For the proof itself, read pages 4–21, then Appendix A for the bounded remainder. Appendices B and C can be read separately. The same source contains every proof, figure, arithmetic row and reference.

| Pages | Question to check | Where the dependence ends |
|---|---|---|
| [3–5](../paper/kagome-79.pdf#page=3) | Is the field normalization right? Why does an inadmissible restriction cost energy? | Equations (3)–(6) and the exact zero-energy crystals |
| [6–9](../paper/kagome-79.pdf#page=6) | Which monomials can occur? What survives dropping period variables? | A route for a specified word when the form descends. A degree bound in the other case |
| [10–14](../paper/kagome-79.pdf#page=10) | Can a patch wind? How many faces are lost at its rims? Does full load determine a color? | Equation (8) or disjoint routes with the local conclusion in §4.4 |
| [15–17](../paper/kagome-79.pdf#page=15) | Does charging the same up triangle on many scales cost a logarithmic factor? | Equation (11), proved from (12)–(13) using a fixed exterior word |
| [18–21](../paper/kagome-79.pdf#page=18) | Can choices of different radii change a signed sum? | Equations (14)–(23). The last inequality keeps a positive cost for one extra flip |
| [22–28](../paper/kagome-79.pdf#page=22) | Can a bounded torus have a zero mode at degree q + 1? | Proposition A, proved with short period lists and two diameter tests |
| [29–33](../paper/kagome-79.pdf#page=29) | What happens within the same sector? | Proposition B and (29), restricted as stated to the two large regimes for the full gap |
| [34–35](../paper/kagome-79.pdf#page=34) | Can the event on triangle spins be combined with an exterior condition? | The complementary fixed-block inequalities (30)–(31) |

## The single extra flip

Every flip sends six units to nearby faces. The choice of where to send them may depend on distant spins. In a word of degree q + 1 the signed sum over all anchors is exactly −6 even when every bounded ball passes some color test. Section 2.1 gives such a word. For this reason neither a forbidden-word list nor an allowance of a tiny fixed error per center is enough.

Section 5 controls color disagreements with terms proportional to the energy and to a count of failed tests. Section 6 controls all errors from the varying radii by the support of the signed deficit. Combining them gives (22). In (23) the left side is a fixed multiple of the **total** energy, and the right side is at least six. Its constant is independent of the number of spins.

## How the earlier arguments were combined

| Earlier material | Consolidated treatment |
|---|---|
| Original §§1–2 and variational comparison | §§1–2 derive the positive triangle operator, the field interval, the bulk derivative, the trial upper bound and the determinant estimate. |
| Kernel and cut audit | §§3.1–3.3 retain the rim spins, maximal period degree, shortest-path closure after contracting marks, merged fibers, and the distinction between a nonzero word and a nonzero leading form. |
| Walk and annulus audit | §§3.4 and 4.1–4.3 use separate variables for repeated steps, a strict threshold, the staircase construction, three empty faces per strip, and explicit rim costs. Equation (8) displays both the stronger and the sufficient bound. |
| Local color audit | §§2.1, 4.4–4.5 use the seven up faces. The proof needs an agreeing color, and allows several passing colors. The missing-face example shows why full coverage matters. |
| Original §§8–12 and discrete supplement | §§5–6 use the discrete argument throughout. It fixes exterior projectors before averaging, limits energy multiplicity, holds a routing fixed while changing the radius, and accounts for signed coverage. The older smooth weight argument is unnecessary here. The stronger fixed-block operator filter remains in Appendix C. |
| Original Appendices A–B and finite audit | Appendix A uses the analytic short-list reduction. It recalculates the binary degree budget after restriction, proves the axial prerequisite, and treats ties explicitly. Earlier exhaustive computation is retained only for cross-checks. |
| Neutral audit | Appendix B treats overlaps with deleted product-graph vertices, counts each shared physical row once, and keeps the third amplitude. The outside weight is bounded directly from (22) and the switch estimate. |

## Scope

The large-square argument suffices for the bulk plateau. The extension to every specified finite size requires the zero-mode exclusion. An error confined to Appendix B would affect the neutral-gap claim, with no implication for the plateau proof. The statement about exactly three ground states applies to the two large regimes at fields strictly inside the interval. The main paper leaves the smaller tori open at close packing. At saturation, additional sectors have zero energy.

## Separate review materials

- [Clarifications](clarifications.md) supply intermediate arguments for the 36-page paper, whose source and PDF are unchanged from the version sent for AI review.
- [The three close-packed kagome crystals](../paper/crystals.pdf) proposes a classification of periodic infinite-plane states at maximum zero-energy density. It derives the one-sided saturation limit separately from the width question. The final page states the assumptions needed to go further.
- [Three crystals on finite kagome tori](../paper/tori.pdf) proposes extending the degree-$q$ kernel classification to every allowed torus. It uses the cut and period methods of the main paper. The explicit states on page 6 can be checked on their own. The two new notes have yet to undergo the same scrutiny as the main paper.

## Version history

The original public version is [the December 2026 review manuscript](https://github.com/DiscreteAlias/kagome-plateau/tree/ed46b8878602baca6c7594771d06dc535363b809). Its repository tree was `eeea63f17cc8365f8ed15e49abe6dcc6972877f4`. The two files in the finite reference directory preserve its verifier and trace. Here the constant is $c_*=g/(2^{12}L)$ from the discrete argument. The same project produced the audits, so their agreement leaves common dependencies open to scrutiny. No higher-spin or anisotropic claim is part of this release.
