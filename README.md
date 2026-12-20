# The 7/9 magnetization plateau on kagome

**Can the magnetization stay at exactly 7/9 of saturation over a nonzero range of magnetic fields, even in an infinite lattice?** This repository presents a proposed proof for the nearest-neighbor spin-1/2 kagome Heisenberg antiferromagnet.

[Read the paper (22 pages)](paper/kagome-plateau-review.pdf) · [Follow the proof](docs/guide.md) · [Reproduce the calculations](docs/testing.md) · [LaTeX source](paper/kagome-plateau-review.tex)

**Status** · Research manuscript for independent review. The derivation, writing and tests used AI assistance. The analytic argument has undergone internal scrutiny. It has no independent peer review or formal proof certificate.

## Run it

From the repository root, with Python 3.10 or newer, run

```sh
python3 reproduce.py
```

The suite uses only the standard library and runs offline. A successful run prints `All recorded checks reproduced` and exits with status zero. On Windows use `py -3 reproduce.py`.

| If you have time for one check | Command | What to expect |
|---|---|---|
| See the physics on 72 spins | `python3 checks/physics.py` | All three crystals cancel. Changing one sign breaks two cancellations. |
| Inspect one difficult finite case | `python3 explain.py` | Three period directions force a deficit of 6 against a budget of 3. |
| Run just the proof computation | `python3 verify.py` | `No survivors` from the 65 lines printed in Appendix B.3. |

The programs test the finite enumeration and specific intermediate claims. **The thermodynamic argument is analytic.** Its most important steps still need to be checked by readers.

## What is being claimed?

![A kagome crystal highlights one hexagon in three. Alternating amplitudes on a single hexagon cancel on each adjacent triangle.](docs/crystal.svg)

A magnon here is one spin flip spread over a hexagon. The signs mark amplitudes, so a highlighted hexagon carries **one** flip. At saturation these magnons can fill a crystal without an energy penalty. On 72 sites there are eight such flips. The total spin along the field drops from 36 to 28, giving the ratio 28/36 = 7/9.

The question is what it costs to go further. At field $h=3J$, let $E_k$ be the least energy with $k$ down spins, and let $E_{\rm pol}$ be the all-up energy. With $N=9q$ sites, the proposed bound is

$$
E_k(3J)-E_{\rm pol}(3J)\ \ge\ cJ(k-q),\qquad k>q.
$$

The **same positive constant** must work for one extra flip, for many added together, and for every compatible torus whose shortest period has length at least five in the hexagon-center lattice. Compatibility means the periods preserve its three-coloring.

Lowering the field by less than $cJ$ cannot pay for another flip, even if several bind. This would pin the magnetization throughout $(3-c)J<h<3J$, including in the two-dimensional thermodynamic limit.

## What would this add?

The localized states and the jump at saturation [were known](https://arxiv.org/abs/cond-mat/0108498). [Capponi and collaborators](https://arxiv.org/pdf/1307.0975#page=3) estimated a width of order $0.1J$ by finite-size extrapolation. The proposed advance is a system-size-independent lower bound for every excess sector. The explicit constant is far too small to predict the observed numerical scale. The paper leaves excitations at fixed $k=q$ and the low-field phase diagram open. We make no priority claim.

## Where to challenge the argument

- **Can local tests miss an extra flip?** Yes. [Example 7.2](paper/kagome-plateau-review.pdf#page=8) constructs a word that looks locally perfect everywhere. The quantum filter in Section 8 controls the probability of these configurations.
- **Could small errors grow with the lattice?** [Sections 10–12](paper/kagome-plateau-review.pdf#page=12) compare local assignments to a common reference. Check the failure-probability factor and the sum over distant failures.
- **Could a small torus escape the bound?** [Appendices A–B](paper/kagome-plateau-review.pdf#page=16) reduce that question to an integer calculation. Inspect the [70 cases](records/trace.csv) or run `python3 explain.py --all`.

To report a gap or counterexample, open a GitHub issue with the section or equation, the disputed implication and the smallest example you can give. For a computational mismatch, include the commit, Python version, exact command and first differing line.
