# Reproduce and challenge the calculations

[Overview](../README.md) · [Proof guide](guide.md) · [Paper](../paper/kagome-plateau-review.pdf)

Use Python 3.10 or later from the repository root. There is no install step. A full local run uses one CPU process at a time, writes the regenerated CSV in a temporary directory, and leaves the tracked files alone. On Windows, replace `python3` with `py -3`.

## First run

```sh
python3 reproduce.py
```

Expect eight lines beginning with `PASS` and then `All recorded checks reproduced` with elapsed time. Any failed command, changed paper digest, differing listing or unexpected output produces a nonzero exit. For a shorter check, run `python3 reproduce.py --quick`. This skips the second full enumeration, scalar bounds, adversary and graph tests.

The [workflow](../.github/workflows/verify.yml) runs the full suite on pushes, pull requests and manual dispatch. It requests read-only contents access. The ordinary command above has the same test scope.

## What each command verifies

| Command | Input and result | Location in the paper |
|---|---|---|
| `python3 verify.py` | From scratch, enumerate compatible bases in triangular coordinates. Success prints `No survivors`. | [Appendix B.3](../paper/kagome-plateau-review.pdf#page=21) |
| `python3 checks/periods.py` | From scratch, enumerate sublattices of the color lattice. Produces [stage counts](../records/periods.txt). | [Table 1](../paper/kagome-plateau-review.pdf#page=20) |
| `python3 explain.py --all` | Starting from each of 70 rows, recompute the diameter, degree bounds and decisions by scanning lattice displacements. | [Appendices A.3–B.2](../paper/kagome-plateau-review.pdf#page=17) |
| `python3 checks/physics.py` | Compare all eight triangle columns, test the three crystal products by local cancellations on 72 spins and enumerate the two-flip ring. | Sections 1 and 12.2 |
| `python3 checks/algebra.py` | Compare cut spans with directional constraints 18,077 times on 771 labeled connected graphs. Also test 95 walk inclusions modulo 1,000,003. | Sections 4 and 5 |
| `python3 checks/adversary.py` | Test the rank-one inverse estimate through 128 triangles, an illegal conditioning choice and three overpacked words. | Example 7.2, Section 8 and Remark 10.2 |
| `python3 checks/bounds.py` | Recheck integer and rational comparisons at the two patch scales without floating-point exponentials. | Sections 8–12 |

Only [verify.py](../verify.py) is needed for the computational step of the proof. The numbering below refers to the 20 December 2026 review manuscript. All paths in the commands are relative to the repository root.

## Walk through one case

```sh
python3 explain.py --row 6
```

Rows are numbered from 1 after the CSV header. This is the default example. The basis $(9,0),(3,3)$ has determinant $M=27$, giving $N=81$ spins and $q=9$. A hypothetical zero mode with $k=10$ in this row has period degree $r=3$, residual degree $d=1$ and six marks. Equation (33) gives a total deficit budget of 3.

Three distinct primitive lines have length six. In (39), $m=q-\ell=3$ and $B_*=0$. With the last deduction disabled, the cap for each line is $54/27=2$. Each contributes $3-2=1$, and the budget is exactly exhausted. The three lines are nonaxial, so the strict deduction makes each cap $\lfloor 53/27\rfloor=1$. The resulting deficit is $3(3-1)=6$, which exceeds the budget. The candidate is excluded.

| One-based row | Spins | Why it is instructive |
|---|---:|---|
| 3 | 72 | Two marks would need at least three connected components. |
| 6 | 81 | Three distinct directions have the same length. Merging them would lose the contradiction. |
| 36 | 108 | The first three directions already suffice. The program includes further nonzero contributions, giving an even larger deficit. |

Try `python3 explain.py --row 36`. The printed cap before and after refers to the strict nonaxial deduction in (39). Only lines with positive final deficit are printed.

## Rebuild the trace

```sh
python3 checks/periods.py new-trace.csv
python3 explain.py --trace new-trace.csv --all
```

Choose an unused output path. This example writes a new file. The [reference CSV](../records/trace.csv) holds the 70 candidates that pass the first translated-path test. The first two enumerators do not read this file. The explainer reads lattice and degree data and checks the derived fields, so it cannot detect a missing candidate by itself. The full suite regenerates and compares the entire CSV.

| Fields | Meaning |
|---|---|
| `q, a, b, c` | $N=9q$, $M=3q=ab$. The ambient Hermite basis is $(a,0),(c,b)$. The column `c` is a shear, unrelated to the theorem's positive constant. |
| `r, n, d, ell` | Period degree, center degree $n=q+1-r$, residual degree and number of marks $\ell=n-d$. |
| `diameter, component_lb, B_star` | Quotient graph diameter, lower bound on distance-two components and lower bound on missing predecessors from (38). |
| `first_three_lengths` | Lengths of three shortest primitive period directions, retaining multiplicities. |
| `post_component, post_strict` | A 1 means the candidate is still possible after that step. Seven reach the strict test. Zero survive it. |

The count 13,247 is the number of compatible Hermite bases with $7\le q\le127$ **before** filtering by shortest period. Of these, 12,161 have $s\ge5$. The analytic sum-of-lengths bound leaves 814. None of those numbers is a count of many-body eigenstates.

## Negative controls and limitations

- The sign change in the 72-spin example must spoil exactly two cancellations. This is a local check of the crystal product, with no exact diagonalization of a 72-spin Hilbert space.
- The adversarial test deliberately makes the filter fail by conditioning on the same spins. It separately tests the valid inverse estimate with exact fractions. The displayed window minima are rounded only for reporting. These small windows are flat. The proof in Section 10 treats the actual taper.
- The graph experiment uses modular rank bounds for the cut comparison. The walk tests are small modular examples. Neither experiment proves the general lemmas or verifies the full argument in a proof assistant.
- The two enumerators share the inequalities derived in Appendix A. A flaw in those inequalities could affect both implementations. The [review guide](guide.md) identifies the assumptions to check.

## Rebuild the paper or report a discrepancy

With a full TeX Live installation run the following from the root, keeping the reference PDF untouched.

```sh
mkdir -p build
pdflatex -output-directory=build -interaction=nonstopmode -halt-on-error paper/kagome-plateau-review.tex
pdflatex -output-directory=build -interaction=nonstopmode -halt-on-error paper/kagome-plateau-review.tex
```

The figures and bibliography are embedded in the source. Local rebuilds can have different PDF metadata. The [digests](../paper/SHA256SUMS) identify the distributed copies. Run modified scripts directly for experiments. For a discrepancy, share the git revision, Python version, command, first mismatch, and a minimal input if possible. For a proof objection, identify the first equation or implication you dispute, even if no test fails.
