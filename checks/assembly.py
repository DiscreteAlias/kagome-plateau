"""Exact checks at the interfaces between the arguments in the paper.

These checks substitute scalar inequalities, conditional on geometric and
operator lemmas. The number g never has to be represented as a Python value.
"""
from fractions import Fraction as F
from pathlib import Path
import re


def require(ok, why):
    if not ok:
        raise ValueError(why)


def manuscript():
    source = (Path(__file__).resolve().parents[1] / "paper" / "kagome-79.tex").read_text(encoding="utf-8")
    labels = re.findall(r"\\label\{([^}]+)\}", source)
    require(len(labels) == len(set(labels)), "duplicate equation label")
    require(set(re.findall(r"\\eqref\{([^}]+)\}", source)) <= set(labels), "equation reference")
    sections = set(re.findall(r"\\topic\{([^}]+)\}", source)) | {"1.1"}
    require(set(re.findall(r"\\(?:loc|nav)\{([^}]+)\}", source)) <= sections, "section reference")
    require(set(re.findall(r"\\cite\{([^}]+)\}", source)) and
            {key for group in re.findall(r"\\cite\{([^}]+)\}", source) for key in group.split(",")} ==
            set(re.findall(r"\\bibitem\{([^}]+)\}", source)), "bibliography")
    compact = re.sub(r"\s+", "", source)
    for claim in (
        r"\tau=2^{128}", r"h_0=1024", r"P=\tau^{32}", r"C=P^8", r"L=2^{40}C^2",
        r"g=(100L)^{-2^L}", r"c_*=\frac{g}{2^{12}L}",
        r"b_i=b_0+4\taui", r"\varepsilon=2^9\tau^{-256}",
        r"\alpha_R=2^{-8}\tau^{-2}", r"\alpha_R=2^{-16}/P",
        r"2^{13}(L/g)\langleK\rangle\ge6+(\alpha_R/32)\E|\cF|\ge6",
        r"\dist(\psi,\X)^2\le7E+8o", r"B=\frac{2^{20}L}{g\underline\alpha}"
    ):
        require(claim in compact, "check printed expression " + claim)
    print("Manuscript cross-references, bibliography and selected printed constants agree.")


def propagation():
    tau = 2**128
    P = tau**32
    L = 2**40 * P**16
    amin = F(1, 2**16 * P)
    eps = F(2**9, tau**256)
    # Treat x = (L/g) E as the energy coordinate, so E <= x/L.
    # (11) has z <= eps*(f+z) + 2^36*E. Leave the division exact.
    z_f = eps / (1 - eps)
    z_x = F(2**36, L) / (1 - eps)
    for alpha in (F(1, 256*tau*tau), amin):
        f_cost = alpha/16 - 2**22*z_f
        x_cost = 2**12 + 2**22*z_x
        require(f_cost >= alpha/32 and x_cost <= 2**13, "absorption")
        # For e >= 1 extra flips, 6e <= 2^13 x.
        require(F(6, 2**13) >= F(1, 2**12), "one-spin slope")
        # k=q on the large regimes. Reinsert z before dropping f.
        outside = (1+z_f)*x_cost/f_cost + z_x
        require(outside <= 2**20/amin, "neutral outside weight")
    # A_q decreases for q >= 7. Evaluate its largest possible value.
    A7 = (1+F(2,7))*(1+F(2,6))
    require(A7 == F(12,7) and 4*A7 <= 7 and 4*A7+1 <= 8, "neutral compression")
    # A negative control. Adding even a small positive multiple of M to
    # the allowance on the right permits x=0, e=1 on sufficiently large squares.
    side = 3*2**24
    require(F(side*side, 2**40) >= 6, "extensive error control")
    print("Both regimes, the one-flip constant and the neutral outside-weight coefficient passed.")
    print("Negative control: an additive 2^-40 per center permits one excess flip at zero cost.")


if __name__ == "__main__":
    manuscript()
    propagation()
