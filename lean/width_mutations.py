#!/usr/bin/env python3
"""Change physical coefficients in temporary files. Require rejection in the named theorem."""
from quantum_mutations import controls

if __name__ == "__main__":
    controls("Variational", [
        ("Frozen", "Frozen.bond_element", "((Δ:ℂ)/2) * bra ψ (sz j φ)",
         "((Δ:ℂ)/4) * bra ψ (sz j φ)", "halve the longitudinal contribution"),
        ("Star", "star_bonds", " + bond Δ (diag x) (north (x+u))", "",
         "omit one shared bond"),
        ("Add", "energy_join", " r - polarized T Δ h :=", " r - 2 * polarized T Δ h :=",
         "subtract the polarized reference twice"),
        ("Width", "trial_energy", "line T Δ μ = m * (ε-μ)", "line T Δ μ = m * (ε+μ)",
         "reverse the field shift"),
        ("Integer", "int_bond", "= (swapSum c i j : ℝ) + Δ", "= 2 * (swapSum c i j : ℝ) + Δ",
         "count each hop twice"),
        ("Result", "heisenberg_if", " < 210/1000", " < 209/1000",
         "tighten the decimal threshold past the witness"),
    ])
