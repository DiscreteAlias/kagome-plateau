#!/usr/bin/env python3
"""Proof sensitivity controls. Each mutation must fail at the intended theorem."""
from quantum_mutations import controls

if __name__ == "__main__":
    controls("Plateau", [
        ("Cycle", "triangle_cancels", "if lit (src e) then 1 else -1",
         "if lit (src e) then 1 else 1", "remove the alternating sign"),
        ("Pinning", "cost", "J * form (K u v) ψ - (3*J-h)",
         "J * form (K u v) ψ + (3*J-h)", "reverse the field term"),
        ("Slices", "contains", "range (Fintype.card E + 1)", "range (Fintype.card E)",
         "drop the fully reversed sector"),
        ("Boxes", "larger", "3*(x/3+1)", "3*(x/3)", "remove the guaranteed seam")])
