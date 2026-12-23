#!/usr/bin/env python3
"""Build the pinned project and check the proof dependencies reported by Lean."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
TRUSTED = {"propext", "Quot.sound", "Classical.choice"}
TOOLCHAIN = "leanprover/lean4:v4.24.0"
MATHLIB = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
KEY = {"Kagome.Guide.uniformFromModel", "Kagome.Guide.oneExtraFromModel",
       "Kagome.Guide.fieldFromModel", "Kagome.Paper.eq22", "Kagome.Paper.eq23",
       "Kagome.Controls.inhabited", "Kagome.Controls.volumeAtSize",
       "Kagome.Disk.routeFromExpansion", "Kagome.Disk.witnessExcludesPair",
       "Kagome.Disk.polarize", "Kagome.Disk.singleProductSuffices",
       "Kagome.Disk.degreeCap", "Kagome.Disk.Examples.sixSpokes",
       "Kagome.Span.descent_iff", "Kagome.Span.descend", "Kagome.Span.spanning",
       "Kagome.Span.polynomialSpanning", "Kagome.Span.allowed_iff", "Kagome.Span.cutBasis",
       "Kagome.Span.expansionFromFaces", "Kagome.Span.routeOfCycles",
       "Kagome.Span.Grid.gridExact", "Kagome.Span.Grid.gridRegular",
       "Kagome.Span.Grid.gridExpansion", "Kagome.Span.Grid.gridRouting",
       "Kagome.Span.Grid.gridSupport", "Kagome.Span.gridWordSupport",
       "Kagome.Spin.kernelEquiv", "Kagome.Spin.kernel_iff", "Kagome.Spin.gridKernel",
       "Kagome.Spin.shift_identity", "Kagome.Spin.gridEnergy", "Kagome.Spin.gridPhysical",
       "Kagome.Spin.gridGround", "Kagome.Spin.ket_kernel", "Kagome.Spin.gridBlocked",
       "Kagome.Spin.uniform_shift", "Kagome.Spin.gridUniformGround",
       "Kagome.Spin.Tests.bottom_uniform", "Kagome.Spin.Tests.spoke_uniform",
       "Kagome.Projection.gap_first", "Kagome.Projection.selected_first",
       "Kagome.Projection.projection_hermitian", "Kagome.Projection.projection_range",
       "Kagome.Projection.projection_conserves", "Kagome.Projection.embedded_residual",
       "Kagome.Projection.embedded_support", "Kagome.Projection.operator_order",
       "Kagome.Projection.failure_bound", "Kagome.Projection.physical_rectangle",
       "Kagome.Projection.spectral", "Kagome.Projection.family_bound",
       "Kagome.Projection.eigen_floor", "Kagome.Projection.paper_patch",
       "Kagome.Projection.mixed_rectangles", "Kagome.Projection.Periodic.regular",
       "Kagome.Projection.Periodic.exact_overlap", "Kagome.Projection.Periodic.centered_P",
       "Kagome.Projection.Periodic.uniform_rectangle", "Kagome.Projection.Tests.allowed_costs",
       "Kagome.Color.descent", "Kagome.Color.rainbow", "Kagome.Color.star_size",
       "Kagome.Color.balance_raw", "Kagome.Color.signed_balance", "Kagome.Color.signed_witness",
       "Kagome.Color.Lattice.torus_deficit", "Kagome.Color.Lattice.excess",
       "Kagome.Color.absolute_defect", "Kagome.Color.volume_exact", "Kagome.Color.dyadic_switch",
       "Kagome.Color.Bulk.born_deficit", "Kagome.Color.Bulk.born_one_extra",
       "Kagome.Color.Bulk.ActiveBounds", "Kagome.Color.Bulk.average",
       "Kagome.Cover.rigidity", "Kagome.Cover.coverage", "Kagome.Cover.torus_cover",
       "Kagome.Cover.plan_cover", "Kagome.Cover.hole_exact", "Kagome.Cover.physical_rectangle",
       "Kagome.Cover.eight_or_ring", "Kagome.Cover.shortfall", "Kagome.Cover.square_compare",
       "Kagome.Cover.physical_active", "Kagome.Cover.word_D", "Kagome.Cover.physical_D",
       "Kagome.Cover.one_flip_D", "Kagome.Cover.Qbound", "Kagome.Cover.energy_if_Q",
       "Kagome.Quantum.remains", "Kagome.Quantum.count_same", "Kagome.Quantum.unique_word",
       "Kagome.Quantum.physical_charge", "Kagome.Quantum.entry_inj", "Kagome.Quantum.rank_le",
       "Kagome.Quantum.ticket_sum", "Kagome.Quantum.sixteen", "Kagome.Quantum.leakage",
       "Kagome.Quantum.all_loss", "Kagome.Quantum.all_pairs", "Kagome.Quantum.hits_cover",
       "Kagome.Quantum.sharp_Q", "Kagome.Quantum.physical_Q", "Kagome.Quantum.lattice_Q",
       "Kagome.Quantum.one_flip", "Kagome.Quantum.bulk", "Kagome.Quantum.extra_energy",
       "Kagome.Quantum.uniform_bulk", "Kagome.Quantum.lattice_energy"}


def require(ok, msg):
    if not ok:
        raise SystemExit("FAIL  " + msg)


def run(*cmd, capture=False):
    print("+", " ".join(cmd), flush=True)
    if capture and cmd[-1] == "Audit.lean":
        # Printing transitive dependencies can take several minutes. Keep the
        # progress messages separate from the byte-for-byte Lean record.
        start = time.monotonic()
        with subprocess.Popen(cmd, cwd=ROOT, text=True, encoding="utf-8",
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
            while True:
                try:
                    output, _ = proc.communicate(timeout=30)
                    break
                except subprocess.TimeoutExpired:
                    elapsed = round(time.monotonic()-start)
                    print(f"  Axiom audit still running ({elapsed} s).", flush=True)
        result = subprocess.CompletedProcess(cmd, proc.returncode, output)
    else:
        result = subprocess.run(cmd, cwd=ROOT, text=True, encoding="utf-8",
                                stdout=subprocess.PIPE if capture else None,
                                stderr=subprocess.STDOUT if capture else None)
    if result.returncode:
        if capture:
            print(result.stdout)
        raise SystemExit(result.returncode)
    return result.stdout


def inventory():
    """Check the project's simple one-namespace-per-file convention."""
    modules, theorems = set(), set()
    for src in sorted((ROOT / "Kagome").rglob("*.lean")):
        text = src.read_text(encoding="utf-8")
        modules.update(re.findall(r"^import (Mathlib\.\S+)", text, re.M))
        spaces = re.findall(r"^namespace (\S+)", text, re.M)
        require(len(spaces) == 1, f"check namespace in {src.name}")
        for name in re.findall(r"^theorem (\S+)", text, re.M):
            theorems.add(spaces[0] + "." + name)
    audit = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)", audit, re.M)
    require(len(names) == len(set(names)), "duplicate audit entry")
    missing = (theorems | KEY) - set(names)
    require(not missing, f"missing from Audit.lean: {sorted(missing)}")
    return sorted(modules), theorems, names


def check_output(text, names):
    """Require one answer per requested declaration. Reject any unexpected axiom."""
    answers = {}
    for line in text.splitlines():
        if not line.strip():
            continue
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line.strip())
        require(match is not None, f"unexpected Lean output: {line}")
        name, raw = match.groups()
        require(name not in answers, "duplicate result for " + name)
        used = {a.strip() for a in (raw or "").split(",") if a.strip()}
        require(used <= TRUSTED, f"{name} uses {sorted(used - TRUSTED)}")
        answers[name] = used
    require(set(answers) == set(names), "missing or extra axiom reports")
    return set().union(*answers.values())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--fetch", action="store_true", help="download the required Mathlib cache first")
    ap.add_argument("--verbose", action="store_true", help="show every Lean axiom report")
    ap.add_argument("--records", action="store_true", help="compare the Lean records and the exact finite calculations")
    args = ap.parse_args()
    require(shutil.which("lake"), "lake is missing. Install Elan and open a new terminal.")
    require((ROOT / "lean-toolchain").read_text().strip() == TOOLCHAIN, "toolchain file changed")
    lock = json.loads((ROOT / "lake-manifest.json").read_text())
    require([p["rev"] for p in lock["packages"] if p["name"] == "mathlib"] == [MATHLIB],
            "Mathlib revision changed")
    modules, theorems, names = inventory()
    version = run("lean", "--version", capture=True).strip()
    print(version, flush=True)
    require("version 4.24.0," in version, "run from the pinned Elan toolchain")
    if args.fetch:
        run("lake", "exe", "cache", "get", *modules)
    run("lake", "--wfail", "build", "Kagome")
    # Reload the project's compiled declarations into an external-import-only environment.
    project = ["Kagome", *sorted(".".join(p.relative_to(ROOT).with_suffix("").parts)
                                 for p in (ROOT / "Kagome").rglob("*.lean"))]
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "Replay.lean", *project)
    print(f"Checking dependencies for {len(names)} declarations. Progress every 30 s.", flush=True)
    result = run("lake", "env", "lean", "-DwarningAsError=true", "Audit.lean", capture=True)
    if args.verbose:
        print(result, end="")
    used = check_output(result, names)
    print(f"PASS  {len(theorems)} theorems and {len(names)-len(theorems)} supporting definitions audited.")
    print("PASS  Only allowed axioms found (" + ", ".join(sorted(used)) + ").")
    if args.records:
        require(result == (ROOT / "records/axioms.txt").read_text(encoding="utf-8"),
                "axiom report differs from records/axioms.txt")
        view = run("lake", "env", "lean", "-DwarningAsError=true", "Inspect.lean", capture=True)
        require(view == (ROOT / "records/statements.txt").read_text(encoding="utf-8"),
                "Lean output differs from records/statements.txt")
        print("PASS  Axiom and statement records match Lean output.")
        finite = run(sys.executable, "spin_check.py", capture=True)
        require(finite == (ROOT / "records/spin.txt").read_text(encoding="utf-8"),
                "Pauli or support checks differ from records/spin.txt")
        if args.verbose:
            print(finite, end="")
        print("PASS  Exact Pauli and support checks match records/spin.txt.")
        projection = run(sys.executable, "projection_check.py", capture=True)
        require(projection == (ROOT / "records/projection.txt").read_text(encoding="utf-8"),
                "projection or overlap checks differ from records/projection.txt")
        if args.verbose:
            print(projection, end="")
        print("PASS  Exact projection and overlap checks match records/projection.txt.")
        color = run(sys.executable, "color_check.py", capture=True)
        require(color == (ROOT / "records/color.txt").read_text(encoding="utf-8"),
                "color or signed deficit checks differ from records/color.txt")
        if args.verbose:
            print(color, end="")
        print("PASS  Three-color and signed deficit checks match records/color.txt.")
        cover = run(sys.executable, "cover_check.py", capture=True)
        require(cover == (ROOT / "records/cover.txt").read_text(encoding="utf-8"),
                "routing, coverage or shell checks differ from records/cover.txt")
        if args.verbose:
            print(cover, end="")
        print("PASS  Routing, hole coverage and shell checks match records/cover.txt.")
        quantum = run(sys.executable, "quantum_check.py", capture=True)
        require(quantum == (ROOT / "records/quantum.txt").read_text(encoding="utf-8"),
                "amplitude groups or scale budgets differ from records/quantum.txt")
        if args.verbose:
            print(quantum, end="")
        print("PASS  Physical groups and multiscale checks match records/quantum.txt.")
        run("lake", "env", "lean", "-DwarningAsError=true", "QuantumExamples.lean")
        print("PASS  One-extra-flip example on an unbounded family of compatible tori.")
    print("Scope  Physical (Q) proved. Uniform bulk energy proved for systole >= 100 * 2^100.")
    print("       Full plateau and thin-torus results remain outside this verification.")


if __name__ == "__main__":
    main()
