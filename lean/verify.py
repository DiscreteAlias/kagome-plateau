#!/usr/bin/env python3
"""Build the pinned project and check the proof dependencies reported by Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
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
       "Kagome.Quantum.physical_Q", "Kagome.Quantum.uniform_bulk", "Kagome.Quantum.extra_energy",
       "Kagome.Plateau.from_guide", "Kagome.Plateau.field_shift", "Kagome.Plateau.ground_kernel",
       "Kagome.Plateau.three_states", "Kagome.Plateau.all_minimizers", "Kagome.Plateau.independent",
       "Kagome.Plateau.seam", "Kagome.Plateau.periodic_plateau", "Kagome.Plateau.open_plateau",
       "Kagome.Plateau.seven_ninths", "Kagome.Pauli.spin_half_plateau",
       "Kagome.Pauli.periodic_selfadjoint", "Kagome.Pauli.induced_selfadjoint",
       "Kagome.Variational.Certificate", "Kagome.Variational.finiteWidth",
       "Kagome.Variational.bulkWidth", "Kagome.Variational.both_widths",
       "Kagome.Variational.frozen_star", "Kagome.Variational.energy_join",
       "Kagome.Variational.heisenberg_if", "Kagome.Variational.xxz_if",
       "Kagome.Local29.witness", "Kagome.Local29.numbering", "Kagome.Local29.lookup",
       "Kagome.Local29.rank_bijective", "Kagome.Local29.sums", "Kagome.Local29.certified",
       "Kagome.Local29.xxz_upper", "Kagome.Local29.xxz_closed",
       "Kagome.Isotropic.stateTree", "Kagome.Isotropic.chunk", "Kagome.Isotropic.signed",
       "Kagome.Isotropic.numbering", "Kagome.Isotropic.rank_bijective", "Kagome.Isotropic.lookup",
       "Kagome.Isotropic.sums", "Kagome.Isotropic.certified", "Kagome.Isotropic.heisenberg_upper",
       "Kagome.Isotropic.below_210", "Kagome.Isotropic.two_witnesses",
       "Kagome.Isotropic.finite_gain", "Kagome.Isotropic.density_gain"}


def require(ok, msg):
    if not ok:
        raise SystemExit("FAIL  " + msg)


def run(*cmd, capture=False):
    print("+", " ".join(cmd), flush=True)
    if "Replay.lean" in cmd or (capture and Path(cmd[-1]).name.startswith("Audit")
                                and cmd[-1].endswith(".lean")):
        # Keep progress messages outside the byte-for-byte Lean records.
        label = "Kernel replay" if "Replay.lean" in cmd else Path(cmd[-1]).name
        start = time.monotonic()
        with subprocess.Popen(cmd, cwd=ROOT, text=True, encoding="utf-8",
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
            while True:
                try:
                    output, _ = proc.communicate(timeout=30)
                    break
                except subprocess.TimeoutExpired:
                    elapsed = round(time.monotonic()-start)
                    print(f"  {label} still running ({elapsed} s).", flush=True)
        if not capture:
            print(output, end="", flush=True)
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


def audit(names, jobs):
    """Use one Lean invocation by default. Optional parallel files retain report order."""
    command = ("lake", "env", "lean", "-DwarningAsError=true")
    if jobs == 1:
        return run(*command, "Audit.lean", capture=True)
    source = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    directives = [s for s in source.splitlines() if s.strip() and not s.startswith("--")]
    require(directives == ["import Kagome"] + ["#print axioms " + n for n in names],
            "Audit.lean has extra directives. Use --jobs 1 to run it directly.")
    # Consecutive chunks keep each raw line intact. Leave a fresh environment for
    # each import. Each chunk is also checked independently for unexpected axioms.
    with TemporaryDirectory(dir=ROOT / ".lake") as directory:
        def chunk(i):
            group = names[i*len(names)//jobs:(i+1)*len(names)//jobs]
            path = Path(directory) / f"Audit{i+1}.lean"
            path.write_text("import Kagome\n"+"".join(
                "#print axioms "+name+"\n" for name in group), encoding="utf-8")
            report = run(*command, str(path), capture=True)
            check_output(report, group)
            print(f"  Axiom batch {i+1}/{jobs} complete.", flush=True)
            return report
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            return "".join(pool.map(chunk, range(jobs)))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--fetch", action="store_true", help="download the required Mathlib cache first")
    ap.add_argument("--verbose", action="store_true", help="show every Lean axiom report")
    ap.add_argument("--records", action="store_true", help="compare the Lean records and the exact finite calculations")
    ap.add_argument("--jobs", type=int, choices=range(1, 9), default=1,
                    help="split axiom reporting into 1 to 8 simultaneous Lean processes")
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
    print(f"Checking dependencies for {len(names)} declarations with {args.jobs} worker(s).", flush=True)
    result = audit(names, args.jobs)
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
        for tag in ("quantum", "exterior", "plateau"):
            actual = run(sys.executable, tag+"_check.py", capture=True)
            path = "records/"+tag+".txt"
            require(actual == (ROOT / path).read_text(encoding="utf-8"),
                    f"{tag} checks differ from {path}")
            if args.verbose:
                print(actual, end="")
            print(f"PASS  {tag.capitalize()} checks match {path}.")
            run("lake", "env", "lean", "-DwarningAsError=true", tag.capitalize()+"Examples.lean")
            print(f"PASS  {tag.capitalize()} applications elaborated.")
        observed = run(sys.executable, "width_check.py", capture=True)
        require(observed == (ROOT / "records/width.txt").read_text(encoding="utf-8"),
                "external width check differs from records/width.txt")
        if args.verbose:
            print(observed, end="")
        print("PASS  External 29-site calculations match records/width.txt.")
        table = run(sys.executable, "certificate_check.py", "--compiled", capture=True)
        require(table == (ROOT / "records/certificate.txt").read_text(encoding="utf-8"),
                "witness comparison differs from records/certificate.txt")
        if args.verbose:
            print(table, end="")
        print("PASS  Compiled Lean witness and ordered signed coefficients match the original.")
        trial = run(sys.executable, "heisenberg_check.py", "--compiled", capture=True)
        require(trial == (ROOT / "records/heisenberg.txt").read_text(encoding="utf-8"),
                "Heisenberg comparison differs from records/heisenberg.txt")
        if args.verbose:
            print(trial, end="")
        print("PASS  All 118,755 Heisenberg entries and 89 integer rows independently matched.")
    print("Scope  Physical 7/9 plateau for compatible tori with systole >= 100 * 2^100.")
    print("       Open rectangles as both sides grow. No exact ground-space count claimed.")
    print("       Square-period widths on L = 9, 12, ... and bulk along that sequence.")
    print("       XXZ below 0.308 for Delta >= -1/2 and below 0.210 for -1/2 <= Delta <= 1.")


if __name__ == "__main__":
    main()
