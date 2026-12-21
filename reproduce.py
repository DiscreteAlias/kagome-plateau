#!/usr/bin/env python3
"""Run the recorded checks offline. Standard library, Python 3.10+."""
from argparse import ArgumentParser
from difflib import unified_diff
from hashlib import sha256
from pathlib import Path
from subprocess import run
from time import perf_counter
import sys

ROOT = Path(__file__).resolve().parent
# Ordered from faster to slower, so the smoke checks finish first.
TESTS = {
    "physics": ("physics/physics.py", "Triangle matrix, 72-spin crystal and ring trial state"),
    "assembly": ("assembly.py", "Manuscript references and energy coefficients"),
    "filter": ("energy/filter.py", "Fixed-block filter and conditioning control"),
    "energy": ("energy/check.py", "Exterior projections, scales and one-extra-flip examples"),
    "small": ("finite/small.py", "Appendix A, all short-range candidates without using the lists"),
    "certificate": ("extensions/certificate.py", "Two states outside the disjoint-loop span"),
    "crystals": ("extensions/crystals.py", "Periodic crystal note, local geometry and exact probabilities"),
    # The root runner handles integrity. The standalone verifier checks its own five files.
    "bulk": ("bulk/verify.py --working-copy", "Bulk guide, algebraic implications, exterior weights and shared radius"),
    "shapes": ("extensions/shapes.py", "Distinguish the two 72-spin samples by the center counts"),
    "torus": ("extensions/torus.py", "Two neutral enumerations and all 12 small torus labels"),
    "exact": ("extensions/exact.py", "Signed integer elimination including two bases for the 72-spin comparison"),
    "loops": ("extensions/loops.py", "Disjoint loop configurations and signed ranks"),
    "finite": ("finite/verify.py --full", "Appendix A, full lattice ledger, placements and direct algebra"),
    "geometry": ("geometry/verify.py --full", "Cuts, routes, annuli, walks and local color tests"),
    "neutral": ("neutral/verify_neutral.py --full", "Appendix B, product graphs and full physical-row counts"),
}


def verify_manifest():
    entries = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = (ROOT / name).resolve()
        if path in entries or ROOT not in path.parents or not path.is_file():
            raise ValueError("Missing, duplicated or invalid file " + name)
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError("Distributed file has changed: " + name)
        entries[path] = digest
    needed = [ROOT / "paper" / ("kagome-79." + suffix) for suffix in ("pdf", "tex")]
    needed += list((ROOT / "checks").rglob("*.py")) + list((ROOT / "checks").rglob("*.csv"))
    needed += [ROOT / "records" / (name + ".txt") for name in TESTS]
    needed.extend((ROOT / "paper" / (name + ext)) for name in ("crystals", "tori", "kagome-bulk-guide") for ext in (".pdf",".tex"))
    needed.extend([ROOT / "reproduce.py", ROOT / "docs" / "bulk.md"])
    if not set(needed) <= entries.keys():
        raise ValueError("Incomplete manifest")
    print(f"PASS  {len(entries)} distributed files match SHA256SUMS", flush=True)


def execute(name, verbose):
    command, title = TESTS[name]
    relative, *options = command.split()
    program = ROOT / "checks" / relative
    print(f"RUN   {name} | {title}", flush=True)
    check = run([sys.executable, "-B", "-E", "-s", "-X", "utf8", str(program), *options],
                cwd=program.parent, capture_output=True, text=True, encoding="utf-8")
    if check.stderr:
        print(check.stderr, file=sys.stderr, end="")
    if check.returncode:
        print(check.stdout, end="")
        raise RuntimeError(f"{name} returned {check.returncode}")
    expected = (ROOT / "records" / (name + ".txt")).read_text(encoding="utf-8")
    if check.stdout != expected:
        print("".join(unified_diff(expected.splitlines(True), check.stdout.splitlines(True),
                                   fromfile="recorded/" + name, tofile="actual/" + name)))
        raise RuntimeError(f"{name} differs from record")
    if verbose:
        print(check.stdout, end="")
    print(f"PASS  {name}", flush=True)


def main():
    ap = ArgumentParser(description=__doc__)
    modes = ap.add_mutually_exclusive_group()
    modes.add_argument("--quick", action="store_true", help="eight groups including explicit witnesses, crystal examples and the bulk guide")
    modes.add_argument("--only", choices=list(TESTS), help="run one named group")
    modes.add_argument("--full", action="store_true", help="run all groups (default)")
    ap.add_argument("--verbose", action="store_true", help="show actual program output")
    ap.add_argument("--working-copy", action="store_true", help="allow edits and skip the release manifest")
    args = ap.parse_args()
    before = perf_counter()
    if sys.version_info < (3, 10):
        raise SystemExit("Python 3.10 or newer is required.")
    if args.working_copy:
        print("Working copy. Distributed file integrity was not checked.")
    else:
        verify_manifest()
    tasks = [args.only] if args.only else list(TESTS)[:8] if args.quick else list(TESTS)
    for name in tasks:
        execute(name, args.verbose)
    scope = "All" if len(tasks) == len(TESTS) else "Selected"
    print(f"{scope} recorded checks reproduced in {perf_counter()-before:.1f} s.")
    print("Finite checks do not certify the analytic argument.")


if __name__ == "__main__":
    main()
