#!/usr/bin/env python3
"""Run the checks from any working directory. No installation or network needed."""
import argparse
import difflib
import hashlib
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RECORDS = ROOT / "records"


def same(label, actual, expected):
    """A short diff identifies the first mismatch without hiding the exit code."""
    if actual.splitlines() != expected.splitlines():
        diff = difflib.unified_diff(expected.splitlines(), actual.splitlines(),
                                    fromfile="recorded", tofile="computed", lineterm="")
        raise ValueError(label + "\n" + "\n".join(list(diff)[:30]))


def run(script, *args):
    result = subprocess.run(
        [sys.executable, "-B", str(ROOT / script), *map(str, args)],
        cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8",
        env={**os.environ, "PYTHONIOENCODING": "utf-8"}, check=True,
    )
    expected = RECORDS / (Path(script).stem + ".txt")
    same(script, result.stdout, expected.read_text(encoding="utf-8"))
    return result.stdout


def paper():
    source = (ROOT / "paper" / "kagome-plateau-review.tex").read_bytes()
    listing = source.split(b"\\begin{verbatim}\n", 1)[-1].split(b"\\end{verbatim}", 1)[0]
    if listing != (ROOT / "verify.py").read_bytes():
        raise ValueError("Appendix B.3 and verify.py differ")
    for row in (ROOT / "paper" / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        digest, file = row.split("  ", 1)
        if hashlib.sha256((ROOT / "paper" / file).read_bytes()).hexdigest() != digest:
            raise ValueError(f"{file} differs from the review copy")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true",
                        help="paper, physical example, printed verifier and 70 saved rows")
    quick = parser.parse_args().quick
    start = time.monotonic()

    def ok(message):
        print(f"PASS  {message}", flush=True)

    paper()
    ok("Review files and exact Appendix B.3 listing")
    run("checks/physics.py")
    ok("Triangle operator, 72-spin crystals, sign control and two-flip ring")
    run("verify.py")
    ok("Printed finite exclusion. No survivors")
    run("explain.py", "--all")
    ok("All 70 trace rows recomputed, including seven requiring strictness")
    if not quick:
        with tempfile.TemporaryDirectory() as folder:
            new = Path(folder) / "trace.csv"
            run("checks/periods.py", new)
            same("trace.csv", new.read_text(encoding="utf-8"),
                 (RECORDS / "trace.csv").read_text(encoding="utf-8"))
            run("explain.py", "--trace", new, "--all")
        ok("Second enumeration, 13,247 lattices and full regenerated CSV")
        run("checks/bounds.py")
        ok("Scalar inequalities for both patch scales")
        run("checks/adversary.py")
        ok("Rank-one filter, invalid conditioning control and three overpacked words")
        run("checks/algebra.py")
        ok("18,077 cut-space comparisons and 95 walk tests")
    label = "Quick checks passed" if quick else "All recorded checks reproduced"
    print(f"{label} in {time.monotonic()-start:.1f} s.")
    print("These calculations leave the general analytic lemmas for human review.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"FAIL  {error}")
