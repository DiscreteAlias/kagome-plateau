#!/usr/bin/env python3
"""Sensitivity checks on temporary Lean copies. Run after a complete build."""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "Kagome" / "Certificate"


def read(stem):
    return (SRC / (stem + ".lean")).read_text(encoding="utf-8")


def trial(path, source, theorem, broken):
    path.write_text(source, encoding="utf-8")
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                            cwd=ROOT, text=True, encoding="utf-8", stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if not broken:
        if result.returncode:
            raise RuntimeError("original rejected\n" + result.stdout[:1500])
        return
    start = source.index("theorem " + theorem + " ")
    stop = source.find("\ntheorem ", start)
    first = source[:start].count("\n") + 1
    last = source[:stop if stop != -1 else None].count("\n") + 1
    line = re.search(r"\.lean:(\d+):\d+: error:", result.stdout)
    if (result.returncode != 1 or not line or not first <= int(line[1]) <= last
            or any(s in result.stdout for s in ["timeout", "deep recursion", "heartbeat",
                                                "out of memory", "stack overflow"])):
        raise RuntimeError("expected a proof failure at " + theorem + "\n" + result.stdout[:1500])


def check_data(folder):
    # Copy the actual elaborator and data. Only the two affected statements
    # are compiled so the cost stays independent of the number of bond rows.
    v = read("Vector")
    checks = read("Checks")
    text = v.split("end Kagome.Local29")[0] + """
open Gate
set_option Elab.async false
set_option maxHeartbeats 300000000
set_option maxRecDepth 16384
""" + checks[checks.index("theorem countWords"):]
    path = folder / "Data.lean"
    trial(path, text, "countWords", False)
    first = text.index(" 0 ", text.index('let s := "')) + 1
    for token, name, message in [
            ("Z", "countWords", "delete a zero leaf without changing the norm"),
            ("1", "normRow", "change its amplitude from zero to one")]:
        trial(path, text[:first] + token + text[first+1:], name, True)
        print(f"PASS  {name} rejected a changed witness ({message}).", flush=True)


def check_proofs(folder):
    for stem, cases in [
            ("Index", [("index_strict", "u < indexOfWord xs t v", "u > indexOfWord xs t v",
                        "reverse lexicographic order")]),
            ("Result", [("bonds", "hop_15_16 pair_15_16", "hop_15_16 pair_15_14",
                         "substitute another zero pair row"),
                        ("xxz_upper", " < 308/1000", " < 307/1000",
                         "tighten the decimal comparison past the witness")])]:
        original = read(stem)
        path = folder / (stem + ".lean")
        trial(path, original, cases[0][0], False)
        for name, before, after, message in cases:
            if original.count(before) != 1:
                raise RuntimeError("expected one change in " + stem)
            trial(path, original.replace(before, after), name, True)
            print(f"PASS  {name} rejected a changed proof ({message}).", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        check_data(Path(tmp))
        check_proofs(Path(tmp))
