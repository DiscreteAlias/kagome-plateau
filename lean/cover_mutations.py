#!/usr/bin/env python3
"""Optional negative controls. Run after building. Never edit the checked files."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def test(stem, original, broken, expected, folder):
    src = (ROOT/"Kagome"/"Cover"/(stem+".lean")).read_text(encoding="utf-8")
    if src.count(original) != 1:
        raise RuntimeError(f"mutation location changed in {stem}")
    path = folder/(stem+".lean")
    for negative in (False, True):
        path.write_text(src.replace(original, broken) if negative else src, encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                                cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, encoding="utf-8")
        if not negative and result.returncode != 0:
            raise RuntimeError(f"unmodified copy failed\n{result.stdout}")
        if negative:
            if result.returncode == 0 or expected not in result.stdout:
                raise RuntimeError(f"mutation was accepted or failed unexpectedly\n{result.stdout}")
            print(f"PASS  {stem} original checked, deliberate change rejected ({expected}).")


if __name__ == "__main__":
    with TemporaryDirectory(prefix="cover-controls-", dir=ROOT/".lake") as tmp:
        test("Loads", "if f ∈ S then 3/4 else 0", "if f ∈ S then 1 else 0",
             "unsolved goals", Path(tmp))
        test("Bill", "(1 - received Q f)) - ∑", "(1 - received Q f)) + ∑",
             "unsolved goals", Path(tmp))
        test("Counting", "6 + meanCount (fun w => Complex.normSq (ψ w)) (F p) / 2^52",
             "7 + meanCount (fun w => Complex.normSq (ψ w)) (F p) / 2^52",
             "linarith failed", Path(tmp))

