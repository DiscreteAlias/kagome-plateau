#!/usr/bin/env python3
"""Optional negative controls. Run after building. Never edit the checked files."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def test(stem, original, broken, expected, folder):
    src = (ROOT/"Kagome"/"Color"/(stem+".lean")).read_text(encoding="utf-8")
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
    with TemporaryDirectory(prefix="color-controls-", dir=ROOT/".lake") as tmp:
        test("Quotient", "= -6 * (j : ℤ)", "= 6 * (j : ℤ)", "omega could not prove", Path(tmp))
        test("Faces", "(x-v-u,true),", "", "unsolved goals", Path(tmp))
