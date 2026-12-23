#!/usr/bin/env python3
"""Local negative controls. Broken copies are compiled only in a temporary directory."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent

# Each replacement is a well-typed mathematical change. Require a diagnostic
# on the intended proof rather than accepting any compilation failure.
CASES = [
    ("Modes", "+ ψ (insert (side e 2) s)) / 2", "+ ψ (insert (side e 1) s)) / 2",
     "row_formula", "omit one amplitude and repeat another"),
    ("Rank", "ticket A j) ≤ 8", "ticket A j) ≤ 7",
     "ticket_sum", "undercount the four residue classes"),
    ("Volume", "vol u v (scale j / 4) ≤ 576", "vol u v (scale j / 4) ≤ 575",
     "center_factor", "demand a smaller coefficient from the same cover"),
    ("Bulk", "0 < J * rate Cover.gamma ∧ J * rate Cover.gamma ≤",
     "0 < J * rate Cover.gamma ∧ 2 * J * rate Cover.gamma ≤",
     "extra_energy", "double the claimed one-flip lower bound"),
]


def check(case, directory):
    stem, old, new, name, message = case
    src = (ROOT/"Kagome"/"Quantum"/(stem+".lean")).read_text(encoding="utf-8")
    if src.count(old) != 1:
        raise RuntimeError(f"check mutation site in {stem}")
    path = directory / (stem + ".lean")
    for bad in (False, True):
        text = src.replace(old, new) if bad else src
        path.write_text(text, encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                                cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                text=True, encoding="utf-8")
        if not bad:
            if result.returncode != 0:
                raise RuntimeError(result.stdout)
            continue
        start = text[:text.index("theorem "+name+" ")].count("\n")+1
        finish = text.find("\n\n", text.index("theorem "+name+" "))
        end = text[:finish].count("\n")+1
        hit = any(f"{stem}.lean:{line}:" in result.stdout for line in range(start, end+1))
        if result.returncode == 0 or not hit or "error:" not in result.stdout:
            raise RuntimeError("unexpected outcome in "+name+"\n"+result.stdout)
        print(f"PASS  {name} original accepted. Altered proof rejected ({message}).", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(prefix="quantum-controls-",dir=ROOT/".lake") as tmp:
        for case in CASES:
            check(case, Path(tmp))
