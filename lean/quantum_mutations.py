#!/usr/bin/env python3
"""Build originals and check deliberate theorem-breaking changes in isolated copies."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import re

ROOT = Path(__file__).resolve().parent


def controls(namespace, cases):
    with TemporaryDirectory(dir=ROOT/".lake") as tmp:
        for stem, name, before, after, why in cases:
            src = (ROOT/"Kagome"/namespace/(stem+".lean")).read_text(encoding="utf-8")
            if src.count(before) != 1:
                raise RuntimeError("expected a unique substitution in "+stem)
            path = Path(tmp)/(stem+".lean")
            for negative in (False, True):
                data = src.replace(before, after) if negative else src
                path.write_text(data, encoding="utf-8")
                res = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(path)],
                                     cwd=ROOT, text=True, encoding="utf-8",
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if not negative:
                    if res.returncode:
                        raise RuntimeError("unmodified copy failed\n"+res.stdout)
                    continue
                err = re.search(r"\.lean:(\d+):\d+: error:", res.stdout)
                first = data[:data.index("theorem "+name)].count("\n")+1
                boundary = data.find("\ntheorem ", data.index("theorem "+name))
                last = data[:boundary if boundary != -1 else None].count("\n")+1
                if not (res.returncode and err and first <= int(err[1]) <= last):
                    raise RuntimeError(f"{name} accepted or failed elsewhere\n"+res.stdout)
                print(f"PASS  {name} original accepted. Altered proof rejected ({why}).", flush=True)


if __name__ == "__main__":
    controls("Quantum", [
        ("Modes", "row_formula", "ψ (insert (side e 2) s)", "ψ (insert (side e 1) s)",
         "repeat one amplitude"),
        ("Rank", "ticket_sum", "ticket A j) ≤ 8 :=", "ticket A j) ≤ 7 :=",
         "undercount the scale weights"),
        ("Volume", "center_factor", "vol u v (scale j / 4) ≤ 576 :=",
         "vol u v (scale j / 4) ≤ 575 :=", "tighten the volume coefficient"),
        ("Bulk", "extra_energy", "∧ J * rate Cover.gamma ≤", "∧ 2 * J * rate Cover.gamma ≤",
         "double the one-flip bound")])
