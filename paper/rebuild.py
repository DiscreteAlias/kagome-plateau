"""Rebuild a paper in paper/build, separately from the distributed copy."""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
from tempfile import TemporaryDirectory
import os
import re
import shutil
import subprocess
import sys

if __name__ == "__main__":
    source = Path(__file__).resolve().parent
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("paper", nargs="?", choices=("kagome-79", "crystals", "tori", "kagome-bulk-guide"), default="kagome-79")
    tex = source / (parser.parse_args().paper + ".tex")
    if shutil.which("pdflatex") is None:
        sys.exit("Install pdfLaTeX with the packages listed in the manuscript preamble.")
    epoch = "1797811200" if tex.stem == "kagome-bulk-guide" else "1797724800"
    env = dict(os.environ, SOURCE_DATE_EPOCH=epoch, FORCE_SOURCE_DATE="1", TZ="UTC")
    dest = source/"build"
    dest.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=dest) as work:
        for step in range(3):
            result = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=nonstopmode",
                       "-halt-on-error", "-file-line-error", "-output-directory="+work, tex.name],
                       cwd=source, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
            transcript = result.stdout.decode("utf-8", errors="replace")
            if result.returncode:
                sys.exit(transcript[-2600:])
        warnings = re.findall(r"^.*(?:Warning:|Overfull|Missing character|undefined references).*$",
                              transcript, re.MULTILINE)
        # TikZ can load epstopdf even though all drawings here are native
        # and there are no EPS figures. Keep shell escape disabled.
        warnings = [w for w in warnings if w.strip() !=
                    "Package epstopdf Warning: Shell escape feature is not enabled."]
        if warnings:
            sys.exit("Review build warnings\n"+"\n".join(warnings))
        original = tex.with_suffix(".pdf")
        rebuilt = dest/original.name
        shutil.copyfile(Path(work)/original.name, rebuilt)
        digest = sha256(rebuilt.read_bytes()).hexdigest()
        print("Built", rebuilt)
        print("SHA-256",digest)
        print("Matches distributed PDF byte for byte." if digest==sha256(original.read_bytes()).hexdigest()
              else "PDF bytes differ. Check the TeX distribution, fonts and rendering.")
