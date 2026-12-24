#!/usr/bin/env python3
"""Test the full-sector proof with narrowly targeted errors in temporary files."""
from pathlib import Path
from tempfile import TemporaryDirectory

from certificate_mutations import trial

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "Kagome" / "Heisenberg"


def read(stem):
    return (SRC / (stem + ".lean")).read_text(encoding="utf-8")


def data_tests(tmp):
    # The first 2,925 words all contain 0 and 1. Compile the real constructor
    # term and one contiguous chunk so the rest of the tree need not be rescanned.
    vector = read("Vector").split("end Kagome.Isotropic")[0]
    block = read("Chunks").split("theorem chunk11 :", 1)[1].split("theorem chunk1 :", 1)[0]
    source = ("import Kagome.Heisenberg.Scan\n" + vector +
              "\nset_option Elab.async false\ntheorem chunk11 :" + block + "end Kagome.Isotropic\n")
    path = tmp / "Changed.lean"
    trial(path, source, "chunk11", False)
    start = source.index('let s := "')
    leaf = source.index(" -1 ", start) + 1
    for token, why in [("-2", "change the first nonzero amplitude"),
                       ("Z", "remove an allowed adjacent configuration")]:
        trial(path, source[:leaf] + token + source[leaf+2:], "chunk11", True)
        print(f"PASS  chunk11 rejected a modified table ({why}).", flush=True)


def proof_tests(tmp):
    for stem, cases in [
            ("Exact", [("lift_residue", "a.natAbs ≤ 9007199254740992",
                        "a.natAbs ≤ 18446744073709551616", "allow a full modulus of ambiguity")]),
            ("Assembly", [("bonds", "hop_1_0 (-2211318042)", "hop_1_0 (2211318042)",
                           "misread a negative hopping residue"),
                          ("sums", "intP amplitudes = 1037375469", "intP amplitudes = 0",
                           "ignore the pair contribution")]),
            ("Result", [("heisenberg_upper", "/ 24209798462 < 210/1000",
                         "/ 24209798462 < 2098/10000", "claim less than 0.2098"),
                        ("two_witnesses", "4043083226 + 1037375469 * Δ",
                         "4043083226 + 1037375469", "drop anisotropy dependence")])]:
        original = read(stem)
        path = tmp / (stem + ".lean")
        trial(path, original, cases[0][0], False)
        for name, before, after, message in cases:
            if original.count(before) != 1:
                raise RuntimeError("expected a unique change in " + stem)
            trial(path, original.replace(before, after), name, True)
            print(f"PASS  {name} rejected a changed proof ({message}).", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        data_tests(Path(tmp))
        proof_tests(Path(tmp))
