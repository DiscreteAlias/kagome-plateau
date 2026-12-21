"""Reproduce the independent finite-torus audit using only Python 3.10+."""
import sys
sys.dont_write_bytecode=True
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
import budget
import hand
import direct
import marks
import compare
from torus import check


def verify(folder,full):
    print("Independent period ledger",flush=True)
    budget.run(folder)
    print("Hand argument",flush=True)
    charts=hand.run()
    print("Direct placements",flush=True)
    marks.run(folder)
    ref=Path(__file__).resolve().parent/'records'
    for p in sorted(folder.glob('*.csv')):
        check(p.read_bytes()==(ref/p.name).read_bytes(),("record discrepancy",p.name))
    print("  All three regenerated CSVs match the distributed records.")
    if full:
        print("Triangle algebra without the period argument",flush=True)
        direct.run()
        print("Comparison against the archived verifier",flush=True)
        compare.run(charts,folder)
    print("All selected finite checks passed. The general argument needs mathematical review.")


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true',help='also test the direct algebra and original listing')
    parser.add_argument('--output',type=Path,help='keep regenerated CSV files in a new directory')
    opt=parser.parse_args()
    if opt.output:
        opt.output.mkdir(parents=True,exist_ok=False)
        verify(opt.output,opt.full)
    else:
        with TemporaryDirectory() as tmp:
            verify(Path(tmp),opt.full)
