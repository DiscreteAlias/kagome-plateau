"""Run the audit without network access or third-party packages."""
import sys
sys.dont_write_bytecode=True
import argparse
import annulus
import cuts
import local
import routing

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true",
                        help="include all 7-vertex graphs and two larger annular quotient calculations")
    full=parser.parse_args().full
    print("Kagome geometry audit | "+("full" if full else "quick"),flush=True)
    cuts.check_cuts(7 if full else 6)
    routing.run(full)
    local.run(full)
    annulus.run(full)
    print("All finite checks passed. The general proofs require mathematical review.")
