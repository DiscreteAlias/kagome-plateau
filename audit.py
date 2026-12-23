"""Recompute the two proposed bounds and test the embedding on full tori."""
from argparse import ArgumentParser
from pathlib import Path
import exact
import periodic

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('--fresh',type=Path,help='test independently regenerated fresh integer vectors')
    args=p.parse_args()
    ring=exact.ring_data()
    print('PASS  Ring background and single-sign mutation')
    original=[exact.check_one(h) for h in [False,True]]
    path=args.fresh or exact.ROOT/'fresh'
    new=[exact.check_one(h,path,not args.fresh) for h in [False,True]]
    periodic.tests(ring,original+new)
    print('PASS  Exact trial inequalities. General packing and limit require the accompanying argument.')

if __name__=='__main__':
    main()
