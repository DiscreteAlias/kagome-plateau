"""Run the original only after the independent checks. Compare complete
multisets of (length, axial) as well as both chart coordinates."""
from collections import Counter
from contextlib import redirect_stdout
from pathlib import Path
import csv
import io
import runpy
from torus import check,tori


def run(charts,folder):
    ref = Path(__file__).resolve().parent/'reference'/'original-verifier.py'
    buf=io.StringIO()
    with redirect_stdout(buf):
        original=runpy.run_path(str(ref))
    check(buf.getvalue().strip()=="No survivors","reference verdict")
    print("  Reference verifier:",buf.getvalue().strip())
    matches=lines=0
    unreduced=0
    for q in range(7,128):
        for T in tori(q):
            key=T.label()
            L=T.lines()
            published=Counter(original['periods'](*key[1:]))
            chosen=Counter((a,axis) for a,axis,x,y in L)
            check(published==chosen,("line discrepancy",key,published-chosen,chosen-published))
            if L[0][0]>=5:
                check(charts.pop(key,None)==(L[0][0],L[1][0]),("chart disagreement",key))
                matches+=1
            unreduced+=sum(a for a in chosen.values() if a>1)
            lines+=len(L)
    check(not charts,("extra charts",len(charts)))
    print(f"  Exactly {matches:,} eligible labels and length pairs agree between constructions.")
    print(f"  All {lines:,} period entries agree with the archived verifier, including multiplicity.")
    print(f"  {unreduced:,} entries share (length, axial flag) with another line on the same lattice.")
    with (Path(folder)/'ledger.csv').open(newline='') as stream:
        rows=list(csv.DictReader(stream))
    equal=sum(int(r['basic'])==int(r['r']) for r in rows)
    strict=Counter((int(r['q']),int(r['component']),int(r['strict']))
                   for r in rows if r['rejected_by']=='strict')
    check(strict==Counter({(9,3,6):1,(12,5,8):6}),strict)
    print(f"  At the mean test, reversing the equality rule would falsely reject {equal} pending cases.")
    print("  Full deficits before and after strictness: q=9, 3 -> 6 once. q=12, 5 -> 8 six times.")
