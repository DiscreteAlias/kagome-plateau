"""Recreate the original two byte streams from the published polynomial recipe.
Runs without SciPy. The checker of the physical expectations does not use this filter.
"""
from itertools import combinations
from pathlib import Path
import gzip
import struct
from lattice import cluster, require

ROOT = Path(__file__).resolve().parent
def rebuild(hard):
    sites, edges, ext, _ = cluster()
    adj=[[] for p in sites]
    for i,j in edges:
        adj[i].append(j)
        adj[j].append(i)
    words, diag = [], []
    for c in combinations(range(29),5):
        # Count domain walls on the ENTIRE spin graph with the exterior up.
        u = sum(ext[i]+sum(j not in c for j in adj[i]) for i in c)
        if hard and u!=20:
            continue
        words.append(sum(1<<i for i in c))
        diag.append(16 - (30 - u))
    pos = {s:i for i,s in enumerate(words)}
    rows = []
    for s in words:
        row = []
        for i,j in edges:
            if bool(s & (1<<i)) != bool(s & (1<<j)):
                dst = s ^ (1<<i) ^ (1<<j)
                if dst in pos:
                    row.append(pos[dst])
        rows.append(row)
    seed = pos[sum(1<<i for i in (0,3,7,13,19))]
    y = [0]*len(words)
    y[seed]=1
    old = [0]*len(y)
    for j in range(80 if hard else 120):
        get=y.__getitem__
        c=1 if j==0 else 2
        old,y=y,[c*(d*v - sum(map(get,row))) - 225*w
                for row,d,v,w in zip(rows,diag,y,old)]
    peak = max(map(abs,y))
    rounded = [(2*4096*x + peak)//(2*peak) for x in y]
    buf = struct.pack('<%dh'%len(y),*rounded)
    name = ('nonadjacent' if hard else 'heisenberg')+'.i16.gz'
    require(buf==gzip.decompress((ROOT/'original'/name).read_bytes()),name+' mismatch')
    print('MATCH', name, len(y), 'amplitudes checked, peak bits',peak.bit_length(),flush=True)

if __name__=='__main__':
    rebuild(True)
    rebuild(False)
