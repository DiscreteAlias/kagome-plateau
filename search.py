"""Optional fresh variational search. NumPy + SciPy. No spectral claim relies on this."""
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[v] = "1"
import gzip
from itertools import combinations, product
from pathlib import Path
import argparse
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh

def cluster():
    # All midpoints in a doubled 12 x 12 lattice. Discover edges by distance.
    side = 24
    sites = [(i,j) for i,j in product(range(-12,12), repeat=2) if i%2 or j%2]
    def neighbor(p, q):
        a,b = ((i-j+12)%side-12 for i,j in zip(p,q))
        return a*a+a*b+b*b == 1
    nb = {p: {q for q in sites if neighbor(p,q)} for p in sites}
    assert all(len(v)==4 for v in nb.values())
    centers = [(0,0),(2,2),(-2,4),(0,6)]
    rings = {p for p in sites if any(neighbor(p,c) for c in centers)}
    between = {p for p in sites if nb[p] <= rings}
    active = sorted(rings | between)
    bonds = [(i,j) for i,j in combinations(range(len(active)),2)
             if active[j] in nb[active[i]]]
    assert (len(rings),len(between),len(bonds)) == (24,5,44)
    return bonds

def search(restricted, dest):
    edges = [((1<<i),(1<<j)) for i,j in cluster()]
    states = np.array(sorted(sum(1<<i for i in c) for c in combinations(range(29),5)),
                      dtype=np.int64)
    # D_z relative to all up is -1/2 per unlike bond, including the exterior.
    external = [4 - sum((1<<i) in edge for edge in edges) for i in range(29)]
    unlike = sum(((states & i)>0) ^ ((states & j)>0) for i,j in edges)
    unlike += sum(ext*((states & (1<<i))>0) for i,ext in enumerate(external))
    if restricted:
        keep = unlike == 20
        states, unlike = states[keep], unlike[keep]
    n = len(states)
    rows, cols = [], []
    for i,j in edges:
        src = np.flatnonzero(((states&i)>0) ^ ((states&j)>0))
        dst = states[src] ^ (i|j)
        tgt = np.searchsorted(states, dst)
        ok = (tgt < n) & (states[tgt.clip(max=n-1)] == dst)
        rows.append(src[ok])
        cols.append(tgt[ok])
    row,col = np.concatenate(rows),np.concatenate(cols)
    H = coo_matrix((np.full(len(row),0.5),(row,col)),shape=(n,n)).tocsr()
    H.setdiag(3*5 - unlike/2)
    assert (H-H.T).nnz == 0
    seed = np.random.default_rng(739).normal(size=n)
    val, vec = eigsh(H,k=1,which="SA",tol=2e-13, v0=seed)
    x = vec[:,0]
    print("restricted" if restricted else "full",n,"Ritz",format(val[0],'.14g'),
          "residual",format(np.linalg.norm(H@x-val[0]*x),'.3g'),flush=True)
    scaled = np.rint(x*1000000/x[np.argmax(abs(x))]).astype("<i4")
    fn = "fresh-hard.i32.gz" if restricted else "fresh-full.i32.gz"
    (dest/fn).write_bytes(gzip.compress(scaled.tobytes(),mtime=0))

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out",type=Path,help="new directory for two witnesses")
    path = p.parse_args().out
    path.mkdir(parents=True, exist_ok=False)
    for restricted in [True,False]:
        search(restricted,path)
