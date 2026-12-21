"""Construct exact zero modes with a nonzero coordinate absent from all loop packings."""
from chords import generate,next_words,prune,shape,CHOICES,bits
from exact import signed,signed_rows,elim,SHORT
from loops import cycles,packs
from fractions import Fraction
from math import lcm,gcd
from pathlib import Path
import sys

def run(code,chords,k,name,dest):
    M,_,ends=shape(code)
    masks=generate(M,ends,chords)
    rel=signed(M,ends,chords)
    words={0}
    for _ in range(k):
        words=next_words(words,M+1)
        prune(words,masks)
    history=[]
    rank=elim(signed_rows(sorted(words),rel),history)
    free=words-{h for h,_ in history}
    if len(free)+rank!=len(words):raise ArithmeticError('pivots')
    out=cycles(M,ends,chords,2*M-6*(k-1))
    count=[0]
    used={abs(col) for row in packs(out,2*M,k,count) for col in row}
    if not used<=words:raise ArithmeticError('loop sets a zero column')
    for z in sorted(free):
        amplitudes={z:Fraction(1)}
        for h,row in reversed(history):
            a=-sum((v*amplitudes[c] for c,v in row.items() if c in amplitudes),Fraction(0))/row[h]
            if a:amplitudes[h]=a
        extra=amplitudes.keys()-used
        if extra:break
    else:raise ArithmeticError('no coordinate witness')
    scale=lcm(*(a.denominator for a in amplitudes.values()))
    v={m:int(a*scale) for m,a in amplitudes.items()}
    common=gcd(*v.values())
    v={m:a//common for m,a in v.items()}
    # New direct check on the support alone. For every quadratic relation
    # collect contributions to every tail, including those absent from
    # the elimination. Rows not seen here are identically zero on v.
    for row in signed_rows(sorted(v),rel):
        if sum(v[abs(col)]*(1 if col>0 else -1) for col in row):
            raise ArithmeticError('violated square relation')
    def edges(m):return tuple(chords[i.bit_length()-1] for i in bits(m))
    found=min(extra)
    print(name,'k',k,'kernel dimension',len(free),'loop packings',count[0])
    print(' nonzero chord entries',len(v),'largest absolute value',max(map(abs,v.values())))
    print(' uncovered spin word',edges(found),'amplitude',v[found])
    if dest:
        with (Path(dest)/(name+'.csv')).open('w',newline='') as f:
            f.write('amplitude,'+','.join('spin'+str(i) for i in range(1,k+1))+'\n')
            for m in sorted(v):f.write(','.join(map(str,(v[m],*edges(m))))+'\n')

if __name__=='__main__':
    dest=sys.argv[1] if len(sys.argv)>1 else None
    run(*SHORT[7],7,'outside-loops-s4',dest)
    run(*CHOICES[1],6,'outside-loops-s5',dest)
