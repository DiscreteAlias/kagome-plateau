from pathlib import Path
import sys, math
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor as cc
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
import lattice as G
for key, file in [('body','DejaVuSans'),('heavy','DejaVuSans-Bold'),('mono','DejaVuSansMono'),('serif','DejaVuSerif')]:
    fm.registerFont(TTFont(key,'/usr/share/fonts/truetype/dejavu/'+file+'.ttf'))
fm.registerFontFamily('body',normal='body',bold='heavy')
H=812
doc=canvas.Canvas('rebuilt-note.pdf',pagesize=(630,H),invariant=True)
doc.setTitle('A 29-site variational upper bound on the kagome 7/9 plateau')
doc.setAuthor('DiscreteAlias | AI-assisted research note')
ink='#132D40'; teal='#006F68'; sky='#EFF6F6'; gold='#AF461A'; grey='#445F6B'; line='#C4D6DA'; white='#FFFFFF'
def txt(x,y,s,sz=10,font='body',color=ink,aligned='left'):
    w=fm.stringWidth(s,font,sz)
    a=x if aligned=='left' else x-w if aligned=='right' else x-w/2
    if a<39 or a+w>592: print('off',s,a,a+w)
    doc.setFillColor(cc(color));doc.setFont(font,sz);doc.drawString(a,H-y,s)
def para(y,s,x=44,w=542,sz=10.7,ld=15,limit=None,color=ink):
    p=Paragraph(s,ParagraphStyle('b',fontName='body',fontSize=sz,leading=ld,textColor=cc(color)))
    _,h=p.wrap(w,900)
    if limit and y+h>limit: print('overflow',s[:30],y+h,'vs',limit)
    p.drawOn(doc,x,H-y-h)
    return y+h
def box(x,y,w,h,color=sky):
    doc.setFillColor(cc(color));doc.rect(x,H-y-h,w,h,0,1)
def bar(y):
    box(44,y,542,0.8,line)
def sub(y,s):
    txt(44,y,s,13,'heavy',teal)
def header(n,tag,title):
    txt(44,34,'KAGOME   /   7⁄9',10,'heavy',teal)
    txt(586,34,tag.upper(),9,'heavy',grey,'right')
    bar(45)
    txt(44,82,title,21.5,'serif')
    bar(770)
    txt(44,789,'DiscreteAlias     /     AI-assisted research note for independent review',8.6,'body',grey)
    txt(586,789,str(n)+'   /   4',9,'heavy',teal,'right')
def center(y,s,sz=12): txt(315,y,s,sz,'serif',ink,'center')
def link(x,y,text,dest):
    txt(x,y,text,9.3,'body',teal)
    doc.linkURL(dest,(x,H-y-3,x+fm.stringWidth(text,'body',9.3),H-y+10),relative=0,thickness=0)
def plot():
    sites,pairs,_,_=G.cluster()
    _,_,nb=G.graph(9)
    outside=set()
    rem=[]
    for p in sites:
        for q in nb[G.mod(p,18)]:
            q=tuple((v+9)%18-9 for v in q)
            if q not in sites:
                outside.add(q)
                rem.append((p,q))
    assert len(outside)==14
    def coord(p):
        i,j=p
        return 161+(i+0.5*j-1.5)*22.8,H-445+(j-3)*22.8*math.sqrt(3)/2
    for p,q in rem:
        doc.setStrokeColor(cc('#ABC0C4'));doc.setLineWidth(.87)
        doc.line(*coord(p),*coord(q))
    for i,j in pairs:
        doc.setStrokeColor(cc(ink if j<24 else gold));doc.setLineWidth(1.4)
        doc.line(*coord(sites[i]),*coord(sites[j]))
    for p in outside:
        doc.setFillColor(cc(white));doc.setStrokeColor(cc('#88A4A8'));doc.setLineWidth(.9)
        doc.circle(*coord(p),2.7,1,1)
    for i,p in enumerate(sites):
        doc.setFillColor(cc(teal if i<24 else gold));doc.setStrokeColor(cc(white))
        doc.setLineWidth(0.5);doc.circle(*coord(p),4.25 if i<24 else 4.9,1,1)
    for c,l in zip(G.A,['0','u','v','u+v']):
        x,y=coord(G.twice(c))
        txt(x,H-y+3,l,8,'heavy',ink,'center')
header(1,'Variational result   /   Revision 2   /   23 Dec 2026','A 29-site upper bound on the 7/9 plateau')
para(99,'Following Misaki’s suggestion to use sites between hexagons [1, §9], we bound the 7/9 plateau width for the spin-½ kagome XXZ antiferromagnet. Write w(L) for the finite width on a periodic square and w for the bulk width as defined in [1]. Set the transverse exchange to one.',limit=150)
box(44,157,542,71)
txt(57,180,'Heisenberg, Δ = 1',11.1,'heavy',teal)
txt(571,180,'max(w, w(L))   ≤   5080458695 / 24209798462   <   0.210',10.8,'heavy',ink,'right')
txt(57,208,'All Δ > −½',11.1,'heavy',teal)
txt(571,208,'max(w, w(L))   ≤   5967139367 / 19423135533   <   0.308',10.8,'heavy',ink,'right')
para(240,'Here L = 9, 12, 15, … is the number of cells in each primitive direction, V = 3L² and q = V/9. The Hamiltonian sums SˣSˣ + SʸSʸ + Δ SᶻSᶻ once per nearest-neighbor bond and subtracts h times total Sᶻ. Write h = 1 + 2Δ − μ. The crystal has q down spins and magnetization 7/9.',limit=298)
bar(305)
sub(331,'Four rings and five connecting spins')
plot()
txt(161,565,'24 ring sites   /   5 bridges   /   14 frozen neighbors',8.4,'body',grey,'center')
para(354,'Put triangular-lattice vertices at integer pairs in a 60° basis. Each edge midpoint carries a spin. The three midpoints of each elementary triangle form three kagome bonds. Every spin has four neighbors.',284,302,10.5,14.5,430)
para(434,'Color vertices by x − y modulo three. Choose the four color-zero centers A = {0, u, v, u + v} with u = (1,1) and v = (−1,2). Include six spins at each center. A bridge joins the common neighbors of a pair of these centers at distance √3. Five of the six pairs qualify.',284,302,10.5,14.5,539)
txt(284,557,'44 internal bonds   /   28 outward bonds',10.2,'heavy',teal)
bar(583)
sub(607,'Build a state of the entire torus')
para(619,'Put five flips in a joint state on the 29 sites. Put one alternating flip on every other color-zero ring, and freeze all remaining spins up. Each elementary triangle has exactly one color-zero vertex. Two spins belong to that ring. The third is a candidate bridge, active only when its two adjacent color-zero vertices belong to the same selected cluster.',limit=692)
para(695,'Each selected bridge therefore has all four neighbors on its own rings. Every bond leaving the cluster ends at a frozen up spin. There are 10 triangles with three active cluster sites and 14 with two. The centers and their immediate neighbors fit in [−2,2] × [−1,4], which embeds without identifications for every L in the claim.',limit=765)
doc.showPage()
header(2,'Exact calculation   /   two independent evaluations','Counting spin exchanges on the full lattice')
para(98,'Work first at μ = 0 and subtract the polarized energy. For real integer amplitudes a(S) on five-site subsets of the cluster, set D = Σ a(S)². Extend a by zero on omitted subsets. Let P be the sum of a(S)² times the number of bonds occupied at both ends.',limit=151)
sub(177,'1    Longitudinal energy, including the exterior')
para(190,'Every unlike bond changes the diagonal exchange by −Δ/2. Every flip costs 1 + 2Δ in field energy. With p occupied pairs a word has 20 − 2p unlike bonds, counting all four neighbors of each flip. Thus its diagonal cost is 5 + Δp. A frozen neighbor contributes to this count.',limit=247)
sub(268,'2    Transverse energy and signs')
para(281,'The operator SˣSˣ + SʸSʸ swaps unlike spins with coefficient +½. Let T be the sum of a(S)a(S′) over unordered pairs related by one internal swap. The two directions together give coefficient one. A hop onto a frozen site has zero expectation, since it leaves the support. The alternating ring has six amplitudes ±1, six swaps of product −1, and no adjacent pair. It costs 1 − 6/6 = 0.',limit=354)
box(44,366,542,44)
center(393,'ε(Δ) = (5D + T + ΔP) / D',14.3)
sub(438,'3    Recomputed integers for the original witnesses')
rows=[
    ('Space','Words','D','T','P'),
    ('Five flips','118,755','24,209,798,462','−117,005,909,084','1,037,375,469'),
    ('No occupied pair','32,425','19,423,135,533','−91,148,538,298','0')]
for n,row in enumerate(rows):
    y=465+25*n
    if n==0:box(44,y-16,542,23,ink)
    elif n==2:box(44,y-16,542,23)
    for j,(x,v) in enumerate(zip([52,233,347,474,578],row)):
        txt(x,y,v,9.1 if n else 9.5,'body' if n else 'heavy',ink if n else white,'right' if j else 'left')
para(539,'The first numerator is 4043083226 + 1037375469 Δ. The second is 5967139367 at every Δ. Use the smaller quotient. At Δ = 1, the strict cross-product margins for 21/100 and 77/250 are respectively 359898202 and 3796594291.',limit=598)
sub(620,'4    A check using triangle amplitudes')
para(632,'For each of the 24 triangles f let R be its active cluster sites. For each four-site subset U of the cluster, square the sum of a(U ∪ {i}) over i in R outside U. Summing over f and U gives F = 10D + 2T. Each occupied spin appears in two triangles and each internal swap in one.',limit=695)
para(705,'Direct sums give F = 8086166452 and 11934278734. They reproduce the exchange calculation. Neither variational inequality requires an eigenvector, an eigenvalue enclosure or an assumption that five-flip configurations remain on the cluster under time evolution.',limit=763)
doc.showPage()
header(3,'Variational principle   /   finite and infinite volume','Why the energy gain survives at large L')
sub(114,'What the width measures')
para(127,'Let E be the minimum energy and C = V(Δ − h)/2 − μq the crystal energy. The finite width is the supremum of μ ≥ 0 with E = C. The bulk width uses (E − C)/V → 0 along all the stated tori. It suffices to exclude every fixed μ greater than a trial quotient from both sets.',limit=186)
para(194,'Both sets contain zero. To see this, distribute the field equally over the two triangles at each site. At saturation and Δ = −½ the local operator above polarization vanishes in the zero- and three-flip blocks. In each one- and two-flip block it is half the all-ones matrix. Increasing Δ adds (Δ + ½) times the nonnegative number of occupied pairs. The alternating crystal has zero cost.',limit=275)
sub(297,'One cluster fixes the finite bound')
para(310,'Choose m disjoint translates of A. Each replaces four flips by five, giving q + m flips. By page 1, no bond joins active spins in different factors. A frozen spin shared by two factors has two bonds to each, one pair per triangle. Count the longitudinal exchange once on each of the four bonds. Each transverse term has zero expectation because the spin is fixed up. Its field energy is unchanged from the crystal.',limit=387)
box(44,394,542,43)
center(420,'E − C   ≤   ⟨H⟩ − C   =   m (ε − μ)',13.9)
para(452,'For m = 1 and μ > ε this is strictly negative. The field term has the minus sign because lowering h favors the extra flip. The energy density gain from only one copy could vanish.',limit=503)
sub(523,'Many clusters fix the bulk bound')
para(536,'Translate A by every color-zero center. Two copies intersect only at displacement in A − A, which has at most nine elements, including zero. Greedy selection removes at most nine candidate translations per choice, so m ≥ q/9. Hence whenever μ > ε,',limit=592)
center(612,'(E − C) / V   ≤   −(μ − ε) / 81   <   0.',13.1)
para(630,'A second proof uses L divisible by six. The four elements of A realize all four parity classes of coordinates exactly once. Every color-zero vertex has a unique expression as an element of A plus an even-even color-zero anchor. These translates tile the centers, so m = q/4. Along this subsequence the upper bound is −(μ − ε)/36. This alone prevents convergence to zero along all sizes.',limit=718)
para(725,'Both proofs allow equality at the endpoint. They need no lower bound, no gap theorem and no exchange of limits in field and volume.',sz=10.1,ld=14,limit=762,color=grey)
doc.showPage()
header(4,'Reproduction   /   checks and limits','Ways to challenge the bound')
sub(116,'Start with the two original vectors')
para(131,'The archive contains an offline check using only Python 3.10 or newer. In the extracted folder run the following commands. The short check computes the original two fractions by counting swaps. The longer one sums absolute spin energies on entire tori. The last reconstructs every original amplitude from the polynomial recipe in the README.',limit=202)
box(44,210,542,69)
for k,s in enumerate(['python3 small.py','python3 audit.py','python3 rebuild.py']): txt(59,230+18*k,s,10.3,'mono')
sub(305,'Deliberate errors and boundary tests')
para(319,'•  Omitting the 28 outgoing bonds gives 3.025623 for the first vector at Δ = 1. Replacing signed amplitudes by absolute values gives 10.513107. Counting swaps twice gives a negative energy at saturation, contradicting the local positivity check.',limit=378)
para(382,'•  An exposed connecting spin touches a background ring and fails the ownership test. For the chosen five bridges, the full graph checks passed on 107 placements or packings across 23 sizes, L = 9, 12, …, 75. There were 2140 exact energy comparisons, including rotated and seam-crossing examples. These finite checks supplement the proof on page 3.',limit=456)
sub(477,'Fresh vectors give slightly smaller upper bounds')
para(490,'A separate search found the graph by distances between spin positions and used a sparse real eigensolver. Rounding to integers and checking the four vectors by exact arithmetic removes any reliance on eigenvalue accuracy. Each new vector gives the following upper bound.',limit=546)
box(44,551,542,62)
txt(57,574,'Δ = 1',10.1,'heavy',teal)
txt(572,574,'303581934481991 / 1446782072715343   <   0.209833',10.6,'heavy',ink,'right')
txt(57,599,'All Δ > −½',10.1,'heavy',teal)
txt(572,599,'355663624979393 / 1157702278275485   <   0.307216',10.6,'heavy',ink,'right')
para(626,'The trial states bound the width from above. The exact edge, the identity of the first instability and the neutral gap remain undetermined by this calculation. This supplement has no Lean certificate. No claim of priority is made.',limit=685)
bar(693)
link(44,711,'[1]  K. Misaki, Hexagon 2612.06198v1, §§7.1 and 9. Interstitial sites suggested in §9.','https://hexagonmath.org/pdf/2612.06198v1')
link(44,728,'[2]  DiscreteAlias, kagome-plateau v0.9.1, main manuscript §1.3. Earlier ring comparison.','https://github.com/DiscreteAlias/kagome-plateau/blob/23e2c056ea747e08abacb4cf7a9205afa84a0c19/paper/kagome-79.tex#L168-L175')
link(44,745,'[3]  Pudleiner & Mielke, §4.2.','https://arxiv.org/abs/1505.03912')
link(194,745,'[4]  Drescher & Mielke, §4.1. Related hard-core boson clusters.','https://arxiv.org/abs/1704.03905')
doc.showPage()
doc.save()
