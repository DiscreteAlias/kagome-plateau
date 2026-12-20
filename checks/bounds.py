#!/usr/bin/env python3
"""Integer-only verification of the numerical slack in Sections 8 to 12.
Each step checks a scalar comparison, never a geometric or spectral premise.
"""
from fractions import Fraction
from math import isqrt


def demand(test, label):
    if not test:
        raise ArithmeticError(label)


def run():
    r0, P = 1<<64, 1<<4096
    C = P**8
    L = (1<<40)*C*C
    S = 100*P
    # Sec 8. At u>=4096, floor(u/50)>=u/52 and v-3>=u/25.
    demand(4096*(52-50)>=50*52 and 4096>=400,'side length')
    demand(3*106**2 <= 1<<20,'density loss')
    demand(12*2 <= 1<<32 and 12*8*(1<<20)<=1<<32,'external filter')
    demand(3*(1<<20)<=1<<32,'exponential denominator')
    # Sec 9. Dyadic proof: use 2^{-t} as upper bound on exp(-t).
    demand(r0>=30 and 25**2 < 1<<12,'coarse cover')
    demand(32*r0*r0>=(4*r0+1)**2,'outer volume')
    demand(r0//(1<<35)>37+128+1,'base absorption')
    demand(r0//(1<<35)>2,'dyadic decrease')
    demand((1<<13)*r0**20+(1<<38)*r0**2 <= (2*r0)**20,'induction')
    demand((1<<20) <= r0**12,'rounding')
    demand(4*(2*(r0+10)+1)**2 <= 1<<136,'multiplicity of hole')
    # Common constants before summing the errors.
    demand(2+3*6*(1<<12) <= 1<<20,'reference')
    demand(2*(1<<20)<=1<<21,'inadmissibility')
    demand(36*(1<<12)*(1<<32)+(1<<30)*(1<<32)//4 < 1<<70,'energy losses')
    demand(3*6*18*2*(1<<12)<1<<30,'far variation')
    demand(((1<<21)+(1<<70)+1)*(1<<12)<1<<100,'last step')
    demand(L.bit_length()==65577 and L==(1<<65576),'L')
    demand(3*S*1000*C<L,'finite remainder')
    for exponent in (4096,32768):
        R = 1<<exponent
        T,D,H = 1<<(exponent//16),1<<(exponent//4),isqrt(R)
        demand(T**16==R==D**4==H**2,'roots')
        demand(R//2+r0+10<=R-H and R>100*(T+100),'collar')
        demand(3*(6*R+1)**2<L and 12*R<100*P if R==P else R==C,'disk')
        demand(4*(T+18) < D and 2*(T+18) < H,'taper')
        demand(3*(2*T+21)**2*12*16*4 <= (1<<18)*T*T,'hole accounting')
        demand(2*(1<<18)*T*T<=D,'charge absorption')
        demand(3*(1<<12)*12*2 < 1<<24,'cutoff')
        demand(2*(R+8) < R*4 and 6*(R+8)<8*R,'far support')
        demand((8*R)//(1<<34)>32,'far monotonicity')
        power = min(T//(1<<33), D//2, (8*R)//(1<<34))
        demand(power>72+32*(4+exponent)+40*exponent,'tails')
        demand(40*exponent>172+4096,'positive coefficient')
        print(f'R=2^{exponent}: common bounds passed, tail exponent >= 2^{power.bit_length()-1}')
        if R == C:
            J = R+100*(T+S+1)
            F = 4*S*J
            demand(J < 2*R and 2*(J+S+100)<1000*C,'strip embedding')
            demand(F*2<L and 2*S*J<4*S*R,'strip size')
            demand(8*4*S*(H+100*(T+S+1)+2*S+10)<R,'boundary cost')
            demand(8*21*S<R and J//2-21*S-R//8>=R//4,'strip deficit')
            demand(Fraction(1,16*S)>Fraction(1,(1<<160)*P),'strip reward')
    print('common, transverse and final scalar comparisons passed')


if __name__ == '__main__':
    run()
