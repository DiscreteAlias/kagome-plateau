"""Inverse filter check and an intentionally invalid conditioning."""
from fractions import Fraction as Q
from math import comb


def demand(test,why):
    if not test:
        raise ArithmeticError(why)


def inverse_filter():
    # Test the stronger filter with exact inverses. For fixed l the inverse
    # expectation increases with m, so m=l is the most demanding case.
    worst = Q(0)
    for m in range(1,129):
        delta = 2*Q(2,3)**m
        x = sum(Q(comb(m,j)*2**(m-j),3**m)/(delta+Q(12*j,m)) for j in range(m+1))
        worst = max(worst,x)
        demand(x<1,'rank-one operator test')
    print('inverse filter: all 1 <= m <= l <= 128, max inverse expectation below',
          (worst.numerator*10**7//worst.denominator+1)/10**7)
    # For a crystal at side 9 the event of only AB spins has probability 2^-27.
    # Setting B=A illegally in the filter would imply 1 <= 2*(2/3)^27.
    demand(9**2//3==27 and 2*Q(2,3)**27<1,'negative control')
    print('illegal choice B=A: filter fails for the exact crystal at q=27')


if __name__ == '__main__':
    inverse_filter()
