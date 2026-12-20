"""Independent arithmetic checks on the height cutoffs and prime tests in Section 8."""
from fractions import Fraction as Q
from math import prod


def log_interval(r, n=96):
    x = Q(r)
    u = (x - 1) / (x + 1)
    assert 0 < u < 1
    lower = sum(2 * u**i / i for i in range(1,2*n,2))
    return lower, lower + 2*u**(2*n+1)/((2*n+1)*(1-u**2))


if not __debug__:
    raise SystemExit("Assertions required")
lo2,hi2 = log_interval(2)
_,hi5 = log_interval(5)
lo295,hi295 = log_interval("2.95")
# Take the smallest possible log X at each threshold. The net slopes are positive.
s7 = Q(".455")*6-Q(7,3)
g7 = s7 * 20*lo2 - (4*Q(".455")+1)*hi2 - Q("2.861")
assert s7 > 0 and g7 > 0 and Q(7,3)*20*lo2 >= 9
s5 = Q(".5675")/4-Q(1,8)
g5 = s5*(4*123-4)*lo2-Q(3,4)*hi5-hi295-Q("3.406")
assert s5>0 and g5>0 and lo295+Q(1,8)*(4*123-4)*lo2 >= 9
print("Positive lower bounds for the log contradictions at 2^20 and 2^123",
      float(g7),float(g5))
primes = [29,43,71]
for q,r in zip(primes,[16,41,45]):
    assert all(q%i for i in range(2,q)) and r!=1 and pow(r,7,q)==1
    roots = [pow(r,i,q) for i in range(1,7)]
    assert len(set(roots)) == 6 and 1 not in roots
    for c in [0,1,-1]:
        offsets = [-s if c==0 else pow(c-s,-1,q) for s in roots]
        survivors = [t for t in range(q) if len({pow(t+b,(q-1)//7,q) for b in offsets} - {0}) <= 1]
        assert not survivors
        print("prime",q,"root",r,"branch",c,"survivors",len(survivors))
assert 49*prod(primes)==4338313>2**21
print("Seventh-power divisibility contradiction checked")
