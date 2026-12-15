"""Exact margins and the five-row certificate in Sections 2 and 3 of the paper.
No external theorem, valuation argument, or Galois averaging is verified here.
Python 3.8+ standard library.
"""
from fractions import Fraction as Q
from math import gcd

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def logs(x, n=96):
    """Enclose log x by the atanh series and a geometric majorant, x >= 1."""
    t = Q(x - 1, x + 1)
    assert 0 <= t < 1
    low = 2 * sum(t**(2*i+1) / (2*i+1) for i in range(n))
    return low, low + 2*t**(2*n+1)/((2*n+1)*(1-t**2))


a,b,c,d = map(Q, ("1.73205","0.99585","0.96467","0.73299"))
assert a*a < 3 and b*b < Q(120,121)
assert c**8 < Q(3,4) and d**8 < Q(1,12)
j = Q(".464")
assert a*b*(c+d)/2 - 1 == Q(".464114605093775") > j
assert 12 < Q(5,2)**4
assert 10*Q(11-2,11) <= 11-Q(5,2) and Q(10,11) < 1
assert 2*j < 1
l2, u2 = logs(2)
_, u3 = logs(3)
l26,_ = logs(26,144)
assert Q(".693") < l2 < u2 < Q(".694") and l26 > Q("3.25")
# Use the conservative upper bound for K_+(3) from the stated corollary.
fee = -Q(".85")
assert fee + u2 + Q(3,2)*u3 < Q("1.50")
assert fee + u2 + u3 < Q(".95")
slope = lambda p: (j-Q(1,3))*p-Q(5,6)
right = Q(13,6)*u2 + Q(".95")
assert slope(13)*l26 > right
assert slope(11) == Q(".604") and slope(11)*6*l2 > right
print("PASS: flag constants, height margins, p >= 13 and |x| < 64 at p = 11")

N, w = 23**4, 133034
assert [q for q in range(23,64,22) if all(q%r for r in range(2,q))] == [23]
assert N == 279841 and w % 23 == 2 and pow(w,11,N) == 1
assert len({pow(w,i,23) for i in range(11)}) == 11
rows = [(133034, -315, 61, 29), (60793, -13, 290, 63),
        (131062, -219, 79, 37), (208603, -316, 55, 41),
        (19214, 347, 335, 23)]
for j, (R, A, B, k) in enumerate(rows, 1):
    assert pow(w, j, N) == R and R*B - A == k*N
    assert gcd(A, B) == 1 and max(abs(A), B) > 63
    assert 63*(B + abs(A)) < N
    print(j, R, A, B, k, "max determinant", 63*(B+abs(A)))
checked = 0
for x in range(2,64):
    for y in range(1-x,x):
        if not y:
            continue
        checked += 1
        if gcd(x,y) != 1 or x*y*(x-y)%23 == 0:
            continue
        assert (x**11 - y**11)%N
print("PASS: five rows and", checked, "signed pairs before filtering")
print("The spectral and geometric inputs are outside this calculation.")
