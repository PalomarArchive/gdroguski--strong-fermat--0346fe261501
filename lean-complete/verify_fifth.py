"""Exact independent checker for the three bounded fifth-power charts.

Uses only the Python standard library. The generator and its choice of
polynomials are irrelevant to validity. All residue sets are recomputed.
See FifthCertificate.md for the implication proved by the checks.
"""
from pathlib import Path
import json
import math

ROOT = Path(__file__).resolve().parent
HEIGHT = 2 ** 123


def require(test, *where):
    if not test:
        raise ValueError(where)


def prime(q):
    return q >= 2 and all(q % k for k in range(2, 1 + math.isqrt(q)))


def split(q, c):
    z = next(i for i in range(2, q) if pow(i, 5, q) == 1)
    roots = [pow(z, i, q) for i in range(1, 5)]
    g = [pow(c - u, -1, q) if c else -u for u in roots]
    table = [pow(i, (q-1)//5, q) for i in range(q)]
    for t in range(q):
        if len({table[(t+u) % q] for u in g} - {0}) <= 1:
            yield t


def nonsplit(q, c):
    # Work in F_q[T]/(T^4 + T^3 + T^2 + T + 1). The basis is 1,T,T²,T³.
    def mul(x, y):
        a,b,d,e = x
        u,v,w,r = y
        term = b*r + d*w + e*v
        return ((a*u + d*r + e*w - term) % q, (a*v + b*u + e*r - term) % q,
                (a*w + b*v + d*u - term) % q, (a*r + b*w + d*v + e*u - term) % q)

    one = (1,0,0,0)

    def power(x, n):
        y = one
        while n:
            if n & 1:
                y = mul(x, y)
            n //= 2
            x = mul(x, x)
        return y

    n = (q**(2 if q % 5 == 4 else 4) - 1)//5
    target = power((c,-1,0,0), n) if c else one
    for t in range(q):
        x = (1+t*c, -t, 0, 0) if c else (t,-1,0,0)
        if power(x, n) == target:
            yield t


def check(chart, path):
    with path.open() as stream:
        raw = json.load(stream)
    c = (0,1,-1)[chart]
    D = raw["degree"]
    f = [int(a, 16) for a in raw["coefficients"]]
    require(0 < len(f) <= D+1 and f[-1] != 0, "degree")
    # Prove nonvanishing after removing d^(D - deg f) and integer content.
    h = math.gcd(*f)
    r = raw["witness"]
    require(prime(r), "witness prime")
    reduced = [(a//h) % r for a in f]
    require(reduced[-1] != 0, "infinite root", r)
    for t in range(r):
        require(sum(a * pow(t,j,r) for j,a in enumerate(reduced)) % r != 0,
                "finite root", r, t)
    # Verify a local divisor for every allowed integral pair (a,d).
    # At five we already know 25 divides d.
    modulus = 25**D
    for i, a in enumerate(f):
        require(a % 25**i == 0, "25", i)
    primes = raw["primes"]
    require(len(primes) == len(set(primes)), "distinct")
    slopes = 0
    count = 0
    for q in primes:
        require(prime(q) and q != 5, "prime", q)
        ts = list(split(q, c) if q % 5 == 1 else nonsplit(q, c))
        slopes += q
        count += len(ts)
        m = D//(1 + len(ts))
        require(m > 0, "exponent", q)
        modulus *= q**m
        # Infinite slope.
        for j in range(max(0, D-m+1),len(f)):
            require(f[j] % q**(m-D+j) == 0, "infinity", q, j)
        # Truncated Taylor coefficients by Horner, including the constant.
        small = [a % q**m for a in reversed(f)]
        for t in ts:
            coeff = [0]*m
            for a in small:
                for k in range(m-1,0,-1):
                    coeff[k] = (t*coeff[k]+coeff[k-1]) % (q**m)
                coeff[0] = (t*coeff[0]+a) % (q**m)
            for k, u in enumerate(coeff):
                require(u % q**(m-k) == 0, "finite", q, t, k)
    H = HEIGHT if not c else 2*HEIGHT
    upper = sum(map(abs,f))*H**D
    require(upper < modulus, "strict bound")
    print(f"chart {chart}   c={c}   degree={D}   witness={r}   "
          f"{len(primes)} auxiliary primes   {slopes} slopes   {count} admissible   "
          f"divisor / upper bound >= 2^{(modulus//upper).bit_length()-1}", flush=True)


if __name__ == "__main__":
    for i in range(3):
        check(i, ROOT / "certificates" / f"chart{i}.json")
    print("All three arithmetic certificates passed", flush=True)
