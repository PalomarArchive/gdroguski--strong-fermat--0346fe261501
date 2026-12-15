"""Cross-check local logarithm rows directly in the s=x/x0-1 coordinate.
Synthetic local inputs have depth 2 and 3. No global putative solution is used.
The underlying ring is Z[pi]/(p^N, Phi_p(1+pi)) with pi = zeta-1.
"""

from math import comb, prod
from itertools import combinations

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def vp(n):
    if n == 0:
        return digits
    d = 0
    while n % p == 0:
        n //= p
        d += 1
    return d


def coefficients(x):
    return [x] + [0] * (e - 1) if isinstance(x, int) else x.a


class R:
    def __init__(self, a):
        self.a = tuple(v % mod for v in a)

    def __neg__(self):
        return R(-x for x in self.a)

    def __add__(self, o):
        return R(x + y for x, y in zip(self.a, coefficients(o)))

    __radd__ = __add__

    def __sub__(self, o):
        return self + -o

    def __rsub__(self, o):
        return o + -self

    def __mul__(self, o):
        if isinstance(o, int):
            return R(x * o for x in self.a)
        z = [0] * (2 * e - 1)
        for i, x in enumerate(self.a):
            if x:
                for j, y in enumerate(o.a):
                    z[i + j] += x * y
        for k in range(2 * e - 2, e - 1, -1):
            t = z[k]
            if t:
                for j in range(e):
                    z[k - e + j] -= t * rel[j]
        return R(z[:e])

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            return self.inv() ** (-n)
        z = one
        a = self
        while n:
            if n & 1:
                z = z * a
            n >>= 1
            if n:
                a = a * a
        return z

    def inv(self):
        z = one * pow(self.a[0], -1, p)
        n = 1
        while n < digits * e:
            z = z * (2 - self * z)
            n *= 2
        return z

    def __truediv__(self, o):
        if isinstance(o, int):
            scale = p ** vp(o)
            assert all(x % scale == 0 for x in self.a)
            return R(x // scale for x in self.a) * pow(o // scale, -1, mod)
        return self * o.inv()

    def divpi(self):
        assert self.a[0] % p == 0
        t = -self.a[0] // p
        return R([x + t * r for x, r in zip(self.a[1:], rel[1:])] + [t])

    def sigma(self, i):
        k = zeta ** (i % p) - 1
        z = zero
        for x in reversed(self.a):
            z = z * k + x
        return z

    def v(self):
        return min(e * vp(x) + j for j, x in enumerate(self.a))

    def red(self):
        return self.a[0] % p


def local_root(r):
    # Newton in the original equation. The actual division by p in a
    # correction is made only when r-X^p lies in p O.
    x = one
    for _ in range(6):
        x = x + ((r - x**p) / p) / (x ** (p - 1))
    assert (x**p - r).v() >= 60 and (x - 1).v() > 1
    return x


def Dseries(k, i, N):
    C = 4 * k / (1 + k) ** 2  # x0^p / y0^2
    P = [zero] + [comb(p, j) * C for j in range(1, p + 1)]
    # 2(1+P)A'+P'A = 0, A=(1+P)^(-1/2), coefficient recurrence.
    A = [one]
    for j in range(1, N):
        A.append(
            -sum((2 * j - r) * P[r] * A[j - r] for r in range(1, min(p, j) + 1))
            / (2 * j)
        )
    return [
        i * sum(comb(i - 1, m) * A[j - m] for m in range(0, min(i - 1, j) + 1))
        for j in range(N)
    ]


def local_F(s, D):
    # Normalized primitive in original abscissa. This uses neither the
    # variation formula in z nor its asserted leading Taylor terms.
    x = s
    ret = zero
    for n, c in enumerate(D, 1):
        ret = ret + (c * x) / n
        x *= s
    return ret


def state(k):
    Ds = [Dseries(k, i, 36) for i in I]
    row = []
    for i, D in zip(I, Ds):
        center = -sum(local_F(zeta**a - 1, D) for a in range(1, p)) / p
        row.append(center.sigma(pow(i, -1, p)))
    assert min((u - 1).v() for u in row) >= e
    return Ds, row


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum(
        (-1) ** k * v * det([row[:k] + row[k + 1 :] for row in rows[1:]])
        for k, v in enumerate(rows[0])
    )


def cyclo_units():
    def poly(t, a):
        return sum((t**j for j in range(a)), zero)

    # Test the truncated log after zeta -> exp(T), as polynomials with
    # truncated rational exponential coefficients in O/(p).
    from math import factorial

    E = sum((pi**i / factorial(i) for i in range(e)), zero)

    def L(u):
        s = u / u.red() - 1
        return sum(((-1) ** (n + 1) * s**n / n for n in range(1, e)), zero)

    assert (L(E) - pi).v() >= e
    for a in range(2, g + 1):
        log = L(poly(E, a))
        assert log.a[1] % p == ((a - 1) * pow(2, -1, p)) % p
        assert log.a[2] % p == ((a * a - 1) * pow(24, -1, p)) % p
        if p == 7:
            assert log.a[4] % p == ((1 - a**4) * pow(2880, -1, p)) % p
        assert all(log.a[j] % p == 0 for j in range(3, e, 2))
    for t in range(2, p):
        log = L((t - E) / (-1 - E))
        assert log.a[3] % p == (-t * (t + 1) * pow(6 * (t - 1) ** 3, -1, p)) % p
    print("unit expansions and all allowed cubic tests pass", p)


for p, expected in [(5, [2, 4, 2]), (7, [6, 6, 5])]:
    digits = 42
    mod = p**digits
    e = p - 1
    g = e // 2
    I = list(range(1, g + 1))
    rel = [comb(p, j + 1) for j in range(e)]
    zero = R(coefficients(0))
    one = R(coefficients(1))
    pi = R([0, 1] + [0] * (e - 2))
    zeta = 1 + pi
    assert (zeta**p - 1).v() >= digits * e
    T = sum((-1) ** (a - 1) * pi**a / a for a in range(1, e))
    ratio = T.divpi()
    cyclo_units()
    k = zeta / (1 + zeta + zeta**2)
    k0 = zeta / (1 + zeta)
    D0, center0 = state(k0)
    D, center = state(k)
    for l in [2, 3]:
        for m in [*range(1, p), -1]:
            h = m * p**l
            for case in range(3):
                M = e * (l - 1) + (-1 if case == 0 else 1)

                def U(a):
                    if case == 2:
                        return 1 - h * zeta**a
                    if case == 1:
                        return 1 + (one * h) / (-1 - zeta**a)
                    return 1 + (one * h).divpi() / (1 - zeta**a).divpi()

                def variation(a, b, r):
                    u = U(a) / U(r)
                    w = U(b) / U(r)
                    assert ((w - 1) - (k if case != 2 else k0) * (u - 1)).v() > 90
                    s = local_root(u * w) - 1
                    assert s.v() == M
                    return [
                        local_F(s, ds).sigma(pow(i, -1, p))
                        for i, ds in zip(I, D if case != 2 else D0)
                    ]

                if case < 2:
                    v = variation(*((1, 2, 4) if case == 0 else (1, -1, -2)))

                    def scale(row):
                        if case == 0:
                            return [(x * T) / (h // p) for x in row]
                        return [(x / (h // p)).divpi() / ratio for x in row]

                    f = scale(v)
                    # In this branch k is real. Direct Galois conjugation of the integral gives the second point.
                    b = scale(scale([x + x.sigma(-1) for x in v]))
                    if case == 0:
                        rows = [center, f, b][:g]
                    else:
                        rows = [
                            center,
                            [
                                (x - y).divpi().divpi() / (ratio**2)
                                for x, y in zip(f, center)
                            ],
                        ]
                        if p == 7:
                            rows.append(
                                [
                                    (x - 2 * y + z).divpi().divpi().divpi().divpi()
                                    / (ratio**4)
                                    for x, y, z in zip(b, f, center)
                                ]
                            )
                else:
                    A = [variation(1 + s, 2 + s, 3 + s) for s in range(g)]
                    den = [
                        (i * (1 + k0) * (zeta**3 - zeta)).sigma(pow(i, -1, p)).divpi()
                        for i in I
                    ]
                    A = [
                        [((x / (h // p)).divpi()) / d for x, d in zip(row, den)]
                        for row in A
                    ]
                    rows = []
                    for _ in range(g):
                        rows.append(A[0])
                        A = [
                            [(x - y).divpi() for x, y in zip(r, s)]
                            for r, s in zip(A[1:], A)
                        ]
                reduced = [[x.red() for x in row] for row in rows]
                nodes = [
                    lambda i: -i * i,
                    lambda i: -pow(3 * i * i, -1, p),
                    lambda i: pow(i, -1, p),
                ]
                assert reduced == [
                    [pow(nodes[case](i), j, p) for i in I] for j in range(g)
                ], (p, l, m, case, reduced)
                assert det(reduced) % p == expected[case]
        print(
            "direct abscissa integrals",
            p,
            "depth",
            l,
            "tested",
            p,
            "choices of leading unit in each branch",
        )
