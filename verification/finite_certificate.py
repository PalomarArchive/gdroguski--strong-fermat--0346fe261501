"""Generate and validate the short-vector tables in lean-standalone/StrongFermat.lean.

Run with Python 3.8+ and no dependencies. The Lean proof checks the
certificates again by kernel reduction and proves why the checks suffice.
"""

from argparse import ArgumentParser
from pathlib import Path


def factors(n):
    """Distinct prime divisors by elementary trial division."""
    result = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            result.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        result.append(n)
    return result


def generator(q):
    """Least positive generator of the multiplicative group of F_q."""
    divisors = factors(q-1)
    return next(t for t in range(2, q)
                if all(pow(t, (q-1)//d, q) != 1 for d in divisors))


def witness(p, q, g, k):
    """Find a short positive (a,b) with a/b a lift of g^k mod q."""
    c = pow(g, k, q)
    m = q**p
    for level in range(2, p+1):
        modulus = q**level
        c = (c - pow(p*c**(p-1), -1, modulus)*(c**p-1)) % modulus
    if pow(c, p, m) != 1:
        raise ArithmeticError("root lift failed")

    # The columns (x,u),(y,v) span a = c*b mod m. Euclidean reduction
    # stops when the second horizontal coordinate first passes sqrt(m).
    x, y, u, v = m, c, 0, 1
    while y*y > m:
        quotient = x//y
        x, y, u, v = y, x-quotient*y, v, u-quotient*v
    det = x*v-y*u
    scale = 3*max(abs(x)+abs(y), abs(u)+abs(v))
    # Round down the basis coordinates of (scale, slope*scale).
    for slope in range(3, 300):
        i = (scale*v-scale*slope*y)//det
        j = (scale*slope*x-scale*u)//det
        a, b = i*x+j*y, i*u+j*v
        if (0 < a < b and 8192*b < m and b % q != 0
                and (pow(g, k, q)*b-a) % q == 0 and pow(a, p, m) == pow(b, p, m)):
            return a, b
    raise ArithmeticError(f"no short witness at {(p,q,k)}")


def table(p):
    rows = []
    primes = 0
    count = 8192//p
    for index in range(count, 0, -1):
        q = index*p+1
        factor = factors(q)[-1]
        if factor != q:
            rows.append((factor, []))
            continue
        primes += 1
        g = pow(generator(q), index, q)
        if not (1 < g < q and pow(g, p, q) == 1):
            raise ArithmeticError(f"bad generator at {(p,q)}")
        rows.append((g, [witness(p, q, g, k) for k in range(p-1, 0, -1)]))

    lines, names = [], []
    for i in range(0, count, 30):
        name = f"cert{p}_{i}"
        names.append(name)
        chunk = ",\n  ".join(map(str, rows[i:i+30]))
        lines.append(f"private def {name} : List Row := [\n  {chunk}]")
    lines.append(f"private def cert{p} : List Row := " + " ++ ".join(names))
    lines.append(f"private theorem cert{p}_ok : rowsOK {p} {count} cert{p} = true := by decide +kernel")
    return "\n".join(lines)+"\n", (count, primes, primes*(p-1))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--print", dest="emit", action="store_true",
                        help="print the regenerated Lean table region instead of comparing it")
    emit = parser.parse_args().emit
    data = ""
    for p in (11, 13):
        text, (n, primes, pairs) = table(p)
        data += text
        if not emit:
            print(f"p={p}: {n} rows, {primes} primes, {pairs} short pairs")
    if emit:
        print(data, end="")
        return
    path = Path(__file__).resolve().parents[1]/"lean-standalone"/"StrongFermat.lean"
    source = path.read_text(encoding="utf-8")
    start = source.index("private def cert11_0 : List Row")
    stop = source.index("\nend\n", start)
    if source[start:stop] != data:
        raise ArithmeticError("regenerated certificate differs from lean-standalone/StrongFermat.lean")
    print("PASS: the entire certificate region matches byte for byte.")


if __name__ == "__main__":
    main()
