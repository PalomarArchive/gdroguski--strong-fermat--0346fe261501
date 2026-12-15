"""Direct check of the signed box for p = 11 and 13, independent of the Lean tables.

For q = 1 mod 2p, lift each nonidentity p-th root modulo q to q^p.
Check that the congruence x = root * y mod q^p has no solution in the
signed box 0 < |y| < 4096 and |x| < 4096. See Section 8 of the paper
and StrongFermat.finite_check for the reduction to these congruences.
"""
from math import isqrt


def check(p, expected):
    primes = lifts = 0
    for q in range(2 * p + 1, 8193, 2 * p):
        if any(q % d == 0 for d in range(2, isqrt(q) + 1)):
            continue
        primes += 1
        modulus = q**p
        # Raising to q^(p-1) preserves the residue and kills the component
        # in 1+q Z modulo q^p. The p-1 nontrivial roots lift uniquely.
        residues = {a for a in range(2, q) if pow(a, p, q) == 1}
        roots = {pow(a, q ** (p - 1), modulus) for a in residues}
        if len(roots) != p - 1 or {r % q for r in roots} != residues:
            raise ArithmeticError(f"Incomplete roots at {(p, q)}")
        for r in roots:
            if pow(r, p, modulus) != 1:
                raise ArithmeticError(f"Bad lift at {(p, q, r)}")
            lifts += 1
            # Simultaneous negation lets us assume y > 0. The distance
            # to the nearest multiple of q^p handles both signs of x.
            for y in range(1, 4096):
                x = (r * y) % modulus
                if min(x, modulus - x) < 4096:
                    raise ArithmeticError(f"Surviving congruence at {(p, q, r, x, y)}")
    if (primes, lifts) != expected:
        raise ArithmeticError(f"Unexpected totals at {p}: {(primes, lifts)}")
    print(f"p={p}: {primes} primes, {lifts} lifts, {4095 * lifts} tests, no survivors")


if __name__ == "__main__":
    check(11, (103, 1030))
    check(13, (82, 984))
