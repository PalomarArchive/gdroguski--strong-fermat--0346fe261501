"""Encode a certificate as Lean literals. All generated inputs are checked by Evidence.valid."""
from verify_fifth import ROOT, split, nonsplit
import math
import json
import sys


def module(i):
    c = [0,1,-1][i]
    name = ["Plain", "Plus", "Minus"][i]
    raw = json.loads((ROOT / "certificates" / f"chart{i}.json").read_text())
    f = [int(a,16) for a in raw["coefficients"]]
    h = math.gcd(*f)
    D = raw["degree"]
    k = D+1-len(f)
    coeff = ",\n    ".join(hex(a//h) for a in f)
    tests = []
    for q in raw["primes"]:
        if q % 5 == 1:
            m = D//(1 + len(list(split(q,c))))
            r = next(j for j in range(2,q) if pow(j,5,q) == 1)
            g = [pow(c-pow(r,j,q),-1,q) if c else (-pow(r,j,q))%q for j in range(1,5)]
            row = ".primeField ⟨" + ",".join(map(str,[r]+g)) + "⟩"
        else:
            m = D//(1 + len(list(nonsplit(q,c))))
            b = 2 if q%5 == 4 else 4
            e = (q**b-1)//5
            row = f".extension {b} {e} {(e+1).bit_length()}"
        tests.append(f"⟨{q}, {m}, {row}⟩")
    body = "] ++ [\n    ".join(",\n    ".join(tests[j:j+100]) for j in range(0,len(tests),100)) if i == 0 else ",\n    ".join(tests)
    options = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 1500000 in\n" if i == 0 else ""
    return name, f"""module

public import FifthProof

@[expose] public section
-- Input literals produced by encode_fifth.py. Soundness is proved in FifthProof.
namespace StrongFermat.Certificate

{options}def data{name} : Evidence where
  witness := {raw["witness"]}
  degree := {D}
  zeros := {k}
  content := {hex(h)}
  coeffs := [
    {coeff}]
  tests := [
    {body}]

end StrongFermat.Certificate
"""


if __name__ == "__main__":
    check = sys.argv[1:] == ["--check"]
    for i in (range(3) if check else list(map(int, sys.argv[1:])) or range(3)):
        name, code = module(i)
        target = ROOT / f"FifthData{name}.lean"
        if check:
            if target.read_bytes() != code.encode():
                raise SystemExit(f"Certificate input mismatch in {target.name}")
            print(f"{target.name} matches the JSON certificate", flush=True)
        else:
            target.write_text(code)
