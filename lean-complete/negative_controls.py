"""Exercise the failure paths of the independent checker on temporary copies."""
import json
from pathlib import Path
import tempfile
from verify_fifth import ROOT, check


def changes():
    yield "no auxiliary primes", lambda x: x.update(primes=[]), "strict bound"
    yield "zero constant term", lambda x: x["coefficients"].__setitem__(0, "0x0"), "finite root"
    yield "duplicate prime", lambda x: x["primes"].append(x["primes"][-1]), "distinct"
    yield "composite witness", lambda x: x.update(witness=9), "witness prime"
    yield "bad auxiliary modulus", lambda x: x["primes"].__setitem__(0, 4), "prime"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        for i in range(3):
            file = Path(work) / "altered.json"
            for label, corrupt, expected in changes():
                data = json.loads((ROOT / "certificates" / f"chart{i}.json").read_text())
                corrupt(data)
                file.write_text(json.dumps(data))
                try:
                    check(i, file)
                except ValueError as exc:
                    if exc.args[0][0] != expected:
                        raise
                    print("chart", i, "rejected", label)
                else:
                    raise RuntimeError(f"Accepted modified input for {i}, {label}")
