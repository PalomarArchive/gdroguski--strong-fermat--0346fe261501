"""Replay selected certificate rows through the Lean kernel after lake build.

For example, python3 -EB kernel_rows.py Plus 13001 checks the last row
of the Plus certificate. This does not change the main theorem's axiom set.
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
from build import HERE, ENV, TOOL, BUILD


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("branch",choices=["Plain","Plus","Minus"])
    parser.add_argument("primes",nargs="+",type=int)
    args = parser.parse_args()
    i = ["Plain","Plus","Minus"].index(args.branch)
    c = ["0","1","(-1)"][i]
    primes = json.loads((HERE / "certificates" / f"chart{i}.json").read_text())["primes"]
    name = args.branch
    lines = ["module", f"public import FifthData{name}",
             "namespace StrongFermat.Certificate",
             "set_option maxHeartbeats 0", "set_option maxRecDepth 100000",
             f"def checkedRow (i q : ℕ) : Bool := data{name}.tests[i]?.any fun S =>",
             f"  S.q == q && S.test {c} (pad data{name}.coeffs data{name}.content data{name}.zeros)"]
    for q in dict.fromkeys(args.primes):
        if q not in primes:
            parser.error(f"{q} is not a prime used in {name}")
        label = f"verified{name}{q}"
        lines += [f"theorem {label} : checkedRow {primes.index(q)} {q} = true := by decide +kernel",
                  f"#print axioms {label}"]
    lines += ["end StrongFermat.Certificate"]
    with tempfile.TemporaryDirectory(dir=BUILD) as temp:
        path = Path(temp)/"SelectedRows.lean"
        path.write_text("\n".join(lines)+"\n")
        subprocess.run([TOOL/"lean","-j2","-DwarningAsError=true",path.name],
                       cwd=temp,env=ENV,check=True)
    print("Selected rows passed",name,*args.primes)


if __name__ == "__main__":
    main()
