"""Replay the reduction and three exported finite proofs with Lean's default kernel.

For each exported proof LeanChecker starts from an empty environment.
An audit of the full endpoint export and a separate replay of AllPrimes check
the assembly. The independent reduction check lives in check.py.
"""
from build import TOOL, ENV, BUILD, PROJECT
import argparse
import time
import subprocess

BRANCHES = ("Plain", "Plus", "Minus")
TARGETS = ["StrongFermat.five", "StrongFermat.seven",
           "StrongFermat.polynomial", "StrongFermat.ideal",
           "StrongFermat.certificate_results"]


REDUCTION = [
    "StrongFermat.five_of_results",
    "StrongFermat.polynomial_of_results",
    "StrongFermat.ideal_of_results",
    "StrongFermat.residual_of_certificates",
    "StrongFermat.Certificate.Evidence.excludes",
    "StrongFermat.Certificate.split_sound",
    "StrongFermat.Certificate.nonsplit_sound",
    "StrongFermat.Certificate.root_sound",
    "StrongFermat.Certificate.local_sound"
]


def export(module, targets, check):
    if not (BUILD / (module + ".olean")).exists():
        raise SystemExit("Build the project first")
    auditor = PROJECT / "lean-standalone/audit_export.py"
    pipeline = 'leanexport "$0" -- "${@:2}" | python3 -EB "$1" "${@:2}"'
    if check:
        pipeline += " | leanchecker --from-export /dev/stdin"
    else:
        pipeline += " > /dev/null"
    start = time.monotonic()
    subprocess.run(["bash","-euo","pipefail","-c",pipeline,module,str(auditor),*targets],
                   cwd=BUILD,env=ENV,check=True)
    print("Passed", module, "elapsed seconds", round(time.monotonic()-start,1), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parts", nargs="*", help="reduction, Plain, Plus, Minus, endpoints or monolithic")
    args = parser.parse_args()
    for part in args.parts or ["reduction", *BRANCHES, "endpoints"]:
        if part in BRANCHES:
            export("FifthEval"+part, ["StrongFermat.Certificate.valid"+part], True)
        elif part == "reduction":
            export("FifthReduction", REDUCTION, True)
        elif part == "endpoints":
            subprocess.run([TOOL/"leanchecker","--verbose","AllPrimes"],cwd=BUILD,env=ENV,check=True)
            print("Replayed the final assembly against its imports", flush=True)
            export("AllPrimes",TARGETS,False)
        elif part == "monolithic":
            export("AllPrimes",TARGETS,True)
        else:
            parser.error(f"Unknown part {part}")


if __name__ == "__main__":
    main()
