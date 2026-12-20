"""Check reported axioms and generated row counts after a successful Lake build."""
from build import HERE, BUILD
import argparse
import json
import re

BASE = {"Classical.choice", "Quot.sound", "propext"}
EXPECTED = {
    "StrongFermat.Certificate.validPlain", "StrongFermat.Certificate.validPlus",
    "StrongFermat.Certificate.validMinus", "StrongFermat.Certificate.Kernel.finish",
    "StrongFermat.five", "StrongFermat.seven", "StrongFermat.polynomial", "StrongFermat.ideal",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true", help="Refresh theorem-checks.txt")
    args = parser.parse_args()
    reports = []
    found = set()
    rows = 0
    files = sorted(p for p in HERE.glob("*.lean") if p.name != "Challenge.lean")
    for source in files:
        trace = BUILD / (source.stem + ".trace")
        if not (BUILD/(source.stem + ".olean")).is_file() or not trace.is_file():
            raise SystemExit(f"Run lake build AllPrimes first. Missing build for {source.name}")
        raw = source.read_text()
        code = re.sub(r"/-.*?-/", "", raw, flags=re.S)
        if re.search(r"\b(native_decide|axiom|admit|sorry|sorryAx|ofReduceBool|ofReduceNat)\b", code):
            raise SystemExit(f"Unexpected declaration or tactic in {source.name}")
        rows += len(re.findall(r"^theorem row(?:Plain|Plus|Minus)[0-9]+ :", code, re.M))
        records = json.loads(trace.read_text()).get("log", [])
        if any(m.get("level") in {"warning","error"} for m in records):
            raise SystemExit(f"Inspect Lake diagnostic for {source.name}")
        log = "\n".join(re.sub(r"^.*?\.lean:\d+:\d+: ", "", m["message"])
                         for m in records if m.get("level") == "info").strip()
        if not log:
            continue
        if any(s in log for s in ["error:", "warning:", "sorryAx", "ofReduceBool", "_native."]):
            raise SystemExit(f"Inspect {source.stem}.log")
        reports.append(source.name+"\n"+log)
        for name, axioms in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
            actual = {s.strip() for s in axioms.split(",") if s.strip()}
            if not actual <= BASE:
                raise SystemExit(f"Unexpected axiom for {name}: {actual-BASE}")
            found.add(name)
    if EXPECTED - found:
        raise SystemExit(f"Missing axiom reports: {EXPECTED-found}")
    if rows != 1346:
        raise SystemExit(f"Unexpected proof row count {rows}")
    print(f"Checked {len(files)} local sources and {len(found)} axiom reports")
    print(f"Kernel proofs for {rows} certificate rows")
    print("Final polynomial and ideal theorems use only Classical.choice, Quot.sound and propext")
    if args.save:
        (HERE/"theorem-checks.txt").write_text("\n\n".join(reports)+"\n")


if __name__ == "__main__":
    main()
