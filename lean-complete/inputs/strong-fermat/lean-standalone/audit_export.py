"""Pass through leanexport 3.1 NDJSON, requiring the actual named theorem.

This is a stream sanity check, not a proof verifier. con-ron downstream
performs the independent check. Input and output bytes are identical.
"""
import hashlib
import json
import sys

targets = sys.argv[1:] or ["StrongFermat.norm_from_rows"]
names = {0: ""}
found = {t: 0 for t in targets}
axioms = set()
digest = hashlib.sha256()
for count, line in enumerate(sys.stdin.buffer, 1):
    digest.update(line)
    if b'"in":' in line or b'"thm":' in line or b'"axiom":' in line:
        rec = json.loads(line)
        if "in" in rec:
            part = rec["str"] if "str" in rec else rec["num"]
            parent = names[part["pre"]]
            leaf = part["str"] if "str" in part else str(part["i"])
            names[rec["in"]] = f"{parent}.{leaf}" if parent else leaf
        if "axiom" in rec:
            axioms.add(names[rec["axiom"]["name"]])
        if "thm" in rec and names[rec["thm"]["name"]] in found:
            if "type" not in rec["thm"] or "value" not in rec["thm"]:
                raise ValueError("theorem missing proof or type")
            found[names[rec["thm"]["name"]]] += 1
    sys.stdout.buffer.write(line)

if set(found.values()) != {1}:
    raise ValueError(f"target theorem counts {found}")
if not axioms.issubset({"Classical.choice", "propext", "Quot.sound"}):
    raise ValueError(f"unexpected axiom in export: {sorted(axioms)}")

print(f"Target theorems with proofs: {found}", file=sys.stderr)
print(f"Exported axiom records: {', '.join(sorted(axioms))}", file=sys.stderr)
print("Quotient primitives are represented separately.", file=sys.stderr)
print(f"Export records: {count}", file=sys.stderr)
print(f"Stream SHA256: {digest.hexdigest()}", file=sys.stderr)

