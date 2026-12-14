"""Compile Audit.lean and check each listed declaration's trusted axioms."""

import re
import subprocess
import sys
from collections import Counter
from pathlib import Path


root = Path(__file__).resolve().parents[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
audit = (root / "Audit.lean").read_text(encoding="utf-8")
expected = Counter(re.findall(r"^#print axioms (\S+)", audit, re.MULTILINE))
result = subprocess.run(
    ["lake", "env", "lean", "Audit.lean"], cwd=root,
    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=False,
)
if result.returncode:
    print(result.stdout, end="", file=sys.stderr)
    sys.exit(result.returncode)

reports = re.findall(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    result.stdout, re.MULTILINE,
)
actual = Counter(name for name, _ in reports)
if not expected or actual != expected:
    sys.exit(f"Axiom reports do not match Audit.lean. Missing: {expected - actual}. Extra: {actual - expected}.")
for name, axioms in reports:
    unexpected = {a.strip() for a in axioms.split(",") if a.strip()} - allowed
    if unexpected:
        sys.exit(f"{name} depends on unexpected axioms: {', '.join(sorted(unexpected))}")
print(f"Checked the axioms of {len(actual)} declarations.")
