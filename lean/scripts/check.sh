#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."

if grep -rnE '\b(sorry|admit|native_decide|unsafe|implemented_by|extern)\b' NBodyMeromorphic Solution.lean RegistrySolution.lean PrintAxioms.lean; then
  echo "ERROR: forbidden token found outside RegistryChallenge.lean" >&2
  exit 1
fi
if grep -rnE '^[[:space:]]*((public|private|protected|noncomputable)[[:space:]]+)*axiom[[:space:]]' NBodyMeromorphic Solution.lean RegistrySolution.lean RegistryChallenge.lean PrintAxioms.lean; then
  echo "ERROR: custom axiom declaration found" >&2
  exit 1
fi

sorry_count=$(grep -cE '^[[:space:]]*sorry[[:space:]]*$' RegistryChallenge.lean)
if [[ "$sorry_count" -ne 8 ]]; then
  echo "ERROR: expected 8 sorry stubs in RegistryChallenge.lean, found $sorry_count" >&2
  exit 1
fi

lake env lean --version
lake build
lake build RegistryChallenge RegistrySolution

report=$(lake env lean PrintAxioms.lean)
printf '%s\n' "$report"
python3 - "$report" <<'PY'
import json
import pathlib
import re
import sys

expected = re.findall(r"^#print axioms (\S+)$", pathlib.Path("PrintAxioms.lean").read_text(encoding="utf-8"), re.M)
targets = set(json.loads(pathlib.Path("comparator.json").read_text(encoding="utf-8"))["theorem_names"])
reported = {}
for name, used in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", sys.argv[1]):
    reported[name] = {word.strip() for word in used.split(",") if word.strip()}
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(expected) != len(set(expected)) or not targets <= set(expected) or set(reported) != set(expected):
    sys.exit("Missing, duplicate, or unexpected declaration in the axiom report.")
if any(deps - allowed for deps in reported.values()):
    sys.exit("A declaration depends on an unpermitted axiom.")
print(f"Verified {len(reported)} named axiom reports, including all {len(targets)} compared declarations.")
PY
