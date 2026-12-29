#!/usr/bin/env bash
# Independent-kernel configuration follows the official PalomarTemplate approach:
# https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh
set -euo pipefail
cd "$(dirname "$0")/.."
for cmd in bwrap lake lean python3; do command -v "$cmd" >/dev/null; done
# Fail early if the mandatory isolation is unavailable. Never disable it.
bwrap --unshare-all --ro-bind / / --proc /proc --dev /dev /bin/true
prefix=$(lean --print-prefix)
for cmd in lake leanexport leanchecker nanoda_bin con-ron; do test -x "$prefix/bin/$cmd"; done
cfg=$(mktemp)
trap 'rm -f "$cfg"' EXIT
python3 - "$cfg" "$prefix" <<'CONFIG'
import json,sys
from pathlib import Path
config=json.loads(Path('comparator.json').read_text())
assert set(config)=={'challenge_module','solution_module','theorem_names','permitted_axioms'}
# The generated local verifier config is separate from the submitted metadata.
config['external_kernels']={name:[str(Path(sys.argv[2])/'bin'/binary)] for name,binary in [('nanoda','nanoda_bin'),('con-ron','con-ron')]}
Path(sys.argv[1]).write_text(json.dumps(config))
CONFIG
lake exe cache get
lake comparator --config "$cfg"
