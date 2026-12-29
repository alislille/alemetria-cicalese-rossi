#!/usr/bin/env bash
# Build the original legacy proof without changing the project's pinned dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c SHA256SUMS
python3 scripts/check_pins.py --manifest-only
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lean --version | grep -q "version 4.36.0"
lean --version | grep -q "611c117"
# Resolve and fetch packages using the committed Lake manifest. Refuse any changes.
lake env printenv LEAN_PATH >/dev/null
python3 scripts/check_pins.py
if [[ "${USE_MATHLIB_CACHE:-1}" == 1 ]]; then
    lake exe cache get Mathlib
fi
# Build just the required legacy dependency, game modules and Mathlib imports.
lake --fail-fast build +New.Corollaries.Subspace.RothRidout:olean +Mathlib:olean +RU8.GlobalConstruction:olean +RU8.History:olean
python3 scripts/check_pins.py
# The auxiliary proof modules were originally compiled individually. Keep that route.
build="$PWD/.lake/build/lib/lean"
mkdir -p "$build"
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
for m in CP17_ArithmeticPreparation EisensteinRoute CenteredBall Finiteness BinomialRoots Bridge CheckedInterface FinalCandidate; do
    lean -DwarningAsError=true -R "$PWD" -o "$build/$m.olean" "$m.lean"
done
leanchecker -v FinalCandidate
