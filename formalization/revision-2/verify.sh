#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 1 ]; then echo 'usage: bash verify.sh /absolute/path/to/mathlib4' >&2; exit 2; fi
HERE=$(cd "$(dirname "$0")" && pwd -P)
REPO=$(cd "$HERE/../.." && pwd -P)
MATH=$(cd "$1" && pwd -P)
REV=$(git -C "$MATH" rev-parse HEAD)
[[ "$REV" == c44e0c8ee63ca166450922a373c7409c5d26b00b ]]
VERSION=$(lean --version)
[[ "$VERSION" == *'version 4.19.0'*'6caaee842e94'* ]]
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
printf 'UTC: %s\n%s\nMathlib: %s\n' "$(date -u '+%FT%TZ')" "$VERSION" "$REV"
SOURCES=()
for name in Core Chart Portal Rewire CurvatureArithmetic PeriodBounds GeometryCertificates Witnesses; do SOURCES+=("formalization/$name.lean"); done
SOURCES+=("formalization/supplement/FinalSplice.lean")
for name in Presentation RootedAction RelativeLink SheetReturn ReturnMap DonorOrbit CyclicSchedule; do SOURCES+=("formalization/continuation/$name.lean"); done
for name in RelativeTriangle Monodromy SignedSewing SignedIncidence SignedSheets SignedPortalComposition; do SOURCES+=("formalization/revision-2/$name.lean"); done
(
  cd "$REPO"
  sha256sum "${SOURCES[@]}" formalization/revision-2/verify.sh
  if grep -nE '(^|[^A-Za-z0-9_])(axiom|sorry|admit|native_decide)([^A-Za-z0-9_]|$)' "${SOURCES[@]}"; then
    echo 'Forbidden proof placeholder, user-added postulate or native decision shortcut.' >&2; exit 2
  fi
)
cd "$MATH"
lake env bash -s -- "$REPO" "$BUILD" "${SOURCES[@]}" <<'INNER'
set -euo pipefail
REPO=$1; BUILD=$2; shift 2
export LEAN_PATH="$BUILD:$LEAN_PATH"
for rel in "$@"; do
  file="$REPO/$rel"
  name=$(basename "$file" .lean)
  printf '\n-- %s --\n' "$rel"
  lean --root="$(dirname "$file")" -DwarningAsError=true -o "$BUILD/$name.olean" "$file"
  printf '%s exit: 0\n' "$name"
done
INNER
echo 'PASS: 22 modules compiled with warnings treated as errors.'
