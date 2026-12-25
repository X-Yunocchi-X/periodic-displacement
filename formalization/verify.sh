#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -ne 1 ]; then printf 'usage: bash verify.sh /absolute/path/to/mathlib4\n' >&2; exit 2; fi
FORM=$(cd "$(dirname "$0")" && pwd -P)
MATH=$(cd "$1" && pwd -P)
PIN=c44e0c8ee63ca166450922a373c7409c5d26b00b
ACTUAL=$(git -C "$MATH" rev-parse HEAD)
[ "$ACTUAL" = "$PIN" ] || { printf 'unexpected Mathlib revision: %s\n' "$ACTUAL" >&2; exit 2; }
VERSION=$(lean --version)
[[ "$VERSION" == *'version 4.19.0'* && "$VERSION" == *'6caaee842e94'* ]] || { printf '%s\n' "$VERSION" >&2; exit 2; }
BUILD=$(mktemp -d)
trap 'rm -rf "$BUILD"' EXIT
printf 'UTC: %s\n%s\nMathlib: %s\n' "$(date -u '+%FT%TZ')" "$VERSION" "$ACTUAL"
printf 'Source hashes:\n'
(cd "$FORM" && sha256sum *.lean verify.sh)
if grep -nE '(^|[^A-Za-z0-9_])(axiom|sorry|admit|native_decide)([^A-Za-z0-9_]|$)' "$FORM"/*.lean; then
  printf 'Unpermitted proof shortcuts or user-added axioms found.\n' >&2; exit 2
fi
cd "$MATH"
lake env bash -s -- "$FORM" "$BUILD" <<'INNER'
set -euo pipefail
FORM=$1; BUILD=$2
export LEAN_PATH="$BUILD:$LEAN_PATH"
for NAME in Core Chart Portal Rewire CurvatureArithmetic PeriodBounds GeometryCertificates Witnesses; do
  printf '\n-- %s.lean --\n' "$NAME"
  lean --root="$FORM" -DwarningAsError=true -o "$BUILD/$NAME.olean" "$FORM/$NAME.lean"
  printf 'exit: 0\n'
done
INNER
printf '\nPASS: 8 modules compiled with warnings treated as errors.\n'

