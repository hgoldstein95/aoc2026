#!/usr/bin/env bash
# Build everything and fail if any `sorry` remains.
# Axiom audits (no sorryAx, no native_decide) live next to each theorem as
# `#guard_msgs in #print axioms ...`, so a plain build enforces them.
set -euo pipefail
cd "$(dirname "$0")/.."
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake build 2>&1 | tee "$log"
if grep -qE "declaration uses .sorry." "$log"; then
  echo "FAIL: some declarations still use sorry" >&2
  exit 1
fi
echo "OK: build clean, no sorry"
