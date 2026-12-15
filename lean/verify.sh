#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
flock /tmp/math-sprint-lean-build.lock bash -euo pipefail -c '
  lean --version
  lake build
  lake env lean Rectangle.lean
' 2>&1 | tee build.log
