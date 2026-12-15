#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
{
  python3 verification/verify.py
  python3 verification/obstructions.py
} | tee verify.log
