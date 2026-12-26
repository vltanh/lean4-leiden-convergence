#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for check in scripts/checks/*.py; do
    printf '\n%s\n' "$check"
    python3 -E "$check"
done
