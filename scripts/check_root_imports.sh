#!/usr/bin/env bash
# Verify all .lean files are imported by the root file: `scripts/check_root_imports.sh`
# (the same check as in `.orchestra/validation.sh`).
set -euo pipefail
cd "$(dirname "$0")/.."
lake exe mk_all --lib ConfigurationSpaces --git --check
