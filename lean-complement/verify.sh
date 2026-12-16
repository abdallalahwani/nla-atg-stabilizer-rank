#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 prepare.py "$@"
lake exe cache get
mkdir -p .check
lake env bash -eu -o pipefail -c '
export LEAN_PATH="$PWD/.check:$LEAN_PATH"
lean --version
lean -o .check/Origin.olean Origin.lean
echo "Origin compiled"
lean -o .check/Complement.olean Complement.lean
echo "Complement compiled"
LEAN_NUM_THREADS=2 leanchecker -v Origin
LEAN_NUM_THREADS=2 leanchecker -v Complement
echo "Kernel replay succeeded for both modules."
' 2>&1 | tee verification-local.txt
