#!/usr/bin/env bash
# Run in Ubuntu WSL. A static inventory is never treated as a proof.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
python3 scripts/check-obligations.py --self-test
python3 scripts/check-stage14-examples.py
mkdir -p .local
summary=$(mktemp .local/review.XXXXXXXX)
bash scripts/replay.sh | tee "$summary"
log=$(sed -n 's/^Replay log: //p' "$summary")
test -f "$log"
python3 scripts/check-obligations.py --ready --log "$log"
