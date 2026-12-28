#!/usr/bin/env bash
# Start one interactive toplevel. Run inside tmux to keep it between chats.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
export LEAN_HOL_ROOT=$(cd -- "$here/../.." && pwd -P)
cd -- "${1:?Usage: bash start.sh /path/to/pinned-hol-light}"
test -x ./hol.sh || { echo "Build the pinned HOL Light checkout first." >&2; exit 1; }
pin=096417cac706ff0818f739bbc19f2ed499e43283
if [[ -e .git ]]; then
  [[ $(git rev-parse HEAD) == "$pin" ]] && git diff --quiet HEAD -- ||
    { echo "Expected clean HOL Light commit $pin" >&2; exit 1; }
fi
sha256sum --check <<'HASHES'
7231bc699600b47ebfa5c8a5ddac0dadbec578c85f3ffb15ad3693aca81b4c29  hol.ml
0ec2be14541a9a20ebc1751237d92a573d48d34a97c77cbd4acc14dba7237488  fusion.ml
cc7d62fd7cbeacc61fc841b45b5319af6083819fcb257fc52d88d79131f130e4  Library/wo.ml
ad1a9cb3dbd7fa7fb1147ea23ef221d56c4a443c5adc7b4637cdd7930513cefc  Library/card.ml
HASHES
sha256sum "$here/coherence.ml" "$here/session.ml" "$here/health.ml"
./hol.sh -version
export HOL_ML_PATH="$here/session.ml"
export LINE_EDITOR=env
unset HOLLIGHT_LOAD_PATH
exec ./hol.sh
