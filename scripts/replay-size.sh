#!/usr/bin/env bash
# Start a separate application process. Never reuse a generic proof session.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
root=$(pwd -P)
switch=${LH_SWITCH:-hol-universe-fork-5.5.2}
mkdir -p .local
log=$(mktemp "$root/.local/size-audit.XXXXXXXX.log")
echo "Application log: $log"
trap 'tail -n 25 "$log" >&2' ERR
(cd Lean-HOL-Light && sha256sum --check --quiet SHA256SUMS.txt)
inputs() {
  python3 scripts/check-obligations.py --fingerprint || return 1
  sha256sum proofs/application/size_audit.ml proofs/application/zero_add.ml
}
sources=$(inputs)
opam exec --switch="$switch" -- bash Lean-HOL-Light/details/hol-light/start.sh \
  "$root/hol-light" >"$log" 2>&1 <<'HOL'
loadt (Filename.concat (Filename.dirname project_root) "proofs/replay.ml");;
loadt (Filename.concat (Filename.dirname project_root) "proofs/application/size_audit.ml");;
loadt (Filename.concat (Filename.dirname project_root) "proofs/application/zero_add.ml");;
exit 0;;
HOL
python3 scripts/check-replay.py "$log"
test "$sources" = "$(inputs)"
grep -Fx "GENERIC | ETA_AX SELECT_AX INFINITY_AX | oc_sizes k is a premise" "$log"
grep -Fx "APPLICATION | ETA_AX SELECT_AX INFINITY_AX LEAN_SIZES_AX | 4 axioms" "$log"
grep -Fx "SIZE AXIOM | ?k:num->lean_carrier->bool. oc_sizes k" "$log"
grep -Fx "Checked LH_FIXED_SOUND" "$log"
grep -Fx "FIXED | LH_FIXED_SOUND | closed instance of LH_UNIFORM_SOUND" "$log"
grep -Fx "COMPILED | LH_ZERO_ADD_HOLDS to LH_ZERO_ADD_NATIVE | 4 axioms" "$log"
printf '\nApplication inputs\n%s\n' "$sources" >>"$log"
python3 scripts/check-obligations.py --size-log "$log"
