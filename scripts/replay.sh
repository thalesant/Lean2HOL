#!/usr/bin/env bash
# One fresh HOL process. Optionally fork the fixed application from
# that same run, after the last generic audit, without any saved state.
# In WSL use bash scripts/replay.sh [--with-application [--refresh-stock]] [--paper]
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
root=$(pwd -P)
switch=${LH_SWITCH:-hol-universe-fork-5.5.2}
application=no
refresh=no
if [[ ${1-} == --with-application ]]; then
  application=yes
  shift
  if [[ ${1-} == --refresh-stock ]]; then refresh=yes; shift; fi
fi
paper=no
if [[ ${1-} == --paper ]]; then paper=yes; shift; fi
if (( $# )); then
  echo "Usage: bash scripts/replay.sh [--with-application [--refresh-stock]] [--paper]" >&2
  exit 2
fi
mkdir -p .local
log=$(mktemp "$root/.local/hol-replay.XXXXXXXX.log")
echo "Replay log: $log"
trap 'tail -n 30 "$log" >&2' ERR

(cd Lean-HOL-Light && sha256sum --check --quiet SHA256SUMS.txt)
sources=$(python3 scripts/check-obligations.py --fingerprint)
if [[ $paper == yes ]]; then supplement=$(sha256sum scripts/{check-paper,check-transports,check-paper-fork,check-native}.ml); fi
if [[ $application == yes ]]; then
  inputs=$(sha256sum proofs/application/{live_size,size_audit,zero_add}.ml)
  if [[ $refresh == no ]]; then python3 scripts/check-obligations.py --application-inputs >/dev/null; fi
  export LH_GENERIC_LOG="$log" LH_FINGERPRINT="$sources"
fi
{
  echo 'loadt (Filename.concat (Filename.dirname project_root) "proofs/replay.ml");;'
  if [[ $application == yes ]]; then
    # The application requires a reviewed stock lock. For a changed
    # stock prefix, verify this run's generic transcript before refreshing
    # that lock. A changed application needs its own review as before.
    if [[ $refresh == yes ]]; then
      cat <<'HOL'
let () =
  lh_check_stock ();
  print_endline (Sys.getenv "LH_FINGERPRINT");
  flush_all ();
  let root = Filename.quote (Filename.dirname project_root)
  and log = Filename.quote (Sys.getenv "LH_GENERIC_LOG") in
  let command = "cd " ^ root ^
    " && python3 scripts/check-replay.py " ^ log ^
    " && python3 scripts/check-obligations.py --write-lock --log " ^ log in
  if Sys.command command <> 0 then failwith "Stock review failed";;
HOL
    fi
    echo '#load "unix.cma";;'
    echo 'loadt (Filename.concat (Filename.dirname project_root) "proofs/application/live_size.ml");;'
  fi
  if [[ $paper == yes ]]; then
    # The paper supplement runs in the stock parent, even when the
    # isolated application was requested. Bind its transcript separately.
    echo 'loadt (Filename.concat (Filename.dirname project_root) "scripts/check-paper.ml");;'
    echo 'loadt (Filename.concat (Filename.dirname project_root) "scripts/check-transports.ml");;'
    if [[ $application == yes ]]; then
      echo 'loadt (Filename.concat (Filename.dirname project_root) "scripts/check-paper-fork.ml");;'
    fi
  fi
  echo 'exit 0;;'
} | opam exec --switch="$switch" -- bash Lean-HOL-Light/details/hol-light/start.sh \
  "$root/hol-light" >"$log" 2>&1

# The OCaml toplevel can return zero even after a failed phrase.
python3 scripts/check-replay.py "$log"
grep -Fx "PASS stage 0 | 13 handoff theorems | 3 stock axioms | $root/Lean-HOL-Light" "$log"
grep -Fx "PASS stage 1 | 50 lemmas | 9 definitions | 3 stock axioms" "$log"
grep -Fx "PASS stage 2 | 79 lemmas | 23 definitions | 3 stock axioms" "$log"
grep -Fx "PASS stage 3 | 118 lemmas | 34 definitions | 3 stock axioms" "$log"
grep -Fx "PASS stage 4 | 186 lemmas | 46 definitions | 3 datatypes | 3 stock axioms" "$log"
grep -Fx "PASS stage 5 | 46 lemmas | 199 definitions | 12 datatypes | 3 stock axioms" "$log"
grep -Fx "PASS stage 6 | 120 lemmas | 38 definitions | 2 datatypes | 3 stock axioms" "$log"
grep -Fx "PASS stage 7 | 47 lemmas | 23 definitions | 1 datatype | 3 stock axioms" "$log"
grep -Fx "PASS stage 8 | 96 lemmas | 50 definitions | 1 datatype | 3 stock axioms" "$log"
grep -Fx "PASS stage 9 | 128 lemmas | 47 definitions | 0 datatypes | 3 stock axioms" "$log"
grep -Fx "PASS stage 10 | 89 lemmas | 22 definitions | 0 datatypes | 3 stock axioms" "$log"
grep -Fx "PASS stage 11 | 131 lemmas | 47 definitions | 1 datatype | 3 stock axioms" "$log"
grep -Fx "PASS stage 12 | 82 lemmas | 32 definitions | 1 datatype | 3 stock axioms" "$log"
grep -Fx "PASS stage 13 | 158 lemmas | 93 definitions | 1 distinctness theorem | 3 stock axioms" "$log"
grep -Fx "PASS stage 14a | 241 lemmas | 60 definitions | 3 stock axioms" "$log"
grep -Fx "PASS stage 14 headers | 46 lemmas | 10 definitions | 3 stock axioms" "$log"
grep -Fx "PASS stage 14 specialization | 48 lemmas | 11 definitions | 3 stock axioms" "$log"
grep -Fx "PASS stage 14 restoration | 12 lemmas | 6 definitions | 3 stock axioms" "$log"
grep -Fx "PASS stage 14 predicates | 8 lemmas | 1 definition | 3 stock axioms" "$log"
grep -Fx "PASS stage 14 retention | 8 lemmas | 0 definitions | 3 stock axioms" "$log"
grep -Fx "PASS stage 14 transfer | 34 lemmas | 5 definitions | 3 stock axioms" "$log"
grep -Fx "PASS stage 14 paths | 22 lemmas | 5 definitions | 3 stock axioms" "$log"
grep -Fx "PASS stage 14 repacking | 10 lemmas | 2 definitions | 3 stock axioms" "$log"
grep -Fx "PASS stage 14 publication | 9 lemmas | 1 definition | 3 stock axioms" "$log"
grep -Fx "PASS stage 14 paint | 17 lemmas | 1 definition | 3 stock axioms" "$log"
grep -Fx "PASS stage 14 origins | 4 lemmas | 0 definitions | 3 stock axioms" "$log"
grep -Fx "PASS stage 14 interface | 4 lemmas | 1 definition | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 selection | 13 lemmas | 3 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 supply | 12 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 owner | 22 lemmas | 1 definition | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 issued | 19 lemmas | 5 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 positive_history | 8 lemmas | 1 definition | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 catalogue | 24 lemmas | 8 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 selected | 6 lemmas | 1 definition | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 cuts | 19 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 boundary | 26 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 evidence | 16 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 positions | 16 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 slots | 15 lemmas | 5 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 admission | 9 lemmas | 4 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 calls | 22 lemmas | 7 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 row_stack | 18 lemmas | 4 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 note_support | 22 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 ordinary_action | 11 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 clearance | 12 lemmas | 2 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 quotient_slots | 9 lemmas | 1 definition | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 mixed_bank | 18 lemmas | 5 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 public_bank | 31 lemmas | 9 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 dispatch_policy | 26 lemmas | 11 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 represented_rows | 15 lemmas | 2 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 two_roots | 13 lemmas | 5 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 two_accept | 19 lemmas | 19 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 two_live | 25 lemmas | 6 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 constructor_terminal | 14 lemmas | 5 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 constructor_sites | 11 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 constructor_uses | 14 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 constructor_data | 15 lemmas | 4 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 pack_skeleton | 21 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 method_insertion | 16 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 restored_output | 8 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 copy_exact | 9 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 constructor_output | 8 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 pack_output | 15 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 input_sections | 8 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 branch_sections | 9 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 ordered_sections | 12 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 method_elim | 9 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 hypothesis_levels | 7 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 pack_shared | 11 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 selected_shared | 11 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 pack_recover | 9 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 pack_sections | 5 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 pack_solution | 11 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 selected_peer | 14 lemmas | 4 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 published_pack | 14 lemmas | 4 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 published_rows | 13 lemmas | 2 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 supplied_peers | 14 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 supplied_rule | 8 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 peer_instance | 7 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 restored_peers | 11 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 publish_restored | 5 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 simple_block | 7 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 pair_written | 17 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 mixed_copy_rows | 10 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 paired_fields | 18 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 cut_endpoint | 16 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 cut_policy | 9 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 sample_descent | 22 lemmas | 5 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 residual_path | 40 lemmas | 6 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 paired_scan | 24 lemmas | 10 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 scan_observations | 21 lemmas | 5 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 paired_start | 16 lemmas | 5 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 history_origin | 9 lemmas | 4 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 replay_origins | 9 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 history_copy_data | 10 lemmas | 5 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 history_block | 13 lemmas | 2 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 selected_headers | 20 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 watched_origins | 16 lemmas | 7 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 marked_projection | 19 lemmas | 3 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 marked_quotient | 19 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 frozen_instructions | 15 lemmas | 3 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 history_dispatch | 13 lemmas | 2 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 recursor_responses | 26 lemmas | 3 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 core_history | 29 lemmas | 6 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 role_history | 41 lemmas | 5 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 nat_recursion | 32 lemmas | 3 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 arithmetic_history | 18 lemmas | 3 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 raw_prefix | 18 lemmas | 7 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 builtin_grants | 28 lemmas | 4 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 designated_fibres | 15 lemmas | 2 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 text_carriers | 24 lemmas | 15 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 text_history | 23 lemmas | 7 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 combined_history | 31 lemmas | 6 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 history_interface | 25 lemmas | 3 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 usual_interpretation | 19 lemmas | 15 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 source_tests | 23 lemmas | 6 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 scope_bound | 30 lemmas | 6 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 stored_block | 14 lemmas | 9 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 full_history | 18 lemmas | 8 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 validation_nodes | 24 lemmas | 6 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 constructor_scope | 7 lemmas | 2 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 14 parameter_checks | 4 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 15 scope | 25 lemmas | 2 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 15 ceiling | 20 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 15 transparent | 6 lemmas | 2 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 15 valuations | 28 lemmas | 3 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 15 conversion | 18 lemmas | 3 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 15 uniform | 6 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 16 truth | 6 lemmas | 1 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 16 naturals | 7 lemmas | 6 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 16 identity | 7 lemmas | 8 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 16 addition | 8 lemmas | 5 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 16 source | 5 lemmas | 9 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 16 transport | 8 lemmas | 0 definitions | 3 stock axioms" "$log"

grep -Fx "PASS stage 16 claims | 6 lemmas | 2 definitions | 3 stock axioms" "$log"

# A changed definition can leave every printed theorem name unchanged.
test "$sources" = "$(python3 scripts/check-obligations.py --fingerprint)"
if [[ $refresh == no ]]; then printf '\n%s\n' "$sources" >>"$log"; fi
grep -Fx "GENERIC | ETA_AX SELECT_AX INFINITY_AX | oc_sizes k is a premise" "$log"
if [[ $paper == yes ]]; then
  grep -Fx "PASS paper | consistency, separation and three nested histories" "$log"
  for name in Rose "Wrap Chain" "Shared mutual"; do
    grep -Fx "PASS nested history | $name" "$log"
  done
  grep -Fx "PASS transports | data rows, parity and Boolean quotients | 3 stock axioms" "$log"
  if [[ $application == yes ]]; then
    grep -Fx "PASS paper parent | 3 stock axioms" "$log"
    native_log=$(sed -n 's/^Native log: //p' "$log")
    if grep -Ei '^[[:space:]]*(exception:|error:|error in included file|fatal error:)' "$native_log"; then exit 1; fi
    grep -Fx "PASS native transports | parity and Boolean quotients | 4 axioms" "$native_log"
    echo "Native log: $native_log"
  fi
  test "$supplement" = "$(sha256sum scripts/{check-paper,check-transports,check-paper-fork,check-native}.ml)"
  echo "$supplement" | tee -a "$log"
fi

if [[ $application == yes ]]; then
  test "$inputs" = "$(sha256sum proofs/application/{live_size,size_audit,zero_add}.ml)"
  size_log=$(sed -n 's/^Application log: //p' "$log")
  test -f "$size_log"
  grep -Fx 'Stock parent intact. Check the application log with --size-log.' "$log"
  echo "Application log: $size_log"
  python3 scripts/check-obligations.py --release --self-test --log "$log" --size-log "$size_log"
fi
