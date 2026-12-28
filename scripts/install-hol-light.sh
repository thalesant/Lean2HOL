#!/usr/bin/env bash
# Build the pinned upstream kernel and standard libraries in this checkout.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
root=$(pwd -P)
switch=${LH_SWITCH:-hol-universe-fork-5.5.2}
pin=096417cac706ff0818f739bbc19f2ed499e43283
digest=b214ec9cf686b7169ea07d1931ad57a6a45ccc5b814fc989c37dd2bd751ab456
archive=".local/hol-light-$pin.tar.gz"
if [[ $root =~ [[:space:]] ]]; then
  echo 'Choose a checkout path without spaces for the HOL Light build.' >&2
  exit 1
fi
if [[ -e hol-light || -L hol-light ]]; then
  echo 'hol-light/ already exists. Leaving it untouched.' >&2
  exit 1
fi
opam exec --switch="$switch" -- ocamlc -version
(cd Lean-HOL-Light && sha256sum --check --quiet SHA256SUMS.txt)
mkdir -p .local
if [[ ! -f $archive ]]; then
  curl -fLsS --retry 3 "https://codeload.github.com/jrh13/hol-light/tar.gz/$pin" -o "$archive.part"
  printf '%s  %s\n' "$digest" "$archive.part" | sha256sum -c -
  mv -- "$archive.part" "$archive"
fi
printf '%s  %s\n' "$digest" "$archive" | sha256sum -c -
mkdir hol-light
tar -xzf "$archive" --strip-components=1 -C hol-light
(
  cd hol-light
  opam exec --switch="$switch" -- make
  opam exec --switch="$switch" -- ./hol.sh -version
)
echo 'HOL Light is ready. Run bash scripts/replay.sh --with-application --paper'
