#!/bin/sh
# Write the manifests of the pinned files of spec 09.6. manifests/problems.sha256 covers TAOCP/Problems and TAOCP/Open. manifests/notation.sha256 covers TAOCP/Notation, TAOCP/Algorithm, TAOCP/V1 to TAOCP/V4, TAOCP/MIX and TAOCP/MMIX, because a change there changes the meaning of many problems. Run it after a change to a pinned file, and commit the manifests in the same pull request.
set -eu
write() {
  out=$1
  shift
  dirs=""
  for d in "$@"; do
    [ -d "$d" ] && dirs="$dirs $d"
  done
  if [ -z "$dirs" ]; then
    : > "$out"
    return
  fi
  # shellcheck disable=SC2086
  find $dirs -name '*.lean' -type f | LC_ALL=C sort | while read -r f; do
    if command -v sha256sum >/dev/null; then sha256sum "$f"; else shasum -a 256 "$f"; fi
  done > "$out"
}
write manifests/problems.sha256 TAOCP/Problems TAOCP/Open
write manifests/notation.sha256 TAOCP/Notation TAOCP/Algorithm TAOCP/V1 TAOCP/V2 TAOCP/V3 TAOCP/V4 TAOCP/MIX TAOCP/MMIX
echo "the manifests are written"
