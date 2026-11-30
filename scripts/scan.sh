#!/bin/sh
# Scan the main tree for the escape hatches of spec 09.2: sorry, admit, a new axiom, opaque, native_decide, bv_decide, implemented_by and @[extern]. TAOCP/WIP is not scanned, because TAOCP.lean does not import it. The script prints each hit and exits with code 1 when it finds one.
set -eu
hits=$(grep -rnE '\bsorry\b|\badmit\b|^[[:space:]]*(private |protected )?(axiom|opaque) |native_decide|bv_decide|implemented_by|@\[extern' TAOCP TAOCP.lean --include='*.lean' | grep -v '^TAOCP/WIP/' | grep -vE ':[0-9]+:[[:space:]]*(--|/-|\*)' || true)
if [ -n "$hits" ]; then
  echo "$hits"
  echo "the main tree has an escape hatch; move the proof to TAOCP/WIP"
  exit 1
fi
echo "the main tree has no escape hatch"
