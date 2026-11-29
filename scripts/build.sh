#!/bin/bash
# Build every receipt in this repository against a formal-conjectures checkout,
# then check the #print axioms output and scan the sources.
#
# Usage: scripts/build.sh /path/to/formal-conjectures [OUT_DIR] [LOG_DIR]
#
# The checkout must be at the commit in FORMAL_CONJECTURES_COMMIT, with Mathlib's
# cache fetched and the module FormalConjectures.WrittenOnTheWallII.GraphConjecture133
# built (see README.md).
#
# Environment:
#   J=6            threads per lean process
#   SWAPMAX_MB=    macOS only: kill lean if swap use passes this many MB (unset: no watchdog)
#
# Peak memory is about 14 GB for each Part file. The parts compile one at a time.
set -u
REPO=$(cd "$(dirname "$0")/.." && pwd)
FC=${1:?usage: scripts/build.sh /path/to/formal-conjectures [OUT_DIR] [LOG_DIR]}
FC=$(cd "$FC" && pwd)
OUT=${2:-$REPO/build/olean}
LOGS=${3:-$REPO/build/logs}
J=${J:-6}
mkdir -p "$OUT/LeanHuntNH5" "$LOGS"
OUT=$(cd "$OUT" && pwd)
LOGS=$(cd "$LOGS" && pwd)
SUMMARY=$LOGS/summary.log
: > "$SUMMARY"
say() { echo "$*" | tee -a "$SUMMARY"; }

want=$(cat "$REPO/FORMAL_CONJECTURES_COMMIT")
have=$(git -C "$FC" rev-parse HEAD)
if [ "$have" != "$want" ]; then
  say "formal-conjectures is at $have, expected $want"
  exit 2
fi
say "formal-conjectures $have"
say "toolchain $(cat "$FC/lean-toolchain")"

TIMECMD=""
if [ "$(uname)" = Darwin ]; then TIMECMD="/usr/bin/time -l"
elif /usr/bin/time -v true >/dev/null 2>&1; then TIMECMD="/usr/bin/time -v"; fi

WD=""
if [ -n "${SWAPMAX_MB:-}" ] && [ "$(uname)" = Darwin ]; then
  ( while true; do
      u=$(sysctl -n vm.swapusage | sed -E 's/.*used = ([0-9.]+)M.*/\1/' | cut -d. -f1)
      if [ "$u" -gt "$SWAPMAX_MB" ]; then
        echo "WATCHDOG swap ${u}M > ${SWAPMAX_MB}M, killing lean $(date +%T)" >> "$SUMMARY"
        pkill -f "lean -j"
      fi
      sleep 4
    done ) &
  WD=$!
  trap 'kill $WD 2>/dev/null' EXIT
fi

cd "$FC"

# compile NAME FILE [OLEAN]: one lean run, log to $LOGS/NAME.log, stop on failure.
compile() {
  local name=$1 file=$2 olean=${3:-}
  local oflag=""
  [ -n "$olean" ] && oflag="-R $REPO/src -o $olean"
  say "=== $name start $(date +%T)"
  lake env sh -c "LEAN_PATH=\"\$LEAN_PATH:$OUT\" $TIMECMD lean -j $J $oflag $file" > "$LOGS/$name.log" 2>&1
  local rc=$?
  say "=== $name exit $rc $(date +%T) errors=$(grep -c ': error' "$LOGS/$name.log")"
  if [ $rc -ne 0 ]; then say "STOP at $name"; exit 1; fi
}

# 1. Two stand-alone receipts.
compile C133Week "$REPO/src/C133Week.lean"
compile WangXuAxioms "$REPO/src/WangXuAxioms.lean"

# 2. The chain: Base, Part01..Part12 (each imports the previous), then C133Week8.lean.
for m in Base Part01 Part02 Part03 Part04 Part05 Part06 Part07 Part08 Part09 Part10 Part11 Part12; do
  compile "$m" "$REPO/src/LeanHuntNH5/$m.lean" "$OUT/LeanHuntNH5/$m.olean"
done
compile C133Week8 "$REPO/src/C133Week8.lean"

# 3. Check the axiom output and scan the sources.
python3 "$REPO/scripts/check.py" "$REPO" "$LOGS" | tee -a "$SUMMARY"
exit "${PIPESTATUS[0]}"
