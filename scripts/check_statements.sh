#!/bin/bash
# Run after scripts/build.sh, with the same arguments.
# Compiles C133Week8.lean to an olean, then src/StatementCheck.lean, which checks with
# type_of% that each final theorem has the type of the repository's conjecture133.
# Then reruns scripts/check.py over all logs.
#
# Usage: scripts/check_statements.sh /path/to/formal-conjectures [OUT_DIR] [LOG_DIR]
set -u
REPO=$(cd "$(dirname "$0")/.." && pwd)
FC=${1:?usage: scripts/check_statements.sh /path/to/formal-conjectures [OUT_DIR] [LOG_DIR]}
FC=$(cd "$FC" && pwd)
OUT=$(cd "${2:-$REPO/build/olean}" && pwd)
LOGS=$(cd "${3:-$REPO/build/logs}" && pwd)
J=${J:-6}
[ -f "$OUT/LeanHuntNH5/Part12.olean" ] || { echo "run scripts/build.sh first"; exit 2; }
SUMMARY=$LOGS/summary.log
say() { echo "$*" | tee -a "$SUMMARY"; }
cd "$FC"
for step in "C133Week8.olean:-R $REPO/src -o $OUT/C133Week8.olean $REPO/src/C133Week8.lean" \
            "StatementCheck:$REPO/src/StatementCheck.lean"; do
  name=${step%%:*}; args=${step#*:}
  say "=== $name start $(date +%T)"
  lake env sh -c "LEAN_PATH=\"\$LEAN_PATH:$OUT\" lean -j $J $args" > "$LOGS/$name.log" 2>&1
  rc=$?
  say "=== $name exit $rc $(date +%T) errors=$(grep -c ': error' "$LOGS/$name.log")"
  [ $rc -eq 0 ] || { say "STOP at $name"; exit 1; }
done
python3 "$REPO/scripts/check.py" "$REPO" "$LOGS" | tee -a "$SUMMARY"
exit "${PIPESTATUS[0]}"
