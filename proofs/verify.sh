#!/usr/bin/env bash
# Full verification: build, independent kernel replay of every module, axiom audit, controls.
#
# The kernel replay of each module runs in its own process (Lean 4.36's leanchecker crashes when
# one prefix matches several modules). Replays are independent, so up to EMERGENCE_REPLAY_JOBS of
# them (default 3, the project's core budget) run at once. Every module is still replayed; the
# script checks that every module reported success. Phase and per-module times are printed.
set -eu
main() {
cd "$(dirname "$0")"
if ! command -v lake >/dev/null && [[ -x "$HOME/.elan/bin/lake" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
local t0 t1 t2 t3
t0=$(date +%s)
python3 check_audit_coverage.py
lake build
t1=$(date +%s)
echo "phase-time build $((t1 - t0)) s"

shopt -s globstar
local sources=(Emergence.lean Emergence/**/*.lean)
local done_dir
done_dir=$(mktemp -d "${TMPDIR:-/tmp}/emergence-replay.XXXXXX")
export EMERGENCE_REPLAY_DONE=$done_dir
replay_one() {
  local source=$1 module s e
  module=${source%.lean}
  module=${module//\//.}
  s=$(date +%s)
  EMERGENCE_REPLAY_MODULE=$module lake env lean --stdin <<'LEAN' || { echo "replay FAILED $module" >&2; return 1; }
import LeanChecker
#eval show IO Unit from do
  let some name ← IO.getEnv "EMERGENCE_REPLAY_MODULE"
    | throw (IO.userError "Missing module name")
  Lean.initSearchPath (← Lean.findSysroot)
  replayFromImports name.toName
  IO.println s!"Replayed {name}"
LEAN
  e=$(date +%s)
  echo "replay-time $module $((e - s)) s"
  touch "$EMERGENCE_REPLAY_DONE/$module"
}
export -f replay_one
# Longest-Processing-Time-First (LPT) ordering by .olean size descending (falling back to .lean
# size) so compact-source heavy modules like F7Collar.Block* pack alongside Q4b certificate modules.
for src in "${sources[@]}"; do
  olean=".lake/build/lib/lean/${src%.lean}.olean"
  sz=$(stat -c '%s' "$olean" 2>/dev/null || stat -c '%s' "$src")
  printf '%s %s\n' "$sz" "$src"
done | sort -rn | cut -d' ' -f2- | \
  xargs -P "${EMERGENCE_REPLAY_JOBS:-3}" -I{} bash -c 'replay_one "$1"' _ {}
local n_done
n_done=$(find "$done_dir" -type f | wc -l)
rm -rf "$done_dir"
if [[ $n_done -ne ${#sources[@]} ]]; then
  echo "replay incomplete: $n_done of ${#sources[@]} modules reported success" >&2
  return 1
fi
t2=$(date +%s)
echo "phase-time replay $((t2 - t1)) s (${#sources[@]} modules, ${EMERGENCE_REPLAY_JOBS:-3} at a time)"

lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true MMIControls.lean
t3=$(date +%s)
echo "phase-time audit $((t3 - t2)) s"
echo "phase-time total $((t3 - t0)) s"
}
main "$@"
exit $?
