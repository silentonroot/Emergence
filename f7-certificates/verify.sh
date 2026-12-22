#!/usr/bin/env bash
# Verify the full-cube F7 certificates: check the data, generate the Lean modules, build them,
# replay every generated module through Lean's kernel checker, and audit the axioms.
#
# Needs elan, Python 3.10+ with numpy, and the Mathlib cache (`cd proofs && lake exe cache get`).
# EMERGENCE_REPLAY_JOBS sets the number of parallel replays (default 3).
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
if ! command -v lake >/dev/null && [[ -x "$HOME/.elan/bin/lake" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
t0=$(date +%s)
phase() { echo "phase-time $1 $(($(date +%s) - t0)) s since start"; }

python3 check_maps.py
python3 emit_lean.py
(cd ../proofs && sha256sum --quiet -c ../f7-certificates/SOURCES.sha256)
echo "generated sources match SOURCES.sha256"
phase generate

cd ../proofs
lake build F7Cert
phase build

done_dir=$(mktemp -d)
trap 'rm -rf -- "$done_dir"' EXIT
export done_dir
replay_one() {
  local module=${1%.lean}
  module=${module//\//.}
  F7CERT_MODULE=$module lake env lean --stdin <<'LEAN' || { echo "replay FAILED $module" >&2; return 1; }
import LeanChecker
#eval show IO Unit from do
  let some name ← IO.getEnv "F7CERT_MODULE"
    | throw (IO.userError "Missing module name")
  Lean.initSearchPath (← Lean.findSysroot)
  replayFromImports name.toName
  IO.println s!"Replayed {name}"
LEAN
  touch "$done_dir/$module"
}
export -f replay_one
sources=(F7Cert.lean F7Cert/*.lean F7Cert/*/*.lean)
printf '%s\n' "${sources[@]}" | xargs -P "${EMERGENCE_REPLAY_JOBS:-3}" -I{} bash -c 'replay_one "$1"' _ {}
replayed=$(find "$done_dir" -type f | wc -l)
[[ $replayed -eq ${#sources[@]} ]] || { echo "replayed $replayed of ${#sources[@]} modules" >&2; exit 1; }
echo "replayed all $replayed modules"
phase replay

lake env lean -DwarningAsError=true AuditF7Cert.lean
phase audit
echo "F7 certificates verified"
