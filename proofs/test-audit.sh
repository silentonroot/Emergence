#!/usr/bin/env bash
# Build two corrupted copies in a temporary import path. The project is read-only.
set -eu
cd "$(dirname "$0")"
if ! command -v lake >/dev/null && [[ -x "$HOME/.elan/bin/lake" ]]; then
  export PATH="$HOME/.elan/bin:$PATH"
fi
lake build
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
cp Audit.lean "$stage/"
ln -s "$PWD/.lake/build/lib/lean/Emergence" "$stage/Emergence"
for forbidden in auditSentinel sorryAx; do
  cp Emergence.lean "$stage/"
  if [[ "$forbidden" == auditSentinel ]]; then
    echo 'axiom auditSentinel : False' >> "$stage/Emergence.lean"
  else
    echo 'theorem auditSentinel : False := by sorry' >> "$stage/Emergence.lean"
  fi
  lake env bash -eu -c '
    cd "$1"
    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean -o Emergence.olean Emergence.lean
    if lean -DwarningAsError=true Audit.lean > audit.out 2>&1; then
      echo "audit incorrectly accepted $2" >&2
      exit 1
    fi
    grep -F "depends on unapproved axiom $2" audit.out
  ' bash "$stage" "$forbidden"
done
