#!/usr/bin/env python3
"""Deterministic Emergence module discovery, Audit.lean coverage lint, and --sync generator.

Checks:
  1. Disk sources matching verify.sh scope: Emergence.lean and Emergence/**/*.lean
     (explicitly excluding drafts/, .lake/, and standalone scripts).
  2. Reachability from Emergence.lean (transitive import closure; flags orphan modules).
  3. Audit.lean import coverage:
     - Every in-scope module must appear via `import all <Module>`.
     - No plain `import <Emergence.*>` without `all` (preserves private-helper visibility).
     - No missing, duplicate, moved, or unexpected `Emergence.*` imports.
  4. Module header check: flags any in-scope module missing `module` header.
  5. Optional --verify-log check: confirms every in-scope module has `Replayed <Module>`.
  6. Optional --sync mode: appends missing `import all` lines cleanly inside a managed
     marker block at the end of Audit.lean's import block without altering handwritten
     ordering or `#print axioms` statements.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from collections import Counter

IMPORT_RE = re.compile(
    r"^(?:(?:public|private|meta)\s+)*import\s+(all\s+)?([A-Za-z0-9_.]+)",
    re.MULTILINE,
)
SYNC_BEGIN = "-- BEGIN AUTO-SYNCED AUDIT IMPORTS (managed by check_audit_coverage.py)"
SYNC_END = "-- END AUTO-SYNCED AUDIT IMPORTS"

DOCUMENTED_EXCLUSIONS = {
    "Audit.lean": "Verification driver (not part of library root)",
    "AuditF7.lean": "Legacy F7-only audit driver",
    "MMIControls.lean": "Standalone regression controls checked by verify.sh",
    "drafts/": "Unpromoted staging drafts",
    ".lake/": "Lake build cache and Mathlib dependencies",
}


def discover_modules(proofs_dir: pathlib.Path) -> dict[str, pathlib.Path]:
    mods: dict[str, pathlib.Path] = {}
    root_file = proofs_dir / "Emergence.lean"
    if root_file.is_file():
        mods["Emergence"] = root_file
    em_dir = proofs_dir / "Emergence"
    if em_dir.is_dir():
        for p in sorted(em_dir.rglob("*.lean")):
            rel = p.relative_to(proofs_dir).with_suffix("")
            mod = ".".join(rel.parts)
            mods[mod] = p
    return mods


def strip_lean_comments(text: str) -> str:
    """Remove Lean nested `/- ... -/` block comments and `-- ...` line comments."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)


def parse_imports(path: pathlib.Path) -> list[tuple[bool, str]]:
    text = strip_lean_comments(path.read_text(encoding="utf-8"))
    out: list[tuple[bool, str]] = []
    for m in IMPORT_RE.finditer(text):
        out.append((bool(m.group(1)), m.group(2)))
    return out


def has_module_header(path: pathlib.Path) -> bool:
    for line in strip_lean_comments(path.read_text(encoding="utf-8")).splitlines():
        s = line.strip()
        if not s:
            continue
        return s == "module"
    return False


def build_import_graph(mods: dict[str, pathlib.Path]) -> dict[str, list[str]]:
    graph: dict[str, list[str]] = {}
    for mod, path in mods.items():
        imps = [target for _, target in parse_imports(path) if target in mods]
        graph[mod] = sorted(set(imps))
    return graph


def reachable_from(root: str, graph: dict[str, list[str]]) -> set[str]:
    if root not in graph:
        return set()
    seen = {root}
    stack = [root]
    while stack:
        cur = stack.pop()
        for nxt in graph.get(cur, ()):
            if nxt not in seen:
                seen.add(nxt)
                stack.append(nxt)
    return seen


def sync_audit_lean(audit_path: pathlib.Path, missing: list[str]) -> bool:
    if not missing:
        return False
    lines = audit_path.read_text(encoding="utf-8").splitlines()
    # Find last `import all Emergence` line before `import Lean.Util.CollectAxioms`
    insert_idx = None
    for i, line in enumerate(lines):
        if line.strip().startswith("import all Emergence"):
            insert_idx = i + 1
    if insert_idx is None:
        for i, line in enumerate(lines):
            if line.strip().startswith("import "):
                insert_idx = i
                break
    if insert_idx is None:
        raise RuntimeError("Could not locate import block in Audit.lean")

    # If managed block already exists, insert before SYNC_END; else create block
    if SYNC_END in lines:
        end_idx = lines.index(SYNC_END)
        new_lines = [f"import all {m}" for m in sorted(missing)]
        updated = lines[:end_idx] + new_lines + lines[end_idx:]
    else:
        block = [SYNC_BEGIN] + [f"import all {m}" for m in sorted(missing)] + [SYNC_END]
        updated = lines[:insert_idx] + block + lines[insert_idx:]

    audit_path.write_text("\n".join(updated) + "\n", encoding="utf-8")
    return True


def check_coverage(
    proofs_dir: pathlib.Path,
    verify_log: pathlib.Path | None = None,
) -> tuple[bool, dict]:
    mods = discover_modules(proofs_dir)
    graph = build_import_graph(mods)
    reachable = reachable_from("Emergence", graph)
    unreachable = sorted(set(mods) - reachable)

    audit_path = proofs_dir / "Audit.lean"
    if not audit_path.is_file():
        return False, {"error": f"Missing {audit_path}"}

    audit_imports = parse_imports(audit_path)
    em_all: list[str] = []
    em_plain: list[str] = []
    other_imports: list[str] = []
    for is_all, mod in audit_imports:
        if mod == "Emergence" or mod.startswith("Emergence."):
            if is_all:
                em_all.append(mod)
            else:
                em_plain.append(mod)
        else:
            other_imports.append(mod)

    counts = Counter(em_all)
    duplicates = sorted(m for m, c in counts.items() if c > 1)
    audit_set = set(em_all)
    disk_set = set(mods)

    missing_in_audit = sorted(disk_set - audit_set)
    unexpected_in_audit = sorted(audit_set - disk_set)
    missing_module_header = sorted(m for m, p in mods.items() if not has_module_header(p))

    verify_log_check: dict | None = None
    missing_in_replay: list[str] = []
    unexpected_in_replay: list[str] = []
    if verify_log is not None:
        if not verify_log.is_file():
            verify_log_check = {"ok": False, "error": f"Missing verify log: {verify_log}"}
        else:
            log_text = verify_log.read_text(encoding="utf-8", errors="replace")
            replayed = set(re.findall(r"^Replayed\s+([A-Za-z0-9_.]+)\s*$", log_text, re.M))
            audited_m = re.findall(r"Audited\s+(\d+)\s+declarations", log_text)
            total_m = re.findall(r"^phase-time total\s+\d+\s+s\s*$", log_text, re.M)
            has_failure = bool(re.search(r"(^error:|replay FAILED|build failed)", log_text, re.M))
            missing_in_replay = sorted(disk_set - replayed)
            unexpected_in_replay = sorted(replayed - disk_set)
            verify_log_check = {
                "ok": (
                    not missing_in_replay
                    and not unexpected_in_replay
                    and bool(audited_m)
                    and bool(total_m)
                    and not has_failure
                ),
                "replayed_count": len(replayed),
                "audited_declarations": int(audited_m[-1]) if audited_m else None,
                "phase_time_total_present": bool(total_m),
                "has_failure_marker": has_failure,
                "missing_in_replay": missing_in_replay,
                "unexpected_in_replay": unexpected_in_replay,
            }

    errors: list[str] = []
    if "Emergence" not in disk_set:
        errors.append("Missing root module Emergence.lean")
    if unreachable:
        errors.append(f"Orphan modules not reachable from Emergence.lean ({len(unreachable)}): {unreachable[:10]}")
    if missing_in_audit:
        errors.append(f"Modules missing `import all` in Audit.lean ({len(missing_in_audit)}): {missing_in_audit[:10]}")
    if em_plain:
        errors.append(f"Plain `import` (without `all`) for Emergence modules in Audit.lean: {em_plain}")
    if duplicates:
        errors.append(f"Duplicate `import all` entries in Audit.lean: {duplicates}")
    if unexpected_in_audit:
        errors.append(f"Unexpected/moved modules in Audit.lean not on disk: {unexpected_in_audit}")
    if missing_module_header:
        errors.append(f"In-scope modules missing `module` header ({len(missing_module_header)}): {missing_module_header[:10]}")
    if verify_log_check is not None and not verify_log_check["ok"]:
        errors.append(
            f"verify.log check failed: missing={missing_in_replay[:5]} unexpected={unexpected_in_replay[:5]} "
            f"total_present={verify_log_check.get('phase_time_total_present')} "
            f"has_failure={verify_log_check.get('has_failure_marker')}"
        )

    report = {
        "ok": len(errors) == 0,
        "proofs_dir": str(proofs_dir),
        "disk_module_count": len(disk_set),
        "reachable_from_emergence_count": len(reachable),
        "audit_import_all_unique_count": len(audit_set),
        "audit_plain_emergence_imports": em_plain,
        "audit_other_imports": other_imports,
        "orphan_modules": unreachable,
        "missing_in_audit": missing_in_audit,
        "unexpected_in_audit": unexpected_in_audit,
        "duplicate_in_audit": duplicates,
        "modules_without_module_header": missing_module_header,
        "documented_exclusions": DOCUMENTED_EXCLUSIONS,
        "verify_log_check": verify_log_check,
        "errors": errors,
    }
    return len(errors) == 0, report


def main() -> int:
    ap = argparse.ArgumentParser(description="Check or sync Emergence Audit.lean coverage.")
    ap.add_argument("--proofs-dir", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parent)
    ap.add_argument("--verify-log", type=pathlib.Path, default=None)
    ap.add_argument("--sync", action="store_true", help="Append missing `import all` modules to Audit.lean")
    ap.add_argument("--json", action="store_true", help="Emit JSON report")
    args = ap.parse_args()

    ok, report = check_coverage(args.proofs_dir, args.verify_log)
    if args.sync and report.get("missing_in_audit"):
        changed = sync_audit_lean(args.proofs_dir / "Audit.lean", report["missing_in_audit"])
        if changed:
            ok, report = check_coverage(args.proofs_dir, args.verify_log)
            report["synced"] = True

    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        status = "PASS" if ok else "FAIL"
        print(
            f"[audit-coverage] {status}: disk={report.get('disk_module_count')} "
            f"reachable={report.get('reachable_from_emergence_count')} "
            f"audit_import_all={report.get('audit_import_all_unique_count')} "
            f"missing={len(report.get('missing_in_audit', []))} "
            f"unexpected={len(report.get('unexpected_in_audit', []))} "
            f"dups={len(report.get('duplicate_in_audit', []))}"
        )
        for err in report.get("errors", []):
            print(f"  ERROR: {err}", file=sys.stderr)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
