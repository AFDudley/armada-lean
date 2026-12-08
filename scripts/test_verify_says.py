#!/usr/bin/env python3
"""`scripts/verify_says.sh` used to fail open: `lake env lean ... || true`
swallowed `lean`'s own exit status, and the JSON-error count alone decided
pass/fail — so a crash that printed no `{"severity": "error", ...}` line at
all (an OOM, a panic, a toolchain mismatch) counted as "0 errors found" and
the script exited 0. `test_verify_says_fail_closed_contract` stands for that
crash (plus the JSON-error and clean-run cases of the contract): a fake `lake`
that prints plain non-JSON text and exits 1 must fail closed. Run with:

    pytest scripts/test_verify_says.py
    python3 scripts/test_verify_says.py
"""
from __future__ import annotations

import stat
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VERIFY_SAYS = ROOT / "scripts" / "verify_says.sh"


def _fake_lake(tmp: Path, body: str) -> Path:
    """A fake `lake` executable on `tmp`, ahead of the real one on `PATH`:
    `scripts/verify_says.sh` only ever calls `lake env lean --json ...`, so a
    fake `lake` that ignores its arguments and runs `body` stands in for the
    whole toolchain without a real Lean build."""
    lake = tmp / "lake"
    lake.write_text(f"#!/bin/sh\n{body}\n")
    lake.chmod(lake.stat().st_mode | stat.S_IEXEC | stat.S_IXGRP | stat.S_IXOTH)
    return lake


def _run_with_fake_lake(body: str) -> subprocess.CompletedProcess[str]:
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        _fake_lake(tmp, body)
        env = {"PATH": f"{tmp}:/usr/bin:/bin"}
        return subprocess.run(
            ["bash", str(VERIFY_SAYS), "Fake/DoesNotExist.lean"],
            cwd=ROOT, env=env, capture_output=True, text=True)


def test_verify_says_fail_closed_contract() -> None:
    """`verify_says.sh` must fail closed on a non-JSON `lean` crash (plain panic
    text, exit 1), still fail closed on a reported JSON error line, and still
    exit 0 on a clean run."""
    crash = _run_with_fake_lake('echo "panic: out of memory" >&2; exit 1')
    assert crash.returncode != 0, (
        f"verify_says.sh exited {crash.returncode} on a non-JSON lean crash; "
        f"stdout={crash.stdout!r} stderr={crash.stderr!r}")
    assert "FAIL" in crash.stderr, f"no FAIL reported; stderr={crash.stderr!r}"

    json_err_body = (
        'echo \'{"severity": "error", "fileName": "Fake/DoesNotExist.lean", '
        '"pos": {"line": 1, "column": 0}, "data": "says drifted"}\'; exit 1')
    json_err = _run_with_fake_lake(json_err_body)
    assert json_err.returncode != 0, (
        f"verify_says.sh exited {json_err.returncode} on a reported says-drift; "
        f"stdout={json_err.stdout!r} stderr={json_err.stderr!r}")

    clean = _run_with_fake_lake("exit 0")
    assert clean.returncode == 0, (
        f"verify_says.sh exited {clean.returncode} on a clean lean run; "
        f"stdout={clean.stdout!r} stderr={clean.stderr!r}")


def main() -> int:
    failures = []
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn()
                print(f"PASS {name}")
            except AssertionError as e:
                print(f"FAIL {name}: {e}")
                failures.append(name)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
