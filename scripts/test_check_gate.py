#!/usr/bin/env python3
"""Failure tests for `spec_check.py`'s two gate decisions (review
ship-armada/armada-lean#1, finding 3). Run with:

    python3 scripts/test_check_gate.py

No Lean process runs. Each test calls the real decision function with the exact
JSON shape `scripts/spec_report.lean` produces for a `theorem`'s `axioms` list
(confirmed against a real build on 2026-11-12: the fields read here, `name` and
`axioms`, are unchanged by that confirmation).

1. `bad_axioms` used to pass any axiom whose type was not a `Prop`, so a
   declared `axiom x : Empty` passed unconditionally (`Empty : Type`, not a
   `Prop`) and proved anything. `test_axiom_allowlist_rejects_an_unlisted_axiom`
   stands for that axiom with a name outside `ALLOWED_AXIOMS` and checks that
   `bad_axioms` now rejects it.
2. `scripts/check.sh` used to exit 0 on any spec theorem with `sorryAx` in its
   axioms. `test_sorry_gate_rejects_an_unlisted_theorem` checks that
   `unapproved_sorry` now rejects one, and
   `test_sorry_gate_accepts_a_listed_theorem` checks that a theorem with its own
   row in `scripts/approved-open.tsv` still passes.
"""
from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gate_extra  # noqa: E402
import update_gate_baseline  # noqa: E402
import spec_check  # noqa: E402

FAILURES: list[str] = []


def check(name: str, condition: bool, detail: str) -> None:
    if condition:
        print(f"PASS {name}")
    else:
        FAILURES.append(name)
        print(f"FAIL {name}: {detail}")


def test_axiom_allowlist_accepts_the_six() -> None:
    """The three Lean core axioms and the model's three declared primitives:
    the only axioms any spec theorem or witness ever needs."""
    allowed = sorted(spec_check.ALLOWED_AXIOMS) + ["sorryAx"]
    bad = spec_check.bad_axioms(allowed)
    check("axiom_allowlist_accepts_the_six", bad == [], f"bad_axioms({allowed!r}) = {bad!r}")


def test_axiom_allowlist_rejects_an_unlisted_axiom() -> None:
    """Stands for `axiom x : Empty`: a declared axiom outside `ALLOWED_AXIOMS`.
    The old rule ("passes when its type is not a Prop") let this through; the
    allowlist rejects it by name, whatever its type."""
    axioms = ["propext", "ArmadaLean.EmptyAxiom"]
    bad = spec_check.bad_axioms(axioms)
    check("axiom_allowlist_rejects_an_unlisted_axiom",
          bad == ["ArmadaLean.EmptyAxiom"], f"bad_axioms({axioms!r}) = {bad!r}")


def test_sorry_gate_rejects_an_unlisted_theorem() -> None:
    """A spec theorem with `sorryAx` and no row in `scripts/approved-open.tsv`
    fails. Before this gate, `scripts/check.sh` exited 0 on it."""
    members = [{"name": "ArmadaLean.Pool.unlisted_sorry_theorem",
                "axioms": ["propext", "sorryAx"]}]
    rejected = spec_check.unapproved_sorry(members, approved_open={})
    check("sorry_gate_rejects_an_unlisted_theorem",
          rejected == ["ArmadaLean.Pool.unlisted_sorry_theorem"], f"got {rejected!r}")


def test_sorry_gate_accepts_a_listed_theorem() -> None:
    """A spec theorem with `sorryAx` and its own row in
    `scripts/approved-open.tsv` passes."""
    name = "ArmadaLean.Pool.listed_open_theorem"
    members = [{"name": name, "axioms": [
        "propext", "Quot.sound", "sorryAx",
        "ArmadaLean.EdDSAVerify", "ArmadaLean.VerifyAccepts", "ArmadaLean.VerifyOwnedAccepts",
    ]}]
    approved = {name: {"approved": "2026-11-12", "reason": "listed"}}
    rejected = spec_check.unapproved_sorry(members, approved_open=approved)
    check("sorry_gate_accepts_a_listed_theorem", rejected == [], f"got {rejected!r}")


def test_sorry_gate_rejects_the_approved_name_on_a_different_theorem() -> None:
    """An approved-open row names one theorem, not a prefix or a pattern: a
    second theorem with `sorryAx` and no row of its own still fails."""
    members = [{"name": "ArmadaLean.Pool.apply_backward_refinement_run",
                "axioms": ["sorryAx"]},
               {"name": "ArmadaLean.Pool.apply_backward_refinement",
                "axioms": ["sorryAx"]}]
    approved = {"ArmadaLean.Pool.apply_backward_refinement_run":
                {"approved": "2026-11-12", "reason": "PE7"}}
    rejected = spec_check.unapproved_sorry(members, approved_open=approved)
    check("sorry_gate_rejects_the_approved_name_on_a_different_theorem",
          rejected == ["ArmadaLean.Pool.apply_backward_refinement"], f"got {rejected!r}")


def test_update_gate_baseline_rejects_hashes_only() -> None:
    """`--hashes-only` used to rewrite `file_hashes` from the current tree
    while keeping the committed `decision_findings`, so an edited file's
    hash matched its new content without the file ever being rescanned
    for `decisionScope` violations — a silent bypass. The flag no longer
    exists: `update_gate_baseline.main` takes no flags, so passing it is
    an argparse "unrecognized arguments" error (exit 2), never a run."""
    try:
        update_gate_baseline.main(["--hashes-only"])
        check("update_gate_baseline_rejects_hashes_only", False,
              "main(['--hashes-only']) returned instead of exiting")
    except SystemExit as e:
        check("update_gate_baseline_rejects_hashes_only", e.code == 2,
              f"SystemExit code = {e.code!r}, want 2")


def test_update_gate_baseline_always_runs_the_real_scan() -> None:
    """A bare run (no flags) must call `gate_extra.compute_baseline` — the
    full `decisionScope` scan — and never assemble a baseline out of the
    existing `decision_findings` plus freshly computed `file_hashes`
    (the `--hashes-only` bypass this closes). Stubs out the expensive
    `lake build`/`decisionScope` work inside `compute_baseline` and
    `write_baseline`'s file write, and checks `compute_baseline` ran
    exactly once with no hash-only path left to take instead."""
    calls: list[Path] = []

    def fake_compute_baseline(root: Path) -> dict:
        calls.append(root)
        return {"lint_summary": {}, "decision_findings": [], "file_hashes": {}}

    writes: list[dict] = []

    def fake_write_baseline(root: Path, baseline: dict) -> None:
        writes.append(baseline)

    real_compute, real_write = gate_extra.compute_baseline, gate_extra.write_baseline
    gate_extra.compute_baseline = fake_compute_baseline
    gate_extra.write_baseline = fake_write_baseline
    try:
        rc = update_gate_baseline.main([])
    finally:
        gate_extra.compute_baseline = real_compute
        gate_extra.write_baseline = real_write
    check("update_gate_baseline_always_runs_the_real_scan",
          rc == 0 and len(calls) == 1 and len(writes) == 1,
          f"rc={rc!r} compute_calls={len(calls)} writes={len(writes)}")


def main() -> int:
    test_axiom_allowlist_accepts_the_six()
    test_axiom_allowlist_rejects_an_unlisted_axiom()
    test_sorry_gate_rejects_an_unlisted_theorem()
    test_sorry_gate_accepts_a_listed_theorem()
    test_sorry_gate_rejects_the_approved_name_on_a_different_theorem()
    test_update_gate_baseline_rejects_hashes_only()
    test_update_gate_baseline_always_runs_the_real_scan()
    if FAILURES:
        print(f"FAILED {len(FAILURES)}: {', '.join(FAILURES)}")
        return 1
    print("PASS all")
    return 0


if __name__ == "__main__":
    sys.exit(main())
