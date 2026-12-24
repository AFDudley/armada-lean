# Handoff: armada-lean

State as of 2026-12-23 (`integrated` @ `5d2e439`, linear history; all prior linked worktrees cleaned up).

Design and scope references:
- `armada-laconic/labbook/2026-11-20-temper-and-the-dsl.md` §3 (Charter `machine` replaces hand-written dispatch)
- `armada-laconic/labbook/2026-12-09-charter-full-dsl-and-nitro-scope.md` (full Charter required; virtual channels in scope; legacy `exophial` work paused)

## What is on `integrated` (`5d2e439`)

- `ArmadaLean.HubCustodian` (FROST-only, zero delegate keys), `ArmadaLean.ArmadaNitro` (composed note-native Nitro adjudicator + pool), and `theorem_present` gate checks.
- Landed `feat/fix-nitro-model-and-says` (`815dd15`, atop `feat/remove-hashes-only` `354fdfe`): deleted `--hashes-only` bypass, fixed `ArmadaNitro.lean` ghost-state bugs, added 0-`sorry` non-vacuity witness `ArmadaLean/Witness/ArmadaNitro.lean`, fixed fail-open `scripts/verify_says.sh` + `scripts/test_verify_says.py`.
- Landed `w1-lean-shielded-fees-consensus` (`744d15e`) and `w3-lean-verify-says-clean` (`5d2e439`, Mathlib `ite_eq_right`/`getElem?_eq_none_iff` drift fixes).
- `armada-laconic-mono/armada-sol/lakefile.toml` points cleanly at `../../armada-lean`.

## What is still open

1. New Laconic / Nitro Hub contracts are authored directly in Charter (Mathlib-free) rather than extending `armada-lean`.
2. Open Nitro liveness theorems (`ArmadaLean/Nitro/Liveness.lean`: 1 known false statement + 17 open theorems) remain to be closed for final zero-`sorry` sign-off.
3. `lint_ok` ratchet cleanup (`scripts/gate-baseline.json`; preserved on branch `gate/no-ratchet` + child WIPs `cm/batch1`, `lh/03`, `rw/15`), `gate/lean-port`, `statement/held-to-ledger`, and open pebble `aln-c67` remain tracked on their branches / open spec.
4. Legacy `exophial` Pantograph packaging (`exo-*` / `aln-*`) is paused; do not spend work on legacy `exophial`.
