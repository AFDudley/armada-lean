# Handoff: armada-lean

Written 2026-11-21 by session `01a1f9a0`.

## What is to be done

1. **`lint_ok` is a ratchet.** It passes when no count is higher than `scripts/gate-baseline.json`, so an equal or a
   lower count passes (`scripts/gate_extra.py:214`). Gate GRc of armada-laconic `docs/process.md` depends on it. The
   operator ruling of 2026-11-14 (`AGENTS.md`, "Type-doctrine findings") requires zero findings with no stored number.
2. **Pantograph worker packaging (operator ruling 2026-11-26, `docs/pantograph-worker-env.md`, session `7374f164`).**
   Standardize `armada-lean` Lean proof workers on offline-built **Pantograph** (`stanford-centaur/Pantograph` `dev` @ `6479c9bb8ce67e94b24ffba57f59633b3da9b344` for `leanprover/lean4:v4.35.0`, zero fallback `leanprover-community/repl`; commit-boundary gate `scripts/gate_no_recompile.sh && scripts/check.sh` remains batch-only).
   - Prerequisites already merged on `integrated`: `docs/pantograph-worker-env.md` (`8ff8d52`), committed LKB (`4dadec0`), `local_5090` judge tier (`515f33e`), and root `flake.nix` taking `exophial` as a flake input.
   - **Pending (Correct-by-Construction — zero wrapper scripts):** once `exophial` ships its declarative `flake_output` build-graph oracle (`exo-6032`, `exo-f7ba`, `exo-f3e`) and single offline `packages.<system>.pantograph` export + closure/vintage helpers (`exo-888b`, `exo-0ac`, `exo-90f`), rehearse and file the `aln-*` Pantograph worker-packaging pebble directly against `flake_output` (consuming `exophial.packages.<system>.pantograph`, enforcing `disallowedReferences` on `exophial-gate`, and calling `exophial.lib.assertPantographVintage` — never touching `scripts/check.sh` or adding a wrapper script to `oracle_entrypoints`).

## State

- `integrated` is on GitHub.
- The strict check is parked on branch `gate/lean-port` (`f489d01`, worktree `.scratch/gate-lean`). lean-temper
  `docs/design.md` §10 lists its four defects.
- Open pebble `aln-c67` (`spec_check` reports a witness as blocked when the proof never uses the primitive's field)
  is not part of this work.
- `.exophial/cache/dry-run/e6f0a40d…` (a spec written by hand for the proof-level alias rule) and the worktree
  `.scratch/base-ab5b476` came from a session that wrote them without agreement. Nothing depends on them, and they
  can be deleted.
