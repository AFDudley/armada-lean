/-
  The spec statements of `ArmadaLean/ArmadaNitro.lean` (`docs/spec-module-design.md`). One
  `Spec` definition per spec theorem, `∀ hypotheses, Claim conclusion`;
  `#check_spec_bindings` fails the build when
  a theorem's type is not definitionally equal to its definition. A change to this
  file is a change to an approved statement.
-/

import ArmadaLean.ArmadaNitro
import ArmadaLean.SpecTools

open ArmadaLean.SpecTools (Claim)
open ArmadaLean.Nitro (Adjudicator)

namespace ArmadaLean.ArmadaNitro

/-- **Noted value is conserved.** Every reachable state of the composed
    system splits its total value the same way deployment did: the sum
    of every live contract-owned note's value and the adjudicator's own
    custody never moves except between those two places, and never
    changes in total (operator ruling, 2026-12-07, pebble aln-868; module
    comment). -/
def Spec.notedValue_conserved : Prop :=
  ∀ (V : Term → Term → Term → Prop) (token : Token) (gk0 : Term)
    (live0 : List (Nat × CommitmentPreimage)) (adj0 : Adjudicator Term)
    (s : ReachableState (machine V token gk0 live0 adj0)),
    Claim <|
    notedValue s.state + s.state.adj.held =
      notedValue (genesisState gk0 live0 adj0) + adj0.held

/-- **No uncollateralized mint.** The adjudicator's own custody never
    exceeds the system's total value at deployment: `depositFromNote`
    and `transfer` only ever move value `notedValue_conserved` already
    accounts for between the pool's notes and the adjudicator, never
    create new value for the adjudicator to hold (operator ruling,
    2026-12-07, pebble aln-868). -/
def Spec.no_uncollateralized_mint : Prop :=
  ∀ (V : Term → Term → Term → Prop) (token : Token) (gk0 : Term)
    (live0 : List (Nat × CommitmentPreimage)) (adj0 : Adjudicator Term)
    (s : ReachableState (machine V token gk0 live0 adj0)),
    Claim <|
    s.state.adj.held ≤ notedValue (genesisState gk0 live0 adj0) + adj0.held

/-- **Every live note's value points back to real collateral.** The
    total value this module's own ghost bookkeeping attributes to live,
    contract-owned notes never exceeds the system's total value at
    deployment: a note this module mints (`transfer`) always carries
    exactly the value the adjudicator just paid out, never a value
    manufactured from nothing (operator ruling, 2026-12-07, pebble
    aln-868). -/
def Spec.holdings_point_to_live_notes : Prop :=
  ∀ (V : Term → Term → Term → Prop) (token : Token) (gk0 : Term)
    (live0 : List (Nat × CommitmentPreimage)) (adj0 : Adjudicator Term)
    (s : ReachableState (machine V token gk0 live0 adj0)),
    Claim <|
    notedValue s.state ≤ notedValue (genesisState gk0 live0 adj0) + adj0.held

end ArmadaLean.ArmadaNitro

#check_spec_bindings
