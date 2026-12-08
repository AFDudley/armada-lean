/-
  A real non-vacuity witness for `ArmadaLean/ArmadaNitro.lean` (module comment
  on `reclaim`, operator ruling 2026-12-07, pebble aln-868; `docs/spec-module-
  design.md`). None of `notedValue_conserved`, `no_uncollateralized_mint` or
  `holdings_point_to_live_notes` needs a `spec_premise%` witness (their only
  binder beyond the machine's shared parameters is `s : ReachableState _`, and
  `ArmadaLean.SpecTools.needsWitness` requires no witness when nothing else is
  a hypothesis). That leaves open whether the composed machine's `Step`
  inductive — three constructors added by this operator's own fix (pebble
  aln-868) — is actually inhabited: a `Step` with an unsatisfiable hypothesis
  would still let `notedValue_conserved` hold vacuously for that constructor,
  the same vacuity `writing-lean.md` warns a hypothesis-only spec theorem
  risks. This file rules that out directly: one concrete trace,
  `genesisState → depositFromNote → transfer → reclaim`, fires every `Step`
  constructor in turn and is reachable (`everyStep_reachable`), with 0 `sorry`.

  `V := fun _ _ _ => True` is the trivial FROST verifier (the same choice
  `ArmadaLean/Witness/HubCustodian.lean` makes): every signature verifies, so
  `HubCustodian.IsAuthorized` is discharged by `trivial` at each step and the
  witness is about `Step`'s OWN hypotheses (freshness, the deposit/transfer/
  reclaim guards), not about FROST.

  `Step` and `ArmadaLean.Nitro.Address` are kept fully qualified throughout:
  bare `Step`/`Address` here resolve instead to the unrelated root-level
  `ArmadaLean.Step` (`ArmadaLean.Pool`'s pool machine) and `ArmadaLean.Address`
  (a 160-bit EVM address, `ArmadaLean.Types.Address`) — the same ambiguity
  `ArmadaLean/Witness/HubCustodian.lean`'s module comment warns a bare
  `Term`/`State` risks. -/
import ArmadaLean.ArmadaNitro
import ArmadaLean.Nitro.Lemmas

namespace ArmadaLean.Witness.ArmadaNitro

open ArmadaLean.ArmadaNitro
open ArmadaLean.Nitro (Adjudicator FixedPart Coins Allocation Item Entry ChannelKind)

/-! ### Shared values -/

/-- The trivial FROST verifier: every signature verifies under it. The same
    choice `ArmadaLean/Witness/HubCustodian.lean` makes; the witness below is
    about `Step`'s own data hypotheses, not about FROST. -/
def V : Term → Term → Term → Prop := fun _ _ _ => True

theorem V_trivial (gk sig msg : Term) : V gk sig msg := trivial

def gk0 : Term := Term.val 86800
def tok : Token := ⟨Term.val 86801⟩

/-- The one note live at genesis: contract-owned by this custodian at leaf
    position `0` (`npk gk0 0`), of the module's own token. -/
def pos0 : Nat := 0
def noteVal : Nat := 5
def pre0 : CommitmentPreimage := ⟨npk gk0 pos0, tok, noteVal⟩
def live0 : List (Nat × CommitmentPreimage) := [(pos0, pre0)]

/-- The ledger channel `depositFromNote` deposits the spent note's value
    into. -/
def cDep : FixedPart := ⟨[], 0, ⟨0⟩, 0, .ledger⟩

/-- A second ledger channel, already finalized at genesis with an allocation
    paying the custodian's own external address: this is what `transfer`
    pays out of. The composed machine has no `conclude`/`challenge` step of
    its own (module comment: only `depositFromNote`, `transfer`, `reclaim`),
    so a channel `transfer` reads must already be finalized in `adj0`. -/
def cT : FixedPart := ⟨[], 1, ⟨0⟩, 0, .ledger⟩
def amtT : Nat := 3
def oT : Allocation Term := [⟨ArmadaLean.Nitro.Address.external gk0, .alloc amtT⟩]

/-- Reclaim scaffolding (the same shape as `ArmadaLean.Nitro.NonVacuity.cL`/
    `cV`/`oL`/`oV`, over `ArmadaLean.Nitro.Address Term` instead of
    `Address Nat`): a ledger channel `cL` guarantees a virtual channel `cV`
    for destinations `dA`, `dB`, both already finalized at genesis. -/
def dA : ArmadaLean.Nitro.Address Term := .external (Term.val 86802)
def dB : ArmadaLean.Nitro.Address Term := .external (Term.val 86803)
def cV : FixedPart := ⟨[], 2, ⟨0⟩, 0, .virtual⟩
def amtV0 : Nat := 1
def amtV1 : Nat := 2
def oV : Allocation Term := [⟨dA, .alloc amtV0⟩, ⟨dB, .alloc amtV1⟩]
def cL : FixedPart := ⟨[], 3, ⟨0⟩, 0, .ledger⟩
def amtV : Nat := amtV0 + amtV1
def oL : Allocation Term := [⟨dA, .alloc 0⟩, ⟨dB, .alloc 0⟩, ⟨cV.address, .guarantee amtV [dA, dB]⟩]

/-- The deployment adjudicator: `cDep` unfunded and un-finalized (ready for
    `depositFromNote`), `cT` already finalized and funded for `amtT`
    (ready for `transfer`), `cL`/`cV` already finalized with a matching
    guarantee (ready for `reclaim`). -/
def adj0 : Adjudicator Term :=
  { balances := [(cT.address, amtT)],
    held := amtT,
    status := [(cT, .finalized 0 (.allocation oT) (.allocation oT)),
               (cL, .finalized 0 (.allocation oL) (.allocation oL)),
               (cV, .finalized 0 (.allocation oV) (.allocation oV))],
    now := 0 }

/-- The deployment state. -/
def s0 : State := genesisState gk0 live0 adj0

theorem s0_init : Init gk0 live0 adj0 s0 := rfl

/-! ### Step 1: `depositFromNote` spends `pre0` into `cDep`. -/

def dest1 : ArmadaLean.Nitro.Address Term := .channel cDep
def adj1 : Adjudicator Term :=
  { adj0 with balances := adj0.balances.add dest1 noteVal, held := adj0.held + noteVal }

theorem hDeposit1 : Adjudicator.deposit s0.adj dest1 0 pre0.value = some adj1 := rfl

def s1 : State :=
  { s0 with
      cust := s0.cust.execute 1,
      live := s0.live.erase (pos0, pre0),
      spent := nullifier s0.cust.groupKey pos0 :: s0.spent,
      reg := recordStep s0.reg (hashCommitment pre0) pre0,
      adj := adj1 }

theorem step1 : ArmadaLean.ArmadaNitro.Step V tok s0 s1 :=
  .depositFromNote pos0 pre0 (by decide) rfl rfl (by decide) dest1 0 adj1 hDeposit1 1
    (by decide) (Term.val 0) (V_trivial _ _ _)

/-! ### Step 2: `transfer` pays `cT`'s finalized allocation out to `gk0`,
    re-shielding the payout as a new note at `s1.nextPos`. -/

def adj2 : Adjudicator Term :=
  ((adj1.setStatus cT ((adj1.statusOf cT).withOutcome (.allocation (oT.reduceOwed
      (ArmadaLean.Nitro.Address.external gk0) amtT)))).payTo
        (ArmadaLean.Nitro.Address.external gk0) amtT)
    |> fun s' => { s' with balances := s'.balances.sub cT.address amtT }

theorem hTransfer2 :
    Adjudicator.transfer s1.adj cT (ArmadaLean.Nitro.Address.external s1.cust.groupKey) =
      some adj2 := rfl

def s2 : State :=
  { s1 with
      cust := s1.cust.execute 2,
      live := (s1.nextPos,
        (⟨npk s1.cust.groupKey s1.nextPos, tok, s1.adj.held - adj2.held⟩ : CommitmentPreimage)) ::
        s1.live,
      nextPos := s1.nextPos + 1,
      adj := adj2 }

theorem step2 : ArmadaLean.ArmadaNitro.Step V tok s1 s2 :=
  .transfer cT adj2 hTransfer2 2 (by decide) (Term.val 0) (V_trivial _ _ _)

/-! ### Step 3: `reclaim` moves `cV`'s finalized outcome into `cL`'s ledger
    allocation, bookkeeping-only (no value moves, `reclaim_held_eq`). -/

def adj3 : Adjudicator Term :=
  adj2.setStatus cL ((adj2.statusOf cL).withOutcome
    (.allocation (((oL.addTo dA amtV0).addTo dB amtV1).remove cV.address)))

theorem hReclaim3 : Adjudicator.reclaim s2.adj cL cV = some adj3 := rfl

def s3 : State := { s2 with cust := s2.cust.execute 3, adj := adj3 }

theorem step3 : ArmadaLean.ArmadaNitro.Step V tok s2 s3 :=
  .reclaim cL cV adj3 hReclaim3 3 (by decide) (Term.val 0) (V_trivial _ _ _)

/-! ### The whole trace is reachable, exercising all three constructors. -/

theorem s0_reachable : (machine V tok gk0 live0 adj0).Reachable s0 :=
  ⟨s0, s0_init, .refl⟩

theorem s3_reachable : (machine V tok gk0 live0 adj0).Reachable s3 :=
  ((s0_reachable.tail step1).tail step2).tail step3

/-- **Non-vacuity.** The composed machine's three-step trace
    `genesisState → depositFromNote → transfer → reclaim` is reachable: every
    `Step` constructor this module's fix added (pebble aln-868) is actually
    fireable, not vacuous. -/
theorem everyStep_reachable : Nonempty (ReachableState (machine V tok gk0 live0 adj0)) :=
  ⟨⟨s3, s3_reachable⟩⟩

end ArmadaLean.Witness.ArmadaNitro
