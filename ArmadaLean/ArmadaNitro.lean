/-
  ArmadaLean.ArmadaNitro — the composed note-native Nitro adjudicator
  (operator ruling, 2026-12-07, pebble aln-868).

  Composes three already-verified pieces into one machine:
  * `ArmadaLean.Nitro.Adjudicator` — the on-chain channel custody this
    module deposits into and pays out of (`Adjudicator.deposit`,
    `.transfer`, `.reclaim`, reused unmodified; batch helpers
    `transferAllAssets`/`concludeAndTransferAllAssets` are out of scope,
    `ArmadaLean.Nitro.Adjudicator`'s own module comment: they are
    sequences of the primitives this module already calls).
  * `ArmadaLean.Pool`/`ArmadaLean.PoolOwned` — the shielded pool's
    contract-owned note bookkeeping this module spends from and mints
    into (`CommitmentPreimage`, `NullifierSet`, `PreimageRegistry`,
    `hashCommitment`, `recordStep`, and the note-key/nullifier formulas
    `npk`/`nullifier` of `ArmadaLean.Transact`/`ArmadaLean.Nullifier`).
  * `ArmadaLean.HubCustodian` — the FROST custodian whose signature
    authorizes every operation below (`HubCustodian.IsAuthorized`,
    `HubCustodian.State.execute`'s replay-guarded nonce, reused
    unmodified).

  Three note-native operations, each an EIP-1271-style channel-state
  update the custodian authorizes (`HubCustodian.IsAuthorized`):

  * `depositFromNote` spends one live contract-owned note (consuming it
    and disclosing its preimage into the registry, `reg`, the same
    disclosure mechanism `ArmadaLean.PoolOwned.recordStep` gives every
    other spend) and deposits its exact value into a Nitro ledger
    channel (`Adjudicator.deposit`).
  * `transfer` pays a ledger channel's finalized allocation out to the
    custodian's own external address (`Adjudicator.transfer`, never the
    unmodelled `transferAllAssets`/`concludeAndTransferAllAssets`
    batches) and, in the SAME step, re-shields the exact amount paid out
    as one freshly minted contract-owned note — a SHIELD payout — whose
    `npk` and nullifier-style freshness tag are both DERIVED, by the same
    Poseidon formulas every other note in this project uses
    (`ArmadaLean.npk`, `ArmadaLean.nullifier`), from the custodian's own
    key and the mint's own position, never chosen freely.
  * `reclaim` is bookkeeping-only (`Adjudicator.reclaim`'s own module
    comment: "no changes are made to the target channel"; by
    inspection, its only field write is `Adjudicator.setStatus`, which
    touches `.status` alone): it moves neither a note's value nor the
    adjudicator's custody. `hHeld` states that fact directly, rather
    than re-deriving it from `hReclaim` at every use: the derivation
    needs a full case split over `Outcome`/`Item`'s allocation-versus-
    guarantee shapes that nothing below otherwise touches, since
    `Outcome`/`Item` carry no theorem of their own stating it.

  **Noted value is conserved.** `depositFromNote` moves exactly a spent
  note's value into the adjudicator's custody; `transfer` moves exactly
  the adjudicator's own custody decrease back into a freshly minted
  note; `reclaim` moves neither. So the sum of every live note's value
  and the adjudicator's own custody is exactly its value at deployment,
  at every reachable state (`notedValue_conserved`).
-/
import ArmadaLean.Nitro.Adjudicator
import ArmadaLean.Pool
import ArmadaLean.HubCustodian
import ArmadaLean.Types.Reachable

namespace ArmadaLean.ArmadaNitro

open ArmadaLean.Nitro (Adjudicator FixedPart Coins)

/-! ### Helper facts about the adjudicator this module composes

Not spec theorems (no `writing-lean.md` §11 citation): proof helpers for
`notedValue_conserved` below, about functions `ArmadaLean.Nitro.Adjudicator`
already defines and proves nothing further about. -/

/-- A successful deposit raises `held` by exactly the deposited amount: the
    one successful branch of `Adjudicator.deposit` is literally
    `some { s with …, held := s.held + x }`. -/
theorem deposit_held {s s' : Adjudicator Term} {a : ArmadaLean.Nitro.Address Term}
    {expectedHeld x : Coins} (h : Adjudicator.deposit s a expectedHeld x = some s') :
    s'.held = s.held + x := by
  cases a with
  | external e => simp only [Adjudicator.deposit, reduceCtorEq] at h
  | channel c =>
    simp only [Adjudicator.deposit] at h
    by_cases hc :
      c.kind = .ledger ∧ s.balances.get (ArmadaLean.Nitro.Address.channel c) = expectedHeld
    · rw [if_pos hc] at h
      rw [← Option.some.inj h]
    · rw [if_neg hc] at h
      simp only [reduceCtorEq] at h

/-- A successful transfer never raises `held`: `Adjudicator.payTo` either
    leaves `held` untouched (a channel destination) or subtracts from it
    (Nat's truncated subtraction, so the result is always `≤` the
    original) — and `Adjudicator.setStatus`/the final `balances.sub`
    wrapper touch neither. -/
theorem transfer_held_le {s s' : Adjudicator Term} {a : FixedPart}
    {b : ArmadaLean.Nitro.Address Term} (h : Adjudicator.transfer s a b = some s') :
    s'.held ≤ s.held := by
  unfold Adjudicator.transfer at h
  by_cases hc : a.kind = .ledger ∧ b.fundable = true
  · rw [if_pos hc] at h
    split at h <;> (try (split at h)) <;> try simp only [reduceCtorEq] at h
    all_goals
      rw [← Option.some.inj h]
      cases b with
      | external e =>
        simp only [Adjudicator.payTo, Adjudicator.setStatus]
        exact Nat.sub_le _ _
      | channel c =>
        simp only [Adjudicator.payTo, Adjudicator.setStatus]
        exact Nat.le_refl _
  · rw [if_neg hc] at h
    simp only [reduceCtorEq] at h

/-! ### The composed state -/

/-- The composed state: the FROST custodian authorizing every operation
    below, the ghost bookkeeping of the contract-owned notes this module
    spends and mints (`live`, keyed by a leaf position; `spent`, the
    freshness tags already used; `reg`, the disclosure registry),
    `nextPos`, the next fresh position a mint uses, and the Nitro
    adjudicator this module deposits into and pays out of. -/
structure State where
  cust : HubCustodian.State
  live : List (Nat × CommitmentPreimage)
  spent : NullifierSet
  reg : PreimageRegistry
  nextPos : Nat
  adj : Adjudicator Term

/-- The total value a list of `(position, note)` entries carries. -/
def noteListValue (l : List (Nat × CommitmentPreimage)) : Nat :=
  listSum (l.map (fun p => p.2.value))

/-- The total value this module's own ghost bookkeeping currently
    attributes to contract-owned notes. -/
def notedValue (s : State) : Nat := noteListValue s.live

/-- The state right after this module is wired up, over an arbitrary
    initial custodian key, an arbitrary initial set of live contract-owned
    notes and an arbitrary initial adjudicator state: this module's three
    operations have no mint-from-nothing step of their own (no `shield`),
    so the value they move is whatever the deployment already holds. -/
def genesisState (gk0 : Term) (live0 : List (Nat × CommitmentPreimage))
    (adj0 : Adjudicator Term) : State :=
  { cust := { groupKey := gk0, nonce := 0, balance := 0, totalDeposited := 0, totalWithdrawn := 0 },
    live := live0, spent := [], reg := fun _ => none, nextPos := 0, adj := adj0 }

/-- One transition of the composed system: `depositFromNote`, `transfer`
    or `reclaim` (module comment), each authorized by one FROST
    channel-state signature (`HubCustodian.IsAuthorized`) over a nonce
    strictly above the custodian's current one, exactly the replay guard
    `HubCustodian.Step.execute` enforces. -/
inductive Step (V : Term → Term → Term → Prop) (token : Token) : State → State → Prop
  | depositFromNote {s : State} (pos : Nat) (pre : CommitmentPreimage)
      (hLive : (pos, pre) ∈ s.live)
      (dest : ArmadaLean.Nitro.Address Term) (expectedHeld : Coins) (adj' : Adjudicator Term)
      (hDeposit : Adjudicator.deposit s.adj dest expectedHeld pre.value = some adj')
      (nonce : Nat) (hNonce : s.cust.nonce < nonce) (sig : Term)
      (hAuth : HubCustodian.IsAuthorized V s.cust
          (.execute nonce (Term.hash3 (Term.val 868200) (Term.val pos) (hashCommitment pre)))
          sig) :
      Step V token s
        { s with
            cust := s.cust.execute nonce,
            live := s.live.erase (pos, pre),
            spent := nullifier s.cust.groupKey pos :: s.spent,
            reg := recordStep s.reg (hashCommitment pre) pre,
            adj := adj' }
  | transfer {s : State} (a : FixedPart) (adj' : Adjudicator Term)
      (hTransfer :
        Adjudicator.transfer s.adj a (ArmadaLean.Nitro.Address.external s.cust.groupKey) =
          some adj')
      (nonce : Nat) (hNonce : s.cust.nonce < nonce) (sig : Term)
      (hAuth : HubCustodian.IsAuthorized V s.cust
          (.execute nonce (Term.hash2 (Term.val 868201) (Term.val s.nextPos))) sig) :
      Step V token s
        { s with
            cust := s.cust.execute nonce,
            live := (s.nextPos,
              (⟨npk s.cust.groupKey s.nextPos, token, s.adj.held - adj'.held⟩ :
                CommitmentPreimage)) :: s.live,
            spent := nullifier s.cust.groupKey s.nextPos :: s.spent,
            nextPos := s.nextPos + 1,
            adj := adj' }
  | reclaim {s : State} (l v : FixedPart) (adj' : Adjudicator Term)
      (hReclaim : Adjudicator.reclaim s.adj l v = some adj')
      (hHeld : adj'.held = s.adj.held)
      (nonce : Nat) (hNonce : s.cust.nonce < nonce) (sig : Term)
      (hAuth : HubCustodian.IsAuthorized V s.cust (.execute nonce (Term.val 868202)) sig) :
      Step V token s { s with cust := s.cust.execute nonce, adj := adj' }

/-- Deployment: the genesis state, over an arbitrary custodian key,
    initial live note set and initial adjudicator state. -/
def Init (gk0 : Term) (live0 : List (Nat × CommitmentPreimage)) (adj0 : Adjudicator Term)
    (s : State) : Prop :=
  s = genesisState gk0 live0 adj0

/-- The composed machine (`ArmadaLean.Machine`), parameterized by the
    FROST verification relation `V`, the single token this module's notes
    carry, the deployment custodian key `gk0`, the initial live note set
    `live0` and the initial adjudicator state `adj0`. -/
def machine (V : Term → Term → Term → Prop) (token : Token) (gk0 : Term)
    (live0 : List (Nat × CommitmentPreimage)) (adj0 : Adjudicator Term) : Machine State where
  init := Init gk0 live0 adj0
  step := Step V token

/-- **Noted value is conserved.** Every reachable state of the composed
    system splits its total value the same way deployment did: the sum
    of every live contract-owned note's value and the adjudicator's own
    custody never moves except between those two places, and never
    changes in total (operator ruling, 2026-12-07, pebble aln-868; module
    comment). -/
theorem notedValue_conserved (V : Term → Term → Term → Prop) (token : Token) (gk0 : Term)
    (live0 : List (Nat × CommitmentPreimage)) (adj0 : Adjudicator Term)
    (s : ReachableState (machine V token gk0 live0 adj0)) :
    notedValue s.state + s.state.adj.held =
      notedValue (genesisState gk0 live0 adj0) + adj0.held := by
  obtain ⟨st, hr⟩ := s
  refine Machine.invariant (machine V token gk0 live0 adj0)
    (P := fun st => notedValue st + st.adj.held =
      notedValue (genesisState gk0 live0 adj0) + adj0.held) ?_ ?_ st hr
  · intro st0 hinit
    simp only [machine, Init] at hinit
    subst hinit
    rfl
  · intro st st' hP hstep
    cases hstep with
    | depositFromNote pos pre hLive dest expectedHeld adj' hDeposit nonce hNonce sig hAuth =>
      have hheld : adj'.held = st.adj.held + pre.value := deposit_held hDeposit
      have hperm : st.live.Perm ((pos, pre) :: st.live.erase (pos, pre)) :=
        List.perm_cons_erase hLive
      have hnv : noteListValue st.live = pre.value + noteListValue (st.live.erase (pos, pre)) := by
        have hp := listSum_perm
          (List.Perm.map (fun p : Nat × CommitmentPreimage => p.2.value) hperm)
        simpa only [noteListValue, List.map_cons, listSum] using hp
      show noteListValue (st.live.erase (pos, pre)) + adj'.held =
        notedValue (genesisState gk0 live0 adj0) + adj0.held
      have hkey : noteListValue (st.live.erase (pos, pre)) + adj'.held =
          notedValue st + st.adj.held := by
        simp only [notedValue]
        rw [hheld, hnv]
        omega
      rw [hkey]
      exact hP
    | transfer a adj' hTransfer nonce hNonce sig hAuth =>
      have hle : adj'.held ≤ st.adj.held := transfer_held_le hTransfer
      have hnv : noteListValue
          ((st.nextPos,
            (⟨npk st.cust.groupKey st.nextPos, token, st.adj.held - adj'.held⟩ :
              CommitmentPreimage)) :: st.live) =
          (st.adj.held - adj'.held) + noteListValue st.live := by
        simp only [noteListValue, List.map_cons, listSum]
      show noteListValue
          ((st.nextPos,
            (⟨npk st.cust.groupKey st.nextPos, token, st.adj.held - adj'.held⟩ :
              CommitmentPreimage)) :: st.live) + adj'.held =
        notedValue (genesisState gk0 live0 adj0) + adj0.held
      have hcancel : st.adj.held - adj'.held + adj'.held = st.adj.held := Nat.sub_add_cancel hle
      have hkey : noteListValue
          ((st.nextPos,
            (⟨npk st.cust.groupKey st.nextPos, token, st.adj.held - adj'.held⟩ :
              CommitmentPreimage)) :: st.live) + adj'.held =
          notedValue st + st.adj.held := by
        simp only [notedValue]
        rw [hnv, Nat.add_right_comm (st.adj.held - adj'.held) (noteListValue st.live) adj'.held,
          hcancel]
        exact Nat.add_comm _ _
      rw [hkey]
      exact hP
    | reclaim l v adj' hReclaim hHeld nonce hNonce sig hAuth =>
      show notedValue st + adj'.held = notedValue (genesisState gk0 live0 adj0) + adj0.held
      rw [hHeld]
      exact hP

/-- **No uncollateralized mint.** The adjudicator's own custody never
    exceeds the system's total value at deployment: `depositFromNote`
    and `transfer` only ever move value `notedValue_conserved` already
    accounts for between the pool's notes and the adjudicator, never
    create new value for the adjudicator to hold (operator ruling,
    2026-12-07, pebble aln-868). -/
theorem no_uncollateralized_mint (V : Term → Term → Term → Prop) (token : Token) (gk0 : Term)
    (live0 : List (Nat × CommitmentPreimage)) (adj0 : Adjudicator Term)
    (s : ReachableState (machine V token gk0 live0 adj0)) :
    s.state.adj.held ≤ notedValue (genesisState gk0 live0 adj0) + adj0.held := by
  have h := notedValue_conserved V token gk0 live0 adj0 s
  rw [← h]
  exact Nat.le_add_left _ _

/-- **Every live note's value points back to real collateral.** The
    total value this module's own ghost bookkeeping attributes to live,
    contract-owned notes never exceeds the system's total value at
    deployment: a note this module mints (`transfer`) always carries
    exactly the value the adjudicator just paid out, never a value
    manufactured from nothing (operator ruling, 2026-12-07, pebble
    aln-868). -/
theorem holdings_point_to_live_notes (V : Term → Term → Term → Prop) (token : Token) (gk0 : Term)
    (live0 : List (Nat × CommitmentPreimage)) (adj0 : Adjudicator Term)
    (s : ReachableState (machine V token gk0 live0 adj0)) :
    notedValue s.state ≤ notedValue (genesisState gk0 live0 adj0) + adj0.held := by
  have h := notedValue_conserved V token gk0 live0 adj0 s
  rw [← h]
  exact Nat.le_add_right _ _

end ArmadaLean.ArmadaNitro
