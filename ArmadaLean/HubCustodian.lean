/-
  ArmadaLean.HubCustodian — FROST-only custodian: deposit, withdrawal,
  replay-guarded channel-state execution, and group-key rotation, all
  authorized under one Dolev-Yao opaque group-signature verification
  predicate (operator ruling, 2026-12-07, pebble aln-080: "if a verifier
  validates a signed state then the verifier requires a group key").

  **No second verification path.** The custodian's authorization check,
  `IsAuthorized`, takes exactly one key argument — the current FROST group
  public key, `State.groupKey` — and nothing else: there is no delegate
  key type, no per-signer ECDSA key, and no hot-key fallback branch
  declared anywhere in this file. `V : Term → Term → Term → Prop` stands
  for the group-signature scheme's own verification relation, left
  completely abstract (Dolev-Yao style, `ArmadaLean.Poseidon`'s module
  comment: the free-algebra abstraction IS the cryptographic assumption,
  not a way to state no assumption). Every theorem below is proved for an
  ARBITRARY `V`, so the result holds whatever the concrete FROST
  verification equation turns out to be. `V` is a universally-quantified
  parameter, not a global `axiom` (contrast `ArmadaLean.EdDSAVerify`,
  `ArmadaLean.PoolSafety.VerifyAccepts`): the project's three allowed
  primitive axioms (`docs/spec-module-design.md` §6,
  `scripts/spec_check.py`'s `PRIMITIVE_AXIOMS`) are already fixed, and
  quantifying over every possible verifier is the stronger statement
  anyway — it holds for whichever one FROST turns out to be, not just one
  declared primitive.

  **The replay guard.** `execute` (a channel-state update — the
  EIP-1271-style authorization target) carries a `nonce : Nat`;
  `Step.execute`'s `hnonce` rejects any nonce not strictly greater than
  the custodian's own stored `State.nonce`, checked before the signature
  at all (`nonce_strictly_monotone`).

  **Custody bookkeeping.** `State.totalDeposited`/`State.totalWithdrawn`
  are the running totals `deposit`/`withdraw` maintain; `custody_conserved`
  proves the exact invariant `balance = totalDeposited - totalWithdrawn`
  over every reachable state of the machine (`ArmadaLean.Machine`,
  `ArmadaLean.Types.Reachable`), by induction (`Machine.invariant`).
-/
import ArmadaLean.Poseidon
import ArmadaLean.Machine
import ArmadaLean.Types.Reachable
import Mathlib.Tactic.Says

namespace ArmadaLean.HubCustodian

/-- One custodian action. `deposit` needs no signature (anyone may fund the
    custodian). `withdraw`, `execute` (a channel-state update) and
    `rotate` (a group-key change) each need a group signature, checked by
    `IsAuthorized` below. -/
inductive Action where
  | deposit (amount : Nat)
  | withdraw (amount : Nat)
  | execute (nonce : Nat) (channelState : Term)
  | rotate (newKey : Term)
  deriving DecidableEq

/-- The message one action's group signature covers: Poseidon-tagged by the
    action's own kind, so collision resistance of `Term.hash`
    (`ArmadaLean.Poseidon`, by construction) keeps a signature over one
    action from ever covering a different one or a different payload. -/
def Action.msg : Action → Term
  | .deposit amount => Term.hash2 (Term.val 0) (Term.val amount)
  | .withdraw amount => Term.hash2 (Term.val 1) (Term.val amount)
  | .execute nonce channelState => Term.hash3 (Term.val 2) (Term.val nonce) channelState
  | .rotate newKey => Term.hash2 (Term.val 3) newKey

/-- The custodian's state: the current FROST group public key, the next
    replay nonce `execute` must exceed, the custody balance, and the
    running deposit/withdrawal totals `custody_conserved` ties it to. -/
structure State where
  groupKey : Term
  nonce : Nat
  balance : Nat
  totalDeposited : Nat
  totalWithdrawn : Nat
  deriving DecidableEq

/-- EIP-1271-style authorization: `a` is authorized at state `s` by `sig`
    exactly when `sig` verifies, under the verification relation `V`,
    against the CURRENT group key `s.groupKey` and `a`'s own message. No
    other key, and no other relation, is ever consulted — by construction,
    not by a side condition a caller could omit. -/
def IsAuthorized (V : Term → Term → Term → Prop) (s : State) (a : Action) (sig : Term) : Prop :=
  V s.groupKey sig a.msg

/-- `deposit`: anyone may fund the custodian; the balance and the running
    deposit total both grow by `amount`. -/
def State.deposit (s : State) (amount : Nat) : State :=
  { s with balance := s.balance + amount, totalDeposited := s.totalDeposited + amount }

/-- `withdraw`: the balance and the running withdrawal total both move by
    `amount`; `Step.withdraw`'s `hbal` is the only place `amount ≤
    s.balance` is checked, so the subtraction here never wraps on a legal
    step. -/
def State.withdraw (s : State) (amount : Nat) : State :=
  { s with balance := s.balance - amount, totalWithdrawn := s.totalWithdrawn + amount }

/-- `execute`: install the channel-state action's own nonce as the
    custodian's new replay-guard nonce. -/
def State.execute (s : State) (nonce : Nat) : State := { s with nonce := nonce }

/-- `rotate`: replace the group key. -/
def State.rotate (s : State) (newKey : Term) : State := { s with groupKey := newKey }

/-- One custodian step, parameterized by the opaque group-verification
    relation `V`. Each constructor takes the pre-state, the post-state and
    an explicit equation to the pure state-update function, mirroring
    `ArmadaLean.Nitro.Adjudicator.Step`. -/
inductive Step (V : Term → Term → Term → Prop) : State → State → Prop
  | deposit (s s' : State) (amount : Nat) (heq : s' = s.deposit amount) : Step V s s'
  | withdraw (s s' : State) (amount : Nat) (sig : Term) (hbal : amount ≤ s.balance)
      (hauth : IsAuthorized V s (.withdraw amount) sig) (heq : s' = s.withdraw amount) :
      Step V s s'
  | execute (s s' : State) (nonce : Nat) (channelState sig : Term) (hnonce : s.nonce < nonce)
      (hauth : IsAuthorized V s (.execute nonce channelState) sig)
      (heq : s' = s.execute nonce) : Step V s s'
  | rotate (s s' : State) (newKey sig : Term) (hauth : IsAuthorized V s (.rotate newKey) sig)
      (heq : s' = s.rotate newKey) : Step V s s'

/-- The custodian starts under its deployment group key `gk0`, with zero
    nonce, balance and totals. -/
def Init (gk0 : Term) (s : State) : Prop :=
  s = { groupKey := gk0, nonce := 0, balance := 0, totalDeposited := 0, totalWithdrawn := 0 }

/-- The custodian machine (`ArmadaLean.Machine`), parameterized by the
    group-verification relation `V` and the deployment group key `gk0`. -/
def machine (V : Term → Term → Term → Prop) (gk0 : Term) : Machine State where
  init := Init gk0
  step := Step V

/-- **EIP-1271 channel-state authorization is exactly group-key
    verification.** `execute`'s authorization check consults `s.groupKey`
    alone: there is no second, less-scrutinized code path a delegate or a
    hot key could take (operator ruling, 2026-12-07).

    Every state: a direct unfold of `IsAuthorized`; holds for any `s`,
    reachable or not. -/
theorem isValidSignature_iff_groupKey (V : Term → Term → Term → Prop) (s : State)
    (nonce : Nat) (channelState sig : Term) :
    IsAuthorized V s (.execute nonce channelState) sig ↔
      V s.groupKey sig (Action.execute nonce channelState).msg :=
  Iff.rfl

/-- **Only the custodian's own current group key authorizes a rotation
    (onlySelf).** A step that changes the group key is, by the only
    constructor of `Step` that can change it, authorized under the
    OUTGOING key `s.groupKey` — never the incoming one, and never a
    successor or external key (operator ruling, 2026-12-07).

    Every state: a case split on `Step`; `deposit`, `withdraw` and
    `execute` each fix `groupKey` unchanged in their post-state, so
    `hchange` refutes them; only `rotate` can reach this case, and its own
    `hauth` is exactly the witness. Holds for any `s`, `s'`, reachable or
    not. -/
theorem only_group_key_authorizes (V : Term → Term → Term → Prop) {s s' : State}
    (h : Step V s s') (hchange : s'.groupKey ≠ s.groupKey) :
    ∃ sig, IsAuthorized V s (.rotate s'.groupKey) sig := by
  cases h with
  | deposit amount heq => subst heq; exact absurd rfl hchange
  | withdraw amount sig hbal hauth heq => subst heq; exact absurd rfl hchange
  | execute nonce channelState sig hnonce hauth heq => subst heq; exact absurd rfl hchange
  | rotate newKey sig hauth heq => subst heq; exact ⟨sig, hauth⟩

/-- **The replay guard: `execute` strictly increases the custodian's
    nonce.** An old or repeated nonce is rejected by `hnonce` before the
    signature is even checked; this surfaces that guard as the actual
    state-transition fact (operator ruling, 2026-12-07).

    Every state: a direct unfold of `State.execute`; holds for any `s`,
    reachable or not. -/
theorem nonce_strictly_monotone (V : Term → Term → Term → Prop) (s : State) (nonce : Nat)
    (channelState sig : Term) (hnonce : s.nonce < nonce)
    (hauth : IsAuthorized V s (.execute nonce channelState) sig) :
    s.nonce < (s.execute nonce).nonce := by
  simpa [State.execute] using hnonce

/-- The stronger bookkeeping invariant behind `custody_conserved`: at every
    reachable state, the running withdrawal total never exceeds the
    running deposit total, and the balance is their exact difference.
    Proved together by `Machine.invariant`, because the `withdraw` step
    case needs the first conjunct of the induction hypothesis to justify
    the second without `Nat` subtraction truncating. Not a spec theorem
    (no citation): a proof helper for `custody_conserved`. -/
theorem custody_invariant (V : Term → Term → Term → Prop) (gk0 : Term) (s : State)
    (h : (machine V gk0).Reachable s) :
    s.totalWithdrawn ≤ s.totalDeposited ∧ s.balance = s.totalDeposited - s.totalWithdrawn := by
  refine Machine.invariant (machine V gk0)
    (P := fun s => s.totalWithdrawn ≤ s.totalDeposited ∧
      s.balance = s.totalDeposited - s.totalWithdrawn) ?_ ?_ s h
  · intro s0 hinit
    simp only [machine, Init] at hinit
    subst hinit
    exact ⟨Nat.le_refl 0, rfl⟩
  · intro s s' hP hstep
    obtain ⟨hle, hbal⟩ := hP
    cases hstep with
    | deposit amount heq => subst heq; simp only [State.deposit]; omega
    | withdraw amount sig hbalAmt hauth heq => subst heq; simp only [State.withdraw]; omega
    | execute nonce channelState sig hnonce hauth heq =>
        subst heq; simpa [State.execute] using And.intro hle hbal
    | rotate newKey sig hauth heq =>
        subst heq; simpa [State.rotate] using And.intro hle hbal

/-- **Custody conservation.** At every reachable state of the custodian
    machine, the balance is exactly the running deposits minus the running
    withdrawals: `withdraw`'s own guard (`amount ≤ s.balance`) never lets
    the two accounts drift apart (operator ruling, 2026-12-07). -/
theorem custody_conserved (V : Term → Term → Term → Prop) (gk0 : Term)
    (s : ReachableState (machine V gk0)) :
    s.state.balance = s.state.totalDeposited - s.state.totalWithdrawn :=
  (custody_invariant V gk0 s.state s.reachable).2

end ArmadaLean.HubCustodian
