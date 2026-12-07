/-
  The spec statements of `ArmadaLean/HubCustodian.lean` (`docs/spec-module-design.md`). One
  `Spec` definition per spec theorem, `∀ hypotheses, Claim conclusion`;
  `#check_spec_bindings` fails the build when
  a theorem's type is not definitionally equal to its definition. A change to this
  file is a change to an approved statement.
-/

import ArmadaLean.HubCustodian
import ArmadaLean.SpecTools

open ArmadaLean.SpecTools (Claim)

namespace ArmadaLean.HubCustodian

/-- **EIP-1271 channel-state authorization is exactly group-key
    verification.** `execute`'s authorization check consults `s.groupKey`
    alone: there is no second, less-scrutinized code path a delegate or a
    hot key could take (operator ruling, 2026-12-07).

    Every state: a direct unfold of `IsAuthorized`; holds for any `s`,
    reachable or not. -/
def Spec.isValidSignature_iff_groupKey : Prop :=
  ∀ (V : Term → Term → Term → Prop) (s : State) (nonce : Nat) (channelState sig : Term),
    Claim <|
    IsAuthorized V s (.execute nonce channelState) sig ↔
      V s.groupKey sig (Action.execute nonce channelState).msg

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
def Spec.only_group_key_authorizes : Prop :=
  ∀ (V : Term → Term → Term → Prop) {s s' : State}
    (h : Step V s s') (hchange : s'.groupKey ≠ s.groupKey),
    Claim <|
    ∃ sig, IsAuthorized V s (.rotate s'.groupKey) sig

/-- **The replay guard: `execute` strictly increases the custodian's
    nonce.** An old or repeated nonce is rejected by `hnonce` before the
    signature is even checked; this surfaces that guard as the actual
    state-transition fact (operator ruling, 2026-12-07).

    Every state: a direct unfold of `State.execute`; holds for any `s`,
    reachable or not. -/
def Spec.nonce_strictly_monotone : Prop :=
  ∀ (V : Term → Term → Term → Prop) (s : State) (nonce : Nat) (channelState sig : Term)
    (hnonce : s.nonce < nonce) (hauth : IsAuthorized V s (.execute nonce channelState) sig),
    Claim <|
    s.nonce < (s.execute nonce).nonce

/-- **Custody conservation.** At every reachable state of the custodian
    machine, the balance is exactly the running deposits minus the running
    withdrawals: `withdraw`'s own guard (`amount ≤ s.balance`) never lets
    the two accounts drift apart (operator ruling, 2026-12-07). -/
def Spec.custody_conserved : Prop :=
  ∀ (V : Term → Term → Term → Prop) (gk0 : Term) (s : ReachableState (machine V gk0)),
    Claim <|
    s.state.balance = s.state.totalDeposited - s.state.totalWithdrawn

end ArmadaLean.HubCustodian

#check_spec_bindings
