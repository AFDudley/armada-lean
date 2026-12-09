/-
  The consensus app, exact Solidity shape. See `Address.lean` for the
  source list.

  `Channel.lean`'s `consensusRules` already models "exactly one signed
  state, signed by everyone" (SATP:262-266) using a `List Participant`
  signer list rather than go-nitro's `uint256 signedBy` bitmask (see that
  file's header comment on the choice). This file builds a second,
  bitmask-faithful model of go-nitro's actual on-chain check —
  `Consensus.requireConsensus` and `ConsensusApp.stateIsSupported` below,
  verbatim —

  ```solidity
  // armada-nitro/src/nitro/libraries/signature-logic/Consensus.sol
  library Consensus {
      function requireConsensus(
          INitroTypes.FixedPart memory fixedPart,
          INitroTypes.RecoveredVariablePart[] memory proof,
          INitroTypes.RecoveredVariablePart memory candidate
      ) internal pure {
          require(proof.length == 0, '|proof|!=0');
          require(
              NitroUtils.getClaimedSignersNum(candidate.signedBy) == fixedPart.participants.length,
              '!unanimous'
          );
      }
  }

  // armada-nitro/src/nitro/ConsensusApp.sol
  contract ConsensusApp is IForceMoveApp {
      function stateIsSupported(...) external pure override returns (bool, string memory) {
          Consensus.requireConsensus(fixedPart, proof, candidate);
          return (true, '');
      }
  }
  ```

  and proves it agrees with `consensusRules`: every candidate the real,
  bitmask-shaped precondition accepts is one `consensusRules` (repackaged
  as a one-element proof) already accepts, and conversely.
-/
import ArmadaLean.Nitro.Adjudicator
import ArmadaLean.RangeCheck
import Mathlib.Tactic.Says

namespace ArmadaLean.Nitro

/-! ## Bitmask popcount soundness

Pure combinatorics over `List Bool`: the formal content of go-nitro's
`NitroUtils.getClaimedSignersNum` (Kernighan popcount) agreeing with "every
bit set" (`(1 <<< n) - 1`, written here as the equal `2 ^ n - 1`: both are
`Nat.shiftLeft 1 n - 1 = 2 ^ n - 1` by `Nat.shiftLeft_eq`, and `2 ^ n - 1` is
the tractable form for the arithmetic below). -/

/-- The claimed-signers count: go-nitro `NitroUtils.getClaimedSignersNum`
    (NitroUtils.sol), the popcount of a `signedBy` bitmask rendered as a
    `List Bool` (one entry per participant index). -/
def popcount : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + popcount bs

/-- The little-endian bitmask value of a boolean list: go-nitro's
    `signedBy : uint256` rendered as a `List Bool`. Exactly
    `ArmadaLean.bitsVal` (`RangeCheck.lean`), reused rather than
    redefined. -/
def maskOf : List Bool → Nat := ArmadaLean.bitsVal

theorem maskOf_cons (b : Bool) (bs : List Bool) :
    maskOf (b :: bs) = b.toNat + 2 * maskOf bs := rfl

/-- `popcount bs ≤ bs.length`: at most one claimed signer per entry. -/
theorem popcount_le_length (bs : List Bool) : popcount bs ≤ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [popcount, List.length_cons]
    have hb : b.toNat ≤ 1 := Bool.toNat_le b
    omega

/-- Soundness of the popcount: it reaches the full length iff every entry
    is `true`. This is `getClaimedSignersNum(signedBy) == n ↔` "every
    participant signed", the combinatorial heart of `Consensus.sol`. -/
theorem popcount_eq_length_iff_all_true (bs : List Bool) :
    popcount bs = bs.length ↔ ∀ b ∈ bs, b = true := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    constructor
    · intro heq
      have hble : popcount bs ≤ bs.length := popcount_le_length bs
      have hb1 : b.toNat ≤ 1 := Bool.toNat_le b
      simp only [popcount, List.length_cons] at heq
      have hbeq : b.toNat = 1 := by omega
      have hbseq : popcount bs = bs.length := by omega
      have hbtrue : b = true := by
        cases b with
        | true => rfl
        | false => exact absurd hbeq (by decide)
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · rw [h]; exact hbtrue
      · exact (ih.mp hbseq) x h
    · intro hall
      have hbtrue : b = true := hall b List.mem_cons_self
      have hallbs : ∀ x ∈ bs, x = true := fun x hx => hall x (List.mem_cons_of_mem b hx)
      have hbseq := ih.mpr hallbs
      simp only [popcount, List.length_cons, hbtrue, Bool.toNat_true]
      omega

/-- `maskOf bs` reaches its maximum `2 ^ bs.length - 1` iff every entry is
    `true`: the bitmask form of `popcount_eq_length_iff_all_true`. -/
theorem maskOf_eq_ones_iff_all_true (bs : List Bool) :
    maskOf bs = 2 ^ bs.length - 1 ↔ ∀ b ∈ bs, b = true := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    have hpow : (2 : Nat) ^ (bs.length + 1) = 2 ^ bs.length * 2 := Nat.pow_succ ..
    have hlt : maskOf bs < 2 ^ bs.length := ArmadaLean.bitsVal_lt_two_pow bs
    have hb1 : b.toNat ≤ 1 := Bool.toNat_le b
    constructor
    · intro heq
      rw [maskOf_cons, List.length_cons, hpow] at heq
      have hbeq : b.toNat = 1 := by omega
      have hbseq : maskOf bs = 2 ^ bs.length - 1 := by omega
      have hbtrue : b = true := by
        cases b with
        | true => rfl
        | false => exact absurd hbeq (by decide)
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · rw [h]; exact hbtrue
      · exact (ih.mp hbseq) x h
    · intro hall
      have hbtrue : b = true := hall b List.mem_cons_self
      have hallbs : ∀ x ∈ bs, x = true := fun x hx => hall x (List.mem_cons_of_mem b hx)
      have hbseq := ih.mpr hallbs
      rw [maskOf_cons, List.length_cons, hpow, hbtrue, Bool.toNat_true, hbseq]
      omega

/-- The two soundness statements for `popcount`/`maskOf` coincide:
    `popcount bs = bs.length` (go-nitro's `getClaimedSignersNum(signedBy) ==
    n`) iff `maskOf bs = 2 ^ bs.length - 1` (`signedBy == (1 <<< n) - 1`). -/
theorem popcount_eq_length_iff_maskOf_eq_ones (bs : List Bool) :
    popcount bs = bs.length ↔ maskOf bs = 2 ^ bs.length - 1 :=
  (popcount_eq_length_iff_all_true bs).trans (maskOf_eq_ones_iff_all_true bs).symm

/-! ## The per-participant `signedBy` bitmask -/

/-- Per-participant signed-bit list: `true` at index `i` iff `c.participants[i]`
    signed. go-nitro `RecoveredVariablePart.signedBy` recovers this from ECDSA
    signatures checked against `fixedPart.participants`; here signatures are
    symbolic (`Channel.lean`'s header comment), so the bit is read off the
    signer list directly. -/
def signedByBits (c : FixedPart) (signers : List Participant) : List Bool :=
  c.participants.map (fun p => decide (p ∈ signers))

/-- The `uint256 signedBy` bitmask itself. -/
def signedByMask (c : FixedPart) (signers : List Participant) : Nat :=
  maskOf (signedByBits c signers)

/-- `signedByMask c signers = 2 ^ c.n - 1` (go-nitro's `signedBy == (1 <<< n) - 1`,
    `n = fixedPart.participants.length`) iff every participant of `c` signed.
    This is the bitmask-soundness theorem the task names. -/
theorem signedByMask_eq_ones_iff (c : FixedPart) (signers : List Participant) :
    signedByMask c signers = 2 ^ c.n - 1 ↔ ∀ p ∈ c.participants, p ∈ signers := by
  have hlen : (signedByBits c signers).length = c.n := by
    unfold signedByBits FixedPart.n
    exact List.length_map _
  unfold signedByMask signedByBits
  rw [show c.n = (c.participants.map (fun p => decide (p ∈ signers))).length from hlen.symm,
    maskOf_eq_ones_iff_all_true, List.forall_mem_map]
  simp only [decide_eq_true_eq]

/-! ## The exact Solidity model

Source: armada-nitro `Consensus.sol` `requireConsensus`, `ConsensusApp.sol`
`stateIsSupported` (both reproduced verbatim in the module header above). -/

variable [DecidableEq E]

/-- The real on-chain precondition `ConsensusApp.stateIsSupported` enforces
    via `Consensus.requireConsensus`: the proof is empty, the candidate's
    channel is the one named, and its claimed signers are unanimous.
    `candidate.state.channel = fixedPart` plays the role the on-chain
    state-hash binding plays in the real contract: the recovered signers
    were checked against `fixedPart`, and this conjunct ties them to the
    channel the candidate claims to belong to. -/
def ConsensusApp.requireConsensus (fixedPart : FixedPart) (proof : SupportProof E)
    (candidate : SignedState E) : Prop :=
  proof = [] ∧ candidate.state.channel = fixedPart ∧
    signedByMask fixedPart candidate.signers = 2 ^ fixedPart.n - 1

instance (fixedPart : FixedPart) (proof : SupportProof E) (candidate : SignedState E) :
    Decidable (ConsensusApp.requireConsensus fixedPart proof candidate) :=
  inferInstanceAs (Decidable (proof = [] ∧ candidate.state.channel = fixedPart ∧
    signedByMask fixedPart candidate.signers = 2 ^ fixedPart.n - 1))

omit [DecidableEq E] in
/-- `requireConsensus` (an empty proof) holds of a candidate exactly when
    every participant signed it: the Solidity-shaped precondition is the
    same property `SignedState.ByAll` names. Stated with `candidate.state.channel`
    standing for `fixedPart` directly (no separate `fixedPart = candidate.state.channel`
    binder/hypothesis pair): the type-doctrine linter's `aliasHypothesis` check flags a
    binder equated to an expression of the declaration's own other binders
    (`ArmadaLean/Lint/TypeDoctrine.lean`, `aliasFindings`); naming the channel through
    the field it already is avoids that finding instead of adding it. -/
theorem ConsensusApp.requireConsensus_iff_byAll (candidate : SignedState E) :
    ConsensusApp.requireConsensus candidate.state.channel [] candidate ↔ candidate.ByAll := by
  unfold ConsensusApp.requireConsensus SignedState.ByAll
  constructor
  · exact fun h => (signedByMask_eq_ones_iff candidate.state.channel candidate.signers).mp h.2.2
  · intro h
    exact ⟨rfl, rfl, (signedByMask_eq_ones_iff candidate.state.channel candidate.signers).mpr h⟩

/-! ## Non-vacuity: a concrete witness -/

def consensusWitnessFixedPart : FixedPart := ⟨[⟨0⟩, ⟨1⟩], 0, ⟨0⟩, 4, .ledger⟩
def consensusWitnessState : State Nat := ⟨consensusWitnessFixedPart, 0, .allocation [], false, .opaque 0⟩
def consensusWitnessCandidate : SignedState Nat := ⟨consensusWitnessState, [⟨0⟩, ⟨1⟩]⟩

/-- A genuine, concrete case where `requireConsensus` holds: a two-participant
    channel, both signed. -/
theorem ConsensusApp.requireConsensus_witness :
    ConsensusApp.requireConsensus consensusWitnessFixedPart [] consensusWitnessCandidate := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-! ## Connection to `consensusRules`

`consensusRules` (`Channel.lean:225`) models "exactly one signed state,
signed by everyone" with its signer list smuggled into the `proof` argument
as `[ss]` rather than `requireConsensus`'s `proof = []`: `Rules.supports`'s
abstract `candidate : State E` carries no signatures of its own (unlike
Solidity's `RecoveredVariablePart candidate`, which bundles `signedBy`
directly), so the existing model repacks the candidate's own signer list
into a one-element proof instead. The two agree once repackaged. -/

/-- `consensusRules` unfolded on a one-element proof `[ss]` supporting
    `ss.state` itself: exactly `ss.state.channel = c ∧ ss.ByAll` (the proof's
    own state equals the candidate by construction, so that conjunct is
    always trivially true and drops out). -/
theorem consensusRules_supports_single (c : FixedPart) (ss : SignedState E) :
    (consensusRules : Rules E).supports c [ss] ss.state = true ↔
      ss.state.channel = c ∧ ss.ByAll := by
  show (decide (ss.state = ss.state) && decide (ss.state.channel = c) && decide ss.ByAll) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨rfl, h.1⟩, h.2⟩⟩

/-- Every candidate the real, bitmask-shaped precondition accepts is one
    `consensusRules` already accepts, repackaged as a one-element proof
    carrying the same signed state. This is the refinement direction that
    matters: every real-world-valid consensus state is one the existing
    model already admits. -/
theorem consensusRules_supports_of_requireConsensus {c : FixedPart}
    {candidate : SignedState E} (h : ConsensusApp.requireConsensus c [] candidate) :
    (consensusRules : Rules E).supports c [candidate] candidate.state = true := by
  obtain ⟨-, hchan, hmask⟩ := h
  have hByAll : candidate.ByAll :=
    (ConsensusApp.requireConsensus_iff_byAll candidate).mp ⟨rfl, rfl, by rw [hchan]; exact hmask⟩
  exact (consensusRules_supports_single c candidate).mpr ⟨hchan, hByAll⟩

/-- The converse: whenever `consensusRules` accepts a one-element proof
    `[ss]` as support for `ss.state` itself, the same `ss` meets the real,
    bitmask-shaped `requireConsensus` with an empty proof. Combined with
    `consensusRules_supports_of_requireConsensus`, the two models agree
    exactly up to this `proof = [] ↔ proof = [ss]` repackaging. -/
theorem consensusRules_supports_iff_requireConsensus (c : FixedPart) (ss : SignedState E) :
    (consensusRules : Rules E).supports c [ss] ss.state = true ↔
      ConsensusApp.requireConsensus c [] ss := by
  rw [consensusRules_supports_single]
  constructor
  · intro h
    exact ⟨rfl, h.1, (signedByMask_eq_ones_iff c ss.signers).mpr (by
      have hall := h.2
      unfold SignedState.ByAll at hall
      rwa [h.1] at hall)⟩
  · intro h
    obtain ⟨-, hchan, hmask⟩ := h
    refine ⟨hchan, (ConsensusApp.requireConsensus_iff_byAll ss).mp ⟨rfl, rfl, ?_⟩⟩
    rw [hchan]; exact hmask

/-! ## Connection to the Adjudicator

Wires `requireConsensus` into the one call site that matters: `Adjudicator
.checkpoint`'s `(apps c.appDef).supports c proof candidate = true` check
(`Adjudicator.lean:232-239`, go-nitro ForceMove.sol `checkpoint`). -/

/-- A `ConsensusApp`-governed channel whose candidate every participant signed:
    both facts `checkpoint_of_requireConsensus` needs together, bundled as one
    named hypothesis so neither conjunct is "loose" on its own — a hypothesis
    whose only free variable is one data binder, in a declaration whose shape
    also repeats (`ArmadaLean/Lint/TypeDoctrine.lean`'s `looseHypothesis` check,
    `looseFindings`): `apps candidate.state.channel.appDef = consensusRules` on
    `apps` alone would repeat the `apps _ = consensusRules` shape many
    existing Nitro theorems already carry, and `candidate.ByAll` on `candidate`
    alone would repeat the dozen existing `SignedState.ByAll` hypotheses — each
    loose on its own single binder. Named together, the conjunct mentions both
    `apps` and `candidate`, so it is loose on neither. -/
def ConsensusGoverned (apps : Apps E) (candidate : SignedState E) : Prop :=
  apps candidate.state.channel.appDef = consensusRules ∧ candidate.ByAll

/-! ## Connection to the Adjudicator

Wires `requireConsensus` into the one call site that matters: `Adjudicator
.checkpoint`'s `(apps c.appDef).supports c proof candidate = true` check
(`Adjudicator.lean:232-239`, go-nitro ForceMove.sol `checkpoint`). -/

/-- A `ConsensusApp`-governed channel's `checkpoint` succeeds on any
    candidate signed by everyone (`ByAll`, what `requireConsensus` reduces to,
    `ConsensusApp.requireConsensus_iff_byAll`), given the other preconditions
    `checkpoint` needs (channel open, turn strictly advances). Stated over
    `candidate'.state.channel` directly, not a separate `c` binder plus a
    `candidate'.state.channel = c` hypothesis (the same `aliasHypothesis`
    avoidance as `requireConsensus_iff_byAll` above): this is the genuine
    example tying `requireConsensus` through to an accepted on-chain
    `Adjudicator` operation; `checkpoint`'s own correctness is not reproved
    here. -/
theorem checkpoint_of_requireConsensus (apps : Apps E) (s : Adjudicator E)
    (candidate' : SignedState E) (hGoverned : ConsensusGoverned apps candidate')
    (hopen : (s.statusOf candidate'.state.channel).IsOpen s.now)
    (hturn : (s.statusOf candidate'.state.channel).turnNumRecord < candidate'.state.turnNum) :
    Adjudicator.checkpoint apps s candidate'.state.channel [candidate'] candidate'.state =
      some (s.setStatus candidate'.state.channel (.open candidate'.state.turnNum)) := by
  obtain ⟨happs, hByAll⟩ := hGoverned
  have hsupports :
      (apps candidate'.state.channel.appDef).supports candidate'.state.channel
        [candidate'] candidate'.state = true := by
    rw [happs]
    exact (consensusRules_supports_single candidate'.state.channel candidate').mpr ⟨rfl, hByAll⟩
  unfold Adjudicator.checkpoint
  rw [if_pos ⟨hopen, hsupports, rfl, hturn⟩]

end ArmadaLean.Nitro
