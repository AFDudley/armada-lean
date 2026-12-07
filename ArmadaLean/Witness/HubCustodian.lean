/-
  The non-vacuity witnesses of the spec entries of `ArmadaLean/HubCustodian.lean`
  (`verification.md` §5a, `docs/spec-module-design.md`). Each witness proves
  `spec_premise%` of its entry: values exist for all binders and every
  hypothesis holds. Written by hand (not by `scripts/convert_spec.py`).
  `isValidSignature_iff_groupKey` and `custody_conserved` have no hypothesis
  binder (their only unusual binder, `V : Term → Term → Term → Prop`, is
  universally quantified and unconstrained, not a hypothesis to discharge),
  so the check requires no witness for them. `only_group_key_authorizes` and
  `nonce_strictly_monotone` each do: both witnesses pick the trivial
  verifier `fun _ _ _ => True`, which authorizes everything, and the
  custodian's own zero state. Every name is fully qualified: a bare
  `Term`/`State` here is ambiguous against an unrelated root-level Mathlib
  declaration of the same short name.
-/
import ArmadaLean.Spec.HubCustodian
import ArmadaLean.SpecTools

/-- The custodian state with group key `gk`, nonce, balance and totals all
    zero: the shared starting point every witness below builds from. -/
private def ArmadaLean.HubCustodian.z (gk : ArmadaLean.Term) : ArmadaLean.HubCustodian.State :=
  ⟨gk, 0, 0, 0, 0⟩

theorem ArmadaLean.HubCustodian.Spec.only_group_key_authorizes.witness :
    spec_premise% ArmadaLean.HubCustodian.Spec.only_group_key_authorizes := by
  refine ⟨fun _ _ _ => True, ArmadaLean.HubCustodian.z (ArmadaLean.Term.val 0),
    (ArmadaLean.HubCustodian.z (ArmadaLean.Term.val 0)).rotate (ArmadaLean.Term.val 1),
    ArmadaLean.HubCustodian.Step.rotate _ _ (ArmadaLean.Term.val 1) (ArmadaLean.Term.val 0)
      trivial rfl, ?_, trivial⟩
  exact fun h => absurd (ArmadaLean.Term.val.inj h) (by omega)

theorem ArmadaLean.HubCustodian.Spec.nonce_strictly_monotone.witness :
    spec_premise% ArmadaLean.HubCustodian.Spec.nonce_strictly_monotone := by
  exact ⟨fun _ _ _ => True, ArmadaLean.HubCustodian.z (ArmadaLean.Term.val 0), 1,
    ArmadaLean.Term.val 0, ArmadaLean.Term.val 0, by simp only [ArmadaLean.HubCustodian.z]; omega,
    trivial, trivial⟩
