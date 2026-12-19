import LeanMultisig.Model.Proofs

open LeanMultisig.Model

namespace B018

/-- Invariant carried through a run of votes. -/
def Inv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

theorem inv_approve {ms : Multisig} {q q' : Proposal} {member : Pubkey} {now : Int}
    (hq : Inv ms q) (h : proposalApprove ms q member now = .ok q') : Inv ms q' := by
  obtain ⟨hnd, hperm, _⟩ := hq
  have hpermMember : ms.memberHasPermission member .vote = true := by
    have := LeanMultisig.Model.Proofs.proposalApprove_requires_vote ms q q' member now h
    exact this.2
  have horig := h
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      rename_i _ _ _ hnotA
      have hnotMem : member ∉ q.approved := fun hmem =>
        hnotA (List.contains_iff_mem.mpr hmem)
      cases h
      refine ⟨LeanMultisig.Model.Proofs.nodup_insertKeySorted_of_not_mem member q.approved hnd hnotMem, ?_, ?_⟩
      · intro k hk
        rw [LeanMultisig.Model.Proofs.mem_insertKeySorted] at hk
        cases hk with
        | inl hkm => subst hkm; exact hpermMember
        | inr hka => exact hperm k hka
      · intro ts happ
        exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold ms q _ member now ts horig happ
  | _ => rw [hst] at h; cases h

theorem inv_reject {ms : Multisig} {q q' : Proposal} {member : Pubkey} {now : Int}
    (hq : Inv ms q) (h : proposalReject ms q member now = .ok q') : Inv ms q' := by
  obtain ⟨hnd, hperm, _⟩ := hq
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      refine ⟨LeanMultisig.Model.Proofs.nodup_removeKey member q.approved hnd, ?_, ?_⟩
      · intro k hk
        exact hperm k (LeanMultisig.Model.Proofs.mem_removeKey_imp member k q.approved hk)
      · intro ts' happ
        dsimp only at happ
        split at happ
        · cases happ
        · cases happ
  | _ => rw [hst] at h; cases h

theorem inv_fold {ms : Multisig} :
    ∀ (votes : List (Bool × Pubkey × Int)) (q p : Proposal), Inv ms q →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2
        else proposalReject ms q v.2.1 v.2.2) q = .ok p → Inv ms p
  | [], q, p, hq, h => by
      simp only [List.foldlM_nil] at h
      change Except.ok q = Except.ok p at h
      cases h; exact hq
  | v :: vs, q, p, hq, h => by
      rw [List.foldlM_cons] at h
      cases hv : (if v.1 then proposalApprove ms q v.2.1 v.2.2
                 else proposalReject ms q v.2.1 v.2.2) with
      | error e => rw [hv] at h; cases h
      | ok q' =>
          rw [hv] at h
          dsimp only [bind, Except.bind] at h
          have hq' : Inv ms q' := by
            by_cases hb : v.1
            · simp only [hb] at hv; exact inv_approve hq hv
            · simp only [hb] at hv; exact inv_reject hq hv
          exact inv_fold vs q' p hq' h

end B018

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have h0 : B018.Inv ms p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, ?_⟩
    intro ts' hst
    simp at hst
  obtain ⟨hnd, hperm, hthr⟩ := B018.inv_fold votes p0 p h0 hrun
  exact ⟨hnd, hperm, hthr ts happ⟩
