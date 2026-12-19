import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

theorem frameW (base addr : UInt64) (fits : base.toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat)
    (s : SvmState) (off v : UInt64) (hoff : off.toNat + 8 ≤ 72) :
    (s.writeU64 (base + off) v).readU8 addr = s.readU8 addr := by
  have hadd : (base + off).toNat = base.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  unfold SvmState.readU8
  apply mem_writeU64_outside_span
  · rw [hadd]; omega
  · intro hin
    unfold inSpan at hin
    rw [hadd] at hin
    simp only [show (8 : UInt64).toNat = 8 from rfl] at hin
    omega

theorem frameCopy (base addr src : UInt64) (fits : base.toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < base.toNat ∨ base.toNat + 72 ≤ addr.toNat)
    (s r : SvmState) (h : pubkeyCopy (base + 8) src s = .ok () r) :
    r.readU8 addr = s.readU8 addr := by
  simp [pubkeyCopy, rawLoadU64, rawStoreU64, Bind.bind, SolanaM.bind] at h
  obtain ⟨rfl⟩ := h
  have e1 : (base + 8 + 24) = base + 32 := by
    simp [UInt64.add_assoc]
  have e2 : (base + 8 + 16) = base + 24 := by
    simp [UInt64.add_assoc]
  have e3 : (base + 8 + 8) = base + 16 := by
    simp [UInt64.add_assoc]
  rw [e1, e2, e3,
    frameW base addr fits outside _ 32 _ (by decide),
    frameW base addr fits outside _ 24 _ (by decide),
    frameW base addr fits outside _ 16 _ (by decide),
    frameW base addr fits outside _ 8 _ (by decide)]

set_option maxHeartbeats 800000 in
theorem initFrame (quota authority : AccountView) (budget perRequest : UInt64)
    (addr : UInt64) (s r : SvmState)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (h : Foundra.SpendQuota.initializeQuota quota authority budget perRequest s = .ok () r) :
    r.readU8 addr = s.readU8 addr := by
  unfold Foundra.SpendQuota.initializeQuota at h
  simp only [bind_ok_iff] at h
  obtain ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, hcopy,
    _, s6, h6, _, s7, h7, _, s8, h8, _, s9, h9, h10⟩ := h
  replace h1 := (requireSigner_ok_iff _ _ _ _).mp h1
  replace h3 := (require_ok_iff _ _ _ _ _).mp h3
  replace h4 := (require_ok_iff _ _ _ _ _).mp h4
  obtain ⟨-, rfl⟩ := h1
  cases h2
  obtain ⟨-, rfl⟩ := h3
  obtain ⟨-, rfl⟩ := h4
  cases h6
  cases h7
  cases h8
  cases h9
  cases h10
  have haddr : ∀ off : UInt64, quota + (ABI.accDataOffset + off) =
      AccountView.dataPtr quota + off := fun off => by
    simp [AccountView.dataPtr, UInt64.add_assoc]
  rw [haddr, haddr, haddr, haddr, haddr,
    frameW _ addr fits outside _ 0 _ (by decide),
    frameW _ addr fits outside _ Foundra.SpendQuota.sequenceOffset _ (by decide),
    frameW _ addr fits outside _ Foundra.SpendQuota.reservedOffset _ (by decide),
    frameW _ addr fits outside _ Foundra.SpendQuota.perRequestOffset _ (by decide),
    frameW _ addr fits outside _ Foundra.SpendQuota.budgetOffset _ (by decide)]
  exact frameCopy _ addr _ fits outside _ s5 hcopy

set_option maxHeartbeats 800000 in
theorem reserveFrame (quota authority : AccountView) (sequence amount : UInt64)
    (addr : UInt64) (s r : SvmState)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (outside : addr.toNat < (AccountView.dataPtr quota).toNat ∨
      (AccountView.dataPtr quota).toNat + 72 ≤ addr.toNat)
    (h : Foundra.SpendQuota.reserveQuota quota authority sequence amount s = .ok () r) :
    r.readU8 addr = s.readU8 addr := by
  unfold Foundra.SpendQuota.reserveQuota at h
  simp only [bind_ok_iff] at h
  obtain ⟨_, s1, h1, _, s2, h2, _, s3, h3, _, s4, h4, _, s5, h5, _, s6, h6,
    _, s7, h7, ⟨total, following⟩, s8, hres, _, s9, h9, h10⟩ := h
  replace h3 := (requireKeyEq_ok_iff _ _ _ _ _).mp h3
  replace h2 := (require_ok_iff _ _ _ _ _).mp h2
  cases h1
  obtain ⟨-, rfl⟩ := h2
  obtain ⟨-, rfl⟩ := h3
  cases h4
  cases h5
  cases h6
  cases h7
  have hs8 := (Foundra.SpendQuota.successfulReservation _ _ _ _ _ _ _ _ _ _ hres).2.2.2.2.2.2.2
  subst hs8
  cases h9
  cases h10
  have haddr : ∀ off : UInt64, quota + (ABI.accDataOffset + off) =
      AccountView.dataPtr quota + off := fun off => by
    simp [AccountView.dataPtr, UInt64.add_assoc]
  rw [haddr, haddr,
    frameW _ addr fits outside _ Foundra.SpendQuota.sequenceOffset _ (by decide),
    frameW _ addr fits outside _ Foundra.SpendQuota.reservedOffset _ (by decide)]

theorem initErrCode (quota authority : AccountView) (budget perRequest code : UInt64)
    (s r : SvmState)
    (h : Foundra.SpendQuota.initializeQuota quota authority budget perRequest s = .err code r) :
    code ≠ 0 := by
  by_cases unsigned : s.readU8 (quota + ABI.accIsSignerOffset) = 0
  · simp [Foundra.SpendQuota.initializeQuota, AccountView.requireSigner, AccountView.isSigner,
      rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.require, unsigned] at h
    obtain ⟨rfl, -⟩ := h
    decide
  by_cases fresh : s.readU64 (quota + ABI.accDataOffset) = 0
  · by_cases valid : (perRequest != 0 && perRequest <= budget) = true
    · simp [Foundra.SpendQuota.initializeQuota, AccountView.requireSigner, AccountView.isSigner,
        AccountView.readDataU64, rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require,
        SolanaM.pure, Pure.pure, bne_iff_ne.mpr unsigned, fresh, valid, pubkeyCopy, rawStoreU64,
        AccountView.writeDataU64] at h
    · simp [Foundra.SpendQuota.initializeQuota, AccountView.requireSigner, AccountView.isSigner,
        AccountView.readDataU64, rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require,
        SolanaM.pure, Pure.pure, SolanaM.fail, bne_iff_ne.mpr unsigned, fresh, valid] at h
      obtain ⟨rfl, -⟩ := h
      decide
  · simp [Foundra.SpendQuota.initializeQuota, AccountView.requireSigner, AccountView.isSigner,
      AccountView.readDataU64, rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require,
      SolanaM.pure, Pure.pure, SolanaM.fail, bne_iff_ne.mpr unsigned, fresh] at h
    obtain ⟨rfl, -⟩ := h
    decide


theorem reserveErrCode (quota authority : AccountView) (sequence amount code : UInt64)
    (s r : SvmState)
    (h : Foundra.SpendQuota.reserveQuota quota authority sequence amount s = .err code r) :
    code ≠ 0 := by
  have keyEq_fail : ∀ {p1 p2 e : Ptr}, readPubkey s p1 ≠ readPubkey s p2 →
      requireKeyEq p1 p2 e s = .err e s := by
    intro p1 p2 e hh
    have hpk : pubkeyEq p1 p2 s = .ok false s :=
      (pubkeyEq_ok_iff p1 p2 false s s).mpr ⟨by simp [hh], rfl⟩
    simp [requireKeyEq, Bind.bind, SolanaM.bind, hpk, SolanaM.require, SolanaM.fail]
  by_cases initialized : s.readU64 (AccountView.dataPtr quota) = 1
  · have initialized' : s.readU64 (quota + 88) = 1 := initialized
    by_cases key : readPubkey s (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset) =
        readPubkey s (AccountView.keyPtr authority)
    · cases hres : Foundra.SpendQuota.reserve
          (s.readU64 (quota + (88 + Foundra.SpendQuota.budgetOffset)))
          (s.readU64 (quota + (88 + Foundra.SpendQuota.perRequestOffset)))
          (s.readU64 (quota + (88 + Foundra.SpendQuota.reservedOffset)))
          (s.readU64 (quota + (88 + Foundra.SpendQuota.sequenceOffset)))
          sequence amount s with
      | ok values next =>
        have hnext : next = s :=
          (Foundra.SpendQuota.successfulReservation _ _ _ _ _ _ _ _ _ _ hres).2.2.2.2.2.2.2
        subst hnext
        simp [Foundra.SpendQuota.reserveQuota, AccountView.readDataU64, AccountView.writeDataU64,
          rawLoadU64, rawStoreU64, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure,
          show ABI.accDataOffset = 88 from rfl, initialized',
          (requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨key, rfl⟩, hres] at h
      | err code' next =>
        have hcode : code' ≠ 0 := by
          unfold Foundra.SpendQuota.reserve at hres
          split at hres
          · cases hres; decide
          · split at hres
            · cases hres; decide
            · split at hres
              · cases hres; decide
              · split at hres
                · cases hres; decide
                · cases hres
        simp [Foundra.SpendQuota.reserveQuota, AccountView.readDataU64,
          rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure,
          show ABI.accDataOffset = 88 from rfl, initialized',
          (requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨key, rfl⟩, hres] at h
        obtain ⟨rfl, -⟩ := h
        exact hcode
    · simp [Foundra.SpendQuota.reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind,
        SolanaM.bind, SolanaM.require, SolanaM.pure, show ABI.accDataOffset = 88 from rfl,
        initialized', keyEq_fail key] at h
      obtain ⟨rfl, -⟩ := h
      decide
  · have initialized' : s.readU64 (quota + 88) ≠ 1 := initialized
    simp [Foundra.SpendQuota.reserveQuota, AccountView.readDataU64, rawLoadU64, Bind.bind,
      SolanaM.bind, SolanaM.require, SolanaM.fail, show ABI.accDataOffset = 88 from rfl,
      initialized'] at h
    obtain ⟨rfl, -⟩ := h
    decide


open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have keyEq_fail : ∀ {p1 p2 e : Ptr}, readPubkey state p1 ≠ readPubkey state p2 →
      requireKeyEq p1 p2 e state = .err e state := by
    intro p1 p2 e h
    have hpk : pubkeyEq p1 p2 state = .ok false state :=
      (pubkeyEq_ok_iff p1 p2 false state state).mpr ⟨by simp [h], rfl⟩
    simp [requireKeyEq, Bind.bind, SolanaM.bind, hpk, SolanaM.require, SolanaM.fail]
  have keyEq_ok : ∀ {p1 p2 e : Ptr}, readPubkey state p1 = readPubkey state p2 →
      requireKeyEq p1 p2 e state = .ok () state :=
    fun h => (requireKeyEq_ok_iff _ _ _ _ _).mpr ⟨h, rfl⟩
  by_cases hcount : state.readU64 input = 2
  · have hskip : ∀ p : Ptr, Input.skipAccounts p 0 state = .ok p state := by
      intro p
      simp [Input.skipAccounts]
    simp [Foundra.SpendQuota.entrypoint, Input.parse2, Input.numAccounts, SolanaM.runEntry,
      Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
      rawLoadU64, hcount, hskip, AccountView.nextCursor_exact,
      AccountView.requireNonDup, AccountView.requireWritable, AccountView.requireSigner,
      AccountView.isSigner, AccountView.isWritable, AccountView.dataLen, loadU64, rawLoadU8] at accepted
    generalize hauth : (if state.mem (Input.firstAccount input) = ABI.nonDupMarker then
        Input.firstAccount input + ((state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) +
          ABI.accStrideRoundAdd) &&& ABI.align8Mask)
      else Input.firstAccount input + 8) = authority at accepted
    generalize hafter : (if state.mem authority = ABI.nonDupMarker then
        authority + ((state.readU64 (authority + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&&
          ABI.align8Mask)
      else authority + 8) = after1 at accepted
    by_cases hix : state.readU64 after1 = 24
    · simp [hix, SolanaM.pure] at accepted
      by_cases hnd1 : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker
      · simp [hnd1, SolanaM.pure] at accepted
        by_cases hnd2 : state.readU8 authority = ABI.nonDupMarker
        · simp [hnd2, SolanaM.pure] at accepted
          by_cases hwr : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) = 0
          · simp [hwr, SolanaM.fail] at accepted
            exact absurd accepted.1 (by decide)
          · simp [hwr, SolanaM.pure] at accepted
            by_cases hsig : state.readU8 (authority + ABI.accIsSignerOffset) = 0
            · simp [hsig, SolanaM.fail] at accepted
              exact absurd accepted.1 (by decide)
            · simp [hsig, SolanaM.pure] at accepted
              by_cases hown : readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
                  readPubkey state (after1 + 8 + 24)
              · simp [keyEq_ok hown] at accepted
                by_cases hsize : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) =
                    Foundra.SpendQuota.quotaSize
                · simp [hsize, SolanaM.pure] at accepted
                  by_cases hop1 : state.readU64 (after1 + 8) = 1
                  · simp [hop1] at accepted
                    cases hinit : Foundra.SpendQuota.initializeQuota (Input.firstAccount input) authority
                        (state.readU64 (after1 + 8 + 8)) (state.readU64 (after1 + 8 + 16)) state with
                    | err code s' =>
                      rw [hinit] at accepted
                      simp at accepted
                      exact absurd accepted.1 (initErrCode _ _ _ _ _ _ _ hinit)
                    | ok u s' =>
                      rw [hinit] at accepted
                      simp at accepted
                      obtain ⟨-, rfl⟩ := accepted
                      exact initFrame _ _ _ _ addr state _ fits outside hinit
                  · by_cases hop2 : state.readU64 (after1 + 8) = 2
                    · simp [hop2] at accepted
                      cases hres : Foundra.SpendQuota.reserveQuota (Input.firstAccount input) authority
                          (state.readU64 (after1 + 8 + 8)) (state.readU64 (after1 + 8 + 16)) state with
                      | err code s' =>
                        rw [hres] at accepted
                        simp at accepted
                        exact absurd accepted.1 (reserveErrCode _ _ _ _ _ _ _ hres)
                      | ok u s' =>
                        rw [hres] at accepted
                        simp at accepted
                        obtain ⟨-, rfl⟩ := accepted
                        exact reserveFrame _ _ _ _ addr state _ fits outside hres
                    · simp [hop1, hop2, SolanaM.fail] at accepted
                      exact absurd accepted.1 (by decide)
                · simp [hsize, SolanaM.fail] at accepted
                  exact absurd accepted.1 (by decide)
              · simp [keyEq_fail hown] at accepted
                exact absurd accepted.1 (by decide)
        · simp [hnd2, SolanaM.fail] at accepted
          exact absurd accepted.1 (by decide)
      · simp [hnd1, SolanaM.fail] at accepted
        exact absurd accepted.1 (by decide)
    · simp [hix, SolanaM.fail] at accepted
      exact absurd accepted.1 (by decide)
  · simp [Foundra.SpendQuota.entrypoint, Input.numAccounts, SolanaM.runEntry,
      Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, rawLoadU64, hcount] at accepted
    exact absurd accepted.1 (by decide)
