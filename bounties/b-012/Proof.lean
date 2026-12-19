import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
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
      rawLoadU64, second, hcount, AccountView.nextCursor_exact, hskip,
      AccountView.requireNonDup, AccountView.requireWritable, AccountView.requireSigner,
      AccountView.isSigner, AccountView.isWritable, AccountView.dataLen, loadU64, rawLoadU8] at accepted
    generalize hafter : (if state.mem authority = ABI.nonDupMarker then
        authority + (state.readU64 (authority + ABI.accDataLenOffset) + ABI.accStrideRoundAdd &&& ABI.align8Mask)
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
                  have hinit : state.readU64 (Input.firstAccount input + 88) = 1 := initialized
                  by_cases hop1 : state.readU64 (after1 + 8) = 1
                  · simp [hop1] at accepted
                    by_cases hqsig : state.readU8 (Input.firstAccount input + ABI.accIsSignerOffset) = 0
                    · simp [Foundra.SpendQuota.initializeQuota, AccountView.requireSigner,
                        AccountView.isSigner, rawLoadU8, Bind.bind, SolanaM.bind,
                        SolanaM.require, SolanaM.fail, SolanaM.pure, Pure.pure, hqsig] at accepted
                      exact absurd accepted.1 (by decide)
                    · simp [Foundra.SpendQuota.initializeQuota, AccountView.requireSigner,
                        AccountView.isSigner, AccountView.readDataU64, rawLoadU8, rawLoadU64,
                        Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
                        Pure.pure, bne_iff_ne.mpr hqsig, show ABI.accDataOffset = 88 from rfl, hinit] at accepted
                      exact absurd accepted.1 (by decide)
                  · by_cases hop2 : state.readU64 (after1 + 8) = 2
                    · simp [hop2] at accepted
                      by_cases hkey : readPubkey state
                          (AccountView.dataPtr (Input.firstAccount input) + Foundra.SpendQuota.authorityOffset) =
                          readPubkey state (AccountView.keyPtr authority)
                      · exact ⟨hsig, hkey⟩
                      · have hres : Foundra.SpendQuota.reserveQuota (Input.firstAccount input) authority
                            (state.readU64 (after1 + 8 + 8)) (state.readU64 (after1 + 8 + 16)) state =
                            .err Err.incorrectProgramId state := by
                          simp [Foundra.SpendQuota.reserveQuota, AccountView.readDataU64, rawLoadU64,
                            Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure,
                            show ABI.accDataOffset = 88 from rfl, hinit, keyEq_fail hkey]
                        simp [hres] at accepted
                        exact absurd accepted.1 (by decide)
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
