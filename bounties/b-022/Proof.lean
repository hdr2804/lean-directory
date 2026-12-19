import Geppetto

set_option linter.unusedSimpArgs false

open LeanSVM

@[simp] private theorem toNat8 : (8 : UInt64).toNat = 8 := rfl
@[simp] private theorem toNat16 : (16 : UInt64).toNat = 16 := rfl
@[simp] private theorem toNat24 : (24 : UInt64).toNat = 24 := rfl
@[simp] private theorem toNat40 : (40 : UInt64).toNat = 40 := rfl
@[simp] private theorem toNat72 : (72 : UInt64).toNat = 72 := rfl
@[simp] private theorem toNat80 : (80 : UInt64).toNat = 80 := rfl
@[simp] private theorem toNat88 : (88 : UInt64).toNat = 88 := rfl
@[simp] private theorem toNatFF00 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat =
    18446744073709551360 := rfl
@[simp] private theorem toNatFFF7 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat =
    18446744073709551607 := rfl

private theorem rd_disj {t : SvmState} {a b v : UInt64}
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64) :
    (t.writeU64 a v).readU64 b = t.readU64 b := by
  apply SvmState.readU64_writeU64_disjoint
  · rcases h with h | h
    · exact Or.inl (UInt64.le_iff_toNat_le.mpr (by
        simp only [UInt64.toNat_add, toNat8, toNat16, toNat24, toNat40, toNat72, toNat80, toNat88, toNatFFF7]; omega))
    · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by
        simp only [UInt64.toNat_add, toNat8, toNat16, toNat24, toNat40, toNat72, toNat80, toNat88, toNatFFF7]; omega))
  · exact UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_add, toNat8, toNat16, toNat24, toNat40, toNat72, toNat80, toNat88, toNatFFF7]; omega)
  · exact UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_add, toNat8, toNat16, toNat24, toNat40, toNat72, toNat80, toNat88, toNatFFF7]; omega)

private theorem mem_out {t : SvmState} {a x v : UInt64}
    (ha : a.toNat + 8 < 2 ^ 64) (h : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    (t.writeU64 a v).mem x = t.mem x := by
  apply SvmState.mem_writeU64_outside
  · exact UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.toNat_add, toNat8, toNat16, toNat24, toNat40, toNat72, toNat80, toNat88, toNatFFF7]; omega)
  · rcases h with h | h
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h)
    · exact Or.inr (UInt64.le_iff_toNat_le.mpr (by
        simp only [UInt64.toNat_add, toNat8, toNat16, toNat24, toNat40, toNat72, toNat80, toNat88, toNatFFF7]; omega))

private theorem toNat_add_const (a c : UInt64) (h : a.toNat + c.toNat < 2 ^ 64) :
    (a + c).toNat = a.toNat + c.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem owner_bytes_zero (t : SvmState) (target : UInt64)
    (ht : target.toNat + 256 ≤ 2 ^ 64) (k : UInt64) (hk : k.toNat < 32) :
    ((((t.writeU64 (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64
      (target + 40 + 16) 0).writeU64 (target + 40 + 24) 0).mem
      (target + 40 + k) = 0 := by
  have hcases : k.toNat < 8 ∨ (8 ≤ k.toNat ∧ k.toNat < 16) ∨
      (16 ≤ k.toNat ∧ k.toNat < 24) ∨ (24 ≤ k.toNat ∧ k.toNat < 32) := by omega
  rcases hcases with h1 | h1 | h1 | h1 <;>
    · repeat rw [mem_out (by simp only [UInt64.toNat_add, toNat8, toNat16, toNat24, toNat40, toNat72, toNat80, toNat88, toNatFFF7]; omega)
        (by simp only [UInt64.toNat_add, toNat8, toNat16, toNat24, toNat40, toNat72, toNat80, toNat88, toNatFFF7]; omega)]
      apply LeanSVM.CPI.mem_writeU64_zero_inside <;>
        simp only [UInt64.toNat_add, toNat8, toNat16, toNat24, toNat40, toNat72, toNat80, toNat88, toNatFFF7] <;> omega

private theorem close_writes_spec (t s' : SvmState) (target r : UInt64)
    (ht : target.toNat + 256 ≤ 2 ^ 64) (hr : r.toNat + 9 ≤ 2 ^ 64)
    (hdisj : r.toNat + 8 ≤ target.toNat + 40 ∨ target.toNat + 96 ≤ r.toNat)
    (hs' : s' = ((((((t.writeU64 (target + 88) 0).writeU64 (target + 80) 0).writeU64
        (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64
        (target + 40 + 16) 0).writeU64 (target + 40 + 24) 0) ∨
      s' = (((((t.writeU64 (target + 80) 0).writeU64
        (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64
        (target + 40 + 16) 0).writeU64 (target + 40 + 24) 0)) :
    s'.readU64 (target + 72) = t.readU64 (target + 72) ∧
    s'.readU64 r = t.readU64 r ∧
    s'.readU64 (target + 80) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + 40 + k) = 0 := by
  have e40 : (target + 40).toNat = target.toNat + 40 :=
    toNat_add_const target 40 (by simp only [toNat40]; omega)
  have e48 : (target + 40 + 8).toNat = target.toNat + 48 := by
    have := toNat_add_const (target + 40) 8 (by simp only [toNat8, e40]; omega)
    simp only [toNat8, e40] at this; omega
  have e56 : (target + 40 + 16).toNat = target.toNat + 56 := by
    have := toNat_add_const (target + 40) 16 (by simp only [toNat16, e40]; omega)
    simp only [toNat16, e40] at this; omega
  have e64 : (target + 40 + 24).toNat = target.toNat + 64 := by
    have := toNat_add_const (target + 40) 24 (by simp only [toNat24, e40]; omega)
    simp only [toNat24, e40] at this; omega
  have e72 : (target + 72).toNat = target.toNat + 72 :=
    toNat_add_const target 72 (by simp only [toNat72]; omega)
  have e80 : (target + 80).toNat = target.toNat + 80 :=
    toNat_add_const target 80 (by simp only [toNat80]; omega)
  have e88 : (target + 88).toNat = target.toNat + 88 :=
    toNat_add_const target 88 (by simp only [toNat88]; omega)
  rcases hs' with rfl | rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · repeat rw [rd_disj (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)
        (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)
        (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)]
    · repeat rw [rd_disj (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)
        (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)
        (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)]
    · repeat rw [rd_disj (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)
        (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)
        (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)]
      exact SvmState.readU64_writeU64_same _ _ _
    · intro k hk
      exact owner_bytes_zero _ target ht k (UInt64.lt_iff_toNat_lt.mp hk)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · repeat rw [rd_disj (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)
        (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)
        (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)]
    · repeat rw [rd_disj (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)
        (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)
        (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)]
    · repeat rw [rd_disj (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)
        (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)
        (by first | (simp only [e40, e48, e56, e64, e72, e80, e88]; omega) | omega)]
      exact SvmState.readU64_writeU64_same _ _ _
    · intro k hk
      exact owner_bytes_zero _ target ht k (UInt64.lt_iff_toNat_lt.mp hk)

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨hsw1, -⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨hsw2, -⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp only [Bool.not_false, ↓reduceIte, SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only [bind, SolanaM.bind] at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rw [hspec.2.2.2] at h
            have hnew : newRec = s.readU64 (recipient + ABI.accLamportsOffset) +
                s.readU64 (target + ABI.accLamportsOffset) := hspec.2.1
            dsimp only [LeanSVM.AccountView.setLamports, LeanSVM.AccountView.dataLen,
              LeanSVM.AccountView.dataPtr, LeanSVM.AccountView.ownerPtr,
              LeanSVM.rawStoreU64, LeanSVM.rawLoadU64, bind, SolanaM.bind,
              SolanaM.pure] at h
            have hrec' : recipient + 72 ≤ 0xFFFFFFFFFFFFFFF7 := hrec
            have hdisj' : recipient + 72 + 8 ≤ target + 40 ∨
                target + 88 + 8 ≤ recipient + 72 := hdisj
            have eRec : (recipient + ABI.accLamportsOffset).toNat = (recipient + 72).toNat := rfl
            have htN : target.toNat + 256 ≤ 2 ^ 64 := by
              have h1 := UInt64.le_iff_toNat_le.mp htgt; simp only [toNatFF00] at h1; omega
            have e72 : (target + 72).toNat = target.toNat + 72 :=
              toNat_add_const target 72 (by simp only [toNat72]; omega)
            have hrN : (recipient + 72).toNat + 9 ≤ 2 ^ 64 := by
              have h1 := UInt64.le_iff_toNat_le.mp hrec'; simp only [toNatFFF7] at h1; omega
            have hdN : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
                target.toNat + 96 ≤ (recipient + 72).toNat := by
              rcases hdisj' with hd | hd
              · have h1 := UInt64.le_iff_toNat_le.mp hd
                simp only [UInt64.toNat_add, toNat8, toNat16, toNat24, toNat40, toNat72, toNat80, toNat88, toNatFFF7] at h1 ⊢; omega
              · have h1 := UInt64.le_iff_toNat_le.mp hd
                simp only [UInt64.toNat_add, toNat8, toNat16, toNat24, toNat40, toNat72, toNat80, toNat88, toNatFFF7] at h1 ⊢; omega
            by_cases hdlen : ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                (recipient + ABI.accLamportsOffset) newRec).readU64
                (target + ABI.accDataLenOffset) ≥ 8
            · simp only [hdlen, ↓reduceIte] at h
              cases h
              obtain ⟨g1, g2, g3, g4⟩ := close_writes_spec _ _ target (recipient + 72)
                htN hrN hdN (Or.inl rfl)
              refine ⟨?_, ?_, g3, g4⟩
              · rw [g1, rd_disj (by first | (simp only [e72, eRec]; omega) | omega)
                  (by first | (simp only [e72, eRec]; omega) | omega)
                  (by first | (simp only [e72, eRec]; omega) | omega)]
                exact SvmState.readU64_writeU64_same _ _ _
              · rw [g2, SvmState.readU64_writeU64_same]
                exact hnew
            · simp only [hdlen, ↓reduceIte] at h
              cases h
              obtain ⟨g1, g2, g3, g4⟩ := close_writes_spec _ _ target (recipient + 72)
                htN hrN hdN (Or.inr rfl)
              refine ⟨?_, ?_, g3, g4⟩
              · rw [g1, rd_disj (by first | (simp only [e72, eRec]; omega) | omega)
                  (by first | (simp only [e72, eRec]; omega) | omega)
                  (by first | (simp only [e72, eRec]; omega) | omega)]
                exact SvmState.readU64_writeU64_same _ _ _
              · rw [g2, SvmState.readU64_writeU64_same]
                exact hnew
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
