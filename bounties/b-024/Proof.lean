import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hrt : ∀ (mem : Mem) (addr val : Nat),
      readByWidth (writeByWidth mem addr val w) addr w = val % 2 ^ (w.bytes * 8) := by
    intro mem addr val
    cases w <;>
      simp [readByWidth, writeByWidth, readU8, readU16, readU32, readU64,
        writeU8, writeU16, writeU32, writeU64, Width.bytes] <;>
      omega
  have hrange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold RegionTable.containsWritable at writable
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at writable ⊢
    obtain ⟨r, hr, hrr⟩ := writable
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at hrr ⊢
    exact ⟨hrr.1.1, hrr.2⟩
  have hstx : step (.stx w dst off src) s =
      { s with
        mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w
        pc := s.pc + 1 } := by
    unfold step
    simp only [writable, if_true]
  rw [hstx]
  unfold step
  simp only [sameAddr, hrange, if_true, hrt, Nat.mod_mod, RegFile.get_set_self _ _ _ notFp]
