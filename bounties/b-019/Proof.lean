import LeanBunker.Action
open LeanSVM
@[simp] theorem fail_ne_ok {α : Type} {c : UInt64} {s s' : SvmState} {a : α} :
    SolanaM.fail c s ≠ SvmStep.ok a s' := by simp [SolanaM.fail]
theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState}
    {a : β} (h : (m >>= f) s = .ok a s') :
    ∃ b s'' , m s = .ok b s'' ∧ f b s'' = .ok a s' := by
  simp only [Bind.bind, SolanaM.bind] at h
  cases hm : m s with
  | ok b s2 => exact ⟨b, s2, rfl, by simpa [hm] using h⟩
  | err c s2 => simp [hm] at h
theorem require_ok {c : Bool} {e : UInt64} {s s' : SvmState} {a : Unit}
    (h : SolanaM.require c e s = .ok a s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  split at h
  · simp [SolanaM.pure] at h; exact ⟨by assumption, h.symm⟩
  · simp [SolanaM.fail] at h
theorem loadU8_ok {p off : UInt64} {s s' : SvmState} {a : UInt8}
    (h : loadU8 p off s = .ok a s') : a = s.readU8 (p + off) ∧ s' = s := by
  simp [loadU8, rawLoadU8] at h; exact ⟨h.1.symm, h.2.symm⟩
theorem loadU64_ok {p off : UInt64} {s s' : SvmState} {a : UInt64}
    (h : loadU64 p off s = .ok a s') : a = s.readU64 (p + off) ∧ s' = s := by
  simp [loadU64, rawLoadU64] at h; exact ⟨h.1.symm, h.2.symm⟩

theorem takeOpt_ok {p len off size : UInt64} {s s' : SvmState}
    {r : Bool × UInt64 × UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok r s') :
    s' = s ∧ ((r = (false, 0, off + 1) ∧ s.readU8 (p + off) = 0) ∨
      (r = (true, off + 1, off + 1 + size) ∧ s.readU8 (p + off) = 1)) := by
  unfold LeanBunker.Action.takeOpt at h
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SolanaM.require,
    SolanaM.fail, loadU8, rawLoadU8] at h
  repeat' split at h
  all_goals
    first
      | contradiction
      | (injection h with h1 h2; subst h1; subst h2;
          (try split at *) <;> simp_all [beq_iff_eq, SolanaM.pure, SolanaM.fail])
      | ((try split at *) <;> simp_all [beq_iff_eq, SolanaM.pure, SolanaM.fail])

theorem pure_ok {α : Type} {a b : α} {s s' : SvmState}
    (h : SolanaM.pure a s = .ok b s') : b = a ∧ s' = s := by
  simp [SolanaM.pure] at h; exact ⟨h.1.symm, h.2.symm⟩

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  unfold LeanBunker.Action.decode at h
  have hrest := h
  obtain ⟨u, s1, hreq, hrest⟩ := bind_ok hrest
  try dsimp only at hrest
  obtain ⟨-, hs1⟩ := require_ok hreq
  rw [hs1] at hrest
  obtain ⟨tag, s2, htag, hrest⟩ := bind_ok hrest
  try dsimp only at hrest
  obtain ⟨htagv, hs2⟩ := loadU8_ok htag
  rw [hs2] at hrest
  try dsimp only at hrest
  by_cases h0 : tag = 0
  · simp [h0] at hrest
    obtain ⟨u, s3, hreq, hrest⟩ := bind_ok hrest
    try dsimp only at hrest
    obtain ⟨hlen, hsx⟩ := require_ok hreq
    rw [hsx] at hrest
    obtain ⟨lam, s4, hlam, hrest⟩ := bind_ok hrest
    try dsimp only at hrest
    obtain ⟨-, hsx⟩ := loadU64_ok hlam
    rw [hsx] at hrest
    obtain ⟨ha, -⟩ := pure_ok hrest
    left
    exact ⟨by simp [ha], beq_iff_eq.mp hlen⟩
  by_cases h1 : tag = 1
  · simp [h0, h1] at hrest
    obtain ⟨u, s3, hreq, hrest⟩ := bind_ok hrest
    try dsimp only at hrest
    obtain ⟨hlen, hsx⟩ := require_ok hreq
    rw [hsx] at hrest
    obtain ⟨ha, -⟩ := pure_ok hrest
    right; left
    exact ⟨by simp [ha], beq_iff_eq.mp hlen⟩
  by_cases h2 : tag = 2
  · simp [h0, h1, h2] at hrest
    obtain ⟨r1, s3, ht1, hrest⟩ := bind_ok hrest
    try dsimp only at hrest
    obtain ⟨hsx, hr1⟩ := takeOpt_ok ht1
    rw [hsx] at hrest
    obtain ⟨r2, s4, ht2, hrest⟩ := bind_ok hrest
    try dsimp only at hrest
    obtain ⟨hsx, hr2⟩ := takeOpt_ok ht2
    rw [hsx] at hrest
    obtain ⟨r3, s5, ht3, hrest⟩ := bind_ok hrest
    try dsimp only at hrest
    obtain ⟨hsx, hr3⟩ := takeOpt_ok ht3
    rw [hsx] at hrest
    obtain ⟨u, s6, hreq, hrest⟩ := bind_ok hrest
    try dsimp only at hrest
    obtain ⟨hlen, hsx⟩ := require_ok hreq
    rw [hsx] at hrest
    right; right; left
    rcases hr1 with ⟨rfl, hf1⟩ | ⟨rfl, hf1⟩ <;>
      rcases hr2 with ⟨rfl, hf2⟩ | ⟨rfl, hf2⟩ <;>
      rcases hr3 with ⟨rfl, hf3⟩ | ⟨rfl, hf3⟩ <;>
      simp [loadU64, rawLoadU64, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, Functor.map] at hrest ⊢ <;>
      simp [← hrest.1, hf1, hf2, hf3, beq_iff_eq.mp hlen, UInt64.add_assoc] <;> exact ⟨hf2, hf3, (beq_iff_eq.mp hlen).symm⟩
  by_cases h3 : tag = 3
  · simp [h0, h1, h2, h3] at hrest
    obtain ⟨u, s3, hreq, hrest⟩ := bind_ok hrest
    try dsimp only at hrest
    obtain ⟨hlen, hsx⟩ := require_ok hreq
    rw [hsx] at hrest
    obtain ⟨idx, s4, hidx, hrest⟩ := bind_ok hrest
    try dsimp only at hrest
    obtain ⟨-, hsx⟩ := loadU8_ok hidx
    rw [hsx] at hrest
    obtain ⟨ha, -⟩ := pure_ok hrest
    right; right; right; left
    refine ⟨by simp [ha], ?_⟩
    have := beq_iff_eq.mp hlen
    simp [LeanBunker.Action.REPLACE_KEY_LEN, LeanBunker.RAW_PUBKEY_LEN] at this
    exact this
  by_cases h4 : tag = 4
  · simp [h0, h1, h2, h3, h4] at hrest
    obtain ⟨u, s3, hreq, hrest⟩ := bind_ok hrest
    try dsimp only at hrest
    obtain ⟨hlen, hsx⟩ := require_ok hreq
    rw [hsx] at hrest
    obtain ⟨thr, s4, hthr, hrest⟩ := bind_ok hrest
    try dsimp only at hrest
    obtain ⟨-, hsx⟩ := loadU8_ok hthr
    rw [hsx] at hrest
    obtain ⟨ha, -⟩ := pure_ok hrest
    right; right; right; right
    exact ⟨by simp [ha], beq_iff_eq.mp hlen⟩
  simp [h0, h1, h2, h3, h4, SolanaM.fail] at hrest
