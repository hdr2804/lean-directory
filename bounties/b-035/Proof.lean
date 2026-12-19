import LeanGuard

open LeanGuard

private theorem decLE_lt (k : Bytes) : decLE k < 256 ^ k.length := by
  induction k with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hp : 256 ^ (bs.length + 1) = 256 * 256 ^ bs.length := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [decLE, List.length_cons]
    omega

private theorem encLE_decLE : ∀ (w : Nat) (k : Bytes), k.length = w →
    encLE w (decLE k) = k := by
  intro w
  induction w with
  | zero =>
    intro k hk
    have : k = [] := List.length_eq_zero_iff.mp hk
    simp [this, encLE]
  | succ w ih =>
    intro k hk
    cases k with
    | nil => simp at hk
    | cons b bs =>
      have hlen : bs.length = w := by simpa using hk
      have hb : b.toNat < 256 := UInt8.toNat_lt b
      have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
      have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
      simp only [encLE, decLE, hmod, hdiv, ih bs hlen]
      congr 1
      exact UInt8.toNat.inj (by simp)

private theorem takeN_inv {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    k.length = w ∧ k ++ r = bs := by
  unfold takeN at h
  split at h
  · rename_i hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.length_take_of_le hle, List.take_append_drop _ _⟩
  · cases h

private theorem readLE_inv {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) : n < 256 ^ w ∧ encLE w n ++ r = bs := by
  unfold readLE at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨k, r'⟩, hk, h2⟩ := h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain ⟨hlen, happ⟩ := takeN_inv hk
  refine ⟨by rw [← hlen]; exact decLE_lt k, ?_⟩
  rw [encLE_decLE w k hlen]
  exact happ

private theorem done_inv {a b : Op} {r : Bytes} (h : done a r = some b) :
    r = [] ∧ a = b := by
  unfold done at h
  split at h
  · rename_i hr
    exact ⟨hr, Option.some.inj h⟩
  · cases h

private theorem done_inv_esc {a b : EscOp} {r : Bytes} (h : done a r = some b) :
    r = [] ∧ a = b := by
  unfold done at h
  split at h
  · rename_i hr
    exact ⟨hr, Option.some.inj h⟩
  · cases h

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | memo =>
    simp only [decodeOp, Option.some.injEq] at h
    subst h
    exact ⟨rfl, trivial, rfl⟩
  | ata =>
    simp only [decodeOp] at h
    unfold decodeAta at h
    split at h
    · rename_i hd
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, trivial, rfl⟩
    · cases h
  | system =>
    simp only [decodeOp] at h
    unfold decodeSystem at h
    split at h
    · rename_i r
      obtain ⟨⟨n, r'⟩, hread, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hn, henc⟩ := readLE_inv hread
      obtain ⟨hr', rfl⟩ := done_inv hdone
      subst hr'
      simp only [List.append_nil] at henc
      refine ⟨rfl, by unfold Op.WellFormed; omega, ?_⟩
      simp [encodeOp, henc]
    · cases h
  | computeBudget =>
    simp only [decodeOp] at h
    unfold decodeComputeBudget at h
    split at h
    · rename_i r
      obtain ⟨⟨u, r'⟩, hread, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hu, henc⟩ := readLE_inv hread
      obtain ⟨hr', rfl⟩ := done_inv hdone
      subst hr'
      simp only [List.append_nil] at henc
      refine ⟨rfl, by unfold Op.WellFormed; omega, ?_⟩
      simp [encodeOp, henc]
    · rename_i r
      obtain ⟨⟨p, r'⟩, hread, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hp, henc⟩ := readLE_inv hread
      obtain ⟨hr', rfl⟩ := done_inv hdone
      subst hr'
      simp only [List.append_nil] at henc
      refine ⟨rfl, by unfold Op.WellFormed; omega, ?_⟩
      simp [encodeOp, henc]
    · cases h
  | token =>
    simp only [decodeOp] at h
    unfold decodeToken at h
    split at h
    · -- tokTransfer
      rename_i r
      obtain ⟨⟨a, r'⟩, hread, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ha, henc⟩ := readLE_inv hread
      obtain ⟨hr', rfl⟩ := done_inv hdone
      subst hr'
      simp only [List.append_nil] at henc
      exact ⟨rfl, by unfold Op.WellFormed; omega, by simp [encodeOp, henc]⟩
    · -- tokTransferChecked
      rename_i r
      obtain ⟨⟨a, r₁⟩, hread, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨dd, r'⟩, hread₂, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ha, henc⟩ := readLE_inv hread
      obtain ⟨hd, henc₂⟩ := readLE_inv hread₂
      obtain ⟨hr', rfl⟩ := done_inv hdone
      subst hr'
      simp only [List.append_nil] at henc₂
      refine ⟨rfl, ⟨by omega, by simpa using hd⟩, ?_⟩
      simp [encodeOp, ← henc, henc₂]
    · -- tokApprove
      rename_i r
      obtain ⟨⟨a, r'⟩, hread, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ha, henc⟩ := readLE_inv hread
      obtain ⟨hr', rfl⟩ := done_inv hdone
      subst hr'
      simp only [List.append_nil] at henc
      exact ⟨rfl, by unfold Op.WellFormed; omega, by simp [encodeOp, henc]⟩
    · -- tokApproveChecked
      rename_i r
      obtain ⟨⟨a, r₁⟩, hread, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨dd, r'⟩, hread₂, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ha, henc⟩ := readLE_inv hread
      obtain ⟨hd, henc₂⟩ := readLE_inv hread₂
      obtain ⟨hr', rfl⟩ := done_inv hdone
      subst hr'
      simp only [List.append_nil] at henc₂
      refine ⟨rfl, ⟨by omega, by simpa using hd⟩, ?_⟩
      simp [encodeOp, ← henc, henc₂]
    · -- tokSetAuthority
      rename_i r
      obtain ⟨⟨t, r₁⟩, hread, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨key, r'⟩, hkey, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ht, henc⟩ := readLE_inv hread
      obtain ⟨hr', rfl⟩ := done_inv hdone
      subst hr'
      unfold decodeOptKey at hkey
      split at hkey
      · rename_i r₂
        simp only [Option.some.injEq, Prod.mk.injEq] at hkey
        obtain ⟨rfl, hr'⟩ := hkey
        subst hr'
        refine ⟨rfl, ⟨by simpa using ht, by simp⟩, ?_⟩
        simp [encodeOp, ← henc]
      · rename_i r₂
        rw [Option.map_eq_some_iff] at hkey
        obtain ⟨⟨kk, r₃⟩, htake, h2⟩ := hkey
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, hr'⟩ := h2
        subst hr'
        obtain ⟨hklen, hkapp⟩ := takeN_inv htake
        simp only [List.append_nil] at hkapp
        refine ⟨rfl, ⟨by simpa using ht, by
          intro key hkey2
          simp only [Option.some.injEq] at hkey2
          rw [← hkey2]; exact hklen⟩, ?_⟩
        simp [encodeOp, ← henc , ← hkapp]
      · cases hkey
    · -- tokClose
      rename_i r
      obtain ⟨hr', rfl⟩ := done_inv h
      subst hr'
      exact ⟨rfl, trivial, rfl⟩
    · -- tokBurn
      rename_i r
      obtain ⟨⟨a, r'⟩, hread, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ha, henc⟩ := readLE_inv hread
      obtain ⟨hr', rfl⟩ := done_inv hdone
      subst hr'
      simp only [List.append_nil] at henc
      exact ⟨rfl, by unfold Op.WellFormed; omega, by simp [encodeOp, henc]⟩
    · -- tokBurnChecked
      rename_i r
      obtain ⟨⟨a, r₁⟩, hread, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨dd, r'⟩, hread₂, hdone⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ha, henc⟩ := readLE_inv hread
      obtain ⟨hd, henc₂⟩ := readLE_inv hread₂
      obtain ⟨hr', rfl⟩ := done_inv hdone
      subst hr'
      simp only [List.append_nil] at henc₂
      refine ⟨rfl, ⟨by omega, by simpa using hd⟩, ?_⟩
      simp [encodeOp, ← henc, henc₂]
    · cases h
  | escrow =>
    simp only [decodeOp, Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    unfold decodeEsc at he
    split at he
    · -- openEscrow
      rename_i r
      obtain ⟨⟨a, r'⟩, htake, hdone⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨halen, haapp⟩ := takeN_inv htake
      obtain ⟨hr', rfl⟩ := done_inv_esc hdone
      subst hr'
      simp only [List.append_nil] at haapp
      exact ⟨rfl, halen, by simp [encodeOp, haapp]⟩
    · -- commit
      rename_i r
      obtain ⟨⟨hh, r'⟩, htake, hdone⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨hhlen, hhapp⟩ := takeN_inv htake
      obtain ⟨hr', rfl⟩ := done_inv_esc hdone
      subst hr'
      simp only [List.append_nil] at hhapp
      exact ⟨rfl, hhlen, by simp [encodeOp, hhapp]⟩
    · -- release
      rename_i r
      obtain ⟨⟨ph, r₁⟩, h1, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨⟨pay, r₂⟩, h2, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨⟨salt, r₃⟩, h3, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨⟨n, r₄⟩, h4, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨⟨proof, r₅⟩, h5, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨⟨pv, r'⟩, h6, hdone⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨hph, happ1⟩ := takeN_inv h1
      obtain ⟨hpay, happ2⟩ := takeN_inv h2
      obtain ⟨hsalt, happ3⟩ := takeN_inv h3
      obtain ⟨hn, henc⟩ := readLE_inv h4
      obtain ⟨hproof, happ5⟩ := takeN_inv h5
      obtain ⟨hpv, happ6⟩ := takeN_inv h6
      obtain ⟨hr', rfl⟩ := done_inv_esc hdone
      subst hr'
      simp only [List.append_nil] at happ6
      have hprlen : proof.length = n := hproof
      refine ⟨rfl, ⟨hph, hpay, hsalt, by rw [hprlen]; simpa using hn, hpv⟩, ?_⟩
      simp [encodeOp, ← happ1, ← happ2, ← happ3, ← henc, ← happ5, happ6, ← hprlen ]
    · -- withdraw
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨rfl, trivial, rfl⟩
    · -- closeCommitment
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨rfl, trivial, rfl⟩
    · -- rotateAttestor
      rename_i r
      obtain ⟨⟨kk, r'⟩, htake, hdone⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨hklen, hkapp⟩ := takeN_inv htake
      obtain ⟨hr', rfl⟩ := done_inv_esc hdone
      subst hr'
      simp only [List.append_nil] at hkapp
      exact ⟨rfl, hklen, by simp [encodeOp, hkapp]⟩
    · cases he
