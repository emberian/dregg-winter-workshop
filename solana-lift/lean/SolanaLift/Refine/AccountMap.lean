import Svm.Spec.SlotBank
import SolanaLift.Consensus.BankHash

/-!
# The runtime's accounts as the consensus statement's accounts

The consensus side states a bank step over `PanZk.Solana.Change`: an address and the account
before and after, as `PanZk.Solana.Account`. The runtime model holds `Svm.Account` at
`Svm.Pubkey`. This is the map between them, on its own so that both the transaction leaves
(`SolanaLift.Refine.Account`, `SolanaLift.Refine.Commit`) and the bank step
(`SolanaLift.Consensus.Step`) state their changes through the same `ofSvm` and `keyOf`.

* `ofSvm`, `keyOf`: an `Svm` account and address as the consensus side's. `ofSvm` reads every
  field of `Svm.Account`, so it is injective on accounts whose lamports fit a word
  (`ofSvm_injective`); `keyOf` is injective (`keyOf_injective`).
* `image_ofSvm`: `PanZk.Solana.image` of the mapped account is the byte string
  `Svm.LtHash.ofAccount` hashes.
* `account_live`: every account a bank holds has lamports.
-/

namespace SolanaLift.Refine
open PanZk.Solana

set_option autoImplicit false

/-- An `Svm` account as the consensus statement's account. -/
def ofSvm (a : Svm.Account) : Account :=
  { lamports := UInt64.ofNat a.lamports, data := a.data.data.toList, executable := a.executable,
    owner := a.owner.bytes.data.toList }

/-- An `Svm` address as bytes. -/
def keyOf (k : Svm.Pubkey) : Bytes := k.bytes.data.toList

theorem keyOf_length (k : Svm.Pubkey) : (keyOf k).length = 32 := by
  simp only [keyOf, Array.length_toList]
  exact k.size_eq

theorem keyOf_injective {k q : Svm.Pubkey} (h : keyOf k = keyOf q) : k = q := by
  obtain ⟨⟨kb⟩, hk⟩ := k
  obtain ⟨⟨qb⟩, hq⟩ := q
  simp only [keyOf] at h
  have : kb = qb := Array.toList_inj.1 h
  subst this
  rfl

/-- Accounts whose lamports fit a word are equal when their images under `ofSvm` are. -/
theorem ofSvm_injective {a a' : Svm.Account} (ha : a.lamports < 2 ^ 64) (ha' : a'.lamports < 2 ^ 64)
    (h : ofSvm a = ofSvm a') : a = a' := by
  obtain ⟨l, ⟨d⟩, ⟨⟨o⟩, ho⟩, e⟩ := a
  obtain ⟨l', ⟨d'⟩, ⟨⟨o'⟩, ho'⟩, e'⟩ := a'
  simp only [ofSvm, Account.mk.injEq] at h
  obtain ⟨hl, hd, he, hown⟩ := h
  have hl' := congrArg UInt64.toNat hl
  simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at hl'
  have hd' : d = d' := Array.toList_inj.1 hd
  have ho'' : o = o' := Array.toList_inj.1 hown
  subst hl' hd' ho'' he
  rfl

/-- `ofSvm` keeps the bytes of the data. -/
theorem ofSvm_data_length (a : Svm.Account) : (ofSvm a).data.length = a.data.size := by
  obtain ⟨l, ⟨d⟩, o, e⟩ := a
  exact Array.length_toList

theorem le8_toList (v : Nat) : (Svm.Bytes.le 8 v).data.toList = leBytes 8 v := by
  rw [show (Svm.Bytes.le 8 v).data.toList = Consensus.Sha256.bytes (Svm.Bytes.le 8 v) from rfl,
    Consensus.Sha256.bytes_le, Consensus.BankHash.leBytes_eq]

/-- **The mapped account's image is what the runtime's lattice hash absorbs**
    (the argument of `Svm.LtHash.ofAccount`), for lamports that fit a word. -/
theorem image_ofSvm (k : Svm.Pubkey) (a : Svm.Account) (h : a.lamports < 2 ^ 64) :
    image (keyOf k) (ofSvm a) =
      (Svm.Bytes.le 8 a.lamports ++ a.data ++ ByteArray.mk #[if a.executable then 1 else 0] ++
        a.owner.bytes ++ k.bytes).data.toList := by
  simp only [image, ofSvm, keyOf, ByteArray.data_append, Array.toList_append, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt h]
  rw [le8_toList]
  cases a.executable <;> rfl

/-- Every account a bank holds has lamports. -/
theorem account_live (b : Svm.SlotBank) (k : Svm.Pubkey) (a : Svm.Account)
    (h : b.account k = some a) : a.lamports ≠ 0 := by
  unfold Svm.SlotBank.account Svm.AccountDelta.lookup at h
  split at h
  · unfold Svm.AccountStore.lookup at h
    obtain ⟨la, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact la.property
  · obtain ⟨la, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact la.property

end SolanaLift.Refine
