-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.TrieAcct

/-!
# A state trie holding a Jaune `State`

What it is for a Merkle-Patricia trie to hold Jaune's world state, account by account:

* `StorageTrie S st`: the storage trie `S` (in Ethereum's shape) holds at each slot's key
  (`slotKey`, the nibbles of Keccak-256 of the slot's 32 bytes) the RLP string of the slot's
  nonzero word, nothing at a zero slot and nothing at a key no slot hashes to.
  `StorageRootOf st r`: `r` is the root of such a trie.
* `AcctHeld acc v`: `v` is the account's leaf value, `acctVal` of its nonce, balance, the root of
  its storage and the Keccak-256 of its code.
* `Holds T st`: `T` is in Ethereum's shape; at the key of every address (`addrKey`, the nibbles
  of Keccak-256 of its 20 bytes) it holds nothing when Jaune's account there is empty (no code,
  nonce and balance zero; an absent account reads as empty), whose storage is then empty, and
  the account's leaf value otherwise; and nothing at a key no address hashes to.

`holds_unique`: two tries holding one state are the same trie, so they have one root.
`holds_vals`: the values a holding trie stores are short (`StateTrie.Vals`), which
`refines_of_root` asks of it. `acctVal_inj`: a leaf value determines its four fields.
-/

namespace Dreggference.Evm.StateHolds
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit Dreggference.Evm.TrieKey
open Dreggference.Evm.TrieAcct
set_option autoImplicit false

/-- The state-trie key of an address. -/
def addrKey (a : Address) : List Nat := keyNibs (kec a.toBytes)

/-- A storage word as its trie holds it: absent when zero. -/
def cell (v : Nat) : Option Raw := if v = 0 then none else some (rlpBytes (beBytes v))

def StorageTrie (S : Node) (st : Storage) : Prop :=
  CanonRoot 64 S ∧ (∀ x : U256, S.get (slotKey x.toNat) = some (cell (st.get x).toNat)) ∧
    ∀ k, k.length = 64 → (∀ x : U256, slotKey x.toNat ≠ k) → S.get k = some none

def StorageRootOf (st : Storage) (r : Raw) : Prop := ∃ S, StorageTrie S st ∧ rootOf S = r

def AcctHeld (acc : Account) (v : Raw) : Prop :=
  ∃ r, StorageRootOf acc.storage r ∧ v = acctVal acc.nonce.toNat acc.balance.toNat r (kec acc.code.data.toList)

def Holds (T : Node) (st : State) : Prop :=
  CanonRoot 64 T ∧
    (∀ a : Address, (st.get a).isEmpty → T.get (addrKey a) = some none ∧ StorageTrie .empty (st.get a).storage) ∧
    (∀ a : Address, ¬ (st.get a).isEmpty → ∃ v, T.get (addrKey a) = some (some v) ∧ AcctHeld (st.get a) v) ∧
    ∀ k, k.length = 64 → (∀ a : Address, addrKey a ≠ k) → T.get k = some none

/-! ## Uniqueness -/

theorem storageTrie_unique {S S' : Node} {st : Storage} (h : StorageTrie S st) (h' : StorageTrie S' st) :
    S = S' := by
  refine canonRoot_unique h.1 h'.1 fun k hk => ?_
  by_cases hx : ∃ x : U256, slotKey x.toNat = k
  · obtain ⟨x, rfl⟩ := hx
    rw [h.2.1 x, h'.2.1 x]
  · have hn : ∀ x : U256, slotKey x.toNat ≠ k := fun x hx' => hx ⟨x, hx'⟩
    rw [h.2.2 k hk hn, h'.2.2 k hk hn]

theorem storageRoot_fun {st : Storage} {r r' : Raw} (h : StorageRootOf st r) (h' : StorageRootOf st r') :
    r = r' := by
  obtain ⟨S, hS, rfl⟩ := h
  obtain ⟨S', hS', rfl⟩ := h'
  rw [storageTrie_unique hS hS']

theorem acctHeld_fun {acc : Account} {v v' : Raw} (h : AcctHeld acc v) (h' : AcctHeld acc v') : v = v' := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨r', hr', rfl⟩ := h'
  rw [storageRoot_fun hr hr']

theorem holds_unique {T U : Node} {st : State} (hT : Holds T st) (hU : Holds U st) : T = U := by
  refine canonRoot_unique hT.1 hU.1 fun k hk => ?_
  by_cases hx : ∃ a : Address, addrKey a = k
  · obtain ⟨a, rfl⟩ := hx
    by_cases he : (st.get a).isEmpty
    · rw [(hT.2.1 a he).1, (hU.2.1 a he).1]
    · obtain ⟨v, hv, hav⟩ := hT.2.2.1 a he
      obtain ⟨v', hv', hav'⟩ := hU.2.2.1 a he
      rw [hv, hv', acctHeld_fun hav hav']
  · have hn : ∀ a : Address, addrKey a ≠ k := fun a ha => hx ⟨a, ha⟩
    rw [hT.2.2.2 k hk hn, hU.2.2.2 k hk hn]

#assert_std_axioms holds_unique

/-! ## Leaf values -/

theorem storageRoot_length {st : Storage} {r : Raw} (h : StorageRootOf st r) : r.length = 32 := by
  obtain ⟨S, _, rfl⟩ := h; exact kec_length _

theorem acctVal_items (n b : Nat) (s c : Raw) (hn : n < 2 ^ 256) (hb : b < 2 ^ 256) (hs : s.length = 32)
    (hc : c.length = 32) :
    (∀ x ∈ [rlpBytes (beBytes n), rlpBytes (beBytes b), rlpBytes s, rlpBytes c], Item x) ∧
      [rlpBytes (beBytes n), rlpBytes (beBytes b), rlpBytes s, rlpBytes c].flatten.length < 2 ^ 64 := by
  have hn' := beBytes_length_le 32 n (by simpa using hn)
  have hb' := beBytes_length_le 32 b (by simpa using hb)
  have h1 := rlpBytes_length_le (beBytes n) (by omega)
  have h2 := rlpBytes_length_le (beBytes b) (by omega)
  refine ⟨?_, by simp [rlpBytes_32 hs, rlpBytes_32 hc]; omega⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact rlpBytes_item _ (by omega)
  · exact rlpBytes_item _ (by omega)
  · exact rlpBytes_item _ (by omega)
  · exact rlpBytes_item _ (by omega)

theorem beBytes_inj {a b : Nat} (h : beBytes a = beBytes b) : a = b := by
  rw [← big_beBytes a, ← big_beBytes b, h]

/-- **A leaf value determines its four fields.** -/
theorem acctVal_inj {n b n' b' : Nat} {s c s' c' : Raw} (hn : n < 2 ^ 256) (hb : b < 2 ^ 256)
    (hs : s.length = 32) (hc : c.length = 32) (hn' : n' < 2 ^ 256) (hb' : b' < 2 ^ 256)
    (hs' : s'.length = 32) (hc' : c'.length = 32) (h : acctVal n b s c = acctVal n' b' s' c') :
    n = n' ∧ b = b' ∧ s = s' ∧ c = c' := by
  obtain ⟨i1, l1⟩ := acctVal_items n b s c hn hb hs hc
  obtain ⟨i2, l2⟩ := acctVal_items n' b' s' c' hn' hb' hs' hc'
  have := rlpList_inj i1 i2 l1 l2 h
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨e1, e2, e3, e4⟩ := this
  have hn1 := beBytes_length_le 32 n (by simpa using hn)
  have hn2 := beBytes_length_le 32 n' (by simpa using hn')
  have hb1 := beBytes_length_le 32 b (by simpa using hb)
  have hb2 := beBytes_length_le 32 b' (by simpa using hb')
  exact ⟨beBytes_inj (rlpBytes_inj (by omega) (by omega) e1), beBytes_inj (rlpBytes_inj (by omega) (by omega) e2),
    rlpBytes_inj (by omega) (by omega) e3, rlpBytes_inj (by omega) (by omega) e4⟩

theorem acctHeld_small {acc : Account} {v : Raw} (h : AcctHeld acc v) : v.length < 2 ^ 32 := by
  obtain ⟨r, hr, rfl⟩ := h
  exact acctVal_small _ _ _ _ (Nat.lt_trans acc.nonce.toNat_lt_size (by decide)) (U256.toNat_lt _)
    (storageRoot_length hr) (kec_length _)

/-- The four fields a held leaf value names. -/
theorem acctHeld_fields {acc : Account} {n b : Nat} {s c : Raw} (hn : n < 2 ^ 256) (hb : b < 2 ^ 256)
    (hs : s.length = 32) (hc : c.length = 32) (h : AcctHeld acc (acctVal n b s c)) :
    acc.nonce.toNat = n ∧ acc.balance.toNat = b ∧ StorageRootOf acc.storage s ∧ kec acc.code.data.toList = c := by
  obtain ⟨r, hr, he⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := acctVal_inj hn hb hs hc (Nat.lt_trans acc.nonce.toNat_lt_size (by decide))
    (U256.toNat_lt _) (storageRoot_length hr) (kec_length _) he
  exact ⟨e1.symm, e2.symm, e3 ▸ hr, e4.symm⟩

theorem shaped_get_length {n : Nat} {t : Node} (ht : Shaped n t) :
    ∀ k v, t.get k = some (some v) → k.length = n := by
  induction ht with
  | empty n => intro k v h; simp at h
  | @leaf n p w hp _ =>
    intro k v h
    rw [get_leaf] at h
    split at h
    · next he => rw [← he]; exact hp
    · simp at h
  | @ext n p c _ hle _ _ ih =>
    intro k v h
    rw [get_ext] at h
    split at h
    · next hpre =>
      obtain ⟨r, rfl⟩ := prefix_of_isPrefixOf hpre
      have := ih _ v h
      simp at this ⊢
      omega
    · simp at h
  | @branch n cs _ _ ih =>
    intro k v h
    cases k with
    | nil => simp at h
    | cons j k =>
      rw [get_branch_cons] at h
      by_cases hj : j < cs.length
      · have hm : cs.getD j .empty ∈ cs := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
        have := ih _ hm k v h
        simp [this]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
        simp at h

/-- A trie holding a state stores only short values. -/
theorem holds_vals {T : Node} {st : State} (h : Holds T st) : Vals T := by
  intro k v hk
  have hl := shaped_get_length (canonRoot_shaped h.1) k v hk
  by_cases hx : ∃ a : Address, addrKey a = k
  · obtain ⟨a, rfl⟩ := hx
    by_cases he : (st.get a).isEmpty
    · rw [(h.2.1 a he).1] at hk; cases hk
    · obtain ⟨v', hv', hav⟩ := h.2.2.1 a he
      rw [hk] at hv'; cases hv'
      exact acctHeld_small hav
  · rw [h.2.2.2 k hl fun a ha => hx ⟨a, ha⟩] at hk; cases hk

#assert_std_axioms acctVal_inj acctHeld_fields holds_vals

/-! ## Addresses as words -/

theorem addr_toU256_toNat (a : Address) : a.toU256.toNat = a.toNat := by
  rcases a with ⟨x, y⟩
  simp [Address.toU256, U256.toNat, U128.toNat, Address.toNat]

theorem addr_toU256_toBytes (a : Address) : a.toU256.toBytes = List.replicate 12 0 ++ a.toBytes := by
  rcases a with ⟨x, y⟩
  have h1 : (x.toUInt64 >>> 32).toUInt32 = 0 := by
    apply UInt32.toNat_inj.mp
    have := x.toNat_lt_size
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have : x.toNat / 4294967296 = 0 := Nat.div_eq_of_lt (by simpa using this)
    simp [this]
  have h2 : x.toUInt64.toUInt32 = x := by apply UInt32.toNat_inj.mp; simp
  simp only [Address.toU256, U256.toBytes, U128.toBytes, UInt64.toBytes, Address.toBytes, h1, h2]
  rfl

/-- The 32 big-endian bytes of a word whose value is an address's: twelve zeros, then the
address's 20 bytes. -/
theorem addr_word_bytes (a : Address) (x : U256) (h : x.toNat = a.toNat) : x.toBytes.drop 12 = a.toBytes := by
  have hx : x = a.toU256 := by
    rw [← toU256_toNat x, ← toU256_toNat a.toU256, h, addr_toU256_toNat]
  subst hx
  rw [addr_toU256_toBytes]; simp

#assert_std_axioms addr_word_bytes

/-! ## Instances -/

theorem storageTrie_empty : StorageTrie .empty Storage.empty :=
  ⟨.inl rfl, fun x => by simp [cell, Storage.get, Storage.empty]; decide, fun _ _ _ => by simp⟩

example : Holds .empty ∅ := by
  have he : ∀ a : Address, State.get ∅ a = Account.nil := fun _ => rfl
  refine ⟨.inl rfl, fun a _ => ⟨by simp, by rw [he]; exact storageTrie_empty⟩, fun a ha => absurd ?_ ha,
    fun _ _ _ => by simp⟩
  show (State.get ∅ a).isEmpty
  simp [State.get, Account.isEmpty, Account.nil]; rfl

end Dreggference.Evm.StateHolds
