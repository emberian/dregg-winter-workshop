-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TrieAcct
import Dreggference.Evm.StateInv

/-!
# A state trie holding a Jaune `State`

What it is for a Merkle-Patricia trie to hold Jaune's world state, account by account:

* `StorageTrie S st`: the storage trie `S` (in Ethereum's shape) holds at the key of each slot with
  a nonzero word (`slotKey`, the nibbles of Keccak-256 of the slot's 32 bytes) the RLP string of
  that word, and nothing at a key no such slot hashes to. `StorageRootOf st r`: `r` is the root of
  such a trie.
* `AcctHeld acc v`: `v` is the account's leaf value, `acctVal` of its nonce, balance, the root of
  its storage and the Keccak-256 of its code.
* `Holds T st`: `T` is in Ethereum's shape; an empty account (no code, nonce and balance zero; an
  absent account reads as empty) has empty storage; at the key of every nonempty account
  (`addrKey`, the nibbles of Keccak-256 of its 20 bytes) `T` holds the account's leaf value; and
  nothing at a key no nonempty account hashes to.

Only the slots and accounts that are there constrain the trie. Keccak-256 from 32 bytes to 32
bytes is not injective, so some slot with a zero word has the key of a slot with a nonzero one;
a definition that read every slot of `U256` at its key would hold of no storage with a word in it.
What a trie gives at the key of a zero slot or an empty account is "absent", or the slot's (the
address's) bytes and those of the storage's slots (the state's addresses) collide
(`storageTrie_get`, `holds_empty`): a collision among named byte strings (`StateTrie.Clash`).

`storTrie` and `stateTrie` are the tries Ethereum builds, by inserting every slot with a nonzero
word and every nonempty account. `storageTrie_of`, `holds_of`: they hold the storage and the
state, unless the bytes hashed to their keys collide (`slotBytes`, `stateBytes`).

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
  CanonRoot 64 S ∧ (∀ x : U256, st.get x ≠ 0 → S.get (slotKey x.toNat) = some (cell (st.get x).toNat)) ∧
    ∀ k, k.length = 64 → (∀ x : U256, st.get x ≠ 0 → slotKey x.toNat ≠ k) → S.get k = some none

def StorageRootOf (st : Storage) (r : Raw) : Prop := ∃ S, StorageTrie S st ∧ rootOf S = r

def AcctHeld (acc : Account) (v : Raw) : Prop :=
  ∃ r, StorageRootOf acc.storage r ∧ v = acctVal acc.nonce.toNat acc.balance.toNat r (kec acc.code.data.toList)

def Holds (T : Node) (st : State) : Prop :=
  CanonRoot 64 T ∧
    (∀ a : Address, (st.get a).isEmpty → StorageTrie .empty (st.get a).storage) ∧
    (∀ a : Address, ¬ (st.get a).isEmpty → ∃ v, T.get (addrKey a) = some (some v) ∧ AcctHeld (st.get a) v) ∧
    ∀ k, k.length = 64 → (∀ a : Address, ¬ (st.get a).isEmpty → addrKey a ≠ k) → T.get k = some none

/-! ## The bytes a trie hashes to its keys -/

/-- A storage as the map it is. -/
def smap (st : Storage) : Std.TreeMap U256 U256 compare := st

theorem get_smap (st : Storage) (x : U256) : st.get x = (smap st).getD x 0 := rfl

/-- The slots a storage holds a word at, as the 32 bytes hashed to their keys. -/
def slotBytes (st : Storage) : List Raw := (smap st).keys.map U256.toBytes

/-- The state's addresses, as the 20 bytes hashed to their keys. -/
def addrBytes (st : State) : List Raw := st.keys.map Address.toBytes

/-- Every byte string the state's tries hash to a key: its addresses and every account's slots. -/
def stateBytes (st : State) : List Raw := addrBytes st ++ st.toList.flatMap fun e => slotBytes e.2.storage

/-- The codes of a state's accounts, and the empty code (an absent account's). -/
def codeBytes (st : State) : List Raw := [] :: st.toList.map fun e => e.2.code.data.toList

theorem mem_codeBytes (st : State) (a : Address) : (st.get a).code.data.toList ∈ codeBytes st := by
  by_cases ha : a ∈ st
  · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨(a, st.get a), ?_, rfl⟩)
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    exact Std.TreeMap.getElem?_eq_some_getD ha
  · have : st.get a = .nil := Std.TreeMap.getD_eq_fallback ha
    rw [this]; exact List.mem_cons_self ..

theorem slotKey_shape (x : U256) : (slotKey x.toNat).length = 64 ∧ Nibs (slotKey x.toNat) := by
  rw [slotKey_eq]; exact ⟨by rw [keyNibs_length, kec_length], keyNibs_nibs _⟩

theorem addrKey_shape (a : Address) : (addrKey a).length = 64 ∧ Nibs (addrKey a) :=
  ⟨by rw [addrKey, keyNibs_length, kec_length], keyNibs_nibs _⟩

theorem u256_eq_of_bytes {x y : U256} (h : x.toBytes = y.toBytes) : x = y := by
  rw [← U256.toU256_toBytes x, ← U256.toU256_toBytes y, h]

theorem mem_slotBytes {st : Storage} {x : U256} (h : st.get x ≠ 0) : x.toBytes ∈ slotBytes st := by
  refine List.mem_map_of_mem (Std.TreeMap.mem_keys.2 (Classical.byContradiction fun hx => h ?_))
  rw [get_smap]; exact Std.TreeMap.getD_eq_fallback hx

theorem mem_addrBytes {st : State} {a : Address} (h : ¬ (st.get a).isEmpty) : a.toBytes ∈ addrBytes st := by
  refine List.mem_map_of_mem (Std.TreeMap.mem_keys.2 (Classical.byContradiction fun ha => h ?_))
  show (Std.TreeMap.getD st a .nil).isEmpty
  rw [Std.TreeMap.getD_eq_fallback ha]; decide

/-- Two slots with one key are one slot, or their bytes collide among `Q`. -/
theorem slot_eq_of_key {Q : List Raw} (nb : ¬ Clash Q) {x y : U256} (hx : x.toBytes ∈ Q) (hy : y.toBytes ∈ Q)
    (h : slotKey x.toNat = slotKey y.toNat) : x = y := by
  rw [slotKey_eq, slotKey_eq] at h
  exact u256_eq_of_bytes (kec_inj_in nb hx hy (keyNibs_inj h))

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

theorem address_eq_of_bytes {a b : Address} (h : a.toBytes = b.toBytes) : a = b := by
  apply Address.toU256_inj
  have hb : a.toU256.toBytes = b.toU256.toBytes := by rw [addr_toU256_toBytes, addr_toU256_toBytes, h]
  rw [← toU256_toNat a.toU256, ← toU256_toNat b.toU256, ← big_toBytes, ← big_toBytes, hb]

/-- Two addresses with one key are one address, or their bytes collide among `Q`. -/
theorem addr_eq_of_key {Q : List Raw} (nb : ¬ Clash Q) {a b : Address} (ha : a.toBytes ∈ Q) (hb : b.toBytes ∈ Q)
    (h : addrKey a = addrKey b) : a = b :=
  address_eq_of_bytes (kec_inj_in nb ha hb (keyNibs_inj h))

/-! ## Reading a slot and an account -/

/-- **What a storage trie holds at a slot's key**: the slot's word (absent when zero), or the slot's
bytes collide with one of the storage's. -/
theorem storageTrie_get {S : Node} {st : Storage} (h : StorageTrie S st) (x : U256) :
    S.get (slotKey x.toNat) = some (cell (st.get x).toNat) ∨ Clash (x.toBytes :: slotBytes st) := by
  by_cases hx : st.get x = 0
  · by_cases hy : ∃ y : U256, st.get y ≠ 0 ∧ slotKey y.toNat = slotKey x.toNat
    · obtain ⟨y, hy0, hyk⟩ := hy
      refine .inr ⟨x.toBytes, List.mem_cons_self .., y.toBytes, List.mem_cons_of_mem _ (mem_slotBytes hy0),
        fun e => hy0 (by rw [← u256_eq_of_bytes e]; exact hx), ?_⟩
      rw [slotKey_eq, slotKey_eq] at hyk
      exact (keyNibs_inj hyk).symm
    · refine .inl ?_
      rw [h.2.2 _ (slotKey_shape x).1 fun y hy0 e => hy ⟨y, hy0, e⟩, hx]; rfl
  · exact .inl (h.2.1 x hx)

/-- The same, when the slot and the storage's slots do not collide among `Q`. -/
theorem storageTrie_get_in {Q : List Raw} (nb : ¬ Clash Q) {S : Node} {st : Storage} (h : StorageTrie S st)
    {x : U256} (hx : x.toBytes ∈ Q) (hs : ∀ b ∈ slotBytes st, b ∈ Q) :
    S.get (slotKey x.toNat) = some (cell (st.get x).toNat) :=
  (storageTrie_get h x).resolve_right fun c => nb (c.mono fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hx
    · exact hs b hb)

/-- **What a state trie holds at an empty account's key**: nothing, or the address's bytes collide
with one of the state's. -/
theorem holds_empty {T : Node} {st : State} (h : Holds T st) {a : Address} (he : (st.get a).isEmpty) :
    T.get (addrKey a) = some none ∨ Clash (a.toBytes :: addrBytes st) := by
  by_cases hb : ∃ b : Address, ¬ (st.get b).isEmpty ∧ addrKey b = addrKey a
  · obtain ⟨b, hb0, hbk⟩ := hb
    refine .inr ⟨a.toBytes, List.mem_cons_self .., b.toBytes, List.mem_cons_of_mem _ (mem_addrBytes hb0),
      fun e => hb0 (by rw [← address_eq_of_bytes e]; exact he), (keyNibs_inj hbk).symm⟩
  · exact .inl (h.2.2.2 _ (addrKey_shape a).1 fun b hb0 e => hb ⟨b, hb0, e⟩)

theorem holds_empty_in {Q : List Raw} (nb : ¬ Clash Q) {T : Node} {st : State} (h : Holds T st) {a : Address}
    (he : (st.get a).isEmpty) (ha : a.toBytes ∈ Q) (hs : ∀ b ∈ addrBytes st, b ∈ Q) :
    T.get (addrKey a) = some none :=
  (holds_empty h he).resolve_right fun c => nb (c.mono fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hs b hb)

/-! ## Uniqueness -/

theorem storageTrie_unique {S S' : Node} {st : Storage} (h : StorageTrie S st) (h' : StorageTrie S' st) :
    S = S' := by
  refine canonRoot_unique h.1 h'.1 fun k hk => ?_
  by_cases hx : ∃ x : U256, st.get x ≠ 0 ∧ slotKey x.toNat = k
  · obtain ⟨x, hx0, rfl⟩ := hx
    rw [h.2.1 x hx0, h'.2.1 x hx0]
  · have hn : ∀ x : U256, st.get x ≠ 0 → slotKey x.toNat ≠ k := fun x h0 hx' => hx ⟨x, h0, hx'⟩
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
  by_cases hx : ∃ a : Address, ¬ (st.get a).isEmpty ∧ addrKey a = k
  · obtain ⟨a, he, rfl⟩ := hx
    obtain ⟨v, hv, hav⟩ := hT.2.2.1 a he
    obtain ⟨v', hv', hav'⟩ := hU.2.2.1 a he
    rw [hv, hv', acctHeld_fun hav hav']
  · have hn : ∀ a : Address, ¬ (st.get a).isEmpty → addrKey a ≠ k := fun a he ha => hx ⟨a, he, ha⟩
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
  by_cases hx : ∃ a : Address, ¬ (st.get a).isEmpty ∧ addrKey a = k
  · obtain ⟨a, he, rfl⟩ := hx
    obtain ⟨v', hv', hav⟩ := h.2.2.1 a he
    rw [hk] at hv'; cases hv'
    exact acctHeld_small hav
  · rw [h.2.2.2 k hl fun a he ha => hx ⟨a, he, ha⟩] at hk; cases hk

/-- A storage trie holds short values. -/
theorem storageTrie_vals {S : Node} {st : Storage} (h : StorageTrie S st) : Vals S := by
  intro k v hk
  have hl := shaped_get_length (canonRoot_shaped h.1) k v hk
  by_cases hx : ∃ x : U256, st.get x ≠ 0 ∧ slotKey x.toNat = k
  · obtain ⟨x, hx0, rfl⟩ := hx
    rw [h.2.1 x hx0] at hk
    unfold cell at hk
    split at hk
    · cases hk
    · cases hk
      have h1 := beBytes_length_le 32 _ (by simpa using U256.toNat_lt (st.get x))
      have h2 := rlpBytes_length_le (beBytes ((st.get x).toNat)) (by omega)
      omega
  · rw [h.2.2 k hl fun x h0 hx' => hx ⟨x, h0, hx'⟩] at hk; cases hk

#assert_std_axioms acctVal_inj acctHeld_fields holds_vals storageTrie_vals storageTrie_get holds_empty

/-! ## The tries Ethereum builds -/

/-- Writes of present values, in order. -/
def putAll : Node → List (List Nat × Raw) → Option Node
  | t, [] => some t
  | t, (k, v) :: ws => (t.put k v).bind (putAll · ws)

/-- The last value written at `k`. -/
def lookW : List (List Nat × Raw) → List Nat → Option Raw
  | [], _ => none
  | w :: ws, k => (lookW ws k).or (if k = w.1 then some w.2 else none)

/-- What `k` reads after the writes, over a trie that read `g k`. -/
def readP (ws : List (List Nat × Raw)) (g : Option (Option Raw)) (k : List Nat) : Option (Option Raw) :=
  match lookW ws k with
  | some v => some (some v)
  | none => g

theorem putAll_get {n : Nat} : ∀ (ws : List (List Nat × Raw)) {t : Node}, Shaped n t →
    (∀ w ∈ ws, w.1.length = n ∧ Nibs w.1) →
    ∃ t', putAll t ws = some t' ∧ Shaped n t' ∧ ∀ k, k.length = n → t'.get k = readP ws (t.get k) k
  | [], t, ht, _ => ⟨t, rfl, ht, fun _ _ => rfl⟩
  | (k0, v0) :: ws, t, ht, hws => by
    obtain ⟨hk, hkn⟩ := hws _ (List.mem_cons_self ..)
    obtain ⟨u, hu, hus, hug⟩ := put_get ht k0 v0 hk hkn
    obtain ⟨t', ht', hts, htg⟩ := putAll_get ws hus fun w hw => hws w (List.mem_cons_of_mem _ hw)
    refine ⟨t', by simp [putAll, hu, ht'], hts, fun k hk' => ?_⟩
    rw [htg k hk', hug k hk']
    unfold readP
    simp only [lookW]
    cases lookW ws k <;> by_cases e : k = k0 <;> simp [e]

theorem putAll_canonRoot {n : Nat} : ∀ (ws : List (List Nat × Raw)) {T T' : Node}, CanonRoot n T →
    (∀ w ∈ ws, w.1.length = n ∧ Nibs w.1) → putAll T ws = some T' → CanonRoot n T'
  | [], _, _, h, _, hs => by cases hs; exact h
  | (k, v) :: ws, T, T', hT, hws, hs => by
    obtain ⟨U, hU, hUs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hk, hkn⟩ := hws _ (List.mem_cons_self ..)
    have hc : CanonRoot n U := by
      rcases hT with rfl | hc
      · simp [Node.put] at hU; subst hU; exact .inr (.leaf hk hkn)
      · exact .inr (put_canon hc k v U hk hkn hU)
    exact putAll_canonRoot ws hc (fun w hw => hws w (List.mem_cons_of_mem _ hw)) hUs

theorem lookW_none : ∀ {ws : List (List Nat × Raw)} {k : List Nat}, (∀ w ∈ ws, w.1 ≠ k) → lookW ws k = none
  | [], _, _ => rfl
  | w :: ws, k, h => by
    simp only [lookW, lookW_none fun w' hw' => h w' (List.mem_cons_of_mem _ hw'), Option.none_or]
    have hk : ¬ k = w.1 := fun e => h w (List.mem_cons_self ..) e.symm
    simp [hk]

theorem lookW_mem : ∀ {ws : List (List Nat × Raw)} {k : List Nat} {v : Raw}, (ws.map (·.1)).Nodup → (k, v) ∈ ws →
    lookW ws k = some v
  | w :: ws, k, v, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [lookW]
    rcases List.mem_cons.mp h with rfl | h
    · rw [lookW_none fun w' hw' e => hn.1 (List.mem_map.2 ⟨w', hw', e⟩)]; simp
    · rw [lookW_mem hn.2 h]; rfl

/-- The writes that build a storage's trie: every slot with a nonzero word, at its key. -/
def storWrites (st : Storage) : List (List Nat × Raw) :=
  ((smap st).toList.filter fun e => e.2 != 0).map
    fun e => (slotKey e.1.toNat, rlpBytes (beBytes e.2.toNat))

/-- The storage trie Ethereum builds. -/
def storTrie (st : Storage) : Node := (putAll .empty (storWrites st)).getD .empty

theorem storage_mem_toList {st : Storage} {x : U256} (h : st.get x ≠ 0) : (x, st.get x) ∈ (smap st).toList := by
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  have hm : x ∈ smap st := Classical.byContradiction fun hx => h (by
    rw [get_smap]; exact Std.TreeMap.getD_eq_fallback hx)
  exact Std.TreeMap.getElem?_eq_some_getD hm

theorem storage_get_of_mem {st : Storage} {x v : U256} (h : (x, v) ∈ (smap st).toList) : st.get x = v := by
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some] at h
  rw [get_smap, Std.TreeMap.getD_eq_getD_getElem?, h]; rfl

theorem toNat_ne_zero {x : U256} (h : x ≠ 0) : x.toNat ≠ 0 := fun e =>
  h (U256.toNat_inj _ _ (by rw [e, U256.toNat_zero]))

/-- **The storage trie Ethereum builds holds the storage**, unless the bytes of two of its slots
have one Keccak-256 digest. -/
theorem storageTrie_of (st : Storage) (nb : ¬ Clash (slotBytes st)) : StorageTrie (storTrie st) st := by
  have hsh : ∀ w ∈ storWrites st, w.1.length = 64 ∧ Nibs w.1 := fun w hw => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw; exact slotKey_shape _
  obtain ⟨t, ht, _, htg⟩ := putAll_get (storWrites st) (Shaped.empty 64) hsh
  have he : storTrie st = t := by simp [storTrie, ht]
  have hkey : ∀ e ∈ (smap st).toList, e.1.toBytes ∈ slotBytes st := fun e he =>
    List.mem_map_of_mem (by rw [← Std.TreeMap.map_fst_toList_eq_keys]; exact List.mem_map_of_mem he)
  have hnd : ((storWrites st).map (·.1)).Nodup := by
    unfold storWrites
    rw [List.map_map]
    have hd := (Std.TreeMap.distinct_keys_toList (t := smap st)).filter (fun e => e.2 != 0)
    refine List.pairwise_map.2 (hd.imp_of_mem fun {a b} ha hb hab => ?_)
    · intro e
      apply hab
      have := slot_eq_of_key nb (hkey a (List.mem_filter.mp ha).1) (hkey b (List.mem_filter.mp hb).1) e
      rw [this]; exact Std.ReflCmp.compare_self
  refine ⟨he ▸ putAll_canonRoot _ (.inl rfl) hsh ht, fun x hx => ?_, fun k hk hno => ?_⟩
  · rw [he, htg _ (slotKey_shape x).1, readP,
      lookW_mem hnd (List.mem_map.2 ⟨(x, st.get x), List.mem_filter.2 ⟨storage_mem_toList hx, by simpa using hx⟩, rfl⟩)]
    simp [cell, toNat_ne_zero hx]
  · rw [he, htg k hk, readP, lookW_none]
    · rfl
    · intro w hw e
      obtain ⟨⟨x, v⟩, hm, rfl⟩ := List.mem_map.mp hw
      obtain ⟨hm, hv⟩ := List.mem_filter.mp hm
      have hg := storage_get_of_mem hm
      exact hno x (by rw [hg]; simpa using hv) e

theorem storageRootOf_of (st : Storage) (nb : ¬ Clash (slotBytes st)) : StorageRootOf st (rootOf (storTrie st)) :=
  ⟨_, storageTrie_of st nb, rfl⟩

/-- An account's leaf value in the trie Ethereum builds. -/
def acctLeaf (acc : Account) : Raw :=
  acctVal acc.nonce.toNat acc.balance.toNat (rootOf (storTrie acc.storage)) (kec acc.code.data.toList)

/-- The encoder uses the actual storage trie. The only digest assumption
here concerns the keys of this account's own nonzero slots. -/
theorem acctLeaf_held (acc : Account) (nb : ¬ Clash (slotBytes acc.storage)) :
    AcctHeld acc (acctLeaf acc) :=
  ⟨_, storageRootOf_of _ nb, rfl⟩

/-- The writes that build the state trie: every nonempty account's leaf, at its key. -/
def stateWrites (st : State) : List (List Nat × Raw) :=
  (st.toList.filter fun e => !decide e.2.isEmpty).map fun e => (addrKey e.1, acctLeaf e.2)

/-- The state trie Ethereum builds. -/
def stateTrie (st : State) : Node := (putAll .empty (stateWrites st)).getD .empty

theorem state_mem_toList {st : State} {a : Address} (h : ¬ (st.get a).isEmpty) : (a, st.get a) ∈ st.toList := by
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  have hm : a ∈ st := Classical.byContradiction fun ha => h (by
    show (Std.TreeMap.getD st a .nil).isEmpty
    rw [Std.TreeMap.getD_eq_fallback ha]; decide)
  exact Std.TreeMap.getElem?_eq_some_getD hm

theorem state_get_of_mem {st : State} {a : Address} {acc : Account} (h : (a, acc) ∈ st.toList) : st.get a = acc := by
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some] at h
  show Std.TreeMap.getD st a .nil = acc
  rw [Std.TreeMap.getD_eq_getD_getElem?, h]; rfl

/-- **The state trie Ethereum builds holds the state**, for a state in which no present account is
empty (EIP-161, `StateInv.NoEmpty`), unless two of the byte strings hashed to its keys (its
addresses, its accounts' slots) have one Keccak-256 digest. -/
theorem holds_of (st : State) (hne : StateInv.NoEmpty st) (nb : ¬ Clash (stateBytes st)) : Holds (stateTrie st) st := by
  have hsh : ∀ w ∈ stateWrites st, w.1.length = 64 ∧ Nibs w.1 := fun w hw => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw; exact addrKey_shape _
  obtain ⟨t, ht, _, htg⟩ := putAll_get (stateWrites st) (Shaped.empty 64) hsh
  have he : stateTrie st = t := by simp [stateTrie, ht]
  have nba : ¬ Clash (addrBytes st) := fun c => nb (c.mono fun _ h => List.mem_append_left _ h)
  have hkey : ∀ e ∈ st.toList, e.1.toBytes ∈ addrBytes st := fun e he =>
    List.mem_map_of_mem (by rw [← Std.TreeMap.map_fst_toList_eq_keys]; exact List.mem_map_of_mem he)
  have hnd : ((stateWrites st).map (·.1)).Nodup := by
    unfold stateWrites
    rw [List.map_map]
    have hd := (Std.TreeMap.distinct_keys_toList (t := st)).filter (fun e => !decide e.2.isEmpty)
    refine List.pairwise_map.2 (hd.imp_of_mem fun {a b} ha hb hab => ?_)
    · intro e
      apply hab
      have := addr_eq_of_key nba (hkey a (List.mem_filter.mp ha).1) (hkey b (List.mem_filter.mp hb).1) e
      rw [this]; exact Std.ReflCmp.compare_self
  refine ⟨he ▸ putAll_canonRoot _ (.inl rfl) hsh ht, fun a ha => ?_, fun a ha => ?_, fun k hk hno => ?_⟩
  · rw [StateInv.NoEmpty.storage_of_empty hne ha]
    exact ⟨.inl rfl, fun x hx => absurd rfl hx, fun _ _ _ => rfl⟩
  · have hm := state_mem_toList ha
    refine ⟨acctLeaf (st.get a), ?_, acctLeaf_held _ fun c =>
      nb (c.mono fun b hb => List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hm, hb⟩))⟩
    rw [he, htg _ (addrKey_shape a).1, readP,
      lookW_mem hnd (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hm, by simpa using ha⟩, rfl⟩)]
  · rw [he, htg k hk, readP, lookW_none]
    · rfl
    · intro w hw e
      obtain ⟨⟨a, acc⟩, hm, rfl⟩ := List.mem_map.mp hw
      obtain ⟨hm, hv⟩ := List.mem_filter.mp hm
      have hg := state_get_of_mem hm
      exact hno a (by rw [hg]; simpa using hv) e

#assert_std_axioms storageTrie_of holds_of

theorem storageTrie_empty : StorageTrie .empty Storage.empty :=
  ⟨.inl rfl, fun x h => absurd (by simp [Storage.get, Storage.empty]) h, fun _ _ _ => rfl⟩

end Dreggference.Evm.StateHolds
