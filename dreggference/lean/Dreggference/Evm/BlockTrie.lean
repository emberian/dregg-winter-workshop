-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockLog

/-!
# A block between two state roots, every touched key opened once before and written once after

`BlockLog.runBody_view` makes a block body one statement on views. This module puts the views in
tries: the block's touched accounts and slots are opened once under the parent state root, and
the root after the block is computed by writing each touched key once.

**Writes of optional values** (`setKey`, `setAll`): `put` a value, `del` on `none`, in order;
`setKey_get`, `refines_setAll`, `setAll_canonRoot`, `setAll_not_stub` are `put_get`/`del_get`,
`refines_put`/`refines_del`, `put_canon`/`del_canon` for a list of keys. A storage write is one:
`store_eq` (`store k v` is `setKey k (cell v)`).

**The log as the openings give it** (`AcctLog`): per touched account its address, its leaf
before (nonce, balance, storage root, code hash; `none` when absent), its touched slots with the
word before and after, its nonce, balance and code hash after, and its storage trie as opened
(the touched slots' paths, stubs elsewhere) with the trie after the slot writes, or `none` when
no slot is touched and the storage is not opened (its root after is its root before:
`rootAfter`). `before L` and `after L` are the log's entries as `BlockLog` keys.
`Opened r0 P L`: `P` is the opened state trie with root `r0`, reading every touched account's
leaf; each opened storage trie has the account's storage root and reads every touched slot's
word. `Closed P P' L`: each opened storage trie after is its slot writes on the opened one, an
account left empty has the empty storage root after, and `P'` is `P` with every touched
account's leaf after written (removed when empty).

`state_after`: a state whose view is the parent's with the log's `after` entries is held by a trie
with root `rootOf P'`, and by no trie with another root. `block_root`: for every parent state held by a trie with root `r0`, statements for every
operation of the block body that fit the log, with `after` the log's last entries: `Block.runBody`
succeeds and the state after it is held by a trie whose root is `rootOf P'`, and every trie
holding it has that root; or Keccak-256 has a collision.
-/

namespace Dreggference.Evm.BlockTrie

variable {X : Jaune.Address → Prop}
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.StateHolds Dreggference.Evm.TrieCircuit Dreggference.Evm.TrieKey
open Dreggference.Evm.TrieAcct Dreggference.Evm.BlockLog
set_option autoImplicit false

/-! ## Writes of optional values -/

/-- Write `some v` at `k`, or remove `k` on `none`. -/
def setKey (t : Node) (k : List Nat) : Option Raw → Option Node
  | some v => t.put k v
  | none => t.del k

/-- Writes in order. -/
def setAll : Node → List (List Nat × Option Raw) → Option Node
  | t, [] => some t
  | t, (k, o) :: ws => (setKey t k o).bind (setAll · ws)

/-- The last write at `k`. -/
def lastW : List (List Nat × Option Raw) → List Nat → Option (Option Raw)
  | [], _ => none
  | w :: ws, k => (lastW ws k).or (if k = w.1 then some w.2 else none)

/-- What `k` reads after writes, over the reads `g` before them. -/
def readW (ws : List (List Nat × Option Raw)) (g : List Nat → Option (Option Raw)) (k : List Nat) :
    Option (Option Raw) :=
  match lastW ws k with
  | some o => some o
  | none => g k

theorem readW_cons (w : List Nat × Option Raw) (ws : List (List Nat × Option Raw))
    (g : List Nat → Option (Option Raw)) (k : List Nat) :
    readW (w :: ws) g k = readW ws (fun k' => if k' = w.1 then some w.2 else g k') k := by
  simp only [readW, lastW]
  cases lastW ws k <;> by_cases h : k = w.1 <;> simp [h]

theorem readW_congr (ws : List (List Nat × Option Raw)) {f g : List Nat → Option (Option Raw)} {k : List Nat}
    (h : f k = g k) : readW ws f k = readW ws g k := by
  unfold readW; cases lastW ws k <;> simp [h]

theorem lastW_none {ws : List (List Nat × Option Raw)} {k : List Nat} (h : ∀ w ∈ ws, w.1 ≠ k) :
    lastW ws k = none := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [lastW, ih fun w' hw' => h w' (List.mem_cons_of_mem _ hw'), Option.none_or]
    have hk : ¬ k = w.1 := fun e => h w (List.mem_cons_self ..) e.symm
    simp [hk]

theorem setKey_get {n : Nat} {t : Node} (ht : Shaped n t) (k : List Nat) (o : Option Raw)
    (hk : k.length = n) (hkn : Nibs k) :
    ∃ t', setKey t k o = some t' ∧ Shaped n t' ∧
      ∀ k', k'.length = n → t'.get k' = if k' = k then some o else t.get k' := by
  cases o with
  | some v => exact put_get ht k v hk hkn
  | none => exact del_get ht k hk hkn

theorem refines_setKey {P T : Node} (h : Refines P T) (k : List Nat) (o : Option Raw) {P' : Node}
    (hs : setKey P k o = some P') : ∃ T', setKey T k o = some T' ∧ Refines P' T' := by
  cases o with
  | some v => exact refines_put h k v P' hs
  | none => exact refines_del h k P' hs

theorem setKey_canonRoot {n : Nat} {T T' : Node} (hT : CanonRoot n T) {k : List Nat} (hk : k.length = n)
    (hkn : Nibs k) {o : Option Raw} (hs : setKey T k o = some T') : CanonRoot n T' := by
  cases o with
  | some v =>
    rcases hT with rfl | hc
    · simp [setKey, Node.put] at hs; subst hs; exact .inr (.leaf hk hkn)
    · exact .inr (put_canon hc k v T' hk hkn hs)
  | none =>
    rcases hT with rfl | hc
    · simp [setKey, Node.del] at hs; exact .inl hs.symm
    · rcases del_canon hc k T' hs with ⟨rfl, _⟩ | h
      · exact .inl rfl
      · exact .inr h

theorem setKey_not_stub {t t' : Node} {k : List Nat} {o : Option Raw} (h : setKey t k o = some t') :
    t'.isStub = false := by
  cases o with
  | none =>
    simp only [setKey] at h
    cases t with
    | stub => simp [Node.del] at h
    | empty => simp [Node.del] at h; subst h; rfl
    | leaf => simp [Node.del] at h; subst h; split <;> rfl
    | ext p c =>
      simp only [Node.del] at h
      split at h
      · obtain ⟨c', _, hj⟩ := Option.bind_eq_some_iff.mp h
        cases c' <;> simp [join] at hj <;> subst hj <;> rfl
      · cases h; rfl
    | branch cs =>
      cases k with
      | nil => simp [Node.del] at h; subst h; rfl
      | cons j r =>
        simp only [Node.del] at h
        obtain ⟨cs', _, hs⟩ := Option.bind_eq_some_iff.mp h
        unfold StateTrie.settle at hs
        split at hs
        · rename_i i _
          generalize cs'.getD i .empty = c at hs
          cases c <;> simp [lift] at hs <;> subst hs <;> rfl
        · cases hs; rfl
  | some v =>
    simp only [setKey] at h
    cases t with
    | stub => simp [Node.put] at h
    | empty => simp [Node.put] at h; subst h; rfl
    | leaf p w =>
      simp only [Node.put] at h
      split at h
      · cases h; rfl
      · split at h
        · cases h; unfold wrap; split <;> rfl
        · cases h
    | ext p c =>
      simp only [Node.put] at h
      split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
      · cases h; unfold wrap; split <;> rfl
      · cases h
    | branch cs =>
      cases k with
      | nil => simp [Node.put] at h
      | cons j r =>
        simp only [Node.put] at h
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem setAll_shaped {n : Nat} : ∀ (ws : List (List Nat × Option Raw)) {T : Node}, Shaped n T →
    (∀ w ∈ ws, w.1.length = n ∧ Nibs w.1) →
    ∃ T', setAll T ws = some T' ∧ Shaped n T' ∧ ∀ k', k'.length = n → T'.get k' = readW ws T.get k'
  | [], T, hT, _ => ⟨T, rfl, hT, fun _ _ => rfl⟩
  | (k, o) :: ws, T, hT, hws => by
    obtain ⟨hk, hkn⟩ := hws (k, o) (List.mem_cons_self ..)
    obtain ⟨U, hU, hUs, hUg⟩ := setKey_get hT k o hk hkn
    obtain ⟨T', hT', hT's, hT'g⟩ := setAll_shaped ws hUs (fun w hw => hws w (List.mem_cons_of_mem _ hw))
    refine ⟨T', by simp [setAll, hU, hT'], hT's, fun k' hk' => ?_⟩
    rw [hT'g k' hk', readW_cons]
    exact readW_congr ws (hUg k' hk')

theorem refines_setAll : ∀ (ws : List (List Nat × Option Raw)) {P T P' : Node}, Refines P T →
    setAll P ws = some P' → ∃ T', setAll T ws = some T' ∧ Refines P' T'
  | [], _, _, _, h, hs => by cases hs; exact ⟨_, rfl, h⟩
  | (k, o) :: ws, P, T, P', h, hs => by
    obtain ⟨Q, hQ, hQs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨U, hU, hr⟩ := refines_setKey h k o hQ
    obtain ⟨T', hT', hr'⟩ := refines_setAll ws hr hQs
    exact ⟨T', by simp [setAll, hU, hT'], hr'⟩

theorem setAll_canonRoot {n : Nat} : ∀ (ws : List (List Nat × Option Raw)) {T T' : Node}, CanonRoot n T →
    (∀ w ∈ ws, w.1.length = n ∧ Nibs w.1) → setAll T ws = some T' → CanonRoot n T'
  | [], _, _, h, _, hs => by cases hs; exact h
  | (k, o) :: ws, T, T', h, hws, hs => by
    obtain ⟨U, hU, hUs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨hk, hkn⟩ := hws (k, o) (List.mem_cons_self ..)
    exact setAll_canonRoot ws (setKey_canonRoot h hk hkn hU)
      (fun w hw => hws w (List.mem_cons_of_mem _ hw)) hUs

theorem setAll_not_stub : ∀ (ws : List (List Nat × Option Raw)) {t t' : Node}, t.isStub = false →
    setAll t ws = some t' → t'.isStub = false
  | [], _, _, h, hs => by cases hs; exact h
  | (k, o) :: ws, t, t', _, hs => by
    obtain ⟨u, hu, hus⟩ := Option.bind_eq_some_iff.mp hs
    exact setAll_not_stub ws (setKey_not_stub hu) hus

/-- A storage write is a write of the slot's cell. -/
theorem store_eq (t : Node) (k : List Nat) (v : Nat) : t.store k v = setKey t k (cell v) := by
  unfold Node.store cell; by_cases hv : v = 0 <;> simp [hv, setKey]

/-- An opened path and the whole trie: equal roots before, equal roots after writes that succeed
on the path. -/
theorem refines_root {P T : Node} (h : Refines P T) (hP : P.isStub = false) : rootOf P = rootOf T := by
  unfold rootOf; rw [(refines_enc h).2 hP]

#assert_std_axioms setAll_shaped refines_setAll setAll_canonRoot setAll_not_stub store_eq

/-! ## Keys -/

theorem slotKey_inj {x y : U256} (h : slotKey x.toNat = slotKey y.toNat) (hc : ¬ Collision) : x = y := by
  rw [slotKey_eq, slotKey_eq] at h
  have hk := keyNibs_inj h
  by_cases hb : x.toBytes = y.toBytes
  · apply U256.toNat_inj; rw [← big_toBytes, ← big_toBytes, hb]
  · exact absurd ⟨_, _, hb, hk⟩ hc

theorem slotKey_shape (x : Nat) : (slotKey x).length = 64 ∧ Nibs (slotKey x) := by
  rw [slotKey, TrieKey.nibbles_toNat]
  exact ⟨by rw [TrieKey.keyNibs_length, kec_length], TrieKey.keyNibs_nibs _⟩

theorem addrKey_shape (a : Address) : (addrKey a).length = 64 ∧ Nibs (addrKey a) :=
  ⟨by rw [addrKey, keyNibs_length, kec_length], keyNibs_nibs _⟩

theorem addrKey_inj {a b : Address} (h : addrKey a = addrKey b) (hc : ¬ Collision) : a = b := by
  have hk := keyNibs_inj h
  by_cases hab : a.toBytes = b.toBytes
  · apply Address.toU256_inj
    have hb : a.toU256.toBytes = b.toU256.toBytes := by rw [addr_toU256_toBytes, addr_toU256_toBytes, hab]
    rw [← toU256_toNat a.toU256, ← toU256_toNat b.toU256, ← big_toBytes, ← big_toBytes, hb]
  · exact absurd ⟨_, _, hab, hk⟩ hc

theorem cell_inj {x y : Nat} (h : cell x = cell y) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) : x = y := by
  unfold cell at h
  split at h <;> split at h
  · omega
  · simp at h
  · simp at h
  · exact StateHolds.beBytes_inj (rlpBytes_inj
      (by have := beBytes_length_le 32 x (by simpa using hx); omega)
      (by have := beBytes_length_le 32 y (by simpa using hy); omega) (Option.some.inj h))

/-- A storage trie holds short values. -/
theorem storageTrie_vals {S : Node} {st : Storage} (h : StorageTrie S st) : Vals S := by
  intro k v hk
  have hl := shaped_get_length (canonRoot_shaped h.1) k v hk
  by_cases hx : ∃ x : U256, slotKey x.toNat = k
  · obtain ⟨x, rfl⟩ := hx
    rw [h.2.1 x] at hk
    unfold cell at hk
    split at hk
    · cases hk
    · cases hk
      have h1 := beBytes_length_le 32 _ (by simpa using U256.toNat_lt (st.get x))
      have h2 := rlpBytes_length_le (beBytes ((st.get x).toNat)) (by omega)
      omega
  · rw [h.2.2 k hl fun x hx' => hx ⟨x, hx'⟩] at hk; cases hk

/-- A trie in Ethereum's shape with the empty trie's root is the empty trie, or Keccak-256 has a
collision. -/
theorem eq_empty_of_root {S : Node} (h : CanonRoot 64 S) (hv : Vals S) (hr : rootOf S = rootOf .empty)
    (hc : ¬ Collision) : S = .empty := by
  rcases h with rfl | hS
  · rfl
  · exfalso
    have hw := canon_wf hS (by decide) hv
    have hi : S.inner = true := by cases hS <;> rfl
    exact hc ⟨S.enc, Node.empty.enc, wf_inner_enc_ne hw hi, hr⟩

#assert_std_axioms slotKey_inj addrKey_inj cell_inj storageTrie_vals eq_empty_of_root

/-! ## The log as the openings give it -/

/-- One account the block touches. -/
structure AcctLog where
  addr : Address
  /-- Its leaf before the block: nonce, balance, storage root, code hash; `none` when the trie
  has no leaf at its key. -/
  pre : Option (Nat × Nat × Raw × Raw)
  /-- Its touched slots: the slot, its word before the block, its word after. -/
  slots : List (U256 × Nat × Nat)
  /-- Its nonce, balance and code hash after the block. -/
  post : AcctW
  /-- Its storage trie as opened (the touched slots' paths, stubs elsewhere) and after the slot
  writes; `none` when it is not opened, which needs no touched slot. -/
  sto : Option (Node × Node)

def AcctLog.preW (A : AcctLog) : AcctW :=
  match A.pre with
  | some (n, b, _, c) => ⟨n, b, c⟩
  | none => emptyW

def AcctLog.preRoot (A : AcctLog) : Raw :=
  match A.pre with
  | some (_, _, s, _) => s
  | none => rootOf .empty

def AcctLog.preLeaf (A : AcctLog) : Option Raw := A.pre.map fun (n, b, s, c) => acctVal n b s c

/-- The slot writes of the account's storage trie, in order. -/
def AcctLog.slotWrites (A : AcctLog) : List (List Nat × Option Raw) :=
  A.slots.map fun e => (slotKey e.1.toNat, cell e.2.2)

def AcctLog.before (A : AcctLog) : List (Key × Val) :=
  (.acct A.addr, .acct A.preW) :: A.slots.map fun e => (.slot A.addr e.1, .word e.2.1)

def AcctLog.after (A : AcctLog) : List (Key × Val) :=
  (.acct A.addr, .acct A.post) :: A.slots.map fun e => (.slot A.addr e.1, .word e.2.2)

def before (L : List AcctLog) : List (Key × Val) := L.flatMap AcctLog.before
def after (L : List AcctLog) : List (Key × Val) := L.flatMap AcctLog.after

/-- An account's leaf after the block with storage root `s'`; none when it is left empty. -/
def leafAfter (w : AcctW) (s' : Raw) : Option Raw :=
  if w = emptyW then none else some (acctVal w.nonce w.balance s' w.code)

/-- The storage root after the block: the opened storage trie's after the slot writes, or the
one before when it is not opened. -/
def AcctLog.rootAfter (A : AcctLog) : Raw :=
  match A.sto with
  | some (_, S') => rootOf S'
  | none => A.preRoot

/-- The state trie's writes: one per touched account. -/
def writesOf (L : List AcctLog) : List (List Nat × Option Raw) :=
  L.map fun A => (addrKey A.addr, leafAfter A.post A.rootAfter)

/-- An opened storage trie with the account's storage root before, reading every touched
slot's word; with none opened, no slot is touched. -/
def StorOpened (A : AcctLog) : Prop :=
  match A.sto with
  | some (S, _) => Wf true S ∧ S.isStub = false ∧ rootOf S = A.preRoot ∧
      ∀ e ∈ A.slots, S.get (slotKey e.1.toNat) = some (cell e.2.1)
  | none => A.slots = []

/-- The storage trie after is the slot writes on the opened one. -/
def StorClosed (A : AcctLog) : Prop :=
  match A.sto with
  | some (S, S') => setAll S A.slotWrites = some S'
  | none => True

/-- **The openings before the block.** `P` is the opened state trie with root `r0` (stubs
holding 32-byte digests off the touched paths); it reads every touched account's leaf (or its
absence); every leaf's fields are short; every opened storage trie has the account's storage
root and reads every touched slot's word before; the touched accounts are distinct. -/
structure Opened (r0 : Raw) (P : Node) (L : List AcctLog) : Prop where
  wf : Wf true P
  open_ : P.isStub = false
  root : rootOf P = r0
  leaf : ∀ A ∈ L, P.get (addrKey A.addr) = some A.preLeaf
  small : ∀ A ∈ L, ∀ n b s c, A.pre = some (n, b, s, c) →
    n < 2 ^ 256 ∧ b < 2 ^ 256 ∧ s.length = 32 ∧ c.length = 32
  stor : ∀ A ∈ L, StorOpened A
  words : ∀ A ∈ L, ∀ e ∈ A.slots, e.2.1 < 2 ^ 256
  addrs : (L.map (·.addr)).Nodup
  slots : ∀ A ∈ L, (A.slots.map (·.1)).Nodup

/-- **The writes after the block.** Each opened storage trie after is its slot writes on the
opened one; an account left empty has the empty storage root after; `P'` is `P` with every
touched account's leaf after written. -/
structure Closed (P P' : Node) (L : List AcctLog) : Prop where
  stor : ∀ A ∈ L, StorClosed A
  empty : ∀ A ∈ L, A.post = emptyW → A.rootAfter = rootOf .empty
  root : setAll P (writesOf L) = some P'

/-! ## Reading the log -/

theorem before_addr {A : AcctLog} {k : Key} (h : k ∈ A.before.map (·.1)) : k.addr = A.addr := by
  simp only [AcctLog.before, List.map_cons, List.map_map, List.mem_cons, List.mem_map] at h
  rcases h with rfl | ⟨e, _, rfl⟩ <;> rfl

/-- **Distinct accounts with distinct slots each name distinct keys.** -/
theorem before_keys_nodup : ∀ {L : List AcctLog}, (L.map (·.addr)).Nodup →
    (∀ A ∈ L, (A.slots.map (·.1)).Nodup) → ((before L).map (·.1)).Nodup
  | [], _, _ => List.nodup_nil
  | A :: L, ha, hs => by
    have hsplit : before (A :: L) = A.before ++ before L := List.flatMap_cons
    rw [List.map_cons, List.nodup_cons] at ha
    rw [hsplit, List.map_append, List.nodup_append]
    refine ⟨?_, before_keys_nodup ha.2 (fun B hB => hs B (List.mem_cons_of_mem _ hB)), ?_⟩
    · simp only [AcctLog.before, List.map_cons, List.map_map, List.nodup_cons, List.mem_map]
      refine ⟨fun ⟨_, _, h⟩ => Key.noConfusion h, ?_⟩
      have h1 : ((A.slots.map (·.1)).map (Key.slot A.addr)).Nodup :=
        List.Pairwise.map _ (fun x y (h : x ≠ y) e => h (by cases e; rfl)) (hs A (List.mem_cons_self ..))
      simpa only [List.map_map, Function.comp_def] using h1
    · intro k hk k' hk' e
      subst e
      obtain ⟨B, hB, hkB⟩ : ∃ B ∈ L, k ∈ B.before.map (·.1) := by
        simp only [before, List.map_flatMap, List.mem_flatMap] at hk'
        exact hk'
      exact ha.1 (List.mem_map.2 ⟨B, hB, by rw [← before_addr hkB, before_addr hk]⟩)

theorem look_other {A : AcctLog} {k : Key} (h : k.addr ≠ A.addr) : look A.after k = none := by
  refine look_none_of fun e he => ?_
  simp only [AcctLog.after, List.mem_cons, List.mem_map] at he
  rcases he with rfl | ⟨x, _, rfl⟩ <;> exact fun e => h (by rw [← e]; rfl)

theorem look_after_out : ∀ {L : List AcctLog} {k : Key}, (∀ A ∈ L, A.addr ≠ k.addr) → look (after L) k = none
  | [], _, _ => rfl
  | B :: L, k, h => by
    have hsplit : after (B :: L) = B.after ++ after L := List.flatMap_cons
    rw [hsplit, look_append, look_after_out (fun A hA => h A (List.mem_cons_of_mem _ hA)),
      look_other (fun e => h B (List.mem_cons_self ..) e.symm)]
    rfl

/-- With distinct accounts, a key of a touched account reads its own account's entries. -/
theorem look_after_mem : ∀ {L : List AcctLog} {A : AcctLog}, (L.map (·.addr)).Nodup → A ∈ L →
    ∀ k : Key, k.addr = A.addr → look (after L) k = look A.after k
  | [], _, _, hA, _, _ => absurd hA (by simp)
  | B :: L, A, hd, hA, k, hk => by
    simp only [List.map_cons, List.nodup_cons] at hd
    have hsplit : after (B :: L) = B.after ++ after L := List.flatMap_cons
    rw [hsplit, look_append]
    rcases List.mem_cons.mp hA with hAB | hA'
    · subst hAB
      have hout : ∀ C ∈ L, C.addr ≠ k.addr := fun C hC e => hd.1 (by
        rw [hk] at e; rw [← e]; exact List.mem_map_of_mem hC)
      rw [look_after_out hout, Option.none_or]
    · have hBA : B.addr ≠ k.addr := fun e => hd.1 (by rw [hk] at e; rw [e]; exact List.mem_map_of_mem hA')
      rw [look_after_mem hd.2 hA' k hk, look_other (A := B) (Ne.symm hBA), Option.or_none]

theorem look_after_acct (A : AcctLog) : look A.after (.acct A.addr) = some (.acct A.post) := by
  have h : look (A.slots.map fun e => (Key.slot A.addr e.1, Val.word e.2.2)) (.acct A.addr) = none :=
    look_none_of fun e he => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp he; simp
  simp [AcctLog.after, look, h]

theorem look_after_slot (A : AcctLog) (x : U256) :
    look A.after (.slot A.addr x) = look (A.slots.map fun e => (Key.slot A.addr e.1, Val.word e.2.2)) (.slot A.addr x) := by
  simp only [AcctLog.after, look]; simp

/-- The storage trie's last write at a slot's key is the cell of the log's last entry. -/
theorem lastW_slot (hc : ¬ Collision) (a : Address) (x : U256) :
    ∀ sl : List (U256 × Nat × Nat),
      lastW (sl.map fun e => (slotKey e.1.toNat, cell e.2.2)) (slotKey x.toNat) =
        (look (sl.map fun e => (Key.slot a e.1, Val.word e.2.2)) (.slot a x)).map fun
          | .word v => cell v
          | .acct _ => none
  | [] => rfl
  | e :: sl => by
    simp only [List.map_cons, lastW, look, lastW_slot hc a x sl, Option.map_or]
    congr 1
    by_cases h : x = e.1
    · subst h; simp
    · have h' : slotKey x.toNat ≠ slotKey e.1.toNat := fun e' => h (slotKey_inj e' hc)
      have h2 : ¬ e.1 = x := fun e' => h e'.symm
      simp [h', h2]

/-- No slot write is at a key no slot hashes to. -/
theorem lastW_slot_none (sl : List (U256 × Nat × Nat)) {k : List Nat} (hk : ∀ x : U256, slotKey x.toNat ≠ k) :
    lastW (sl.map fun e => (slotKey e.1.toNat, cell e.2.2)) k = none :=
  lastW_none fun w hw => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
    exact hk e.1

theorem lastW_writes : ∀ {L : List AcctLog} {A : AcctLog}, (L.map (·.addr)).Nodup → A ∈ L → ¬ Collision →
    lastW (writesOf L) (addrKey A.addr) = some (leafAfter A.post A.rootAfter)
  | [], _, _, hA, _ => absurd hA (by simp)
  | B :: L, A, hd, hA, hc => by
    simp only [List.map_cons, List.nodup_cons] at hd
    simp only [writesOf, List.map_cons, lastW]
    rcases List.mem_cons.mp hA with rfl | hA'
    · rw [lastW_none]
      · simp
      · intro w hw
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hw
        exact fun e => hd.1 (addrKey_inj e hc ▸ List.mem_map_of_mem hC)
    · rw [show (L.map fun A => (addrKey A.addr, leafAfter A.post A.rootAfter)) = writesOf L from rfl,
        lastW_writes hd.2 hA' hc]
      rfl

theorem lastW_writes_out {L : List AcctLog} {k : List Nat} (h : ∀ A ∈ L, addrKey A.addr ≠ k) :
    lastW (writesOf L) k = none :=
  lastW_none fun w hw => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hw
    exact h A hA

/-! ## The accounts before -/

/-- What the openings say of a touched account of every parent state held by a trie with the
opened root: its words before are the log's, its storage has the log's storage root before, and
an opened storage trie refines a trie holding its storage. -/
theorem acct_before {r0 : Raw} {P : Node} {L : List AcctLog} (ho : Opened r0 P L) {T0 : Node} {st : State}
    (hT0 : Holds T0 st) (href : Refines P T0) (hc : ¬ Collision) {A : AcctLog} (hA : A ∈ L) :
    acctW (st.get A.addr) = A.preW ∧ StorageRootOf (st.get A.addr).storage A.preRoot ∧
      ∀ S S', A.sto = some (S, S') → ∃ T, StorageTrie T (st.get A.addr).storage ∧ Refines S T := by
  have hg : T0.get (addrKey A.addr) = some A.preLeaf := refines_get href _ _ (ho.leaf A hA)
  have hroot : acctW (st.get A.addr) = A.preW ∧ StorageRootOf (st.get A.addr).storage A.preRoot := by
    cases hpre : A.pre with
    | none =>
      have hl : A.preLeaf = none := by simp [AcctLog.preLeaf, hpre]
      have he : (st.get A.addr).isEmpty := Decidable.byContradiction fun hne => by
        obtain ⟨v, hv, _⟩ := hT0.2.2.1 _ hne
        rw [hg, hl] at hv; cases hv
      refine ⟨by rw [(acctW_empty_iff hc).mp he]; simp [AcctLog.preW, hpre], ⟨_, (hT0.2.1 _ he).2, ?_⟩⟩
      simp [AcctLog.preRoot, hpre]
    | some f =>
      obtain ⟨n, b, s, c⟩ := f
      have hl : A.preLeaf = some (acctVal n b s c) := by simp [AcctLog.preLeaf, hpre]
      obtain ⟨hn, hb, hs, hcl⟩ := ho.small A hA n b s c hpre
      have hne : ¬ (st.get A.addr).isEmpty := fun he => by
        rw [(hT0.2.1 _ he).1, hl] at hg; cases hg
      obtain ⟨v, hv, hav⟩ := hT0.2.2.1 _ hne
      rw [hg, hl] at hv; cases hv
      obtain ⟨e1, e2, hS, e4⟩ := acctHeld_fields hn hb hs hcl hav
      exact ⟨by simp [acctW, AcctLog.preW, hpre, e1, e2, e4], by simpa [AcctLog.preRoot, hpre] using hS⟩
  refine ⟨hroot.1, hroot.2, fun S S' hsto => ?_⟩
  have hso := ho.stor A hA
  simp only [StorOpened, hsto] at hso
  obtain ⟨hw, hsn, hsr, _⟩ := hso
  obtain ⟨T, hT, hrT⟩ := hroot.2
  rcases refines_of_root hw (canonRoot_wf hT.1 (by decide) (storageTrie_vals hT)) hsn (hsr.trans hrT.symm) with
    h | h
  · exact ⟨T, hT, h⟩
  · exact absurd h hc

/-- Every parent state held by a trie with the opened root agrees with the log's `before`
entries. -/
theorem before_agrees {r0 : Raw} {P : Node} {L : List AcctLog} (ho : Opened r0 P L) {T0 : Node} {st : State}
    (hT0 : Holds T0 st) (href : Refines P T0) (hc : ¬ Collision) :
    ∀ k v, look (before L) k = some v → view st k = v := by
  intro k v hk
  obtain ⟨A, hA, he⟩ := List.mem_flatMap.mp (look_mem hk)
  obtain ⟨hw, _, hsto⟩ := acct_before ho hT0 href hc hA
  simp only [AcctLog.before, List.mem_cons, List.mem_map] at he
  rcases he with he | ⟨e, he, he'⟩
  · cases he; simp [view, hw]
  · cases he'
    simp only [view, Val.word.injEq]
    have hso := ho.stor A hA
    cases hs : A.sto with
    | none => simp only [StorOpened, hs] at hso; rw [hso] at he; cases he
    | some SS =>
      obtain ⟨S, S'⟩ := SS
      simp only [StorOpened, hs] at hso
      obtain ⟨T, hT, hr⟩ := hsto S S' hs
      have h1 := hT.2.1 e.1
      rw [refines_get hr _ _ (hso.2.2.2 e he)] at h1
      exact (cell_inj (Option.some.inj h1) (ho.words A hA e he) (U256.toNat_lt _)).symm

/-! ## The block -/

/-- The opened state trie refines every trie with its root holding a state, unless Keccak-256 has a
collision. -/
theorem opened_refines {L : List AcctLog} {r0 : Raw} {P : Node} (ho : Opened r0 P L) {T0 : Node} {st : State}
    (hT0 : Holds T0 st) (hr0 : rootOf T0 = r0) (hc : ¬ Collision) : Refines P T0 := by
  rcases refines_of_root ho.wf (canonRoot_wf hT0.1 (by decide) (holds_vals hT0)) ho.open_
    (ho.root.trans hr0.symm) with h | h
  · exact h
  · exact absurd h hc

/-- **The state after, from the openings.** Let `P` be the openings of the touched accounts and
slots under `r0` (`Opened`), `P'` the writes after (`Closed`), and `st` a state held by a trie with
root `r0`. A state `st'` whose view is that of `st` with the log's `after` entries is held by a trie
whose root is `rootOf P'`, and every trie holding it has that root; or Keccak-256 has a collision. -/
theorem state_after {L : List AcctLog} {r0 : Raw} {P P' : Node} (ho : Opened r0 P L) (hcl : Closed P P' L)
    {T0 : Node} {st st' : State} (hT0 : Holds T0 st) (hr0 : rootOf T0 = r0) (hc : ¬ Collision)
    (hv : view st' = upd (view st) (after L)) :
    ∃ T', Holds T' st' ∧ rootOf T' = rootOf P' ∧ ∀ U, Holds U st' → rootOf U = rootOf P' := by
  have href := opened_refines ho hT0 hr0 hc
  have hva : ∀ a, view st' (.acct a) = upd (view st) (after L) (.acct a) := fun a => congrFun hv _
  have hvs : ∀ a x, view st' (.slot a x) = upd (view st) (after L) (.slot a x) :=
    fun a x => congrFun hv _
  -- the state trie after
  have hwk : ∀ w ∈ writesOf L, w.1.length = 64 ∧ Nibs w.1 := fun w hw => by
    obtain ⟨A, _, rfl⟩ := List.mem_map.mp hw; exact addrKey_shape _
  obtain ⟨T', hT', hr'⟩ := refines_setAll _ href hcl.root
  have hroot : rootOf P' = rootOf T' := refines_root hr' (setAll_not_stub _ ho.open_ hcl.root)
  obtain ⟨T'', hT'', _, hget⟩ := setAll_shaped (writesOf L) (canonRoot_shaped hT0.1) hwk
  rw [hT'] at hT''; cases hT''
  have hcan : CanonRoot 64 T' := setAll_canonRoot _ hT0.1 hwk hT'
  -- the accounts outside the log
  have hout : ∀ a, (∀ A ∈ L, A.addr ≠ a) →
      acctW (st'.get a) = acctW (st.get a) ∧
      (∀ x, ((st'.get a).storage.get x).toNat = ((st.get a).storage.get x).toNat) ∧
      T'.get (addrKey a) = T0.get (addrKey a) := fun a ha => by
    refine ⟨?_, fun x => ?_, ?_⟩
    · have := hva a; simpa [upd, look_after_out (k := .acct a) ha, view] using this
    · have := hvs a x; simpa [upd, look_after_out (k := .slot a x) ha, view] using this
    · rw [hget _ (addrKey_shape a).1, readW, lastW_writes_out fun A hA e => ha A hA (addrKey_inj e hc)]
  -- the accounts in the log
  have hin : ∀ A ∈ L, acctW (st'.get A.addr) = A.post ∧
      ∃ S', StorageTrie S' (st'.get A.addr).storage ∧ rootOf S' = A.rootAfter ∧
      T'.get (addrKey A.addr) = some (leafAfter A.post A.rootAfter) := fun A hA => by
    have hacct := hva A.addr
    rw [upd, look_after_mem ho.addrs hA (.acct A.addr) rfl, look_after_acct] at hacct
    simp only [view, Option.getD_some, Val.acct.injEq] at hacct
    refine ⟨hacct, ?_⟩
    have hT'g : T'.get (addrKey A.addr) = some (leafAfter A.post A.rootAfter) := by
      rw [hget _ (addrKey_shape _).1, readW, lastW_writes ho.addrs hA hc]
    obtain ⟨_, ⟨T, hT, hrT⟩, hsto⟩ := acct_before ho hT0 href hc hA
    have hso := ho.stor A hA
    have hscl := hcl.stor A hA
    cases hs : A.sto with
    | none =>
      simp only [StorOpened, hs] at hso
      refine ⟨T, storageTrie_congr (fun x => ?_) hT, by simp [AcctLog.rootAfter, hs, hrT], hT'g⟩
      have hslot := hvs A.addr x
      rw [upd, look_after_mem ho.addrs hA (.slot A.addr x) rfl, look_after_slot, hso] at hslot
      simp only [List.map_nil, look, Option.getD_none, view, Val.word.injEq] at hslot
      exact hslot.symm
    | some SS =>
      obtain ⟨S0, S1⟩ := SS
      simp only [StorClosed, hs] at hscl
      simp only [StorOpened, hs] at hso
      obtain ⟨S, hS, hrS⟩ := hsto S0 S1 hs
      have hsk : ∀ w ∈ A.slotWrites, w.1.length = 64 ∧ Nibs w.1 := fun w hw => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw; exact slotKey_shape _
      obtain ⟨S', hS', hrS'⟩ := refines_setAll _ hrS hscl
      obtain ⟨S'', hS'', _, hSg⟩ := setAll_shaped A.slotWrites (canonRoot_shaped hS.1) hsk
      rw [hS'] at hS''; cases hS''
      refine ⟨S', ⟨setAll_canonRoot _ hS.1 hsk hS', fun x => ?_, fun k hk hnk => ?_⟩,
        ?_, hT'g⟩
      · have hslot := hvs A.addr x
        rw [upd, look_after_mem ho.addrs hA (.slot A.addr x) rfl, look_after_slot] at hslot
        rw [hSg _ (slotKey_shape _).1, readW]
        have hl := lastW_slot hc A.addr x A.slots
        simp only [AcctLog.slotWrites] at hl ⊢
        rw [hl]
        cases hlk : look (A.slots.map fun e => (Key.slot A.addr e.1, Val.word e.2.2)) (.slot A.addr x) with
        | none =>
          rw [hlk] at hslot
          simp only [Option.map_none, Option.getD_none, view, Val.word.injEq] at hslot ⊢
          rw [hS.2.1 x, hslot]
        | some w =>
          rw [hlk] at hslot
          have hmem := look_mem hlk
          obtain ⟨e, _, he⟩ := List.mem_map.mp hmem
          cases he
          simp only [Option.getD_some, view, Val.word.injEq] at hslot
          simp [hslot]
      · rw [hSg k hk, readW, show A.slotWrites = A.slots.map (fun e => (slotKey e.1.toNat, cell e.2.2)) from rfl,
          lastW_slot_none _ hnk]
        exact hS.2.2 k hk hnk
      · rw [← refines_root hrS' (setAll_not_stub _ hso.2.1 hscl)]
        simp [AcctLog.rootAfter, hs]
  have hH : Holds T' st' := by
    refine ⟨hcan, fun a he => ?_, fun a hne => ?_, fun k hk hnk => ?_⟩
    · by_cases hA : ∃ A ∈ L, A.addr = a
      · obtain ⟨A, hA, rfl⟩ := hA
        obtain ⟨hw, S', hS', hrS', hg⟩ := hin A hA
        have hpe : A.post = emptyW := hw ▸ (acctW_empty_iff hc).mp he
        refine ⟨by simp [hg, leafAfter, hpe], ?_⟩
        have hS'e : S' = .empty :=
          eq_empty_of_root hS'.1 (storageTrie_vals hS') (hrS'.trans (hcl.empty A hA hpe)) hc
        exact hS'e ▸ hS'
      · have ha : ∀ A ∈ L, A.addr ≠ a := fun A hA' e => hA ⟨A, hA', e⟩
        obtain ⟨hw, hs, hg⟩ := hout a ha
        have he0 := (isEmpty_congr hw hc).mp he
        exact ⟨by rw [hg]; exact (hT0.2.1 a he0).1, storageTrie_congr (fun x => (hs x).symm) (hT0.2.1 a he0).2⟩
    · by_cases hA : ∃ A ∈ L, A.addr = a
      · obtain ⟨A, hA, rfl⟩ := hA
        obtain ⟨hw, S', hS', hrS', hg⟩ := hin A hA
        have hpe : A.post ≠ emptyW := fun h => hne ((acctW_empty_iff hc).mpr (hw.trans h))
        refine ⟨acctVal A.post.nonce A.post.balance A.rootAfter A.post.code, by simp [hg, leafAfter, hpe],
          A.rootAfter, ⟨S', hS', hrS'⟩, ?_⟩
        rw [← hw]; rfl
      · have ha : ∀ A ∈ L, A.addr ≠ a := fun A hA' e => hA ⟨A, hA', e⟩
        obtain ⟨hw, hs, hg⟩ := hout a ha
        have hne0 : ¬ (st.get a).isEmpty := fun h => hne ((isEmpty_congr hw hc).mpr h)
        obtain ⟨v, hv, hav⟩ := hT0.2.2.1 a hne0
        exact ⟨v, by rw [hg, hv], acctHeld_congr hw.symm (fun x => (hs x).symm) hav⟩
    · rw [hget k hk, readW, lastW_writes_out fun A _ e => hnk A.addr e]
      exact hT0.2.2.2 k hk hnk
  exact ⟨T', hH, hroot.symm, fun U hU => by rw [holds_unique hU hH, ← hroot]⟩

#assert_std_axioms state_after

/-- **A block between two state roots, every touched key opened once.** Let a block's
transactions decode to `txs`, and let `ss` be statements for every operation of its body that fit
the log from its `before` entries (`hfit`, `hP0`), whose `after` entries are the log's last
entries (`hlast`). Let `P` be the openings of the touched accounts and slots under `r0`
(`Opened`), and `P'` the writes after (`Closed`). Then for every parent whose state is held by a
trie with root `r0`, either two distinct byte strings have one Keccak-256 digest, or
`Block.runBody` succeeds, a trie with root `rootOf P'` holds the state after it, and every trie
holding that state has root `rootOf P'`.

Who discharges the hypotheses: `hdec` is Jaune's decoding of the block; `ss`, `hfit`, `hP0` and
`hlast` are the block statement's operations and their consistency (`BlockLog`); `ho` and `hcl`
are what the block's state-access circuit checks (each node of `P` and of each storage trie
hashed once, before and after); `hT0` and `hr0` are the chain's state at the parent's root. -/
theorem block_root {fork : Fork} {parent : BlockChain} {blk : Block} {txs : List Jaune.Transaction}
    (hdec : blk.transactions.mapM (decodeTransaction (initBlockContext fork parent blk.header).rules) = .ok txs)
    (ss : Stmts X (initBlockContext fork parent blk.header)
      (Body.operations (initBlockContext fork parent blk.header) txs blk.ommers blk.withdrawals))
    (P0 : BlockOutput → Prop) (L : List AcctLog) (hfit : ss.Fits (before L) P0) (hP0 : P0 BlockOutput.init)
    (hlast : ∀ k, look (before L ++ ss.writes) k = look (after L) k)
    {r0 : Raw} {P P' : Node} (ho : Opened r0 P L) (hcl : Closed P P' L)
    (T0 : Node) (hT0 : Holds T0 parent.state) (hr0 : rootOf T0 = r0)
    (hR : StateInv.Rules (initBlockContext fork parent blk.header).rules)
    (hI : StateInv.StateOk X parent.state) :
    Collision ∨ ∃ q T', Block.runBody fork parent blk = .ok q ∧ Holds T' q.state ∧ rootOf T' = rootOf P' ∧
      ∀ U, Holds U q.state → rootOf U = rootOf P' := by
  by_cases hc : Collision
  · exact .inl hc
  right
  have hbef := before_agrees ho hT0 (opened_refines ho hT0 hr0 hc) hc
  obtain ⟨q, hq, hv⟩ := runBody_view hdec ss (before L) P0 hfit hP0 hbef hc hR hI
  rw [upd_after hbef hlast] at hv
  obtain ⟨T', hH, hroot, hU⟩ := state_after ho hcl hT0 hr0 hc hv
  exact ⟨q, T', hq, hH, hroot, hU⟩

#assert_std_axioms block_root

end Dreggference.Evm.BlockTrie
