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
with root `rootOf P'`, and by no trie with another root; or two of the byte strings the block's
statements hash have one Keccak-256 digest (`blockSeen`, `StateTrie.Clash`). `block_root`: for every parent state held by a trie with root `r0`, statements for every
operation of the block body that fit the log, with `after` the log's last entries: `Block.runBody`
succeeds and the state after it is held by a trie whose root is `rootOf P'`, and every trie
holding it has that root; or two of the byte strings the block's statements hash collide
(`blockSeen` of the parent's state and the state after the body, and `Stmts.seenAlong`).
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

theorem cell_inj {x y : Nat} (h : cell x = cell y) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) : x = y := by
  unfold cell at h
  split at h <;> split at h
  · omega
  · simp at h
  · simp at h
  · exact StateHolds.beBytes_inj (rlpBytes_inj
      (by have := beBytes_length_le 32 x (by simpa using hx); omega)
      (by have := beBytes_length_le 32 y (by simpa using hy); omega) (Option.some.inj h))

theorem canonRoot_isStub {n : Nat} {t : Node} (h : CanonRoot n t) : t.isStub = false := by
  rcases h with rfl | h
  · rfl
  · cases h <;> rfl

/-- A trie in Ethereum's shape whose encoding is that of `P`, where `P` has the empty trie's root, is
the empty trie, when `P`'s encoding and the empty trie's are among `Q` and `Q` holds no collision. -/
theorem empty_of_root_in {Q : List Raw} (nb : ¬ Clash Q) {P S : Node} (hS : CanonRoot 64 S) (hv : Vals S)
    (hPS : P.enc = S.enc) (hPQ : P.enc ∈ Q) (hE : Node.empty.enc ∈ Q) (hr : rootOf P = rootOf .empty) :
    S = .empty := by
  rcases hS with rfl | hc
  · rfl
  · exfalso
    have hw := canon_wf hc (by decide) hv
    have hi : S.inner = true := by cases hc <;> rfl
    exact wf_inner_enc_ne hw hi (hPS.symm.trans (kec_inj_in nb hPQ hE hr))

#assert_std_axioms cell_inj empty_of_root_in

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

/-- The storage trie's last write at a slot's key is the cell of the log's last entry, when the
slots' bytes are among `Q` and `Q` holds no collision. -/
theorem lastW_slot {Q : List Raw} (nb : ¬ Clash Q) (a : Address) (x : U256) (hx : x.toBytes ∈ Q) :
    ∀ sl : List (U256 × Nat × Nat), (∀ e ∈ sl, e.1.toBytes ∈ Q) →
      lastW (sl.map fun e => (slotKey e.1.toNat, cell e.2.2)) (slotKey x.toNat) =
        (look (sl.map fun e => (Key.slot a e.1, Val.word e.2.2)) (.slot a x)).map fun
          | .word v => cell v
          | .acct _ => none
  | [], _ => rfl
  | e :: sl, hs => by
    simp only [List.map_cons, lastW, look, lastW_slot nb a x hx sl fun e' he' => hs e' (List.mem_cons_of_mem _ he'),
      Option.map_or]
    congr 1
    by_cases h : x = e.1
    · subst h; simp
    · have h' : slotKey x.toNat ≠ slotKey e.1.toNat := fun e' =>
        h (slot_eq_of_key nb hx (hs e (List.mem_cons_self ..)) e')
      have h2 : ¬ e.1 = x := fun e' => h e'.symm
      simp [h', h2]

theorem lastW_some : ∀ {ws : List (List Nat × Option Raw)} {k : List Nat} {o : Option Raw}, lastW ws k = some o →
    ∃ w ∈ ws, w.1 = k
  | [], _, _, h => by cases h
  | w :: ws, k, o, h => by
    simp only [lastW] at h
    cases hl : lastW ws k with
    | some o' =>
      obtain ⟨w', hw', e⟩ := lastW_some hl
      exact ⟨w', List.mem_cons_of_mem _ hw', e⟩
    | none =>
      rw [hl, Option.none_or] at h
      split at h
      · next he => exact ⟨w, List.mem_cons_self .., he.symm⟩
      · cases h

theorem look_some_of_mem : ∀ {ws : List (Key × Val)} {e : Key × Val}, e ∈ ws → ∃ v, look ws e.1 = some v
  | w :: ws, e, h => by
    simp only [look]
    rcases List.mem_cons.mp h with rfl | h
    · cases look ws e.1 <;> simp
    · obtain ⟨v, hv⟩ := look_some_of_mem h
      rw [hv]; exact ⟨v, rfl⟩

/-- No slot write is at a key no slot hashes to. -/
theorem lastW_slot_none (sl : List (U256 × Nat × Nat)) {k : List Nat} (hk : ∀ x : U256, slotKey x.toNat ≠ k) :
    lastW (sl.map fun e => (slotKey e.1.toNat, cell e.2.2)) k = none :=
  lastW_none fun w hw => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw
    exact hk e.1

theorem lastW_writes {Q : List Raw} (nb : ¬ Clash Q) : ∀ {L : List AcctLog} {A : AcctLog}, (L.map (·.addr)).Nodup →
    A ∈ L → (∀ B ∈ L, B.addr.toBytes ∈ Q) → lastW (writesOf L) (addrKey A.addr) = some (leafAfter A.post A.rootAfter)
  | [], _, _, hA, _ => absurd hA (by simp)
  | B :: L, A, hd, hA, hq => by
    simp only [List.map_cons, List.nodup_cons] at hd
    simp only [writesOf, List.map_cons, lastW]
    rcases List.mem_cons.mp hA with rfl | hA'
    · rw [lastW_none]
      · simp
      · intro w hw
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hw
        exact fun e => hd.1 (addr_eq_of_key nb (hq C (List.mem_cons_of_mem _ hC)) (hq _ (List.mem_cons_self ..)) e ▸
          List.mem_map_of_mem hC)
    · rw [show (L.map fun A => (addrKey A.addr, leafAfter A.post A.rootAfter)) = writesOf L from rfl,
        lastW_writes nb hd.2 hA' fun C hC => hq C (List.mem_cons_of_mem _ hC)]
      rfl

theorem lastW_writes_out {L : List AcctLog} {k : List Nat} (h : ∀ A ∈ L, addrKey A.addr ≠ k) :
    lastW (writesOf L) k = none :=
  lastW_none fun w hw => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hw
    exact h A hA

/-! ## What the block's statements hash

A block statement reads keys of tries it does not see whole, through hashes. Each step that uses
a hash's injectivity uses it on byte strings the statement names: nodes of the opened tries and of
the tries holding the states, the touched addresses and slots, the slots and addresses of the
states, their codes. `Covers Q L P T0 st` says `Q` holds those of the state before, `CoversAfter`
those of the state after; `blockSeen` is the list of all of them. A theorem that concludes
`Clash (blockSeen L P T0 st st')` names two of these byte strings with one Keccak-256 digest. -/

/-- The nodes of an account's opened storage trie, before and after the slot writes. -/
def AcctLog.stoNodes (A : AcctLog) : List Raw :=
  match A.sto with
  | some (S, S') => S.nodes ++ S'.nodes
  | none => []

/-- What a touched account's statements hash: its address, its touched slots, its opened storage
trie before and after, the storage trie Ethereum builds of its storage before, and its slots before
and after. -/
def AcctLog.seen (A : AcctLog) (st st' : State) : List Raw :=
  [[A.addr.toBytes], A.slots.map (fun e => e.1.toBytes), A.stoNodes, (storTrie (st.get A.addr).storage).nodes,
    slotBytes (st.get A.addr).storage, slotBytes (st'.get A.addr).storage].flatten

/-- **The byte strings a block's statements hash**, from the openings `L`, `P` and the honest trie
`T0` with the states before and after: the empty trie's encoding, the opened state trie's nodes,
`T0`'s nodes, each touched account's (`AcctLog.seen`), and the addresses and codes of both states. -/
def blockSeen (L : List AcctLog) (P T0 : Node) (st st' : State) : List Raw :=
  [[Node.empty.enc], P.nodes, T0.nodes, L.flatMap (·.seen st st'), addrBytes st, addrBytes st', codeBytes st,
    codeBytes st'].flatten

/-- `Q` holds what the block's statements hash of the state before. -/
structure Covers (Q : List Raw) (L : List AcctLog) (P T0 : Node) (st : State) : Prop where
  empty : Node.empty.enc ∈ Q
  opened : ∀ x ∈ P.nodes, x ∈ Q
  honest : ∀ x ∈ T0.nodes, x ∈ Q
  addr : ∀ A ∈ L, A.addr.toBytes ∈ Q
  slot : ∀ A ∈ L, ∀ e ∈ A.slots, e.1.toBytes ∈ Q
  sto : ∀ A ∈ L, ∀ x ∈ A.stoNodes, x ∈ Q
  stor : ∀ A ∈ L, ∀ x ∈ (storTrie (st.get A.addr).storage).nodes, x ∈ Q
  slots : ∀ A ∈ L, ∀ x ∈ slotBytes (st.get A.addr).storage, x ∈ Q
  addrs : ∀ x ∈ addrBytes st, x ∈ Q
  codes : ∀ x ∈ codeBytes st, x ∈ Q

/-- `Q` holds what the block's statements hash of the state after. -/
structure CoversAfter (Q : List Raw) (L : List AcctLog) (st' : State) : Prop where
  slots : ∀ A ∈ L, ∀ x ∈ slotBytes (st'.get A.addr).storage, x ∈ Q
  addrs : ∀ x ∈ addrBytes st', x ∈ Q
  codes : ∀ x ∈ codeBytes st', x ∈ Q

theorem Covers.mono {Q Q' : List Raw} {L : List AcctLog} {P T0 : Node} {st : State} (h : Covers Q L P T0 st)
    (s : ∀ x ∈ Q, x ∈ Q') : Covers Q' L P T0 st :=
  ⟨s _ h.empty, fun x hx => s x (h.opened x hx), fun x hx => s x (h.honest x hx), fun A hA => s _ (h.addr A hA),
    fun A hA e he => s _ (h.slot A hA e he), fun A hA x hx => s x (h.sto A hA x hx),
    fun A hA x hx => s x (h.stor A hA x hx), fun A hA x hx => s x (h.slots A hA x hx),
    fun x hx => s x (h.addrs x hx), fun x hx => s x (h.codes x hx)⟩

theorem CoversAfter.mono {Q Q' : List Raw} {L : List AcctLog} {st' : State} (h : CoversAfter Q L st')
    (s : ∀ x ∈ Q, x ∈ Q') : CoversAfter Q' L st' :=
  ⟨fun A hA x hx => s x (h.slots A hA x hx), fun x hx => s x (h.addrs x hx), fun x hx => s x (h.codes x hx)⟩

theorem mem_flat {x : Raw} {l : List Raw} {ls : List (List Raw)} (hl : l ∈ ls) (hx : x ∈ l) : x ∈ ls.flatten :=
  List.mem_flatten.2 ⟨l, hl, hx⟩

theorem mem_seen {L : List AcctLog} {P T0 : Node} {st st' : State} {A : AcctLog} (hA : A ∈ L) {x : Raw} {l : List Raw}
    (hl : l ∈ [[A.addr.toBytes], A.slots.map (fun e => e.1.toBytes), A.stoNodes,
      (storTrie (st.get A.addr).storage).nodes, slotBytes (st.get A.addr).storage, slotBytes (st'.get A.addr).storage])
    (hx : x ∈ l) : x ∈ blockSeen L P T0 st st' :=
  mem_flat (l := L.flatMap (·.seen st st')) (by simp) (List.mem_flatMap.2 ⟨A, hA, mem_flat hl hx⟩)

theorem covers_blockSeen (L : List AcctLog) (P T0 : Node) (st st' : State) :
    Covers (blockSeen L P T0 st st') L P T0 st where
  empty := mem_flat (by simp) (List.mem_singleton_self _)
  opened _ h := mem_flat (by simp) h
  honest _ h := mem_flat (by simp) h
  addr _ hA := mem_seen hA (by simp) (List.mem_singleton_self _)
  slot _ hA e he := mem_seen hA (by simp) (List.mem_map_of_mem (f := fun e : U256 × Nat × Nat => e.1.toBytes) he)
  sto _ hA _ h := mem_seen hA (by simp) h
  stor _ hA _ h := mem_seen hA (by simp) h
  slots _ hA _ h := mem_seen hA (by simp) h
  addrs _ h := mem_flat (by simp) h
  codes _ h := mem_flat (by simp) h

theorem coversAfter_blockSeen (L : List AcctLog) (P T0 : Node) (st st' : State) :
    CoversAfter (blockSeen L P T0 st st') L st' where
  slots _ hA _ h := mem_seen hA (by simp) h
  addrs _ h := mem_flat (by simp) h
  codes _ h := mem_flat (by simp) h

/-! ## The accounts before -/

/-- What the openings say of a touched account of every parent state held by a trie the opened
state trie refines: its words before are the log's, the storage trie Ethereum builds of its storage
holds it and has the log's storage root before, and an opened storage trie refines that trie; when
`Q` holds what is hashed and no collision. -/
theorem acct_before {Q : List Raw} (nb : ¬ Clash Q) {r0 : Raw} {P : Node} {L : List AcctLog} (ho : Opened r0 P L)
    {T0 : Node} {st : State} (hT0 : Holds T0 st) (href : Refines P T0) (hq : Covers Q L P T0 st)
    {A : AcctLog} (hA : A ∈ L) :
    acctW (st.get A.addr) = A.preW ∧ StorageTrie (storTrie (st.get A.addr).storage) (st.get A.addr).storage ∧
      rootOf (storTrie (st.get A.addr).storage) = A.preRoot ∧
      ∀ S S', A.sto = some (S, S') → Refines S (storTrie (st.get A.addr).storage) := by
  have hstor : StorageTrie (storTrie (st.get A.addr).storage) (st.get A.addr).storage :=
    storageTrie_of _ fun c => nb (c.mono (hq.slots A hA))
  have hg : T0.get (addrKey A.addr) = some A.preLeaf := refines_get href _ _ (ho.leaf A hA)
  have h0 : ([] : Raw) ∈ Q := hq.codes _ (List.mem_cons_self ..)
  have hroot : acctW (st.get A.addr) = A.preW ∧ StorageRootOf (st.get A.addr).storage A.preRoot := by
    cases hpre : A.pre with
    | none =>
      have hl : A.preLeaf = none := by simp [AcctLog.preLeaf, hpre]
      have he : (st.get A.addr).isEmpty := Decidable.byContradiction fun hne => by
        obtain ⟨v, hv, _⟩ := hT0.2.2.1 _ hne
        rw [hg, hl] at hv; cases hv
      refine ⟨by rw [(acctW_empty_iff_in nb (hq.codes _ (mem_codeBytes st _)) h0).mp he]; simp [AcctLog.preW, hpre],
        ⟨_, hT0.2.1 _ he, ?_⟩⟩
      simp [AcctLog.preRoot, hpre]
    | some f =>
      obtain ⟨n, b, s, c⟩ := f
      have hl : A.preLeaf = some (acctVal n b s c) := by simp [AcctLog.preLeaf, hpre]
      obtain ⟨hn, hb, hs, hcl⟩ := ho.small A hA n b s c hpre
      have hne : ¬ (st.get A.addr).isEmpty := fun he => by
        rw [holds_empty_in nb hT0 he (hq.addr A hA) hq.addrs, hl] at hg; cases hg
      obtain ⟨v, hv, hav⟩ := hT0.2.2.1 _ hne
      rw [hg, hl] at hv; cases hv
      obtain ⟨e1, e2, hS, e4⟩ := acctHeld_fields hn hb hs hcl hav
      exact ⟨by simp [acctW, AcctLog.preW, hpre, e1, e2, e4], by simpa [AcctLog.preRoot, hpre] using hS⟩
  obtain ⟨T, hT, hrT⟩ := hroot.2
  have hTe : T = storTrie (st.get A.addr).storage := storageTrie_unique hT hstor
  subst hTe
  refine ⟨hroot.1, hstor, hrT, fun S S' hsto => ?_⟩
  have hso := ho.stor A hA
  simp only [StorOpened, hsto] at hso
  obtain ⟨hw, hsn, hsr, _⟩ := hso
  have hSq : ∀ x ∈ S.nodes, x ∈ Q := fun x hx => hq.sto A hA x (by simp [AcctLog.stoNodes, hsto, hx])
  exact refines_in nb hw (canonRoot_wf hstor.1 (by decide) (storageTrie_vals hstor)) hsn hSq (hq.stor A hA)
    (hsr.trans hrT.symm)

/-- Every parent state held by a trie the opened state trie refines agrees with the log's `before`
entries, when `Q` holds what is hashed and no collision. -/
theorem before_agrees {Q : List Raw} (nb : ¬ Clash Q) {r0 : Raw} {P : Node} {L : List AcctLog} (ho : Opened r0 P L)
    {T0 : Node} {st : State} (hT0 : Holds T0 st) (href : Refines P T0) (hq : Covers Q L P T0 st) :
    ∀ k v, look (before L) k = some v → view st k = v := by
  intro k v hk
  obtain ⟨A, hA, he⟩ := List.mem_flatMap.mp (look_mem hk)
  obtain ⟨hw, hS, _, hsto⟩ := acct_before nb ho hT0 href hq hA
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
      have h1 := storageTrie_get_in nb hS (hq.slot A hA e he) (hq.slots A hA)
      rw [refines_get (hsto S S' hs) _ _ (hso.2.2.2 e he)] at h1
      exact (cell_inj (Option.some.inj h1) (ho.words A hA e he) (U256.toNat_lt _)).symm

/-! ## The block -/

/-- **The opened state trie refines the trie with its root holding the state**, or two of their
nodes have one Keccak-256 digest. -/
theorem opened_refines {L : List AcctLog} {r0 : Raw} {P : Node} (ho : Opened r0 P L) {T0 : Node} {st : State}
    (hT0 : Holds T0 st) (hr0 : rootOf T0 = r0) : Refines P T0 ∨ Clash (P.nodes ++ T0.nodes) :=
  refines_of_root ho.wf (canonRoot_wf hT0.1 (by decide) (holds_vals hT0)) ho.open_ (ho.root.trans hr0.symm)

theorem opened_refines_in {Q : List Raw} (nb : ¬ Clash Q) {L : List AcctLog} {r0 : Raw} {P : Node}
    (ho : Opened r0 P L) {T0 : Node} {st : State} (hT0 : Holds T0 st) (hr0 : rootOf T0 = r0)
    (hP : ∀ x ∈ P.nodes, x ∈ Q) (hT : ∀ x ∈ T0.nodes, x ∈ Q) : Refines P T0 :=
  refines_in nb ho.wf (canonRoot_wf hT0.1 (by decide) (holds_vals hT0)) ho.open_ hP hT (ho.root.trans hr0.symm)

/-- `state_after` when `Q` holds what the block's statements hash and no collision. -/
theorem state_after_in {Q : List Raw} (nb : ¬ Clash Q) {L : List AcctLog} {r0 : Raw} {P P' : Node}
    (ho : Opened r0 P L) (hcl : Closed P P' L) {T0 : Node} {st st' : State} (hT0 : Holds T0 st)
    (hr0 : rootOf T0 = r0) (hq : Covers Q L P T0 st) (hq' : CoversAfter Q L st')
    (hv : view st' = upd (view st) (after L)) :
    ∃ T', Holds T' st' ∧ rootOf T' = rootOf P' ∧ ∀ U, Holds U st' → rootOf U = rootOf P' := by
  have href := opened_refines_in nb ho hT0 hr0 hq.opened hq.honest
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
  have h0 : ([] : Raw) ∈ Q := hq.codes _ (List.mem_cons_self ..)
  have hempty' : ∀ a, (st'.get a).isEmpty ↔ acctW (st'.get a) = emptyW := fun a =>
    acctW_empty_iff_in nb (hq'.codes _ (mem_codeBytes st' a)) h0
  -- the accounts outside the log
  have hout : ∀ a, (∀ A ∈ L, A.addr ≠ a) →
      acctW (st'.get a) = acctW (st.get a) ∧
      ∀ x, ((st'.get a).storage.get x).toNat = ((st.get a).storage.get x).toNat := fun a ha => by
    refine ⟨?_, fun x => ?_⟩
    · have := hva a; simpa [upd, look_after_out (k := .acct a) ha, view] using this
    · have := hvs a x; simpa [upd, look_after_out (k := .slot a x) ha, view] using this
  have houtE : ∀ a, (∀ A ∈ L, A.addr ≠ a) → ((st'.get a).isEmpty ↔ (st.get a).isEmpty) := fun a ha =>
    isEmpty_congr_in nb (hq'.codes _ (mem_codeBytes st' a)) (hq.codes _ (mem_codeBytes st a)) (hout a ha).1
  have houtK : ∀ a, a.toBytes ∈ Q → (∀ A ∈ L, A.addr ≠ a) → T'.get (addrKey a) = T0.get (addrKey a) :=
    fun a hqa ha => by
      rw [hget _ (addrKey_shape a).1, readW,
        lastW_writes_out fun A hA e => ha A hA (addr_eq_of_key nb (hq.addr A hA) hqa e)]
  -- the accounts in the log
  have hin : ∀ A ∈ L, acctW (st'.get A.addr) = A.post ∧
      ∃ S', StorageTrie S' (st'.get A.addr).storage ∧ rootOf S' = A.rootAfter ∧
        (A.rootAfter = rootOf .empty → S' = .empty) ∧
        T'.get (addrKey A.addr) = some (leafAfter A.post A.rootAfter) := fun A hA => by
    have hacct := hva A.addr
    rw [upd, look_after_mem ho.addrs hA (.acct A.addr) rfl, look_after_acct] at hacct
    simp only [view, Option.getD_some, Val.acct.injEq] at hacct
    refine ⟨hacct, ?_⟩
    have hT'g : T'.get (addrKey A.addr) = some (leafAfter A.post A.rootAfter) := by
      rw [hget _ (addrKey_shape _).1, readW, lastW_writes nb ho.addrs hA hq.addr]
    obtain ⟨_, hS, hrS, hsto⟩ := acct_before nb ho hT0 href hq hA
    have hso := ho.stor A hA
    have hscl := hcl.stor A hA
    cases hs : A.sto with
    | none =>
      simp only [StorOpened, hs] at hso
      have hsame : ∀ x, ((st'.get A.addr).storage.get x).toNat = ((st.get A.addr).storage.get x).toNat := fun x => by
        have hslot := hvs A.addr x
        rw [upd, look_after_mem ho.addrs hA (.slot A.addr x) rfl, look_after_slot, hso] at hslot
        simp only [List.map_nil, look, Option.getD_none, view, Val.word.injEq] at hslot
        exact hslot
      refine ⟨_, storageTrie_congr (fun x => (hsame x).symm) hS, by simp [AcctLog.rootAfter, hs, hrS],
        fun he => ?_, hT'g⟩
      exact empty_of_root_in nb hS.1 (storageTrie_vals hS) rfl
        (hq.stor A hA _ (enc_mem_nodes (canonRoot_isStub hS.1))) hq.empty
        (hrS.trans (by simpa [AcctLog.rootAfter, hs] using he))
    | some SS =>
      obtain ⟨S0, S1⟩ := SS
      simp only [StorClosed, hs] at hscl
      simp only [StorOpened, hs] at hso
      have hrS0 := hsto S0 S1 hs
      have hsk : ∀ w ∈ A.slotWrites, w.1.length = 64 ∧ Nibs w.1 := fun w hw => by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hw; exact slotKey_shape _
      obtain ⟨S', hS', hrS'⟩ := refines_setAll _ hrS0 hscl
      obtain ⟨S'', hS'', _, hSg⟩ := setAll_shaped A.slotWrites (canonRoot_shaped hS.1) hsk
      rw [hS'] at hS''; cases hS''
      have hS'c : CanonRoot 64 S' := setAll_canonRoot _ hS.1 hsk hS'
      have hS1 : S1.isStub = false := setAll_not_stub _ hso.2.1 hscl
      have hslotOf : ∀ x, view st' (.slot A.addr x) =
          (look (A.slots.map fun e => (Key.slot A.addr e.1, Val.word e.2.2)) (.slot A.addr x)).getD
            (view st (.slot A.addr x)) := fun x => by
        have hslot := hvs A.addr x
        rw [upd, look_after_mem ho.addrs hA (.slot A.addr x) rfl, look_after_slot] at hslot
        exact hslot
      have hS'T : StorageTrie S' (st'.get A.addr).storage := by
        refine ⟨hS'c, fun x hx => ?_, fun k hk hnk => ?_⟩
        · have hqx := hq'.slots A hA _ (mem_slotBytes hx)
          have hslot := hslotOf x
          rw [hSg _ (slotKey_shape _).1, readW]
          have hl := lastW_slot nb A.addr x hqx A.slots (hq.slot A hA)
          simp only [AcctLog.slotWrites] at hl ⊢
          rw [hl]
          cases hlk : look (A.slots.map fun e => (Key.slot A.addr e.1, Val.word e.2.2)) (.slot A.addr x) with
          | none =>
            rw [hlk] at hslot
            simp only [Option.map_none, Option.getD_none, view, Val.word.injEq] at hslot ⊢
            rw [storageTrie_get_in nb hS hqx (hq.slots A hA), hslot]
          | some w =>
            rw [hlk] at hslot
            obtain ⟨e, _, he⟩ := List.mem_map.mp (look_mem hlk)
            cases he
            simp only [Option.getD_some, view, Val.word.injEq] at hslot
            simp [hslot]
        · rw [hSg k hk, readW]
          cases hlw : lastW A.slotWrites k with
          | some o =>
            obtain ⟨w, hw, hwk⟩ := lastW_some hlw
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
            simp only at hwk
            subst hwk
            have hl := lastW_slot nb A.addr e.1 (hq.slot A hA e he) A.slots (hq.slot A hA)
            simp only [AcctLog.slotWrites] at hlw
            rw [hl] at hlw
            have hslot := hslotOf e.1
            cases hlk : look (A.slots.map fun e => (Key.slot A.addr e.1, Val.word e.2.2)) (.slot A.addr e.1) with
            | none => rw [hlk] at hlw; cases hlw
            | some v =>
              rw [hlk] at hlw hslot
              obtain ⟨e', _, he'⟩ := List.mem_map.mp (look_mem hlk)
              simp only [Prod.mk.injEq] at he'
              obtain ⟨-, rfl⟩ := he'
              simp only [Option.map_some, Option.some.injEq] at hlw
              subst hlw
              simp only [Option.getD_some, view, Val.word.injEq] at hslot
              have hz : e'.2.2 = 0 := Decidable.byContradiction fun hz =>
                hnk e.1 (fun h0 => hz (by rw [← hslot, h0]; rfl)) rfl
              simp [cell, hz]
          | none =>
            simp only
            refine hS.2.2 k hk fun y hy hyk => ?_
            by_cases hyw : ∃ e ∈ A.slots, e.1 = y
            · obtain ⟨e, he, rfl⟩ := hyw
              have hl := lastW_slot nb A.addr e.1 (hq.slot A hA e he) A.slots (hq.slot A hA)
              obtain ⟨v', hv'⟩ := look_some_of_mem
                (List.mem_map_of_mem (f := fun e : U256 × Nat × Nat => (Key.slot A.addr e.1, Val.word e.2.2)) he)
              simp only at hv'
              rw [hv', hyk] at hl
              simp only [AcctLog.slotWrites] at hlw
              rw [hlw] at hl; cases hl
            · have hslot := hslotOf y
              rw [look_none_of fun e' he' h => hyw (by
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
                exact ⟨e, he, (Key.slot.inj h).2⟩)] at hslot
              simp only [Option.getD_none, view, Val.word.injEq] at hslot
              exact hnk y (fun h0 => hy (U256.toNat_inj _ _ (by rw [← hslot, h0]))) hyk
      have hroot' : rootOf S' = A.rootAfter := by
        rw [← refines_root hrS' hS1]
        simp [AcctLog.rootAfter, hs]
      refine ⟨S', hS'T, hroot', fun he => ?_, hT'g⟩
      exact empty_of_root_in nb hS'c (storageTrie_vals hS'T) ((refines_enc hrS').2 hS1)
        (hq.sto A hA _ (by simp [AcctLog.stoNodes, hs, enc_mem_nodes hS1])) hq.empty
        (by simpa [AcctLog.rootAfter, hs] using he)
  have hH : Holds T' st' := by
    refine ⟨hcan, fun a he => ?_, fun a hne => ?_, fun k hk hnk => ?_⟩
    · by_cases hA : ∃ A ∈ L, A.addr = a
      · obtain ⟨A, hA, rfl⟩ := hA
        obtain ⟨hw, S', hS', _, hemp, _⟩ := hin A hA
        have hpe : A.post = emptyW := hw ▸ (hempty' _).mp he
        exact hemp (hcl.empty A hA hpe) ▸ hS'
      · have ha : ∀ A ∈ L, A.addr ≠ a := fun A hA' e => hA ⟨A, hA', e⟩
        exact storageTrie_congr (fun x => ((hout a ha).2 x).symm) (hT0.2.1 a ((houtE a ha).mp he))
    · by_cases hA : ∃ A ∈ L, A.addr = a
      · obtain ⟨A, hA, rfl⟩ := hA
        obtain ⟨hw, S', hS', hrS', _, hg⟩ := hin A hA
        have hpe : A.post ≠ emptyW := fun h => hne ((hempty' _).mpr (hw.trans h))
        refine ⟨acctVal A.post.nonce A.post.balance A.rootAfter A.post.code, by simp [hg, leafAfter, hpe],
          A.rootAfter, ⟨S', hS', hrS'⟩, ?_⟩
        rw [← hw]; rfl
      · have ha : ∀ A ∈ L, A.addr ≠ a := fun A hA' e => hA ⟨A, hA', e⟩
        have hne0 : ¬ (st.get a).isEmpty := fun h => hne ((houtE a ha).mpr h)
        obtain ⟨v, hv, hav⟩ := hT0.2.2.1 a hne0
        exact ⟨v, by rw [houtK a (hq'.addrs _ (mem_addrBytes hne)) ha, hv],
          acctHeld_congr (hout a ha).1.symm (fun x => ((hout a ha).2 x).symm) hav⟩
    · rw [hget k hk, readW]
      by_cases hkA : ∃ A ∈ L, addrKey A.addr = k
      · obtain ⟨A, hA, rfl⟩ := hkA
        obtain ⟨hw, _⟩ := hin A hA
        rw [lastW_writes nb ho.addrs hA hq.addr]
        have hpe : A.post = emptyW := Decidable.byContradiction fun hpe =>
          hnk A.addr (fun h => hpe (hw ▸ (hempty' _).mp h)) rfl
        simp [leafAfter, hpe]
      · rw [lastW_writes_out fun A hA e => hkA ⟨A, hA, e⟩]
        refine hT0.2.2.2 k hk fun a hne e => ?_
        have ha : ∀ A ∈ L, A.addr ≠ a := fun A hA h => hkA ⟨A, hA, h ▸ e⟩
        exact hnk a (fun h => hne ((houtE a ha).mp h)) e
  exact ⟨T', hH, hroot.symm, fun U hU => by rw [holds_unique hU hH, ← hroot]⟩

/-- **The state after, from the openings.** Let `P` be the openings of the touched accounts and
slots under `r0` (`Opened`), `P'` the writes after (`Closed`), and `st` a state held by a trie `T0`
with root `r0`. A state `st'` whose view is that of `st` with the log's `after` entries is held by a
trie whose root is `rootOf P'`, and every trie holding it has that root; or two of the byte strings
the block's statements hash (`blockSeen`: the opened nodes, `T0`'s, the touched addresses and slots,
the storage tries, the states' addresses and codes) have one Keccak-256 digest. -/
theorem state_after {L : List AcctLog} {r0 : Raw} {P P' : Node} (ho : Opened r0 P L) (hcl : Closed P P' L)
    {T0 : Node} {st st' : State} (hT0 : Holds T0 st) (hr0 : rootOf T0 = r0)
    (hv : view st' = upd (view st) (after L)) :
    Clash (blockSeen L P T0 st st') ∨
      ∃ T', Holds T' st' ∧ rootOf T' = rootOf P' ∧ ∀ U, Holds U st' → rootOf U = rootOf P' := by
  by_cases nb : Clash (blockSeen L P T0 st st')
  · exact .inl nb
  · exact .inr (state_after_in nb ho hcl hT0 hr0 (covers_blockSeen ..) (coversAfter_blockSeen ..) hv)

#assert_std_axioms acct_before before_agrees opened_refines state_after_in state_after

/-- The state Jaune's run of a block body ends in (the parent's when the run fails). -/
def bodyState (fork : Fork) (parent : BlockChain) (blk : Block) : State :=
  match Block.runBody fork parent blk with
  | .ok q => q.state
  | .error _ => parent.state

/-- **A block between two state roots, every touched key opened once.** Let a block's
transactions decode to `txs`, and let `ss` be statements for every operation of its body that fit
the log from its `before` entries (`hfit`, `hP0`), whose `after` entries are the log's last
entries (`hlast`). Let `P` be the openings of the touched accounts and slots under `r0`
(`Opened`), and `P'` the writes after (`Closed`). Then for every parent whose state is held by a
trie with root `r0`, either two of the byte strings the block's statements hash have one
Keccak-256 digest (`blockSeen` of the parent's state and the state after the body, and what the
operations' statements hash along Jaune's fold, `Stmts.seenAlong`), or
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
    Clash (blockSeen L P T0 parent.state (bodyState fork parent blk) ++ ss.seenAlong (Body.Prefix.init parent.state)) ∨
      ∃ q T', Block.runBody fork parent blk = .ok q ∧ Holds T' q.state ∧ rootOf T' = rootOf P' ∧
      ∀ U, Holds U q.state → rootOf U = rootOf P' := by
  by_cases hc : Clash (blockSeen L P T0 parent.state (bodyState fork parent blk) ++
    ss.seenAlong (Body.Prefix.init parent.state))
  · exact .inl hc
  right
  have nb1 : ¬ Clash (blockSeen L P T0 parent.state (bodyState fork parent blk)) := fun c => hc (c.append_left _)
  have hq := covers_blockSeen L P T0 parent.state (bodyState fork parent blk)
  have hbef := before_agrees nb1 ho hT0 (opened_refines_in nb1 ho hT0 hr0 hq.opened hq.honest) hq
  rcases runBody_view hdec ss (before L) P0 hfit hP0 hbef hR hI with hcl | ⟨q, hq', hv⟩
  · exact absurd (hcl.append_right _) hc
  rw [upd_after hbef hlast] at hv
  have hst : bodyState fork parent blk = q.state := by simp only [bodyState, hq']
  rw [hst] at nb1
  obtain ⟨T', hH, hroot, hU⟩ := state_after_in nb1 ho hcl hT0 hr0
    (covers_blockSeen ..) (coversAfter_blockSeen ..) hv
  exact ⟨q, T', hq', hH, hroot, hU⟩

#assert_std_axioms block_root

end Dreggference.Evm.BlockTrie
