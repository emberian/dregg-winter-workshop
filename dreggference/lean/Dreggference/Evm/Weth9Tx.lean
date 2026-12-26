-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Prove
import Dreggference.Evm.Weth9Trie
import Dreggference.Evm.TrieKey
import Dreggference.Evm.Weth9Gas
import Dreggference.Evm.StateHolds

/-!
# A WETH9 transfer as one statement about the state root

`txCircuit` is one circuit for one `transfer`: the execution path of `Weth9.transferCircuit`,
two storage writes (`TrieKey.updateBodyK`) and the token's account update
(`TrieCircuit.acctBodyW`), over one witness. Its 24 public words are the state root before
(words 0-3) and after (4-7) and the transfer's call value, caller, amount and recipient words
(8-23); the storage roots, the keys, and the balances read and written are private words the
pieces share. The circuit names no slot: each write's trie key is Keccak-256 of the key the
execution reads, computed in the circuit, so one circuit serves every caller and recipient whose
storage paths have its shape (depth, present children, value lengths).

`tx_root`: the witness spells openings (`TxOpen`: the token's account path under public word 0,
two storage paths, the two slots and their words), and for every state trie in Ethereum's shape
whose root is public word 0, either two of the nodes the account path and the trie hash have one
Keccak-256 digest, or the trie holds at the account's key the account with the kept nonce, balance
and code hash and some storage root `S0`; and for every storage trie with root `S0` and every
frame running the deployed WETH9 bytes on `transfer` call data over that storage, with the
published call words, either two of the byte strings the run's statement hashes have one digest
(`txSeen`: the storage paths' nodes, the storage trie's, the two slots, the slots of the token's
storage), or the run returns `1` having written the two balances at the two slots, and the state
root after is the root of every state trie holding the same accounts with that account's storage
root replaced by the root of the storage after the writes. The state roots are the only state the
statement takes in.
-/

namespace Dreggference.Evm.Weth9Tx
open Jaune Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.Sym Dreggference.Evm.Weth9 Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## Storage as a trie -/

/-- A storage word as the storage trie holds it: absent when zero, else the RLP string of its
minimal big-endian bytes. -/
def cell (v : Nat) : Option Raw := if v = 0 then none else some (rlpBytes (beBytes v))

/-- `ST` is the storage trie of the storage `st`: every slot with a nonzero word holds it at the
slot's key, and nothing is held at a key no such slot hashes to. (A slot with a zero word may share
its key with one that has a word: Keccak-256 is not injective on 32 bytes. What the trie holds at
its key is then the other slot's word; `storageOf_get` reads it when the slot's bytes and those of
the slots with a word do not collide among a list that holds them.) -/
def StorageOf (ST : Node) (st : U256 → U256) : Prop :=
  (∀ slot : U256, st slot ≠ 0 → ST.get (slotKey slot.toNat) = some (cell (st slot).toNat)) ∧
    ∀ k, k.length = 64 → (∀ slot : U256, st slot ≠ 0 → slotKey slot.toNat ≠ k) → ST.get k = some none

theorem slotKey_len (x : U256) : (slotKey x.toNat).length = 64 := by
  rw [TrieKey.slotKey_eq, TrieKey.keyNibs_length, kec_length]

/-- **What a storage trie holds at a slot's key**: the slot's word, when the slot's bytes and the
bytes of every slot with a word are among `Q` and no two byte strings of `Q` have one digest
(two slots with one key are then one slot: `StateHolds.slot_eq_of_key`). -/
theorem storageOf_get {ST : Node} {st : U256 → U256} (hST : StorageOf ST st) {Q : List Raw} (nb : ¬ Clash Q)
    (hs : ∀ y, st y ≠ 0 → y.toBytes ∈ Q) {slot : U256} (hx : slot.toBytes ∈ Q) :
    ST.get (slotKey slot.toNat) = some (cell (st slot).toNat) := by
  by_cases h0 : st slot = 0
  · rw [hST.2 _ (slotKey_len slot) fun y hy e => hy (by rw [StateHolds.slot_eq_of_key nb (hs y hy) hx e]; exact h0),
      h0]; rfl
  · exact hST.1 slot h0

theorem readAfter_one (k : List Nat) (v : Nat) (g : List Nat → Option (Option Raw)) (k' : List Nat) :
    readAfter [(k, v)] g k' =
      if k' = k then (if v = 0 then some none else some (some (rlpBytes (beBytes v)))) else g k' := by
  simp [readAfter]

theorem readAfter_two (k1 k2 : List Nat) (v1 v2 : Nat) (g : List Nat → Option (Option Raw)) :
    readAfter [(k1, v1), (k2, v2)] g = readAfter [(k2, v2)] (readAfter [(k1, v1)] g) := by
  simp [readAfter]

/-- Every key a shaped trie holds a value at has the trie's key length. -/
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

/-- A write of a word below `2 ^ 256` keeps every value of a shaped trie short. -/
theorem vals_store {T T' : Node} (hT : Shaped 64 T) (hv : Vals T) {k : List Nat} (hk : k.length = 64)
    (hkn : Nibs k) {x : Nat} (hx : x < 2 ^ 256) (hs : T.store k x = some T') : Vals T' := by
  obtain ⟨T2, h2, hsh, hget⟩ := store_shaped hT hk hkn x
  rw [hs] at h2; cases h2
  intro k' v hk'
  have hl := shaped_get_length hsh k' v hk'
  rw [hget k' hl] at hk'
  split at hk'
  · split at hk'
    · simp at hk'
    · simp only [Option.some.injEq] at hk'
      rw [← hk']
      have h1 := beBytes_length_le 32 x (by simpa using hx)
      have h2 := rlpBytes_length_le (beBytes x) (by omega)
      omega
  · exact hv k' v hk'

theorem beBytes_inj {a b : Nat} (h : rlpBytes (beBytes a) = rlpBytes (beBytes b))
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) : a = b := by
  have la := beBytes_length_le 32 a (by simpa using ha)
  have lb := beBytes_length_le 32 b (by simpa using hb)
  have := rlpBytes_inj (by omega) (by omega) h
  rw [← big_beBytes a, ← big_beBytes b, this]

/-- A storage trie holding a nonzero word `x` at a slot's key reads `x` there, when the slot's
bytes and those of every slot with a word do not collide among `Q`. -/
theorem read_of_get {ST : Node} {st : U256 → U256} (hST : StorageOf ST st) {Q : List Raw} (nb : ¬ Clash Q)
    (hs : ∀ y, st y ≠ 0 → y.toBytes ∈ Q) {slot : U256} (hq : slot.toBytes ∈ Q)
    {x : Nat} (hx : x < 2 ^ 256) (hg : ST.get (slotKey slot.toNat) = some (some (rlpBytes (beBytes x)))) :
    (st slot).toNat = x := by
  have h := storageOf_get hST nb hs hq
  rw [hg] at h
  unfold cell at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    exact beBytes_inj h.symm (U256.toNat_lt _) hx

/-- A single write as `storeAll` is the write itself. -/
theorem store_of_storeAll {P P' : Node} {k : List Nat} {v : Nat} (h : P.storeAll [(k, v)] = some P') :
    P.store k v = some P' := by
  obtain ⟨Q, hQ, hQs⟩ := Option.bind_eq_some_iff.mp h
  cases hQs
  exact hQ

/-- **A storage write of a nonzero word changes the trie only along the opened path**
(`StateTrie.nodes_put`): every node of the trie after is a node of the path after or of the trie
before. -/
theorem nodes_store {P T P' T' : Node} (h : Refines P T) {k : List Nat} {v : Nat} (hv : v ≠ 0)
    (hp : P.store k v = some P') (ht : T.store k v = some T') : ∀ x ∈ T'.nodes, x ∈ P'.nodes ∨ x ∈ T.nodes := by
  unfold Node.store at hp ht
  rw [if_neg hv] at hp ht
  exact nodes_put h hp ht

/-! ## The circuit -/

/-- Words `i ..< i + n` of `ws`. -/
def seg (ws : List WWord) (i n : Nat) : List WWord := (ws.drop i).take n

theorem seg_length (ws : List WWord) (i n : Nat) (h : i + n ≤ ws.length) : (seg ws i n).length = n := by
  simp [seg]; omega

set_option maxRecDepth 100000 in
theorem transferSpec_size : transferSpec.size = 52 := by decide +kernel

/-- The execution's words: the 16 call words (public words 8-23), then the keys, the words
read, the writes and the returned word. -/
def exWords (pub rest : List WWord) : List WWord := (pub.drop 8).take 16 ++ rest

/-- The words of the transfer path's statement, in `transferSpec`'s order. -/
def exVec (pub : WVec 28) (rest : WVec 36) : WVec transferSpec.size :=
  ⟨exWords pub.words rest.words, by rw [transferSpec_size]; simp [exWords, pub.len_eq, rest.len_eq]⟩

/-- Sixteen words from four groups of four. -/
def vec16 (a b c d : List WWord) (ha : a.length = 4) (hb : b.length = 4) (hc : c.length = 4)
    (hd : d.length = 4) : WVec 16 :=
  ⟨a ++ b ++ c ++ d, by simp [ha, hb, hc, hd]⟩

/-- The words of storage write A: storage roots `S0`, `S1`, the sender's balance read and
written. -/
def vecA (ex sr : List WWord) (hex : ex.length = 52) (hsr : sr.length = 12) : WVec 16 :=
  vec16 (seg sr 0 4) (seg sr 4 4) (seg ex 24 4) (seg ex 36 4) (seg_length _ _ _ (by omega))
    (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega))

/-- Storage write B: `S1`, `S2`, the recipient's balance read and written. -/
def vecB (ex sr : List WWord) (hex : ex.length = 52) (hsr : sr.length = 12) : WVec 16 :=
  vec16 (seg sr 4 4) (seg sr 8 4) (seg ex 28 4) (seg ex 44 4) (seg_length _ _ _ (by omega))
    (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega))

/-- The account update: state roots before and after (public), storage roots `S0` and `S2`. -/
def vecT (pub sr : List WWord) (hp : pub.length = 28) (hsr : sr.length = 12) : WVec 16 :=
  vec16 (seg pub 0 4) (seg pub 4 4) (seg sr 0 4) (seg sr 8 4) (seg_length _ _ _ (by omega))
    (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega))

theorem exWords_length (pub : WVec 28) (rest : WVec 36) : (exWords pub.words rest.words).length = 52 := by
  simp [exWords, pub.len_eq, rest.len_eq]

/-! ## Reading the pieces' words -/

theorem wordBytes_seg (w : Nat → BitVec 64) (ws : List WWord) (i : Nat) :
    wordBytes w ((seg ws (4 * i) 4).map (·.idx)) = pubBytes (ws.map (·.val w)) i := by
  rw [wordBytes_idx, pubBytes, seg, List.map_take, List.map_drop]

theorem chunk_seg (ws : List WWord) (i : Nat) : chunk ws i = (seg ws (4 * i) 4).map (·.lin) := rfl

theorem linsVal_seg (w : Nat → BitVec 64) (ws : List WWord) (i : Nat) :
    linsVal w ((seg ws (4 * i) 4).map (·.lin)) = pubNat (ws.map (·.val w)) i := by
  rw [← chunk_seg, linsVal_chunk]


theorem four {α : Type} {l : List α} (h : l.length = 4) : ∃ x0 x1 x2 x3, l = [x0, x1, x2, x3] := by
  match l, h with
  | [x0, x1, x2, x3], _ => exact ⟨x0, x1, x2, x3, rfl⟩

/-- The four groups of a `vec16`. -/
theorem vec16_parts (a b c d : List WWord) (ha : a.length = 4) (hb : b.length = 4)
    (hc : c.length = 4) (hd : d.length = 4) :
    (vec16 a b c d ha hb hc hd).words.take 4 = a ∧ ((vec16 a b c d ha hb hc hd).words.drop 4).take 4 = b ∧
      ((vec16 a b c d ha hb hc hd).words.drop 8).take 4 = c ∧
      ((vec16 a b c d ha hb hc hd).words.drop 12).take 4 = d := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := four ha
  obtain ⟨b0, b1, b2, b3, rfl⟩ := four hb
  obtain ⟨c0, c1, c2, c3, rfl⟩ := four hc
  obtain ⟨d0, d1, d2, d3, rfl⟩ := four hd
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The execution's first sixteen words are public words 8-23. -/
theorem ex_pubNat (w : Nat → BitVec 64) (pub rest : List WWord) (hp : pub.length = 28) (j : Nat)
    (hj : j < 4) : pubNat ((exWords pub rest).map (·.val w)) j = pubNat (pub.map (·.val w)) (j + 2) := by
  unfold pubNat exWords
  rw [List.map_append, List.drop_append_of_le_length (by simp; omega),
    List.take_append_of_le_length (by simp; omega)]
  simp only [List.map_take, List.map_drop, List.drop_take, List.take_take, List.drop_drop]
  rw [Nat.min_eq_left (by omega)]
  congr 3
  omega

theorem seg_val (w : Nat → BitVec 64) (ws : List WWord) (i : Nat) :
    (seg ws (4 * i) 4).map (·.val w) = ((ws.map (·.val w)).drop (4 * i)).take 4 := by
  simp [seg, List.map_take, List.map_drop]

/-! ## The transaction circuit

Each storage write is `TrieKey.updateBodyK` at the key the witness holds, which the circuit
computes as Keccak-256 of the 32 bytes of the execution's read key (`slotKeyW`); rows say each
write key is the read key and that the two trie keys differ. The circuit's shape is the pattern
of present children per level of each storage path, the two value lengths, and the account
update. -/

section Keyed
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieKeccak

/-- The trie key of the slot held in four words: Keccak-256 of its 32 big-endian bytes. -/
def slotKeyW (ws : List WWord) : SlabM (WVec 4) := do
  let m ← wordMsgW (ws.map (·.lin))
  keccakLayW (segsLen [Seg.r (m.map (·.idx)) 0 32]) (segLay 0 [Seg.r (m.map (·.idx)) 0 32])

theorem slotKeyW_noPub (ws : List WWord) : NoPub (slotKeyW ws) :=
  NoPub.bind (wordMsgW_noPub _) fun _ => NoPub.of (keccakLayW_pubIoRev _ _)

theorem slotKeyW_sound (w : Nat → BitVec 64) (ws : List WWord) (hl : ws.length = 4) :
    SlabSound w (slotKeyW ws) (fun kw =>
      wordBytes w kw.indices = kec (u256Of ((ws.map (·.lin)).map (·.eval w))).toBytes) := by
  unfold slotKeyW
  apply (wordMsg_bytes w _ (by simp [hl])).step; intro m ⟨hm, hmx⟩
  have hml : (wordBytes w (m.map (·.idx))).length = 32 := by rw [wordBytes_length]; simp [hm]
  have hok : segsOk w 0 [Seg.r (m.map (·.idx)) 0 32] := by
    refine ⟨⟨Nat.le_refl 0, by simp [hm], fun j hj => ?_⟩, trivial⟩
    rcases hj with hj | hj
    · omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  refine (keccakLayW_bytes w _ hok).weaken fun kw h => ?_
  rw [h]
  simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.drop_zero, List.append_nil]
  rw [List.take_of_length_le (by omega), hmx]

/-- Rows saying two word lists hold the same words. -/
def sameRows (xs ys : List WWord) : List SlabAndRow :=
  List.zipWith SlabAndRow.eqLin (xs.map (·.lin)) (ys.map (·.lin))

/-- The two keys are not the same 32 bytes. -/
def keysDifferW (ka kb : WVec 4) : SlabM Unit := do
  let f ← PanZk.Zkvm.Word256.isZeroW (List.zipWith SlabLin.xor (ka.words.map (·.lin)) (kb.words.map (·.lin)))
  emitRow (SlabAndRow.eqLin f SlabLin.zero)

theorem keysDifferW_noPub (ka kb : WVec 4) : NoPub (keysDifferW ka kb) :=
  NoPub.bind (NoPub.of (PanZk.Zkvm.Word256.isZeroW_pubIoRev _)) fun _ => NoPub.of fun _ => rfl

theorem wvec4 (v : WVec 4) : ∃ a0 a1 a2 a3, v.words = [a0, a1, a2, a3] := four v.len_eq

theorem keysDifferW_sound (w : Nat → BitVec 64) (ka kb : WVec 4) :
    SlabSound w (keysDifferW ka kb) (fun _ => wordBytes w ka.indices ≠ wordBytes w kb.indices) := by
  unfold keysDifferW
  apply (PanZk.Zkvm.Word256.isZeroW_sound w _).step; intro f ⟨_, hf⟩
  refine (emitRow_sound w _).weaken fun _ hr heq => ?_
  rw [eqLin_sat_iff, eval_zero] at hr
  obtain ⟨a0, a1, a2, a3, ha⟩ := wvec4 ka
  obtain ⟨b0, b1, b2, b3, hb⟩ := wvec4 kb
  have hz : linsVal w (List.zipWith SlabLin.xor (ka.words.map (·.lin)) (kb.words.map (·.lin))) = 0 := by
    simp only [WVec.indices, ha, hb, wordBytes, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil] at heq
    obtain ⟨e0, heq⟩ := List.append_inj heq rfl
    obtain ⟨e1, heq⟩ := List.append_inj heq rfl
    obtain ⟨e2, e3⟩ := List.append_inj heq rfl
    rw [(linsVal_eq_zero w _)]
    intro a hmem
    simp only [ha, hb, List.map_cons, List.map_nil, List.zipWith_cons_cons, List.zipWith_nil_right,
      List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
      simp [eval_xor, WWord.val, le8_inj e0, le8_inj e1, le8_inj e2, le8_inj e3] <;>
      first | exact le8_inj e0 | exact le8_inj e1 | exact le8_inj e2 | exact le8_inj e3
  rw [if_pos hz, hr] at hf
  exact absurd hf (by decide)

/-! ## Two values that differ, and enough gas -/

theorem natLE_inj : ∀ {xs ys : List (BitVec 64)}, xs.length = ys.length → natLE xs = natLE ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [natLE] at h
    have hx : x.toNat < 18446744073709551616 := x.isLt
    have hy : y.toNat < 18446744073709551616 := y.isLt
    rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl] at h
    have h1 : x.toNat = y.toNat := by omega
    have h2 : natLE xs = natLE ys := by omega
    rw [BitVec.eq_of_toNat_eq h1, natLE_inj (by simpa using hl) h2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem zip_xor_zero (w : Nat → BitVec 64) : ∀ (xs ys : List SlabLin), xs.map (·.eval w) = ys.map (·.eval w) →
    ∀ a ∈ List.zipWith SlabLin.xor xs ys, a.eval w = 0#64
  | [], _, _, a, ha => by simp at ha
  | _ :: _, [], _, a, ha => by simp at ha
  | x :: xs, y :: ys, h, a, ha => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zipWith_cons_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [eval_xor, h.1, BitVec.xor_self]
    · exact zip_xor_zero w xs ys h.2 a ha

/-- The two lists of limbs do not hold the same values. -/
def differW (xs ys : List SlabLin) : SlabM Unit := do
  let f ← PanZk.Zkvm.Word256.isZeroW (List.zipWith SlabLin.xor xs ys)
  emitRow (SlabAndRow.eqLin f SlabLin.zero)

theorem differW_noPub (xs ys : List SlabLin) : NoPub (differW xs ys) :=
  NoPub.bind (NoPub.of (PanZk.Zkvm.Word256.isZeroW_pubIoRev _)) fun _ => NoPub.of fun _ => rfl

theorem differW_sound (w : Nat → BitVec 64) (xs ys : List SlabLin) :
    SlabSound w (differW xs ys) (fun _ => xs.map (·.eval w) ≠ ys.map (·.eval w)) := by
  unfold differW
  apply (PanZk.Zkvm.Word256.isZeroW_sound w _).step; intro f ⟨_, hf⟩
  refine (emitRow_sound w _).weaken fun _ hr heq => ?_
  rw [eqLin_sat_iff, eval_zero] at hr
  rw [if_pos ((linsVal_eq_zero w _).2 (zip_xor_zero w xs ys heq)), hr] at hf
  exact absurd hf (by decide)

/-- The gas the transfer path uses when both balance slots are cold at entry
(`Weth9.transfer_of_gas`: 8,662 plus 2,100 for the first read of each slot). -/
def transferGas : Nat := 12862

/-- The four limbs of a constant below `2 ^ 64`. -/
def constLins (n : Nat) : List SlabLin := [SlabLin.const (BitVec.ofNat 64 n), .zero, .zero, .zero]

theorem linsVal_constLins (w : Nat → BitVec 64) (n : Nat) (hn : n < 2 ^ 64) : linsVal w (constLins n) = n := by
  simp only [constLins, linsVal, eval_const, eval_zero, BitVec.toNat_ofNat]
  simp; omega

/-- The value of `g` is at least `n`. -/
def atLeastW (g : List SlabLin) (n : Nat) : SlabM Unit := do
  let r ← PanZk.Zkvm.Word256.subW g (constLins n)
  emitRow (SlabAndRow.eqLin r.2 SlabLin.zero)

theorem atLeastW_noPub (g : List SlabLin) (n : Nat) : NoPub (atLeastW g n) :=
  NoPub.bind (NoPub.of (PanZk.Zkvm.Word256.subW_pubIoRev _ _)) fun _ => NoPub.of fun _ => rfl

theorem atLeastW_sound (w : Nat → BitVec 64) (g : List SlabLin) (hg : g.length = 4) (n : Nat) (hn : n < 2 ^ 64) :
    SlabSound w (atLeastW g n) (fun _ => n ≤ linsVal w g) := by
  unfold atLeastW
  apply (PanZk.Zkvm.Word256.subW_sound w g (constLins n) (by simp [constLins, hg])).step
  intro r ⟨_, _, _, hb⟩
  refine (emitRow_sound w _).weaken fun _ hr => ?_
  rw [eqLin_sat_iff, eval_zero] at hr
  rw [hr, linsVal_constLins w n hn] at hb
  by_cases h : linsVal w g < n
  · rw [if_pos h] at hb; exact absurd hb (by decide)
  · omega

/-- The rows after the public words. Every word the prover chooses comes first, after the 28
public words: the execution's 36 words, the three storage roots, then the child digests of write
A, write B and the account's stubs; every later word is defined by a row. -/
def txBody (UA UB : UpdateK) (AU : AcctUpdate) (pub : WVec 28) : SlabM Unit := do
  let rest ← allocPrivVec 36
  let sr ← allocPrivVec 12
  let stA ← allocPrivVec (64 * UA.shape.length)
  let stB ← allocPrivVec (64 * UB.shape.length)
  let stT ← allocPrivVec (64 * AU.levels.length)
  let _ ← pathBody transferSpec (exVec pub rest)
  let ka ← slotKeyW (seg (exWords pub.words rest.words) 16 4)
  let kb ← slotKeyW (seg (exWords pub.words rest.words) 20 4)
  emitRows (sameRows (seg (exWords pub.words rest.words) 32 4) (seg (exWords pub.words rest.words) 16 4))
  emitRows (sameRows (seg (exWords pub.words rest.words) 40 4) (seg (exWords pub.words rest.words) 20 4))
  keysDifferW ka kb
  differW ((seg (exWords pub.words rest.words) 36 4).map (·.lin)) ((seg (exWords pub.words rest.words) 24 4).map (·.lin))
  differW ((seg (exWords pub.words rest.words) 44 4).map (·.lin)) ((seg (exWords pub.words rest.words) 28 4).map (·.lin))
  atLeastW ((seg pub.words 24 4).map (·.lin)) transferGas
  updateBodyK UA (vecA _ _ (exWords_length pub rest) sr.len_eq) ka stA
  updateBodyK UB (vecB _ _ (exWords_length pub rest) sr.len_eq) kb stB
  acctBodyW AU (vecT _ _ pub.len_eq sr.len_eq) stT

def txM (UA UB : UpdateK) (AU : AcctUpdate) : SlabM (WVec 28) := do
  let pub ← allocPubVec 28
  txBody UA UB AU pub
  return pub

def txCircuit (UA UB : UpdateK) (AU : AcctUpdate) : SlabCircuit := SlabM.build (txM UA UB AU)

theorem txBody_noPub (UA UB : UpdateK) (AU : AcctUpdate) (pub : WVec 28) : NoPub (txBody UA UB AU pub) := by
  unfold txBody
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (pathBody_noPub _ _) fun _ => ?_
  refine NoPub.bind (slotKeyW_noPub _) fun _ => ?_
  refine NoPub.bind (slotKeyW_noPub _) fun _ => ?_
  refine NoPub.bind (NoPub.of fun _ => rfl) fun _ => ?_
  refine NoPub.bind (NoPub.of fun _ => rfl) fun _ => ?_
  refine NoPub.bind (keysDifferW_noPub _ _) fun _ => ?_
  refine NoPub.bind (differW_noPub _ _) fun _ => ?_
  refine NoPub.bind (differW_noPub _ _) fun _ => ?_
  refine NoPub.bind (atLeastW_noPub _ _) fun _ => ?_
  refine NoPub.bind (updateBodyK_noPub _ _ _ _) fun _ => ?_
  refine NoPub.bind (updateBodyK_noPub _ _ _ _) fun _ => ?_
  exact acctBodyW_noPub _ _ _

/-- What the pieces of `txBody` conclude, on the private words `rest`, `sr` and the two key
vectors. -/
structure TxConcl (AU : AcctUpdate) (w : Nat → BitVec 64) (pub : WVec 28) (rest : WVec 36)
    (sr : WVec 12) (ka kb : WVec 4) : Prop where
  path : ∀ env, PathHyp w env transferSpec (exWords pub.words rest.words) →
    PathConcl w env transferSpec (exWords pub.words rest.words)
  keyA : wordBytes w ka.indices =
    kec (u256Of (((seg (exWords pub.words rest.words) 16 4).map (·.lin)).map (·.eval w))).toBytes
  keyB : wordBytes w kb.indices =
    kec (u256Of (((seg (exWords pub.words rest.words) 20 4).map (·.lin)).map (·.eval w))).toBytes
  sameA : ∀ r ∈ sameRows (seg (exWords pub.words rest.words) 32 4) (seg (exWords pub.words rest.words) 16 4), r.Sat w
  sameB : ∀ r ∈ sameRows (seg (exWords pub.words rest.words) 40 4) (seg (exWords pub.words rest.words) 20 4), r.Sat w
  differ : wordBytes w ka.indices ≠ wordBytes w kb.indices
  newA : ((seg (exWords pub.words rest.words) 36 4).map (·.lin)).map (·.eval w) ≠
    ((seg (exWords pub.words rest.words) 24 4).map (·.lin)).map (·.eval w)
  newB : ((seg (exWords pub.words rest.words) 44 4).map (·.lin)).map (·.eval w) ≠
    ((seg (exWords pub.words rest.words) 28 4).map (·.lin)).map (·.eval w)
  gas : transferGas ≤ linsVal w ((seg pub.words 24 4).map (·.lin))
  updA : UpdateConclK w (vecA _ _ (exWords_length pub rest) sr.len_eq).words ka
  updB : UpdateConclK w (vecB _ _ (exWords_length pub rest) sr.len_eq).words kb
  acct : AcctConcl AU w (vecT _ _ pub.len_eq sr.len_eq).words

theorem txBody_sound (w : Nat → BitVec 64) (UA UB : UpdateK) (AU : AcctUpdate)
    (hUA : UA.ok = true) (hUB : UB.ok = true) (hAU : AU.ok = true) (pub : WVec 28) :
    SlabSound w (txBody UA UB AU pub) (fun _ => ∃ rest sr ka kb, TxConcl AU w pub rest sr ka kb) := by
  unfold txBody
  apply (allocPrivVec_sound w _).step; intro rest _
  apply (allocPrivVec_sound w _).step; intro sr _
  apply (allocPrivVec_sound w _).step; intro stA _
  apply (allocPrivVec_sound w _).step; intro stB _
  apply (allocPrivVec_sound w _).step; intro stT _
  apply (SlabSound.forall_imp fun env hyp =>
    lowerPath_body_sound w transferSpec (exVec pub rest) env hyp).step
  intro _ hpath
  have hel := exWords_length pub rest
  apply (slotKeyW_sound w _ (seg_length _ _ _ (by omega))).step; intro ka hka
  apply (slotKeyW_sound w _ (seg_length _ _ _ (by omega))).step; intro kb hkb
  apply (emitRows_sound w _).step; intro _ hsA
  apply (emitRows_sound w _).step; intro _ hsB
  apply (keysDifferW_sound w ka kb).step; intro _ hdiff
  apply (differW_sound w _ _).step; intro _ hnewA
  apply (differW_sound w _ _).step; intro _ hnewB
  apply (atLeastW_sound w _ (by simp [seg, pub.len_eq])
    transferGas (by decide)).step; intro _ hgas
  apply (updateBodyK_sound w UA hUA _ ka stA).step; intro _ hA
  apply (updateBodyK_sound w UB hUB _ kb stB).step; intro _ hB
  refine (acctBodyW_sound w AU hAU _ stT).weaken fun _ hT =>
    ⟨rest, sr, ka, kb, hpath, hka, hkb, hsA, hsB, hdiff, hnewA, hnewB, hgas, hA, hB, hT⟩

theorem txM_sound (w : Nat → BitVec 64) (UA UB : UpdateK) (AU : AcctUpdate)
    (hUA : UA.ok = true) (hUB : UB.ok = true) (hAU : AU.ok = true) :
    SlabSoundPub w (txM UA UB AU) (fun pub => pub.vals w)
      (fun pub => ∃ rest sr ka kb, TxConcl AU w pub rest sr ka kb) := by
  unfold txM
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w 28) ?_ (fun _ _ => ?_) ?_
  · intro pub s
    exact (NoPub.bind (txBody_noPub UA UB AU pub) fun _ => NoPub.pure _) s
  · simp only [SlabM.run_bind, SlabM.run_pure]
  · intro pub _
    exact (txBody_sound w UA UB AU hUA hUB hAU pub).step fun _ h =>
      SlabSound.pure w pub (P := fun r : WVec 28 => ∃ rest sr ka kb, TxConcl AU w r rest sr ka kb) h

theorem pubNat_drop8 (vs : List (BitVec 64)) (j : Nat) : pubNat (vs.drop 8) j = pubNat vs (j + 2) := by
  unfold pubNat
  rw [List.drop_drop]
  congr 3
  omega

/-- The openings a transfer's statement names: the token's account path before and after, the two
storage paths before and after their writes, the two slots, and the words before and after at each. -/
structure TxWit where
  Pa : Node
  Pa' : Node
  PA : Node
  PA' : Node
  PB : Node
  PB' : Node
  ka : U256
  kb : U256
  x : Nat
  a : Nat
  y : Nat
  b : Nat

/-- **The openings of a transfer between the state roots `r` and `r'`.** The token's account path
`Pa`, with root `r`, holds at `AU.key` the account with the storage root of `PA`, and replacing that
storage root by the root of `PB'` gives `Pa'`, with root `r'`. The storage path `PA` holds the word
`x` at slot `ka`, and writing `a` there gives `PA'`; the storage path `PB` has the root of `PA'`,
holds `y` at slot `kb`, and writing `b` there gives `PB'`. -/
structure TxOpen (AU : AcctUpdate) (r r' : Raw) (z : TxWit) : Prop where
  acct : Wf true z.Pa ∧ z.Pa.isStub = false ∧ z.Pa'.isStub = false ∧ rootOf z.Pa = r ∧ rootOf z.Pa' = r' ∧
    z.Pa.get AU.key = some (some (acctRLP AU.acct (rootOf z.PA))) ∧
    z.Pa.put AU.key (acctRLP AU.acct (rootOf z.PB')) = some z.Pa'
  slotA : Wf true z.PA ∧ z.PA.isStub = false ∧ z.PA.get (slotKey z.ka.toNat) = some (cell z.x) ∧
    z.PA.store (slotKey z.ka.toNat) z.a = some z.PA'
  slotB : Wf true z.PB ∧ z.PB.isStub = false ∧ rootOf z.PB = rootOf z.PA' ∧
    z.PB.get (slotKey z.kb.toNat) = some (cell z.y) ∧ z.PB.store (slotKey z.kb.toNat) z.b = some z.PB'

/-- What the run's part of a transfer's statement hashes: the storage paths' nodes (before each
write, and after the first, which the trie of the second is made of), the nodes of the storage trie
`ST`, the two slots' bytes, and the bytes of every slot the token's storage `st` holds a word at. -/
def txSeen (z : TxWit) (ST : Node) (st : Storage) : List Raw :=
  z.PA.nodes ++ z.PA'.nodes ++ z.PB.nodes ++ ST.nodes ++ [z.ka.toBytes, z.kb.toBytes] ++ StateHolds.slotBytes st

/-- **A transfer between the state roots `r` and `r'`** for the call words `call` (the sixteen words
of the call value, caller, amount and recipient, then the four of the gas the call starts with): the
openings `z` (`TxOpen`), and for every state trie `T` in Ethereum's shape with root `r`, either two of
the nodes `z.Pa` and `T` hash have one Keccak-256 digest, or `T` holds at `AU.key` the account with
`AU`'s nonce, balance and code hash and a storage root `S0`; and for every storage trie `ST` with root
`S0` and every frame running the deployed WETH9 bytes on `transfer` call data with those words over
the storage `ST` holds, under priced rules with net-metered `SSTORE`, not static, its storage as at
the transaction's start with none of its slots warm: either two of the byte strings of
`txSeen z ST` (with the frame's token storage) have one digest, or the run returns `1` having written
`z.a` at `z.ka` and `z.b` at `z.kb`, with exactly `transferGas` less gas and the refund counter it
found, and `r'` is the root of every state trie in Ethereum's shape holding `T`'s accounts with the
account at `AU.key` holding the root of the storage after the two writes. -/
def TxAtWith (AU : AcctUpdate) (r r' : Raw) (call : List (BitVec 64)) (z : TxWit) : Prop :=
  TxOpen AU r r' z ∧
  ∀ T : Node, CanonRoot 64 T → Vals T → rootOf T = r →
    Clash (z.Pa.nodes ++ T.nodes) ∨ ∃ S0 : Raw, T.get AU.key = some (some (acctRLP AU.acct S0)) ∧
      ∀ ST : Node, CanonRoot 64 ST → Vals ST → rootOf ST = S0 →
      ∀ ctx : CallContext, ctx.code = code → ∀ args : Bytes, args.length = 64 →
        ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args →
      Priced ctx.block.rules → ctx.block.rules.sstore.netMetering = true →
        ctx.block.rules.sstore.stipendSentry = true → ctx.isStatic = false →
      ∀ s : Frame.State, s.machine.stack = [] → s.machine.memory = .empty →
      StorageOf ST (storeOf ctx s) →
      (∀ k, origOf ctx s k = storeOf ctx s k) → (∀ k, (gaugeOf ctx s).warm k = false) →
      s.machine.gasLeft = pubNat call 4 →
      pubNat call 0 = ctx.value.toNat → pubNat call 1 = ctx.caller.toU256.toNat →
      pubNat call 2 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat →
      pubNat call 3 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat →
        Clash (txSeen z ST (Jaune.State.get s.world.state ctx.recipient).storage) ∨
        ∃ e', Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
          storeOf ctx e' = applyPairs [(z.ka, Nat.toU256 z.a), (z.kb, Nat.toU256 z.b)] (storeOf ctx s) ∧
          e'.machine.gasLeft = pubNat call 4 - transferGas ∧
          e'.substate.refund = s.substate.refund ∧
          ∀ ST' : Node, CanonRoot 64 ST' →
            (∀ k, k.length = 64 → ST'.get k =
              readAfter [(slotKey z.ka.toNat, z.a), (slotKey z.kb.toNat, z.b)] ST.get k) →
          ∀ T' : Node, CanonRoot 64 T' →
            (∀ k, k.length = 64 → T'.get k =
              if k = AU.key then some (some (acctRLP AU.acct (rootOf ST'))) else T.get k) →
          rootOf T' = r'

/-- A transfer with some opening. A block retains the particular opening in `TxAtWith`. -/
def TxAt (AU : AcctUpdate) (r r' : Raw) (call : List (BitVec 64)) : Prop :=
  ∃ z : TxWit, TxAtWith AU r r' call z

/-- What an accepted transaction circuit says, for the account update `AU`: the statement of
`tx_root`, a transfer (`TxAt`) between public digest 0 (the state root before) and public digest 1
(after), for the call words after them: the call's value, caller, amount and recipient words (public
words 2-5), and the gas the call starts with (word 6). -/
def TxRoot (AU : AcctUpdate) (pubIo : List (BitVec 64)) : Prop :=
  TxAt AU (pubBytes pubIo 0) (pubBytes pubIo 1) (pubIo.drop 8)

/-- **One transfer between any two holders moves the state root as Ethereum does, and uses
exactly its gas.** If a witness satisfies `txCircuit UA UB AU` with public words `pubIo`, the witness
opens the token's account path under public digest 0 and the two storage paths of the transfer
(`TxOpen`), and for every state trie `T` in Ethereum's shape whose root is public digest 0: either
two of the nodes the account path and `T` hash have one Keccak-256 digest, or `T` holds at `AU.key`
the account with `AU`'s nonce, balance and code hash and a storage root `S0`; and for every storage
trie `ST` in Ethereum's shape with root `S0`, and every frame running the deployed WETH9 bytes on
`transfer` call data at its first instruction over the storage `ST` holds, whose call value, caller,
amount and recipient words are public words 2-5 and whose gas is public word 6: either two of the
byte strings `txSeen` lists (the storage paths' nodes, `ST`'s, the two slots, the slots the token's
storage holds words at) have one digest, or Jaune's run returns `1` with the two opened slots
written, leaves exactly `transferGas` (12,862) less gas and the refund counter it found, and public
digest 1 is the root of every state trie in Ethereum's shape holding `T`'s accounts with the account
at `AU.key` holding the root of that storage after the writes. The run does not halt exceptionally:
the circuit checks the gas word is at least 12,862.

Who discharges the hypotheses: `hUA`, `hUB`, `hAU` and the account key's shape are `decide` on
the shape; `hsat` is the proof's verification; `T` and the facts about it are the chain's state
at the published root; the rule facts (`Priced`, net metering, the stipend sentry) hold of every
fork from Berlin to Osaka; the frame facts say it is the transaction's call of the token: not
static, the token's storage as at the transaction's start, none of its slots warm (a transaction
without an access list naming them), and the gas the transaction left for the call.

A transfer has no witness when its two trie keys are equal (a holder paying itself), when an
amount leaves a balance unchanged (amount zero) or zero, or when a balance before is zero: those
price `SSTORE` differently and the circuit asks that they do not occur. -/
theorem tx_root (UA UB : UpdateK) (AU : AcctUpdate)
    (hUA : UA.ok = true) (hUB : UB.ok = true) (hAU : AU.ok = true)
    (hAk : AU.key.length = 64) (hAn : Nibs AU.key)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (txCircuit UA UB AU).Sat pubIo w) :
    TxRoot AU pubIo := by
  obtain ⟨hpub, rest, sr, ka, kb, ⟨hpath, hkA, hkB, hsA, hsB, hdiff, hnewA, hnewB, hgasC, hcA, hcB, hcT⟩⟩ :=
    SlabM.run_sound (txM_sound w UA UB AU hUA hUB hAU) hsat
  generalize ((txM UA UB AU).run SlabSt.empty).1 = pub at hpub hpath hkA hkB hsA hsB hnewA hnewB hgasC hcA hcB hcT
  have hpubIo : pubIo = pub.words.map (·.val w) := hpub
  subst hpubIo
  have hpl := pub.len_eq
  have hsl := sr.len_eq
  have hexl := exWords_length pub rest
  simp only [vecA, vecB, vecT] at hcA hcB hcT
  have hexv : ∀ i, linsVal w ((seg (exWords pub.words rest.words) (4 * i) 4).map (·.lin)) = pubNat ((exWords pub.words rest.words).map (·.val w)) i := linsVal_seg w _
  -- the trie keys are the keys of the slots the execution reads
  have hxa : (u256Of (((seg (exWords pub.words rest.words) 16 4).map (·.lin)).map (·.eval w))).toNat = pubNat ((exWords pub.words rest.words).map (·.val w)) 4 :=
    ((holds_u256Of w _ (by simp [seg_length _ _ _ (show 16 + 4 ≤ (exWords pub.words rest.words).length by omega)])).2).symm.trans (hexv 4)
  have hxb : (u256Of (((seg (exWords pub.words rest.words) 20 4).map (·.lin)).map (·.eval w))).toNat = pubNat ((exWords pub.words rest.words).map (·.val w)) 5 :=
    ((holds_u256Of w _ (by simp [seg_length _ _ _ (show 20 + 4 ≤ (exWords pub.words rest.words).length by omega)])).2).symm.trans (hexv 5)
  have hKA : keyNibs (wordBytes w ka.indices) = slotKey (pubNat ((exWords pub.words rest.words).map (·.val w)) 4) := by
    rw [hkA, ← TrieKey.slotKey_eq, hxa]
  have hKB : keyNibs (wordBytes w kb.indices) = slotKey (pubNat ((exWords pub.words rest.words).map (·.val w)) 5) := by
    rw [hkB, ← TrieKey.slotKey_eq, hxb]
  have hla : (slotKey (pubNat ((exWords pub.words rest.words).map (·.val w)) 4)).length = 64 := by
    rw [← hKA, TrieKey.keyNibs_length, wordBytes_length]; simp [WVec.indices, ka.len_eq]
  have hlb : (slotKey (pubNat ((exWords pub.words rest.words).map (·.val w)) 5)).length = 64 := by
    rw [← hKB, TrieKey.keyNibs_length, wordBytes_length]; simp [WVec.indices, kb.len_eq]
  have hna : Nibs (slotKey (pubNat ((exWords pub.words rest.words).map (·.val w)) 4)) := hKA ▸ TrieKey.keyNibs_nibs _
  have hnb : Nibs (slotKey (pubNat ((exWords pub.words rest.words).map (·.val w)) 5)) := hKB ▸ TrieKey.keyNibs_nibs _
  have hab : slotKey (pubNat ((exWords pub.words rest.words).map (·.val w)) 5) ≠ slotKey (pubNat ((exWords pub.words rest.words).map (·.val w)) 4) := by
    rw [← hKA, ← hKB]
    exact fun h => hdiff (TrieKey.keyNibs_inj h).symm
  -- each write key is the read key
  have hsame : ∀ o o' : Nat, o < 13 → o' < 13 →
      (∀ r ∈ sameRows (seg (exWords pub.words rest.words) (4 * o) 4) (seg (exWords pub.words rest.words) (4 * o') 4), r.Sat w) →
      pubNat ((exWords pub.words rest.words).map (·.val w)) o = pubNat ((exWords pub.words rest.words).map (·.val w)) o' := by
    intro o o' ho ho' h
    have := eqRows_vals w _ _ (by rw [seg_length _ _ _ (by omega), seg_length _ _ _ (by omega)]) h
    rw [pubNat, pubNat, ← seg_val, ← seg_val, this]
  have k8 := hsame 8 4 (by decide) (by decide) hsA
  have k10 := hsame 10 5 (by decide) (by decide) hsB
  -- the account
  obtain ⟨Pa, Pa', hwfa, hsta, hsta', hra, hga, hpa, hra'⟩ := hcT
  obtain ⟨t0, t1, t2, t3⟩ := vec16_parts (seg pub.words 0 4) (seg pub.words 4 4) (seg sr.words 0 4)
    (seg sr.words 8 4) (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega))
    (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega))
  rw [t0] at hra; rw [t2] at hga; rw [t3] at hpa; rw [t1] at hra'
  have hR0 : wordBytes w ((seg pub.words 0 4).map (·.idx)) = pubBytes (pub.words.map (·.val w)) 0 :=
    wordBytes_seg w pub.words 0
  have hR1 : wordBytes w ((seg pub.words 4 4).map (·.idx)) = pubBytes (pub.words.map (·.val w)) 1 :=
    wordBytes_seg w pub.words 1
  -- storage write A
  obtain ⟨PA, PA', hwfA, hstA, hrA, hgA, hwA, hrA', hzA, hzA'⟩ := hcA
  obtain ⟨a0, a1, a2, a3⟩ := vec16_parts (seg sr.words 0 4) (seg sr.words 4 4)
    (seg (exWords pub.words rest.words) 24 4) (seg (exWords pub.words rest.words) 36 4)
    (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega))
    (seg_length _ _ _ (by omega))
  rw [a0] at hrA; rw [a1] at hrA'
  simp only [chunk, show 4 * 2 = 8 from rfl, show 4 * 3 = 12 from rfl] at hgA hwA hzA hzA'
  rw [a2] at hgA hzA; rw [a3] at hwA hzA'
  rw [(hexv 6 : linsVal w ((seg (exWords pub.words rest.words) 24 4).map (·.lin)) = _)] at hzA
  rw [(hexv 9 : linsVal w ((seg (exWords pub.words rest.words) 36 4).map (·.lin)) = _)] at hzA'
  rw [(hexv 6 : linsVal w ((seg (exWords pub.words rest.words) 24 4).map (·.lin)) = _), hKA] at hgA
  rw [(hexv 9 : linsVal w ((seg (exWords pub.words rest.words) 36 4).map (·.lin)) = _), hKA] at hwA
  -- storage write B
  obtain ⟨PB, PB', hwfB, hstB, hrB, hgB, hwB, hrB', hzB, hzB'⟩ := hcB
  obtain ⟨b0, b1, b2, b3⟩ := vec16_parts (seg sr.words 4 4) (seg sr.words 8 4)
    (seg (exWords pub.words rest.words) 28 4) (seg (exWords pub.words rest.words) 44 4)
    (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega))
    (seg_length _ _ _ (by omega))
  rw [b0] at hrB; rw [b1] at hrB'
  simp only [chunk, show 4 * 2 = 8 from rfl, show 4 * 3 = 12 from rfl] at hgB hwB hzB hzB'
  rw [b2] at hgB hzB; rw [b3] at hwB hzB'
  rw [(hexv 7 : linsVal w ((seg (exWords pub.words rest.words) 28 4).map (·.lin)) = _)] at hzB
  rw [(hexv 11 : linsVal w ((seg (exWords pub.words rest.words) 44 4).map (·.lin)) = _)] at hzB'
  rw [(hexv 7 : linsVal w ((seg (exWords pub.words rest.words) 28 4).map (·.lin)) = _), hKB] at hgB
  rw [(hexv 11 : linsVal w ((seg (exWords pub.words rest.words) 44 4).map (·.lin)) = _), hKB] at hwB
  have hEl : (exWords pub.words rest.words).length = transferSpec.size := by
    rw [transferSpec_size]; exact hexl
  generalize hEV : (exWords pub.words rest.words).map (·.val w) = EV at *
  -- the values each write changes, and the keys
  have hne : ∀ i j, i < 13 → j < 13 → ((seg (exWords pub.words rest.words) (4 * i) 4).map (·.lin)).map (·.eval w) ≠
      ((seg (exWords pub.words rest.words) (4 * j) 4).map (·.lin)).map (·.eval w) → pubNat EV i ≠ pubNat EV j := by
    intro i j hi hj hd heq
    apply hd
    simp only [List.map_map, Function.comp_def, WWord.eval_lin]
    have li : ((seg (exWords pub.words rest.words) (4 * i) 4).map (·.val w)).length = 4 := by
      simp [seg_length _ _ _ (show 4 * i + 4 ≤ (exWords pub.words rest.words).length by omega)]
    have lj : ((seg (exWords pub.words rest.words) (4 * j) 4).map (·.val w)).length = 4 := by
      simp [seg_length _ _ _ (show 4 * j + 4 ≤ (exWords pub.words rest.words).length by omega)]
    refine natLE_inj (li.trans lj.symm) ?_
    rw [seg_val, seg_val, hEV]; exact heq
  have hnA : pubNat EV 9 ≠ pubNat EV 6 := hne 9 6 (by decide) (by decide) hnewA
  have hnB : pubNat EV 11 ≠ pubNat EV 7 := hne 11 7 (by decide) (by decide) hnewB
  have hkeys : Nat.toU256 (pubNat EV 5) ≠ Nat.toU256 (pubNat EV 4) := by
    intro h
    apply hab
    rw [← U256.toNat_toU256_of_lt (pubNat_lt EV 5), ← U256.toNat_toU256_of_lt (pubNat_lt EV 4), h]
  have hka := U256.toNat_toU256_of_lt (pubNat_lt EV 4)
  have hkb := U256.toNat_toU256_of_lt (pubNat_lt EV 5)
  have cellA : PA.get (slotKey (Nat.toU256 (pubNat EV 4)).toNat) = some (cell (pubNat EV 6)) := by
    rw [hka, hgA]; unfold cell; rw [if_neg hzA]
  have cellB : PB.get (slotKey (Nat.toU256 (pubNat EV 5)).toNat) = some (cell (pubNat EV 7)) := by
    rw [hkb, hgB]; unfold cell; rw [if_neg hzB]
  have stA : PA.store (slotKey (Nat.toU256 (pubNat EV 4)).toNat) (pubNat EV 9) = some PA' := by
    rw [hka]; exact store_of_storeAll hwA
  have stB : PB.store (slotKey (Nat.toU256 (pubNat EV 5)).toNat) (pubNat EV 11) = some PB' := by
    rw [hkb]; exact store_of_storeAll hwB
  have gPa : Pa.get AU.key = some (some (acctRLP AU.acct (rootOf PA))) := by rw [hrA]; exact hga
  have pPa : Pa.put AU.key (acctRLP AU.acct (rootOf PB')) = some Pa' := by rw [hrB']; exact hpa
  unfold TxRoot TxAt TxAtWith
  refine ⟨⟨Pa, Pa', PA, PA', PB, PB', Nat.toU256 (pubNat EV 4), Nat.toU256 (pubNat EV 5), pubNat EV 6, pubNat EV 9,
      pubNat EV 7, pubNat EV 11⟩,
    ⟨⟨hwfa, hsta, hsta', hra.trans hR0, hra'.trans hR1, gPa, pPa⟩, ⟨hwfA, hstA, cellA, stA⟩,
      ⟨hwfB, hstB, hrB.trans hrA'.symm, cellB, stB⟩⟩, fun T hT hv hroot => ?_⟩
  rcases put_root hwfa hsta hsta' hT hv ((hra.trans hR0).trans hroot.symm) hAk hAn hga hpa with
    hcl | ⟨hTget, hTroot⟩
  · exact .inl hcl
  refine .inr ⟨_, hTget, fun ST hST hSv hSr ctx hcode args hargs hcd hpr hnet hsen hstat s hs hm hstore horig hcold hG
    hvalue hcaller hwad hto => ?_⟩
  have d0 : pubNat ((pub.words.map (·.val w)).drop 8) 0 = pubNat (pub.words.map (·.val w)) 2 := pubNat_drop8 _ 0
  have d1 : pubNat ((pub.words.map (·.val w)).drop 8) 1 = pubNat (pub.words.map (·.val w)) 3 := pubNat_drop8 _ 1
  have d2 : pubNat ((pub.words.map (·.val w)).drop 8) 2 = pubNat (pub.words.map (·.val w)) 4 := pubNat_drop8 _ 2
  have d3 : pubNat ((pub.words.map (·.val w)).drop 8) 3 = pubNat (pub.words.map (·.val w)) 5 := pubNat_drop8 _ 3
  have d4 : pubNat ((pub.words.map (·.val w)).drop 8) 4 = pubNat (pub.words.map (·.val w)) 6 := pubNat_drop8 _ 4
  rw [d4] at hG; rw [d0] at hvalue; rw [d1] at hcaller; rw [d2] at hwad; rw [d3] at hto
  by_cases hcol : Clash (PA.nodes ++ PA'.nodes ++ PB.nodes ++ ST.nodes ++
      [(Nat.toU256 (pubNat EV 4)).toBytes, (Nat.toU256 (pubNat EV 5)).toBytes] ++
      StateHolds.slotBytes (Jaune.State.get s.world.state ctx.recipient).storage)
  · exact .inl hcol
  right
  have inQ : ∀ x, x ∈ PA.nodes ∨ x ∈ PA'.nodes ∨ x ∈ PB.nodes ∨ x ∈ ST.nodes ∨
      x = (Nat.toU256 (pubNat EV 4)).toBytes ∨ x = (Nat.toU256 (pubNat EV 5)).toBytes ∨
      x ∈ StateHolds.slotBytes (Jaune.State.get s.world.state ctx.recipient).storage →
      x ∈ PA.nodes ++ PA'.nodes ++ PB.nodes ++ ST.nodes ++
        [(Nat.toU256 (pubNat EV 4)).toBytes, (Nat.toU256 (pubNat EV 5)).toBytes] ++
        StateHolds.slotBytes (Jaune.State.get s.world.state ctx.recipient).storage := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
    rcases hx with h | h | h | h | h | h | h <;> simp [h]
  generalize PA.nodes ++ PA'.nodes ++ PB.nodes ++ ST.nodes ++
      [(Nat.toU256 (pubNat EV 4)).toBytes, (Nat.toU256 (pubNat EV 5)).toBytes] ++
      StateHolds.slotBytes (Jaune.State.get s.world.state ctx.recipient).storage = Q at hcol inQ
  have nodesQ : ∀ A B : Node, (∀ x ∈ A.nodes, x ∈ Q) → (∀ x ∈ B.nodes, x ∈ Q) → ¬ Clash (A.nodes ++ B.nodes) :=
    fun A B hA hB c => hcol (c.mono fun x hx => (List.mem_append.mp hx).elim (hA x) (hB x))
  have qPA : ∀ x ∈ PA.nodes, x ∈ Q := fun x hx => inQ x (.inl hx)
  have qPA' : ∀ x ∈ PA'.nodes, x ∈ Q := fun x hx => inQ x (.inr (.inl hx))
  have qPB : ∀ x ∈ PB.nodes, x ∈ Q := fun x hx => inQ x (.inr (.inr (.inl hx)))
  have qST : ∀ x ∈ ST.nodes, x ∈ Q := fun x hx => inQ x (.inr (.inr (.inr (.inl hx))))
  have qka : (Nat.toU256 (pubNat EV 4)).toBytes ∈ Q := inQ _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  have qkb : (Nat.toU256 (pubNat EV 5)).toBytes ∈ Q := inQ _ (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  have qslots : ∀ y, storeOf ctx s y ≠ 0 → y.toBytes ∈ Q := fun y hy =>
    inQ _ (.inr (.inr (.inr (.inr (.inr (.inr
      (StateHolds.mem_slotBytes (st := (Jaune.State.get s.world.state ctx.recipient).storage) hy)))))))
  -- storage write A, on `ST`
  have hrAS : rootOf PA = rootOf ST := hrA.trans hSr.symm
  rcases write_root hwfA hstA hST hSv hrAS hla hna hgA hwA with hcl | ⟨hSTa, hrootA⟩
  · exact absurd hcl (nodesQ _ _ qPA qST)
  have hrefA : Refines PA ST :=
    (refines_of_root hwfA (canonRoot_wf hST (by decide) hSv) hstA hrAS).resolve_right (nodesQ _ _ qPA qST)
  -- the trie after write A, made of `PA'`'s nodes and `ST`'s
  obtain ⟨T1, hT1s, _, hT1g⟩ := store_shaped (canonRoot_shaped hST) hla hna (pubNat EV 9)
  have hT1c : CanonRoot 64 T1 := store_canonRoot hST hla hna hT1s
  have hT1v : Vals T1 := vals_store (canonRoot_shaped hST) hSv hla hna (pubNat_lt _ _) hT1s
  have hT1r : rootOf T1 = rootOf PA' := hrootA T1 hT1c fun k hk => by rw [hT1g k hk, readAfter_one]
  have qT1 : ∀ x ∈ T1.nodes, x ∈ Q := fun x hx =>
    (nodes_store hrefA hzA' (store_of_storeAll hwA) hT1s x hx).elim (qPA' x) (qST x)
  -- storage write B, on `T1`
  rcases write_root hwfB hstB hT1c hT1v (hrB.trans (hrA'.symm.trans hT1r.symm)) hlb hnb hgB hwB with
    hcl | ⟨hT1b, hrootB⟩
  · exact absurd hcl (nodesQ _ _ qPB qT1)
  have hSTb : ST.get (slotKey (pubNat EV 5)) = some (some (rlpBytes (beBytes (pubNat EV 7)))) := by
    rw [← hT1b, hT1g _ hlb, if_neg hab]
  -- the run
  have hreadA : (storeOf ctx s (Nat.toU256 (pubNat EV 4))).toNat = pubNat EV 6 := by
    refine read_of_get hstore hcol qslots qka (pubNat_lt _ _) ?_
    rw [hka]; exact hSTa
  have hreadB : (storeOf ctx s (Nat.toU256 (pubNat EV 5))).toNat = pubNat EV 7 := by
    refine read_of_get hstore hcol qslots qkb (pubNat_lt _ _) ?_
    rw [hkb]; exact hSTb
  have hgas : 8662 + 2100 + 2100 ≤ s.machine.gasLeft := by
    rw [hG, ← (linsVal_seg w pub.words 6 : linsVal w ((seg pub.words (4 * 6) 4).map (·.lin)) = _)]
    exact hgasC
  obtain ⟨e', hrun, hst, hgl, href⟩ := transfer_of_gas (exWords pub.words rest.words) hEl EV hEV hpath ctx hcode args hargs hcd s hs hm
    (by rw [← hEV]; exact (ex_pubNat w pub.words rest.words hpl 0 (by decide)).trans hvalue)
    (by rw [← hEV]; exact (ex_pubNat w pub.words rest.words hpl 1 (by decide)).trans hcaller)
    (by rw [← hEV]; exact (ex_pubNat w pub.words rest.words hpl 2 (by decide)).trans hwad)
    (by rw [← hEV]; exact (ex_pubNat w pub.words rest.words hpl 3 (by decide)).trans hto) hreadA hreadB
    hpr hnet hsen hstat hkeys k8 k10 (horig _) (horig _) hzA hzB hnA hnB hzA' hzB' 2100 2100
    (by rw [hcold]; rfl) (by rw [hcold]; rfl) hgas
  refine ⟨e', hrun, by rw [hst, k8, k10], by rw [hgl, hG, d4]; rfl, href, fun ST' hST' hST'g T' hT' hT'g => ?_⟩
  try dsimp only at hST'g
  have hS2 : rootOf ST' = rootOf PB' := (hrootB ST' hST' fun k hk => by
    rw [hST'g k hk, readAfter_two, readAfter_one, readAfter_one, readAfter_one, hT1g k hk, hka, hkb])
  rw [hR1.symm, ← hra']
  exact hTroot T' hT' fun k hk => by rw [hT'g k hk, hS2, hrB']

#assert_std_axioms tx_root

end Keyed

/-! ## Instances -/

/-- The token's account under two full branches of the state trie, with `acctDeep`'s nonce,
balance and code hash: the account of the fixture-scale transaction, whose recorded transfer
has no account proof. -/
def acctShallow : AcctUpdate :=
  { levels := Weth9Trie.acctDeep.levels.take 2, leaf := (Weth9Trie.addrKey Weth9Trie.weth9Address).drop 2,
    acct := Weth9Trie.acctDeep.acct }

set_option maxRecDepth 100000 in
theorem acctShallow_ok : acctShallow.ok = true ∧ acctShallow.key.length = 64 ∧ Nibs acctShallow.key := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have : acctShallow.key.all (· < 16) = true := by decide +kernel
  simpa [Nibs] using this

set_option maxRecDepth 100000 in
theorem acctDeep_facts : Weth9Trie.acctDeep.key.length = 64 ∧ Nibs Weth9Trie.acctDeep.key := by
  refine ⟨by decide +kernel, ?_⟩
  have : Weth9Trie.acctDeep.key.all (· < 16) = true := by decide +kernel
  simpa [Nibs] using this


/-- The storage path of the fixture's token: one branch holding the two balances. -/
def fixShape : TrieKey.UpdateK := ⟨[Weth9Trie.kidsAB], 8, 8⟩

/-- A storage path at mainnet depth: six full branches. -/
def deepShape : TrieKey.UpdateK := ⟨List.replicate 6 (List.replicate 16 true), 8, 8⟩

set_option maxRecDepth 100000 in
theorem shapes_ok : fixShape.ok = true ∧ deepShape.ok = true := by
  refine ⟨by decide +kernel, by decide +kernel⟩

/-- The recorded transfer's circuit: storage paths of one branch, the account under two. -/
def fixTx : SlabCircuit := txCircuit fixShape fixShape acctShallow

/-- The transfer at mainnet depth: both balances under six full branches, the account under
seven. -/
def deepTx : SlabCircuit := txCircuit deepShape deepShape Weth9Trie.acctDeep

/-- `tx_root` for `fixTx`. -/
theorem fixTx_root {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : fixTx.Sat pubIo w) :
    TxRoot acctShallow pubIo :=
  tx_root _ _ _ shapes_ok.1 shapes_ok.1 acctShallow_ok.1 acctShallow_ok.2.1 acctShallow_ok.2.2 hsat

/-- `tx_root` for `deepTx`. -/
theorem deepTx_root {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : deepTx.Sat pubIo w) :
    TxRoot Weth9Trie.acctDeep pubIo :=
  tx_root _ _ _ shapes_ok.2 shapes_ok.2 Weth9Trie.acctDeep_ok acctDeep_facts.1 acctDeep_facts.2 hsat

#assert_std_axioms fixTx_root deepTx_root

#assert_std_axioms slotKey_len storageOf_get readAfter_one readAfter_two shaped_get_length vals_store beBytes_inj read_of_get
  store_of_storeAll nodes_store seg_length transferSpec_size exWords_length wordBytes_seg chunk_seg linsVal_seg four vec16_parts
  ex_pubNat seg_val slotKeyW_noPub slotKeyW_sound keysDifferW_noPub wvec4 keysDifferW_sound natLE_inj zip_xor_zero differW_noPub
  differW_sound linsVal_constLins atLeastW_noPub atLeastW_sound txBody_noPub txBody_sound txM_sound pubNat_drop8 acctShallow_ok
  acctDeep_facts shapes_ok

end Dreggference.Evm.Weth9Tx
