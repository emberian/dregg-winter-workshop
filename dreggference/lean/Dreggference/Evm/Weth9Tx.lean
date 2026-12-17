-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.Weth9Prove
import Dreggference.Evm.Weth9Trie

/-!
# A WETH9 transfer as one statement about the state root

`txCircuit` is one circuit for one `transfer`: the execution path of `Weth9.transferCircuit`,
the two storage writes of `TrieCircuit.updateCircuit` and the token's account update of
`TrieCircuit.acctCircuit`, over one witness. Its 24 public words are the state root before
(words 0-3) and after (4-7) and the transfer's call value, caller, amount and recipient words
(8-23); the storage roots, the balances read and written and the keys are private words the
pieces share. Rows tie the execution's read and write keys to the slots `sa` and `sb` whose
trie keys the update shapes open.

`tx_root`: for every state trie in Ethereum's shape whose root is public word 0, either
Keccak-256 has a collision, or the trie holds at the account's key the account with the kept
nonce, balance and code hash and some storage root `S0`, and for every storage trie with root
`S0` and every frame running the deployed WETH9 bytes on `transfer` call data over that
storage, with the published call words, the run halts exceptionally, or returns `1` having
written two balances, and the state root after is the root of every state trie holding the
same accounts with that account's storage root replaced by the root of the storage after the
writes. The state roots are the only state the statement takes in.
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

/-- `ST` is the storage trie of the storage `st`: every slot's word is held at the slot's key. -/
def StorageOf (ST : Node) (st : U256 → U256) : Prop :=
  ∀ slot : U256, ST.get (slotKey slot.toNat) = some (cell (st slot).toNat)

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

/-- A storage trie holding a nonzero word `x` at a slot's key reads `x` there. -/
theorem read_of_get {ST : Node} {st : U256 → U256} (hST : StorageOf ST st) (slot : U256) {x : Nat}
    (hx : x < 2 ^ 256) (hg : ST.get (slotKey slot.toNat) = some (some (rlpBytes (beBytes x)))) :
    (st slot).toNat = x := by
  have h := hST slot
  rw [hg] at h
  unfold cell at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    exact beBytes_inj h.symm (U256.toNat_lt _) hx

/-! ## Little-endian limbs of a constant -/

/-- The four little-endian limbs of a natural. -/
def limbsBV (n : Nat) : List (BitVec 64) := (List.range 4).map fun i => BitVec.ofNat 64 (n / 2 ^ (64 * i))

theorem natLE_limbsBV (n : Nat) (hn : n < 2 ^ 256) : natLE (limbsBV n) = n := by
  simp only [limbsBV, List.range, List.range.loop, List.map, natLE, BitVec.toNat_ofNat]
  simp only [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl,
    show (2 : Nat) ^ (64 * 0) = 1 from rfl, show (2 : Nat) ^ (64 * 1) = 18446744073709551616 from rfl,
    show (2 : Nat) ^ (64 * 2) = 340282366920938463463374607431768211456 from rfl,
    show (2 : Nat) ^ (64 * 3) = 6277101735386680763835789423207666416102355444464034512896 from rfl]
  rw [show (2 : Nat) ^ 256 =
    115792089237316195423570985008687907853269984665640564039457584007913129639936 from rfl] at hn
  omega

/-- Rows saying the four words `ws` are the limbs of `n`. -/
def constRows (ws : List WWord) (n : Nat) : List SlabAndRow :=
  List.zipWith SlabAndRow.eqLin (ws.map (·.lin)) ((limbsBV n).map SlabLin.const)

theorem constRows_val (w : Nat → BitVec 64) (ws : List WWord) (hl : ws.length = 4) (n : Nat)
    (hn : n < 2 ^ 256) (h : ∀ r ∈ constRows ws n, r.Sat w) :
    natLE (ws.map (·.val w)) = n := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ws = [a, b, c, d] := by
    match ws, hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  simp only [constRows, limbsBV, List.range, List.range.loop, List.map, List.zipWith,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  simp only [eqLin_sat_iff, WWord.eval_lin, eval_const] at h
  rw [← natLE_limbsBV n hn]
  obtain ⟨ha, hb, hc, hd⟩ := h
  simp only [List.map, limbsBV, List.range, List.range.loop, ha, hb, hc, hd]

/-! ## The circuit -/

/-- Words `i ..< i + n` of `ws`. -/
def seg (ws : List WWord) (i n : Nat) : List WWord := (ws.drop i).take n

theorem seg_length (ws : List WWord) (i n : Nat) (h : i + n ≤ ws.length) : (seg ws i n).length = n := by
  simp [seg]; omega

set_option maxRecDepth 100000 in
theorem transferSpec_size : transferSpec.size = 52 := by decide +kernel

/-- The execution's words: the 16 call words (public words 8-23), then the keys, the words
read, the writes and the returned word. -/
def exWords (pub rest : List WWord) : List WWord := pub.drop 8 ++ rest

/-- The words of the transfer path's statement, in `transferSpec`'s order. -/
def exVec (pub : WVec 24) (rest : WVec 36) : WVec transferSpec.size :=
  ⟨exWords pub.words rest.words, by rw [transferSpec_size]; simp [exWords, pub.len_eq, rest.len_eq]⟩

/-- The transfer path's rows (`lowerPath` after its public words). -/
def pathBody (P : PathSpec) (pub : WVec P.size) : SlabM (WVec P.size) := do
  let ins1 ← keccakPass (mkIns pub.words 0 P.plan.base) P.plan.keccaks
  checkOuts ins1 ((mkLoads pub.words P.plan.base.length (P.plan.base.length + P.plan.loads.length)
    P.plan.loads).map fun (k, kc, _) => (k, kc))
  checkConds (ins1 ++ loadIns (mkLoads pub.words P.plan.base.length
    (P.plan.base.length + P.plan.loads.length) P.plan.loads)) P.conds
  checkOuts (ins1 ++ loadIns (mkLoads pub.words P.plan.base.length
    (P.plan.base.length + P.plan.loads.length) P.plan.loads))
    (mkIns pub.words (P.plan.base.length + 2 * P.plan.loads.length) P.outs)
  return pub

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
def vecT (pub sr : List WWord) (hp : pub.length = 24) (hsr : sr.length = 12) : WVec 16 :=
  vec16 (seg pub 0 4) (seg pub 4 4) (seg sr 0 4) (seg sr 8 4) (seg_length _ _ _ (by omega))
    (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega))

/-- The execution's read keys (words 16-19, 20-23) and write keys (32-35, 40-43) are the slots
`sa` and `sb`. -/
def keyRows (ex : List WWord) (sa sb : Nat) : List SlabAndRow :=
  constRows (seg ex 16 4) sa ++ constRows (seg ex 32 4) sa ++ constRows (seg ex 20 4) sb ++
    constRows (seg ex 40 4) sb

theorem exWords_length (pub : WVec 24) (rest : WVec 36) : (exWords pub.words rest.words).length = 52 := by
  simp [exWords, pub.len_eq, rest.len_eq]

/-- The rows after the public words. Every word the prover chooses comes first, after the 24
public words: the execution's 36 words, the three storage roots, then the stub digests of write
A, write B and the account; every later word is defined by a row. -/
def txBody (UA UB : Update) (AU : AcctUpdate) (sa sb : Nat) (pub : WVec 24) : SlabM Unit := do
  let rest ← allocPrivVec 36
  let sr ← allocPrivVec 12
  let stA ← allocPrivVec (64 * UA.levels.length)
  let stB ← allocPrivVec (64 * UB.levels.length)
  let stT ← allocPrivVec (64 * AU.levels.length)
  let _ ← pathBody transferSpec (exVec pub rest)
  updateBody UA (vecA _ _ (exWords_length pub rest) sr.len_eq) stA
  updateBody UB (vecB _ _ (exWords_length pub rest) sr.len_eq) stB
  acctBodyW AU (vecT _ _ pub.len_eq sr.len_eq) stT
  emitRows (keyRows (exWords pub.words rest.words) sa sb)

def txM (UA UB : Update) (AU : AcctUpdate) (sa sb : Nat) : SlabM (WVec 24) := do
  let pub ← allocPubVec 24
  txBody UA UB AU sa sb pub
  return pub

def txCircuit (UA UB : Update) (AU : AcctUpdate) (sa sb : Nat) : SlabCircuit :=
  SlabM.build (txM UA UB AU sa sb)

/-! ## Soundness of the circuit -/

/-- What the pieces conclude, on the private words `rest` (the execution's) and `sr` (the
storage roots). -/
structure TxConcl (UA UB : Update) (AU : AcctUpdate) (sa sb : Nat) (w : Nat → BitVec 64)
    (pub : WVec 24) (rest : WVec 36) (sr : WVec 12) : Prop where
  path : ∀ env, PathHyp w env transferSpec (exWords pub.words rest.words) →
    PathConcl w env transferSpec (exWords pub.words rest.words)
  updA : UpdateConcl UA w (vecA _ _ (exWords_length pub rest) sr.len_eq).words
  updB : UpdateConcl UB w (vecB _ _ (exWords_length pub rest) sr.len_eq).words
  acct : AcctConcl AU w (vecT _ _ pub.len_eq sr.len_eq).words
  keys : ∀ r ∈ keyRows (exWords pub.words rest.words) sa sb, r.Sat w

theorem pathBody_noPub (P : PathSpec) (pub : WVec P.size) : NoPub (pathBody P pub) :=
  NoPub.bind (keccakPass_noPub _ _) fun _ => NoPub.bind (checkOuts_noPub _ _) fun _ =>
    NoPub.bind (checkConds_noPub _ _) fun _ => NoPub.bind (checkOuts_noPub _ _) fun _ => NoPub.pure _

theorem txBody_noPub (UA UB : Update) (AU : AcctUpdate) (sa sb : Nat) (pub : WVec 24) :
    NoPub (txBody UA UB AU sa sb pub) := by
  unfold txBody
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (pathBody_noPub _ _) fun _ => ?_
  refine NoPub.bind (updateBody_noPub _ _ _) fun _ => ?_
  refine NoPub.bind (updateBody_noPub _ _ _) fun _ => ?_
  refine NoPub.bind (acctBodyW_noPub _ _ _) fun _ => ?_
  exact NoPub.of fun _ => rfl

theorem txBody_sound (w : Nat → BitVec 64) (UA UB : Update) (AU : AcctUpdate) (sa sb : Nat)
    (hUA : UA.ok = true) (hUB : UB.ok = true) (hAU : AU.ok = true) (pub : WVec 24) :
    SlabSound w (txBody UA UB AU sa sb pub)
      (fun _ => ∃ rest sr, TxConcl UA UB AU sa sb w pub rest sr) := by
  unfold txBody
  apply (allocPrivVec_sound w _).step; intro rest _
  apply (allocPrivVec_sound w _).step; intro sr _
  apply (allocPrivVec_sound w _).step; intro stA _
  apply (allocPrivVec_sound w _).step; intro stB _
  apply (allocPrivVec_sound w _).step; intro stT _
  apply (SlabSound.forall_imp fun env hyp =>
    lowerPath_body_sound w transferSpec transferSpec_ok (exVec pub rest) env hyp).step
  intro _ hpath
  apply (updateBody_sound w UA hUA _ stA).step; intro _ hA
  apply (updateBody_sound w UB hUB _ stB).step; intro _ hB
  apply (acctBodyW_sound w AU hAU _ stT).step; intro _ hT
  refine (emitRows_sound w _).weaken fun _ hk => ⟨rest, sr, hpath, hA, hB, hT, hk⟩

theorem txM_sound (w : Nat → BitVec 64) (UA UB : Update) (AU : AcctUpdate) (sa sb : Nat)
    (hUA : UA.ok = true) (hUB : UB.ok = true) (hAU : AU.ok = true) :
    SlabSoundPub w (txM UA UB AU sa sb) (fun pub => pub.vals w)
      (fun pub => ∃ rest sr, TxConcl UA UB AU sa sb w pub rest sr) := by
  unfold txM
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w 24) ?_ (fun _ _ => ?_) ?_
  · intro pub s
    exact (NoPub.bind (txBody_noPub UA UB AU sa sb pub) fun _ => NoPub.pure _) s
  · simp only [SlabM.run_bind, SlabM.run_pure]
  · intro pub _
    exact (txBody_sound w UA UB AU sa sb hUA hUB hAU pub).step fun _ h =>
      SlabSound.pure w pub (P := fun r : WVec 24 => ∃ rest sr, TxConcl UA UB AU sa sb w r rest sr) h

/-! ## The statement -/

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
theorem ex_pubNat (w : Nat → BitVec 64) (pub rest : List WWord) (hp : pub.length = 24) (j : Nat)
    (hj : j < 4) : pubNat ((exWords pub rest).map (·.val w)) j = pubNat (pub.map (·.val w)) (j + 2) := by
  unfold pubNat exWords
  rw [List.map_append, List.drop_append_of_le_length (by simp; omega),
    List.take_append_of_le_length (by simp; omega)]
  simp only [List.map_drop, List.drop_drop]
  congr 3
  omega

theorem seg_val (w : Nat → BitVec 64) (ws : List WWord) (i : Nat) :
    (seg ws (4 * i) 4).map (·.val w) = ((ws.map (·.val w)).drop (4 * i)).take 4 := by
  simp [seg, List.map_take, List.map_drop]

theorem natLE_lt : ∀ xs : List (BitVec 64), natLE xs < 2 ^ (64 * xs.length)
  | [] => by simp [natLE]
  | x :: xs => by
    have ih := natLE_lt xs
    have hx : x.toNat < 18446744073709551616 := x.isLt
    show x.toNat + 2 ^ 64 * natLE xs < 2 ^ (64 * (xs.length + 1))
    rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    generalize 2 ^ (64 * xs.length) = A at ih ⊢
    rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
    omega

theorem pubNat_lt (vs : List (BitVec 64)) (i : Nat) : pubNat vs i < 2 ^ 256 := by
  unfold pubNat
  have h := natLE_lt ((vs.drop (4 * i)).take 4)
  have hl : 64 * ((vs.drop (4 * i)).take 4).length ≤ 256 := by simp; omega
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hl)

/-- What an accepted transaction circuit says, for the account update `AU` and the slots `sa`
and `sb`: the statement of `tx_root`. -/
def TxRoot (AU : AcctUpdate) (sa sb : Nat) (pubIo : List (BitVec 64)) : Prop :=
  ∀ T : Node, CanonRoot 64 T → Vals T → rootOf T = pubBytes pubIo 0 →
    Collision ∨ ∃ S0 : Raw, T.get AU.key = some (some (acctRLP AU.acct S0)) ∧
      ∀ ST : Node, CanonRoot 64 ST → Vals ST → rootOf ST = S0 →
      ∀ ctx : CallContext, ctx.code = code → ∀ args : Bytes, args.length = 64 →
        ctx.calldata = [0xa9, 0x05, 0x9c, 0xbb] ++ args →
      ∀ s : Frame.State, s.machine.stack = [] → s.machine.memory = .empty →
      StorageOf ST (storeOf ctx s) →
      pubNat pubIo 2 = ctx.value.toNat → pubNat pubIo 3 = ctx.caller.toU256.toNat →
      pubNat pubIo 4 = (Bytes.toU256 (ctx.calldata.sliceD 36 32 0)).toNat →
      pubNat pubIo 5 = (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toNat →
      Res.of (Frame.run ⟨0, ctx, s⟩) = .halted ∨
        ∃ e' a b, Res.of (Frame.run ⟨0, ctx, s⟩) = .finished (Nat.toU256 1).toBytes e' ∧
          storeOf ctx e' = applyPairs [(Nat.toU256 sa, a), (Nat.toU256 sb, b)] (storeOf ctx s) ∧
          ∀ ST' : Node, CanonRoot 64 ST' →
            (∀ k, k.length = 64 → ST'.get k =
              readAfter [(slotKey sa, a.toNat), (slotKey sb, b.toNat)] ST.get k) →
          ∀ T' : Node, CanonRoot 64 T' →
            (∀ k, k.length = 64 → T'.get k =
              if k = AU.key then some (some (acctRLP AU.acct (rootOf ST'))) else T.get k) →
          rootOf T' = pubBytes pubIo 1

/-- **One transfer moves the state root as Ethereum does.** If a witness satisfies
`txCircuit UA UB AU sa sb` with public words `pubIo`, then for every state trie `T` in Ethereum's
shape whose root is public digest 0: either Keccak-256 has a collision, or `T` holds at
`AU.key` the account with `AU`'s nonce, balance and code hash and a storage root `S0`, and for
every storage trie `ST` in Ethereum's shape with root `S0`, and every frame running the deployed
WETH9 bytes on `transfer` call data at its first instruction over the storage `ST` holds, whose
call value, caller, amount and recipient words are public words 2-5, Jaune's run halts
exceptionally, or returns `1` with the storage written at slots `sa` and `sb`, and public digest
1 is the root of every state trie in Ethereum's shape holding `T`'s accounts with the account at
`AU.key` holding the root of that storage after the writes.

Who discharges the hypotheses: `hUA`, `hUB`, `hAU`, `hka`, `hkb`, `hab`, the key shapes and the
slot bounds are `decide` on the instance (`Weth9Trie`); `hsat` is the proof's verification;
`T` and the facts about it are the chain's state at the published root; the frame and the
storage trie are any that the hypotheses describe (the token's call at the block's state). -/
theorem tx_root (UA UB : Update) (AU : AcctUpdate) (sa sb : Nat)
    (hUA : UA.ok = true) (hUB : UB.ok = true) (hAU : AU.ok = true)
    (hka : UA.key = slotKey sa) (hkb : UB.key = slotKey sb) (hab : slotKey sb ≠ slotKey sa)
    (hla : (slotKey sa).length = 64) (hna : Nibs (slotKey sa))
    (hlb : (slotKey sb).length = 64) (hnb : Nibs (slotKey sb))
    (hsa : sa < 2 ^ 256) (hsb : sb < 2 ^ 256)
    (hAk : AU.key.length = 64) (hAn : Nibs AU.key)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (txCircuit UA UB AU sa sb).Sat pubIo w) :
    TxRoot AU sa sb pubIo := by
  intro T hT hv hroot
  by_cases hcol : Collision
  · exact .inl hcol
  right
  obtain ⟨hpub, rest, sr, ⟨hpath, hcA, hcB, hcT, hk⟩⟩ :=
    SlabM.run_sound (txM_sound w UA UB AU sa sb hUA hUB hAU) hsat
  generalize ((txM UA UB AU sa sb).run SlabSt.empty).1 = pub at hpub hpath hcA hcB hcT hk
  have hpubIo : pubIo = pub.words.map (·.val w) := hpub
  subst hpubIo
  have hpl := pub.len_eq
  have hsl := sr.len_eq
  have hexl := exWords_length pub rest
  simp only [vecA, vecB, vecT] at hcA hcB hcT
  -- keys
  have hkey : ∀ (o : Nat), o < 13 → ∀ n : Nat, n < 2 ^ 256 → (∀ r ∈ constRows (seg (exWords pub.words rest.words) (4 * o) 4) n, r.Sat w) →
      pubNat ((exWords pub.words rest.words).map (·.val w)) o = n := by
    intro o ho n hn h
    rw [pubNat, ← seg_val]
    exact constRows_val w _ (seg_length _ _ _ (by omega)) n hn h
  simp only [keyRows, List.mem_append] at hk
  have k4 := hkey 4 (by decide) sa hsa fun r hr => hk r (.inl (.inl (.inl hr)))
  have k8 := hkey 8 (by decide) sa hsa fun r hr => hk r (.inl (.inl (.inr hr)))
  have k5 := hkey 5 (by decide) sb hsb fun r hr => hk r (.inl (.inr hr))
  have k10 := hkey 10 (by decide) sb hsb fun r hr => hk r (.inr hr)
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
  rcases put_root hwfa hsta hsta' hT hv ((hra.trans hR0).trans hroot.symm) hAk hAn hga hpa with
    hcl | ⟨hTget, hTroot⟩
  · exact absurd hcl hcol
  refine ⟨_, hTget, fun ST hST hSv hSr ctx hcode args hargs hcd s hs hm hstore hvalue hcaller hwad hto => ?_⟩
  have hexv : ∀ i, linsVal w ((seg (exWords pub.words rest.words) (4 * i) 4).map (·.lin)) =
      pubNat ((exWords pub.words rest.words).map (·.val w)) i := linsVal_seg w _
  -- storage write A, on `ST`
  obtain ⟨PA, PA', hwfA, hstA, hrA, hgA, hsA, hrA'⟩ := hcA
  obtain ⟨a0, a1, a2, a3⟩ := vec16_parts (seg sr.words 0 4) (seg sr.words 4 4)
    (seg (exWords pub.words rest.words) 24 4) (seg (exWords pub.words rest.words) 36 4)
    (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega))
    (seg_length _ _ _ (by omega))
  rw [a0] at hrA; rw [a1] at hrA'
  simp only [chunk, show 4 * 2 = 8 from rfl, show 4 * 3 = 12 from rfl] at hgA hsA
  rw [a2] at hgA; rw [a3] at hsA
  rw [(hexv 6 : linsVal w ((seg (exWords pub.words rest.words) 24 4).map (·.lin)) = _), hka] at hgA
  rw [(hexv 9 : linsVal w ((seg (exWords pub.words rest.words) 36 4).map (·.lin)) = _), hka] at hsA
  rcases write_root hwfA hstA hST hSv (hrA.trans hSr.symm) hla hna hgA hsA with hcl | ⟨hSTa, hrootA⟩
  · exact absurd hcl hcol
  -- the trie after write A
  obtain ⟨T1, hT1s, _, hT1g⟩ := store_shaped (canonRoot_shaped hST) hla hna
    (pubNat ((exWords pub.words rest.words).map (·.val w)) 9)
  have hT1c : CanonRoot 64 T1 := store_canonRoot hST hla hna hT1s
  have hT1v : Vals T1 := vals_store (canonRoot_shaped hST) hSv hla hna (pubNat_lt _ _) hT1s
  have hT1r : rootOf T1 = rootOf PA' := hrootA T1 hT1c fun k hk => by rw [hT1g k hk, readAfter_one]
  -- storage write B, on `T1`
  obtain ⟨PB, PB', hwfB, hstB, hrB, hgB, hsB, hrB'⟩ := hcB
  obtain ⟨b0, b1, b2, b3⟩ := vec16_parts (seg sr.words 4 4) (seg sr.words 8 4)
    (seg (exWords pub.words rest.words) 28 4) (seg (exWords pub.words rest.words) 44 4)
    (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega)) (seg_length _ _ _ (by omega))
    (seg_length _ _ _ (by omega))
  rw [b0] at hrB; rw [b1] at hrB'
  simp only [chunk, show 4 * 2 = 8 from rfl, show 4 * 3 = 12 from rfl] at hgB hsB
  rw [b2] at hgB; rw [b3] at hsB
  rw [(hexv 7 : linsVal w ((seg (exWords pub.words rest.words) 28 4).map (·.lin)) = _), hkb] at hgB
  rw [(hexv 11 : linsVal w ((seg (exWords pub.words rest.words) 44 4).map (·.lin)) = _), hkb] at hsB
  rcases write_root hwfB hstB hT1c hT1v (hrB.trans (hrA'.symm.trans hT1r.symm)) hlb hnb hgB hsB with
    hcl | ⟨hT1b, hrootB⟩
  · exact absurd hcl hcol
  have hSTb : ST.get (slotKey sb) = some (some (rlpBytes (beBytes
      (pubNat ((exWords pub.words rest.words).map (·.val w)) 7)))) := by
    rw [← hT1b, hT1g _ hlb, if_neg hab]
  -- the run
  have hreadA : (storeOf ctx s (Nat.toU256 (pubNat ((exWords pub.words rest.words).map (·.val w)) 4))).toNat =
      pubNat ((exWords pub.words rest.words).map (·.val w)) 6 := by
    rw [k4]
    refine read_of_get hstore _ (pubNat_lt _ _) ?_
    rw [U256.toNat_toU256_of_lt hsa]; exact hSTa
  have hreadB : (storeOf ctx s (Nat.toU256 (pubNat ((exWords pub.words rest.words).map (·.val w)) 5))).toNat =
      pubNat ((exWords pub.words rest.words).map (·.val w)) 7 := by
    rw [k5]
    refine read_of_get hstore _ (pubNat_lt _ _) ?_
    rw [U256.toNat_toU256_of_lt hsb]; exact hSTb
  have hEl : (exWords pub.words rest.words).length = transferSpec.size := by
    rw [transferSpec_size]; exact hexl
  rcases transfer_of (exWords pub.words rest.words) hEl hpath ctx hcode args hargs hcd s hs hm
    ((ex_pubNat w pub.words rest.words hpl 0 (by decide)).trans hvalue)
    ((ex_pubNat w pub.words rest.words hpl 1 (by decide)).trans hcaller)
    ((ex_pubNat w pub.words rest.words hpl 2 (by decide)).trans hwad)
    ((ex_pubNat w pub.words rest.words hpl 3 (by decide)).trans hto) hreadA hreadB with h | ⟨e', hrun, hst⟩
  · exact .inl h
  · right
    refine ⟨e', _, _, hrun, by rw [hst, k8, k10], fun ST' hST' hST'g T' hT' hT'g => ?_⟩
    have ha := U256.toNat_toU256_of_lt (pubNat_lt ((exWords pub.words rest.words).map (·.val w)) 9)
    have hb := U256.toNat_toU256_of_lt (pubNat_lt ((exWords pub.words rest.words).map (·.val w)) 11)
    have hS2 : rootOf ST' = rootOf PB' := (hrootB ST' hST' fun k hk => by
      rw [hST'g k hk, readAfter_two, readAfter_one, readAfter_one, readAfter_one, hT1g k hk, ha, hb])
    rw [hR1.symm, ← hra']
    exact hTroot T' hT' fun k hk => by rw [hT'g k hk, hS2, hrB']

#assert_std_axioms tx_root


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

set_option maxRecDepth 100000 in
theorem slot_facts : slotKey slotB ≠ slotKey slotA ∧ slotA < 2 ^ 256 ∧ slotB < 2 ^ 256 := by
  refine ⟨?_, by decide, by decide⟩
  intro h
  have : (slotKey slotB == slotKey slotA) = false := by decide +kernel
  simp [h] at this

/-- The fixture's transfer as one circuit: its two storage writes on the recorded storage trie
(`Weth9Trie.updA`, `updB`) and the token's account under two branches. -/
def fixTx : SlabCircuit := txCircuit Weth9Trie.updA Weth9Trie.updB acctShallow slotA slotB

/-- The transfer at mainnet depth: both balances under six full branches, the account under
seven. -/
def deepTx : SlabCircuit := txCircuit Weth9Trie.updDeep Weth9Trie.updDeepB Weth9Trie.acctDeep slotA slotB

/-- `tx_root` for `fixTx`. -/
theorem fixTx_root {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : fixTx.Sat pubIo w) :
    TxRoot acctShallow slotA slotB pubIo :=
  tx_root _ _ _ _ _ Weth9Trie.updA_ok Weth9Trie.updB_ok acctShallow_ok.1 Weth9Trie.updA_key.1
    Weth9Trie.updB_key.1 slot_facts.1 (Weth9Trie.updA_key.1 ▸ Weth9Trie.updA_key.2.1)
    (Weth9Trie.updA_key.1 ▸ Weth9Trie.updA_key.2.2) (Weth9Trie.updB_key.1 ▸ Weth9Trie.updB_key.2.1)
    (Weth9Trie.updB_key.1 ▸ Weth9Trie.updB_key.2.2) slot_facts.2.1 slot_facts.2.2 acctShallow_ok.2.1
    acctShallow_ok.2.2 hsat

/-- `tx_root` for `deepTx`. -/
theorem deepTx_root {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : deepTx.Sat pubIo w) :
    TxRoot Weth9Trie.acctDeep slotA slotB pubIo :=
  tx_root _ _ _ _ _ Weth9Trie.updDeep_ok Weth9Trie.updDeepB_ok Weth9Trie.acctDeep_ok Weth9Trie.updDeep_key
    Weth9Trie.updDeepB_key slot_facts.1 (Weth9Trie.updA_key.1 ▸ Weth9Trie.updA_key.2.1)
    (Weth9Trie.updA_key.1 ▸ Weth9Trie.updA_key.2.2) (Weth9Trie.updB_key.1 ▸ Weth9Trie.updB_key.2.1)
    (Weth9Trie.updB_key.1 ▸ Weth9Trie.updB_key.2.2) slot_facts.2.1 slot_facts.2.2 acctDeep_facts.1
    acctDeep_facts.2 hsat

#assert_std_axioms fixTx_root deepTx_root

end Dreggference.Evm.Weth9Tx
