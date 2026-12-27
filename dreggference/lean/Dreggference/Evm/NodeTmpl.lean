-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockLeaf
import Dsig.Compiler.SlabCall
import PanZk.Keccak.KeccakCall

/-!
# Merkle-Patricia nodes as a library of templates

A block's state circuit hashes some 17,000 trie nodes. Their encodings fall into few shapes: a
branch is fixed by which of its sixteen children are present, an extension by its path's length,
a leaf by its path's length and its value's length classes. Each shape is a **template**: one
`SlabCircuit` with no per-block data (`Tmpl.circ`), whose input words (its ports: the children's
digest words, a path's hex-prefix bytes, a leaf's fields) come first and whose digest words are
`Tmpl.out`. The library is the same for every block; a block uses `count` instances of each
template it needs, side by side, as one uniform row block (`Entry.block`), and ties them together
with rows of its own (`*Use`): a parent's child ports equal to its child's digest words, a path's
words equal to the path's constant bytes, a leaf's field ports equal to the block's account and
slot words.

* `Tmpl`: `br js` (a branch whose present children are `js`), `ext l` (an extension whose path has
  `l` hex-prefix bytes), `aleaf l cn cb` (an account leaf; `cn`, `cb` its nonce's and balance's
  RLP shapes), `sleaf l L` (a storage leaf of an `L`-byte word at least 128), `sleafS l` (a storage
  leaf of a word below 128, whose value item is its one byte), `akey` and `skey` (an address's
  and a slot's key), `lit bs` (Keccak-256 of constant bytes), `mapkey p` (a mapping's slot for a key
  word), `raw n` (Keccak-256 of `n` words' bytes).
* `Tmpl.Fact t v d`: what the template's rows say of its ports under the words `v`, its digest
  words `d`; `Tmpl.circ_fact`: every witness of `t.circ` gives `t.Fact` at `t.out`. For a branch it
  is `OT`'s one-level step: for any children whose references the ports hold, `d` is the digest of
  the branch over them.
* `Tmpl.direct`: the template with its Keccak-f permutations as calls of `keccakFCo`, built
  without writing a permutation's rows (`Tmpl.callForm`: the rows before its Keccak-256, the
  sponge's rows over reserved slots, a call per slot), the words nothing reads dropped;
  `Tmpl.direct_fact`: every witness of it gives `t.Fact` (through `Tmpl.circ_fact`, the slots'
  interiors filled from the calls, and `Tmpl.fact_congr`: a `Fact` reads only the template's input
  words and its digest words).
* `layout s lib`: the templates of `lib` with their counts, instance `r` of an entry at words
  `base + r * n`, its glue rows one uniform row block (`Entry.block`) and each of its calls one
  family over all instances (`Entry.fams`); `lanesHold_of_blocks`: when every entry's block and
  families hold (and `Entry.ok`: the template has its call form, its shape checks and its rows read its
  own words), every instance's `Fact` holds of the words at its offset (`LanesHold`).
* `brUse`, `extUse`, `aleafUse`, `sleafUse`, `akeyUse`, `skeyUse`, `litUse`: the rows that take one
  instance, with the same statement as the gadget the instance runs (`TrieOpen.KidsRel` to
  `Hashed`, `BlockLeaf.acctLeafW_sound`, ...). A lane the layout does not hold is one row no
  witness satisfies.
* `OT.digL`: an opened trie hashed by node templates, each extension and branch its lane `r`;
  `OT.digL_sound`: its words are the reference of the node it spells.
-/

namespace Dreggference.Evm.NodeTmpl
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds
open Dreggference.Evm.TrieOpen Dreggference.Evm.BlockLeaf
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
open PanZk.Keccak.KeccakCall (keccakFSlot gadget)
open Dsig.Compiler.SlabCall (keccakFCo)
open PanZk.Keccak.Keccak256Slab (emitKeccakF k256Blocks)
open Dsig.Compiler
set_option autoImplicit false

/-! ## Ports -/

/-- Four consecutive words from `o`. -/
def ww4 (o : Nat) : List WWord := [⟨o⟩, ⟨o + 1⟩, ⟨o + 2⟩, ⟨o + 3⟩]
def wv4 (o : Nat) : WVec 4 := ⟨ww4 o, rfl⟩

/-- The words that hold `l` hex-prefix bytes. -/
def pwN (l : Nat) : Nat := (l + 7) / 8

/-- A branch's child ports: child `j` of `js` at four words from `o`, the next one four on. -/
def kidPorts : Nat → List Nat → List (Nat × WVec 4)
  | _, [] => []
  | o, j :: js => (j, wv4 o) :: kidPorts (o + 4) js

theorem kidPorts_fst : ∀ (o : Nat) (js : List Nat), (kidPorts o js).map (·.1) = js
  | _, [] => rfl
  | o, j :: js => by simp [kidPorts, kidPorts_fst (o + 4) js]

/-- An extension's encoding, its path's `l` hex-prefix bytes from the words `pw`. -/
def extSegsW (pw : List Nat) (l : Nat) (below : List Nat) : List Seg :=
  listSegs (pathSegsW pw l ++ hashRef below)

theorem extSegsW_len (pw : List Nat) (l : Nat) (below : List Nat) :
    segsLen (extSegsW pw l below) = segsLen (extSegsW [] l z4) := by
  simp [extSegsW, listSegs, segsLen, segsLen_append, pathSegsW_len, hashRef, Seg.len]

/-! ## Templates -/

deriving instance Hashable for Cls

/-- A node template. -/
inductive Tmpl where
  | br (js : List Nat)
  | ext (l : Nat)
  | aleaf (l : Nat) (cn cb : Cls)
  | sleaf (l L : Nat)
  | sleafS (l : Nat)
  | akey
  | skey
  /-- Keccak-256 of the constant bytes `bs` (the empty string's and the empty trie's digests). -/
  | lit (bs : Raw)
  /-- A mapping's slot: Keccak-256 of the key word's 32 big-endian bytes and the 32 bytes of the
  mapping's own slot `p`. -/
  | mapkey (p : Nat)
  /-- Keccak-256 of the bytes of `n` words, eight little-endian bytes each. -/
  | raw (n : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- The number of input words, which come first. -/
def Tmpl.nIn : Tmpl → Nat
  | .br js => 4 * js.length
  | .ext l => pwN l + 4
  | .aleaf l _ _ => pwN l + 16
  | .sleaf l _ => pwN l + 4
  | .sleafS l => pwN l + 4
  | .akey => 4
  | .skey => 4
  | .lit _ => 0
  | .mapkey _ => 4
  | .raw n => n

/-- A mapping's slot words: Keccak-256 of the key word `x` and the constant `p`. -/
def mapKeyT (x : List WWord) (p : Nat) : SlabM (WVec 4) := do
  let m ← Sym.wordMsgW (linsOf x)
  let gs := [Seg.r (m.map (·.idx)) 0 32, .c (Nat.toU256 p).toBytes]
  keccakLayW (segsLen gs) (segLay 0 gs)

/-- The template's rows over its input words: the gadget its node runs. -/
def Tmpl.body : Tmpl → SlabM (WVec 4)
  | .br js =>
    let gs := brSegsO ((kidPorts 0 js).map fun e => (e.1, e.2.indices))
    keccakLayW (segsLen gs) (segLay 0 gs)
  | .ext l =>
    let gs := extSegsW (List.range (pwN l)) l (wv4 (pwN l)).indices
    keccakLayW (segsLen gs) (segLay 0 gs)
  | .aleaf l cn cb => acctLeafW (List.range (pwN l)) l cn cb (ww4 (pwN l)) (ww4 (pwN l + 4))
      (wv4 (pwN l + 8)).indices (wv4 (pwN l + 12)).indices
  | .sleaf l L => slotLeafW (List.range (pwN l)) l L (ww4 (pwN l))
  | .sleafS l => slotLeafSW (List.range (pwN l)) l (ww4 (pwN l))
  | .akey => addrKeyT (ww4 0)
  | .skey => slotKeyT (ww4 0)
  | .lit bs => keccakLayW (segsLen [.c bs]) (segLay 0 [.c bs])
  | .mapkey p => mapKeyT (ww4 0) p
  | .raw n => keccakLayW (segsLen [.r (List.range n) 0 (8 * n)]) (segLay 0 [.r (List.range n) 0 (8 * n)])

def Tmpl.prog (t : Tmpl) : SlabM (WVec 4) := do
  let _ ← allocPrivVec t.nIn
  t.body

/-- The template's circuit, the same for every block. -/
def Tmpl.circ (t : Tmpl) : SlabCircuit := SlabM.build t.prog

/-- Its digest (or key) words. -/
def Tmpl.out (t : Tmpl) : WVec 4 := (t.prog.run SlabSt.empty).1

/-- The shape facts each template's soundness needs, decided on its parameters. -/
def Tmpl.ok : Tmpl → Bool
  | .br js => decide (32 ≤ segsLen (brSegsO (js.map (·, z4))))
  | .ext l => decide (1 ≤ l) && decide (l < 56) && decide (32 ≤ segsLen (extSegsW [] l z4))
  | .aleaf l cn cb => acctLeafOk l cn cb
  | .sleaf l L => slotLeafOk l L
  | .sleafS l => slotLeafSOk l
  | .akey => true
  | .skey => true
  | .lit _ => true
  | .mapkey _ => true
  | .raw _ => true

/-- What a template's rows say of its ports under the words `w`, its digest words `d`. -/
def Tmpl.Fact (t : Tmpl) (w : Nat → BitVec 64) (d : WVec 4) : Prop :=
  match t with
  | .br js => ∀ ns : List (Nat × Node), KidsRel w (kidPorts 0 js) ns →
      Hashed w d (.branch ((List.range 16).map fun j => (ns.lookup j).getD .empty))
  | .ext l => ∀ (p : List Nat) (c : Node), Nibs p → PathOk w (List.range (pwN l)) l (hp p false) →
      Ref w (wv4 (pwN l)) c → Hashed w d (.ext p c)
  | .aleaf l _ _ => ∀ p, Nibs p → PathOk w (List.range (pwN l)) l (hp p true) →
      Hashed w d (.leaf p (acctVal (valOf w (ww4 (pwN l))) (valOf w (ww4 (pwN l + 4)))
        (wordBytes w (wv4 (pwN l + 8)).indices) (wordBytes w (wv4 (pwN l + 12)).indices)))
  | .sleaf l _ | .sleafS l => valOf w (ww4 (pwN l)) ≠ 0 ∧ ∀ p, Nibs p → PathOk w (List.range (pwN l)) l (hp p true) →
      Hashed w d (.leaf p (rlpBytes (beBytes (valOf w (ww4 (pwN l))))))
  | .akey => valOf w (ww4 0) < 2 ^ 160 ∧ (addrOf w (ww4 0)).toNat = valOf w (ww4 0) ∧
      addrKey (addrOf w (ww4 0)) = keyNibs (wordBytes w d.indices)
  | .skey => slotKey (slotOf w (ww4 0)).toNat = keyNibs (wordBytes w d.indices)
  | .lit bs => wordBytes w d.indices = kec bs
  | .mapkey p => wordBytes w d.indices = kec ((slotOf w (ww4 0)).toBytes ++ (Nat.toU256 p).toBytes)
  | .raw n => wordBytes w d.indices = kec (wordBytes w (List.range n))

theorem mapKeyT_sound (w : Nat → BitVec 64) (x : List WWord) (p : Nat) (hx : x.length = 4) :
    SlabSound w (mapKeyT x p) (fun d =>
      wordBytes w d.indices = kec ((slotOf w x).toBytes ++ (Nat.toU256 p).toBytes)) := by
  unfold mapKeyT
  apply (wordMsg_bytes w _ (by simp [linsOf, hx])).step; intro m ⟨hm, hmx⟩
  have hml : (m.map (·.idx)).length = 4 := by simp [hm]
  have hok : segsOk w 0 [.r (m.map (·.idx)) 0 32, .c (Nat.toU256 p).toBytes] := by
    refine ⟨⟨Nat.le_refl _, by rw [hml], fun j hj => ?_⟩, trivial, trivial⟩
    rcases hj with hj | hj
    · omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length, hml]; omega)]; rfl
  refine (keccakLayW_bytes w _ hok).weaken fun d hd => ?_
  simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.drop_zero, List.append_nil, hmx] at hd
  rw [List.take_of_length_le (by simp [Jaune.U256.length_toBytes])] at hd
  exact hd

theorem raw_sound (w : Nat → BitVec 64) (n : Nat) :
    SlabSound w (Tmpl.raw n).body ((Tmpl.raw n).Fact w) := by
  have hok : segsOk w 0 [.r (List.range n) 0 (8 * n)] := by
    refine ⟨⟨Nat.le_refl _, by simp, fun j hj => ?_⟩, trivial⟩
    rcases hj with hj | hj
    · omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length]; simp; omega)]; rfl
  refine (keccakLayW_bytes w _ hok).weaken fun d hd => ?_
  simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.drop_zero, List.append_nil] at hd
  rw [List.take_of_length_le (by rw [wordBytes_length]; simp)] at hd
  exact hd

theorem br_sound (w : Nat → BitVec 64) (js : List Nat) (h32 : 32 ≤ segsLen (brSegsO (js.map (·, z4)))) :
    SlabSound w (Tmpl.br js).body ((Tmpl.br js).Fact w) := by
  show SlabSound w (keccakLayW _ _) _
  have hdl : ∀ e ∈ (kidPorts 0 js).map (fun e => (e.1, e.2.indices)), e.2.length = 4 := fun e he => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he; exact WVec.indices_length _
  have hok : segsOk w 0 (brSegsO ((kidPorts 0 js).map fun e => (e.1, e.2.indices))) := by
    refine listSegs_ok w _ _ ?_
    rw [segsOk_append]
    exact ⟨flatMap_range_ok w _ (kidSegsO_ok w _ hdl) 16 _, ⟨trivial, trivial⟩⟩
  refine (keccakLayW_bytes w _ hok).weaken fun out hout ns hds => ?_
  have he : (brSegsO ((kidPorts 0 js).map fun e => (e.1, e.2.indices))).flatMap (Seg.eval w) =
      (Node.branch ((List.range 16).map fun j => (ns.lookup j).getD .empty)).enc := by
    simp only [brSegsO, Node.enc]
    refine listSegs_eval w _ 0 ?_ _ ?_
    · rw [segsOk_append]
      exact ⟨flatMap_range_ok w _ (kidSegsO_ok w _ hdl) 16 _, ⟨trivial, trivial⟩⟩
    · rw [List.flatMap_append, encKids_map, List.flatten_append, flatMap_range_assoc, List.map_map,
        flatten_map]
      simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil, List.flatten_cons,
        List.flatten_nil]
      congr 1
      exact flatMap_range_congr _ _ 16 fun j _ => kidSegsO_eval w _ ns hds j
  refine ⟨?_, rfl, ?_⟩
  · show wordBytes w out.indices = kec _
    rw [hout, he]
  · rw [← he, eval_length w _ 0 hok, brSegsO_len]
    have hi : ((kidPorts 0 js).map fun e => (e.1, e.2.indices)).map (fun e => (e.1, z4)) = js.map (·, z4) := by
      conv => rhs; rw [← kidPorts_fst 0 js]
      simp [List.map_map, Function.comp_def]
    rw [hi]; exact h32

theorem ext_sound (w : Nat → BitVec 64) (l : Nat) (hl1 : 1 ≤ l) (hl : l < 56)
    (h32 : 32 ≤ segsLen (extSegsW [] l z4)) : SlabSound w (Tmpl.ext l).body ((Tmpl.ext l).Fact w) := by
  show SlabSound w (keccakLayW _ _) _
  by_cases hz : l ≤ 8 * (List.range (pwN l)).length ∧
      ∀ j, l ≤ j → (wordBytes w (List.range (pwN l))).getD j 0 = 0
  · have hps := pathSegsW_ok w _ l hz.1 hz.2
    have hok : segsOk w 0 (extSegsW (List.range (pwN l)) l (wv4 (pwN l)).indices) := by
      refine listSegs_ok w _ _ ?_
      rw [segsOk_append]; exact ⟨hps _, hashRef_ok w _ (WVec.indices_length _) _⟩
    refine (keccakLayW_bytes w _ hok).weaken fun d hd p c hnp hpo hc => ?_
    have he : (extSegsW (List.range (pwN l)) l (wv4 (pwN l)).indices).flatMap (Seg.eval w) =
        (Node.ext p c).enc := by
      simp only [extSegsW, Node.enc]
      refine listSegs_eval w _ 0 ?_ _ ?_
      · rw [segsOk_append]; exact ⟨hps _, hashRef_ok w _ (WVec.indices_length _) _⟩
      · rw [List.flatMap_append, pathSegsW_eval w _ l _ hpo hl1 hl (fun _ => hp_head_lt p hnp false),
          hashRef_eval w _ (WVec.indices_length _)]
        unfold Ref at hc
        rw [← hc]
        simp
    refine ⟨?_, rfl, ?_⟩
    · show wordBytes w d.indices = kec _
      rw [hd, he]
    · rw [← he, eval_length w _ 0 hok, extSegsW_len]; exact h32
  · exact ⟨fun _ _ p c _ hpo _ => absurd ⟨hpo.2.1, hpo.2.2⟩ hz⟩

theorem Tmpl.body_sound (w : Nat → BitVec 64) (t : Tmpl) (ht : t.ok = true) : SlabSound w t.body (t.Fact w) := by
  cases t with
  | br js => exact br_sound w js (by simpa [Tmpl.ok] using ht)
  | ext l =>
    simp only [Tmpl.ok, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ext_sound w l ht.1.1 ht.1.2 ht.2
  | aleaf l cn cb => exact acctLeafW_sound w _ l cn cb _ _ _ _ rfl rfl rfl rfl ht
  | sleaf l L => exact slotLeafW_sound w _ l L _ rfl ht
  | sleafS l => exact slotLeafSW_sound w _ l _ rfl ht
  | akey => exact addrKeyT_sound w _ rfl
  | skey => exact slotKeyT_sound w _ rfl
  | lit bs =>
    refine (keccakLayW_bytes w [.c bs] ⟨trivial, trivial⟩).weaken fun out h => ?_
    show wordBytes w out.indices = kec bs
    simpa only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil] using h
  | mapkey p => exact mapKeyT_sound w _ p rfl
  | raw n => exact raw_sound w n

theorem Tmpl.body_noPub (t : Tmpl) : Sym.NoPub t.body := by
  cases t with
  | br _ => exact Sym.NoPub.of (keccakLayW_pubIoRev _ _)
  | ext _ => exact Sym.NoPub.of (keccakLayW_pubIoRev _ _)
  | aleaf _ _ _ => exact acctLeafW_noPub _ _ _ _ _ _ _ _
  | sleaf _ _ => exact slotLeafW_noPub _ _ _ _
  | sleafS _ => exact slotLeafSW_noPub _ _ _
  | akey => exact addrKeyT_noPub _
  | skey => exact slotKeyT_noPub _
  | lit _ => exact Sym.NoPub.of (keccakLayW_pubIoRev _ _)
  | mapkey _ => exact Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => Sym.NoPub.of (keccakLayW_pubIoRev _ _)
  | raw _ => exact Sym.NoPub.of (keccakLayW_pubIoRev _ _)

theorem Tmpl.prog_noPub (t : Tmpl) : Sym.NoPub t.prog :=
  Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ => t.body_noPub

theorem Tmpl.circ_pub (t : Tmpl) : t.circ.pubIoWords = [] := by
  show (t.prog.run SlabSt.empty).2.pubIoRev.reverse = []
  rw [t.prog_noPub SlabSt.empty]; rfl

/-- **A template's rows give its `Fact`.** Every witness of `t.circ` (whose shape checks) gives
`t.Fact` of its digest words. -/
theorem Tmpl.circ_fact {t : Tmpl} (ht : t.ok = true) {v : Nat → BitVec 64} (hsat : t.circ.Sat [] v) :
    t.Fact v t.out := by
  have hspec : SlabSoundPub v t.prog (fun _ => []) (t.Fact v) :=
    ⟨fun s => by rw [t.prog_noPub s]; simp, (allocPrivVec_sound v _).step fun _ _ => t.body_sound v ht⟩
  exact (SlabM.run_sound hspec hsat).2

#assert_std_axioms Tmpl.circ_fact

/-! ## A template's facts read only its ports and its digest words -/

theorem wordBytes_agree {w w' : Nat → BitVec 64} {ks : List Nat} (h : ∀ k ∈ ks, w k = w' k) :
    wordBytes w ks = wordBytes w' ks := by
  unfold wordBytes; rw [List.map_congr_left h]

theorem valOf_congr {w w' : Nat → BitVec 64} {xs ys : List WWord} (h : xs.map (·.val w) = ys.map (·.val w')) :
    valOf w xs = valOf w' ys := by
  unfold valOf linsOf
  rw [Sym.linsVal_eq_natLE, Sym.linsVal_eq_natLE, List.map_map, List.map_map]
  simp only [Function.comp_def, WWord.eval_lin]
  rw [h]

theorem hashed_congr {w w' : Nat → BitVec 64} {d d' : WVec 4} {n : Node} (hd : d.vals w = d'.vals w') :
    Hashed w d n → Hashed w' d' n := by
  unfold Hashed Digest; rw [wordBytes_vals, wordBytes_vals, hd]; exact id

theorem mem_wv4 {o k : Nat} (h : k ∈ (wv4 o).indices) : o ≤ k ∧ k < o + 4 := by
  simp [wv4, ww4, WVec.indices] at h
  omega

theorem mem_ww4 {o : Nat} {x : WWord} (h : x ∈ ww4 o) : o ≤ x.idx ∧ x.idx < o + 4 := by
  simp only [ww4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp only <;> omega

theorem kidsRel_agree {w w' : Nat → BitVec 64} : ∀ (o : Nat) (js : List Nat) (ns : List (Nat × Node)),
    (∀ k, o ≤ k → k < o + 4 * js.length → w k = w' k) →
    KidsRel w' (kidPorts o js) ns → KidsRel w (kidPorts o js) ns
  | _, [], [], _, _ => trivial
  | o, j :: js, (j', n) :: ns, h, hk => by
    obtain ⟨hj, hr, hrest⟩ := hk
    refine ⟨hj, ?_, kidsRel_agree (o + 4) js ns (fun k h1 h2 => h k (by omega) (by simp; omega)) hrest⟩
    unfold Ref at hr ⊢
    rw [wordBytes_agree fun k hk => h k (mem_wv4 hk).1 (by have := (mem_wv4 hk).2; simp; omega)]
    exact hr
  | _, [], _ :: _, _, h => absurd h id
  | _, _ :: _, [], _, h => absurd h id

/-- **A template's `Fact` reads its input words and its digest words' values, nothing else.** -/
theorem Tmpl.fact_congr (t : Tmpl) {w w' : Nat → BitVec 64} {d d' : WVec 4}
    (hp : ∀ k, k < t.nIn → w k = w' k) (hd : d.vals w = d'.vals w') : t.Fact w d → t.Fact w' d' := by
  have hW : ∀ ks : List Nat, (∀ k ∈ ks, k < t.nIn) → wordBytes w' ks = wordBytes w ks :=
    fun ks h => (wordBytes_agree fun k hk => hp k (h k hk)).symm
  have hV : ∀ o, o + 4 ≤ t.nIn → valOf w' (ww4 o) = valOf w (ww4 o) := fun o ho =>
    (valOf_congr (List.map_congr_left fun x hx => hp x.idx (by have := mem_ww4 hx; omega))).symm
  have hR : ∀ ks : List Nat, (∀ k ∈ ks, k < t.nIn) → ∀ bs : Raw, ∀ l,
      PathOk w' ks l bs → PathOk w ks l bs := fun ks h bs l => by unfold PathOk; rw [hW ks h]; exact id
  have hD : wordBytes w d.indices = wordBytes w' d'.indices := by rw [wordBytes_vals, wordBytes_vals, hd]
  have h4 : ∀ o, o + 4 ≤ t.nIn → ∀ k ∈ (wv4 o).indices, k < t.nIn := fun o ho k hk => by
    have := mem_wv4 hk; omega
  have hr : ∀ m, m ≤ t.nIn → ∀ k ∈ List.range m, k < t.nIn := fun m hm k hk => by
    have := List.mem_range.1 hk; omega
  cases t with
  | br js =>
    intro hf ns hk
    exact hashed_congr hd (hf ns (kidsRel_agree 0 js ns (fun k _ h2 => hp k (by simpa [Tmpl.nIn] using h2)) hk))
  | ext l =>
    intro hf p c hn hpo hc
    refine hashed_congr hd (hf p c hn (hR _ (hr _ (by simp only [Tmpl.nIn]; omega)) _ _ hpo) ?_)
    unfold Ref at hc ⊢; rw [← hW _ (h4 _ (by simp only [Tmpl.nIn]; omega))]; exact hc
  | aleaf l cn cb =>
    intro hf p hn hpo
    have h := hashed_congr hd (hf p hn (hR _ (hr _ (by simp only [Tmpl.nIn]; omega)) _ _ hpo))
    rwa [← hV _ (by simp only [Tmpl.nIn]; omega), ← hV _ (by simp only [Tmpl.nIn]; omega),
      ← hW _ (h4 _ (by simp only [Tmpl.nIn]; omega)), ← hW _ (h4 _ (by simp only [Tmpl.nIn]; omega))] at h
  | sleaf l L =>
    intro ⟨hz, hf⟩
    have hv := hV (pwN l) (by simp only [Tmpl.nIn]; omega)
    refine ⟨hv ▸ hz, fun p hn hpo => ?_⟩
    rw [hv]
    exact hashed_congr hd (hf p hn (hR _ (hr _ (by simp only [Tmpl.nIn]; omega)) _ _ hpo))
  | sleafS l =>
    intro ⟨hz, hf⟩
    have hv := hV (pwN l) (by simp only [Tmpl.nIn]; omega)
    refine ⟨hv ▸ hz, fun p hn hpo => ?_⟩
    rw [hv]
    exact hashed_congr hd (hf p hn (hR _ (hr _ (by simp only [Tmpl.nIn]; omega)) _ _ hpo))
  | akey =>
    intro ⟨h1, h2, h3⟩
    have hv := hV 0 (by simp only [Tmpl.nIn]; omega)
    refine ⟨hv ▸ h1, ?_, ?_⟩
    · unfold addrOf at h2 ⊢; rw [hv]; exact h2
    · unfold addrOf at h3 ⊢; rw [hv, ← hD]; exact h3
  | skey =>
    intro h
    have hs : BlockLeaf.slotOf w' (ww4 0) = BlockLeaf.slotOf w (ww4 0) := by
      unfold BlockLeaf.slotOf linsOf
      rw [List.map_map, List.map_map]
      simp only [Function.comp_def, WWord.eval_lin]
      congr 1
      exact List.map_congr_left fun x hx => (hp x.idx (by have := mem_ww4 hx; simp [Tmpl.nIn]; omega)).symm
    show slotKey (BlockLeaf.slotOf w' (ww4 0)).toNat = keyNibs (wordBytes w' d'.indices)
    rw [hs, ← hD]; exact h
  | lit bs =>
    intro h
    show wordBytes w' d'.indices = kec bs
    rw [← hD]; exact h
  | mapkey p =>
    intro h
    have hs : BlockLeaf.slotOf w' (ww4 0) = BlockLeaf.slotOf w (ww4 0) := by
      unfold BlockLeaf.slotOf linsOf
      rw [List.map_map, List.map_map]
      simp only [Function.comp_def, WWord.eval_lin]
      congr 1
      exact List.map_congr_left fun x hx => (hp x.idx (by have := mem_ww4 hx; simp [Tmpl.nIn]; omega)).symm
    show wordBytes w' d'.indices = kec ((BlockLeaf.slotOf w' (ww4 0)).toBytes ++ _)
    rw [hs, ← hD]; exact h
  | raw n =>
    intro h
    show wordBytes w' d'.indices = kec (wordBytes w' (List.range n))
    rw [← hD, hW _ (hr n (Nat.le_refl _))]; exact h

/-! ## A template with its permutations as calls, built directly

Every template's rows end in one `keccakLayW`: `t.body` is `t.pre` (the gadget's checks; the
length and layout of the bytes it hashes) followed by `keccakLayW` of them (`Tmpl.body_pre`).
`keccakLayW` places its permutation slots at the next words and writes 600 rows into each. The
call form (`Tmpl.callForm`) runs `t.pre`, reserves the same slots without their rows, writes the
sponge's rows over them (`laySlotsW`) and calls `keccakFCo` once per slot: the circuit
`SlabCall.lift` would make of `t.circ`, with no permutation row ever written.
`Tmpl.callForm_fact` proves its `Fact` from `t.circ`'s (`Tmpl.circ_fact`), filling the slots'
interiors from the calls (`SlabCall.fillW`, `KeccakCall.gadget`). -/

/-- The rows a template writes before its Keccak-256, and the length and layout of the bytes it
hashes. -/
def Tmpl.pre : Tmpl → SlabM (Nat × Lay)
  | .br js =>
    let gs := brSegsO ((kidPorts 0 js).map fun e => (e.1, e.2.indices))
    pure (segsLen gs, segLay 0 gs)
  | .ext l =>
    let gs := extSegsW (List.range (pwN l)) l (wv4 (pwN l)).indices
    pure (segsLen gs, segLay 0 gs)
  | .aleaf l cn cb => do
    let nm ← Sym.wordMsgW (linsOf (ww4 (pwN l)))
    let bm ← Sym.wordMsgW (linsOf (ww4 (pwN l + 4)))
    fieldCheckW nm cn
    fieldCheckW bm cb
    let gs := acctLeafSegs (pathSegsW (List.range (pwN l)) l) cn cb (nm.map (·.idx)) (bm.map (·.idx))
      (wv4 (pwN l + 8)).indices (wv4 (pwN l + 12)).indices
    pure (segsLen gs, segLay 0 gs)
  | .sleaf l L => do
    let vm ← Sym.wordMsgW (linsOf (ww4 (pwN l)))
    valCheckW L vm
    let gs := leafSegsG (pathSegsW (List.range (pwN l)) l) L (vm.map (·.idx))
    pure (segsLen gs, segLay 0 gs)
  | .sleafS l => do
    let vm ← Sym.wordMsgW (linsOf (ww4 (pwN l)))
    fieldCheckW vm .small
    let gs := leafSegsS (pathSegsW (List.range (pwN l)) l) (vm.map (·.idx))
    pure (segsLen gs, segLay 0 gs)
  | .akey => do
    TxWords.leW (linsOf (ww4 0)) addrMax
    let m ← Sym.wordMsgW (linsOf (ww4 0))
    let ps ← keyRunW (vec4 m) 12
    pure (segsLen ps, segLay 0 ps)
  | .skey => do
    let m ← Sym.wordMsgW (linsOf (ww4 0))
    let gs := [Seg.r (m.map (·.idx)) 0 32]
    pure (segsLen gs, segLay 0 gs)
  | .lit bs => pure (segsLen [.c bs], segLay 0 [.c bs])
  | .mapkey p => do
    let m ← Sym.wordMsgW (linsOf (ww4 0))
    let gs := [Seg.r (m.map (·.idx)) 0 32, .c (Nat.toU256 p).toBytes]
    pure (segsLen gs, segLay 0 gs)
  | .raw n => pure (segsLen [.r (List.range n) 0 (8 * n)], segLay 0 [.r (List.range n) 0 (8 * n)])

theorem Tmpl.body_pre (t : Tmpl) : t.body = t.pre >>= fun p => keccakLayW p.1 p.2 := by
  cases t <;> rfl

/-- The `nb` slots of 625 words from word `s` on, where `allocKeccakFSlots` places them. -/
def slotsAt (s nb : Nat) : List Nat := (List.range nb).map fun i => s + 625 * i

/-- One call of `keccakFCo` on the ports of each slot. -/
def keccakCalls (bs : List Nat) : SlabCall.CallBlock :=
  ⟨keccakFCo, bs.map fun b => SlabCall.Family.one (keccakFSlot.ins.map (b + ·)) (keccakFSlot.outs.map (b + ·))⟩

/-- `t.pre` run after the input words. -/
def Tmpl.split (t : Tmpl) : (Nat × Lay) × SlabSt := (allocPrivVec t.nIn >>= fun _ => t.pre).run SlabSt.empty

/-- The slots of the template's Keccak-256. -/
def slotsOf (r : (Nat × Lay) × SlabSt) : List Nat := slotsAt r.2.nextWord (k256Blocks r.1.1)

/-- The state after `t.pre` with the slots' words reserved, and their rows (`rows`) or none. -/
def slotSt (r : (Nat × Lay) × SlabSt) (rows : Bool) : SlabSt :=
  { r.2 with nextWord := r.2.nextWord + 625 * k256Blocks r.1.1
             rowsRev := if rows then ((slotsOf r).flatMap emitKeccakF).reverse ++ r.2.rowsRev else r.2.rowsRev }

/-- The sponge's rows over the slots. -/
def spongeOf (r : (Nat × Lay) × SlabSt) (rows : Bool) : WVec 4 × SlabSt :=
  (laySlotsW (slotsOf r) (limbLin r.1.2 r.1.1)).run (slotSt r rows)

/-- **A template with its permutations as calls**: the rows of `t.pre`, the sponge's rows over the
slots `keccakLayW` would place, one call of `keccakFCo` per slot; the slots; the digest words. -/
def Tmpl.callForm (t : Tmpl) : SlabCall.Circuit × List Nat × WVec 4 :=
  let s := spongeOf t.split false
  (⟨s.2.toCircuit, [keccakCalls (slotsOf t.split)]⟩, slotsOf t.split, s.1)

/-- `t.prog` writes the call form's rows and the slots' permutation rows. -/
theorem Tmpl.prog_run (t : Tmpl) : t.prog.run SlabSt.empty = spongeOf t.split true := by
  unfold Tmpl.prog
  rw [t.body_pre]
  rfl

/-- What a receiver checks of a template's call form: its slots do not overlap; no row, input
word or digest word lies inside a slot's interior; no multiplication rows. -/
def callOk (nIn : Nat) (c : SlabCall.Circuit) (bs : List Nat) (out : WVec 4) : Bool :=
  SlabCall.slotsDisjoint keccakFSlot.size bs && c.base.mulRows.isEmpty &&
  c.base.andRows.all (fun r => (SlabCall.rowSlot keccakFSlot bs r).isNone) &&
  (List.range nIn).all (fun k => (SlabCall.slotOf keccakFSlot bs k).isNone) &&
  out.indices.all (fun j => (SlabCall.slotOf keccakFSlot bs j).isNone)

/-- **Filling the slots.** If the circuit of `sC`'s rows with a call per slot holds, the circuit of
`sW`, which adds the slots' permutation rows, holds once the slots' interiors are filled from
their inputs (`SlabCall.fillW`). -/
theorem fill_sat (bs : List Nat) (sC sW : SlabSt)
    (hp : sW.pubIoRev = sC.pubIoRev) (hm : sW.mulRowsRev = sC.mulRowsRev)
    (hr : ∀ x ∈ sW.rowsRev, x ∈ sC.rowsRev ∨ ∃ b ∈ bs, x ∈ emitKeccakF b)
    (hd : SlabCall.slotsDisjoint keccakFSlot.size bs = true) (hmul : sC.mulRowsRev = [])
    (hrows : ∀ x ∈ sC.rowsRev, SlabCall.rowSlot keccakFSlot bs x = none) (u : Nat → BitVec 64)
    (hs : (⟨sC.toCircuit, [keccakCalls bs]⟩ : SlabCall.Circuit).Sat [] u) :
    sW.toCircuit.Sat [] (SlabCall.fillW keccakFSlot bs u) := by
  obtain ⟨hs0, hcalls⟩ := hs
  obtain ⟨hpub, hand, _, _⟩ := (sat_iff_pubIo _ _ _).1 hs0
  have hblock := hcalls _ (List.mem_singleton_self _)
  have hrel : ∀ b ∈ bs, keccakFCo.Rel (keccakFSlot.ins.map fun j => u (b + j))
      (keccakFSlot.outs.map fun j => u (b + j)) := by
    intro b hb
    have := hblock (SlabCall.Family.one (keccakFSlot.ins.map (b + ·)) (keccakFSlot.outs.map (b + ·)))
      (List.mem_map.2 ⟨b, hb, rfl⟩) 0 (by simp [SlabCall.Family.one])
    rw [SlabCall.Family.one_inWords, SlabCall.Family.one_outWords, List.map_map, List.map_map] at this
    exact this
  refine (sat_iff_pubIo _ _ _).2 ⟨?_, ?_, ?_, ?_⟩
  · have h0 : sC.pubIoRev = [] := by simpa [SlabSt.toCircuit] using hpub.symm
    simp [SlabSt.toCircuit, hp, h0]
  · intro x hx
    have hx' : x ∈ sW.rowsRev := by simpa [SlabSt.toCircuit, SlabCircuit.allAndRows] using hx
    rcases hr x hx' with hc | ⟨b, hb, hxb⟩
    · have hsat : x.Sat u := hand x (by simpa [SlabSt.toCircuit, SlabCircuit.allAndRows] using hc)
      refine (SlabCall.row_sat_congr fun i hi => ?_).1 hsat
      exact (SlabCall.fillW_outside _ _ _ (List.findSome?_eq_none_iff.1 (hrows x hc) i hi)).symm
    · exact gadget.complete b u (SlabCall.fillW keccakFSlot bs u) (hrel b hb)
        (fun j hj => SlabCall.fillW_slot keccakFSlot gadget.interior_lt hd u hb j hj) x hxb
  · intro x hx
    simp [SlabSt.toCircuit, hm, hmul] at hx
  · intro rd hrd
    simp [SlabSt.toCircuit, SlabCircuit.allShoutReads] at hrd

/-- **A template's call form gives its `Fact`.** Every witness of `t.callForm`'s circuit (whose
calls each satisfy `keccakFCo`) gives `t.Fact` of its digest words. Who discharges `hok`: the
receiver, which computes `callOk` (`Tmpl.direct`). -/
theorem Tmpl.callForm_fact {t : Tmpl} (ht : t.ok = true) {c : SlabCall.Circuit} {bs : List Nat}
    {d : WVec 4} (h : t.callForm = (c, bs, d)) (hok : callOk t.nIn c bs d = true)
    {u : Nat → BitVec 64} (hs : c.Sat [] u) : t.Fact u d := by
  unfold Tmpl.callForm at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  simp only [callOk, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none,
    List.mem_range] at hok
  obtain ⟨⟨⟨⟨hd, hmul⟩, hrows⟩, hin⟩, hout⟩ := hok
  have hW := fill_sat (slotsOf t.split) (spongeOf t.split false).2 (spongeOf t.split true).2 rfl rfl
    (fun x hx => by
      simp only [spongeOf, laySlotsW, slotSt, ite_true, List.mem_append, List.mem_reverse,
        List.mem_flatMap] at hx ⊢
      rcases hx with hx | (⟨b, hb, hxb⟩ | hx)
      · exact .inl (.inl hx)
      · exact .inr ⟨b, hb, hxb⟩
      · exact .inl (.inr hx))
    hd (by simpa [SlabSt.toCircuit] using hmul)
    (fun x hx => hrows x (by simpa [SlabSt.toCircuit] using hx)) u hs
  have hc : t.circ = (spongeOf t.split true).2.toCircuit := by
    unfold Tmpl.circ SlabM.build; rw [t.prog_run]
  have ho : t.out = (spongeOf t.split true).1 := by
    unfold Tmpl.out; rw [t.prog_run]
  have hf := Tmpl.circ_fact ht (hc ▸ hW)
  rw [ho] at hf
  refine t.fact_congr (fun k hk => SlabCall.fillW_outside _ _ _ (hin k hk)) ?_ hf
  simp only [WVec.vals]
  apply List.map_congr_left
  intro x hx
  exact SlabCall.fillW_outside _ _ _ (hout x.idx (List.mem_map.2 ⟨x, hx, rfl⟩))

/-- Each word of `d` sent through `ρ`. -/
def shR (ρ : Nat → Nat) (d : WVec 4) : WVec 4 := ⟨d.words.map fun x => ⟨ρ x.idx⟩, by simp [d.len_eq]⟩

/-- The words nothing reads dropped (`SlabCall.Circuit.rename` by the rank among the kept words,
as `Circuit.compact` does), the digest words where they moved; `none` when the compaction does
not apply or would move an input word. -/
def compactT (nIn : Nat) (c1 : SlabCall.Circuit) (out : WVec 4) : Option (SlabCall.Circuit × WVec 4) :=
  let rank := c1.rank
  if c1.compactOk && (List.range nIn).all (fun k => rank.getD k 0 == k) then
    some (c1.rename (fun i => rank.getD i 0) c1.keep.size, shR (fun i => rank.getD i 0) out)
  else none

theorem compactT_sat {nIn : Nat} {c1 c : SlabCall.Circuit} {out d : WVec 4}
    (h : compactT nIn c1 out = some (c, d)) {u : Nat → BitVec 64} (hs : c.Sat [] u) :
    ∃ u' : Nat → BitVec 64, c1.Sat [] u' ∧ (∀ k, k < nIn → u' k = u k) ∧ d.vals u = out.vals u' := by
  unfold compactT at h
  dsimp only at h
  split at h
  · next hok =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.mem_range] at hok
    obtain ⟨hc, hin⟩ := hok
    have hren : SlabCall.renameOk (fun i => c1.rank.getD i 0) c1 = true := by
      unfold SlabCall.Circuit.compactOk at hc
      simp only [Bool.and_eq_true] at hc
      exact hc.1
    refine ⟨fun i => u (c1.rank.getD i 0), SlabCall.rename_sound _ _ c1 hren [] u hs,
      fun k hk => by show u (c1.rank.getD k 0) = u k; rw [hin k hk], ?_⟩
    simp [WVec.vals, shR, WWord.val, List.map_map, Function.comp_def]
  · cases h

/-- **A template with its Keccak-f permutations as calls**: its call form (`Tmpl.callForm`) when
`callOk` holds of it, compacted (`compactT`). Computed without writing a permutation row. -/
def Tmpl.direct (t : Tmpl) : Option (SlabCall.Circuit × WVec 4) :=
  let f := t.callForm
  if callOk t.nIn f.1 f.2.1 f.2.2 then compactT t.nIn f.1 f.2.2 else none

/-- **A template with calls gives its `Fact`.** Every witness of `t.direct`'s circuit (whose calls
each satisfy `keccakFCo`) gives `t.Fact` of its digest words. Who discharges `h`: the receiver,
through `Entry.ok`, which holds only for a template whose `direct` is the entry's. -/
theorem Tmpl.direct_fact {t : Tmpl} (ht : t.ok = true) {c : SlabCall.Circuit} {d : WVec 4}
    (h : t.direct = some (c, d)) {u : Nat → BitVec 64} (hs : c.Sat [] u) : t.Fact u d := by
  unfold Tmpl.direct at h
  dsimp only at h
  split at h
  · next hok =>
    obtain ⟨u', h1, hin, hd⟩ := compactT_sat h hs
    have hf := Tmpl.callForm_fact (c := t.callForm.1) (bs := t.callForm.2.1) (d := t.callForm.2.2) ht rfl hok h1
    exact t.fact_congr hin hd.symm hf
  · cases h

/-- Every call of a template's direct form is `Keccak-f[1600]`. -/
theorem Tmpl.direct_co {t : Tmpl} {c : SlabCall.Circuit} {d : WVec 4} (h : t.direct = some (c, d)) :
    ∀ b ∈ c.calls, b.co = keccakFCo := by
  unfold Tmpl.direct compactT at h
  dsimp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro b hb
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 (show b ∈ t.callForm.1.calls.map (SlabCall.renBlock _) from hb)
      simp only [Tmpl.callForm, List.mem_singleton] at hb0
      subst hb0
      rfl
    · cases h
  · cases h

#assert_std_axioms Tmpl.direct_fact Tmpl.direct_co

/-! ## A block's lanes -/

/-- One template of a block: its `count` instances, instance `r` at words `base + r * n`; the
template's circuit with calls `c` and digest words `out` (`Tmpl.direct`, when `called`). -/
structure Entry where
  t : Tmpl
  count : Nat
  base : Nat
  c : SlabCall.Circuit
  out : WVec 4
  called : Bool
  /-- `hash t`: `lane` compares it before the template. -/
  h : UInt64

def Entry.n (e : Entry) : Nat := e.c.base.numWords

/-- The templates of `lib` with their counts, laid out from word `s` on. -/
def layout (s : Nat) : List (Tmpl × Nat) → List Entry
  | [] => []
  | (t, k) :: rest =>
    match t.direct with
    | some (c, d) => ⟨t, k, s, c, d, true, hash t⟩ :: layout (s + k * c.base.numWords) rest
    | none => ⟨t, k, s, ⟨default, []⟩, wv4 0, false, hash t⟩ :: layout s rest

theorem mem_layout : ∀ {s : Nat} {lib : List (Tmpl × Nat)} {e : Entry}, e ∈ layout s lib →
    e.called = true → e.t.direct = some (e.c, e.out)
  | _, [], _, h, _ => by simp [layout] at h
  | s, (t, k) :: rest, e, h, hl => by
    unfold layout at h
    split at h
    · next c d hc =>
      rcases List.mem_cons.1 h with rfl | h
      · exact hc
      · exact mem_layout h hl
    · rcases List.mem_cons.1 h with rfl | h
      · cases hl
      · exact mem_layout h hl

/-- The words of every lane. -/
def laneWords (L : List Entry) : Nat := (L.map fun e => e.count * e.n).sum

/-- Reserve `n` words (the lanes) without naming them. -/
def skipWords (n : Nat) : SlabM Unit :=
  ⟨fun s => ((), { s with nextWord := s.nextWord + n }),
   fun _ => ⟨by simp, fun _ h => h, ⟨[], by simp⟩, fun _ h => h⟩⟩

theorem skipWords_pubIoRev (n : Nat) (s : SlabSt) : ((skipWords n).run s).2.pubIoRev = s.pubIoRev := rfl

/-- An entry's instances' glue rows as a uniform row block. -/
def Entry.block (e : Entry) : UniformRowBlock :=
  ⟨e.count, 0, (List.range e.n).map fun k => .affine (e.base + k) e.n, e.c.base.andRows, []⟩

/-- A call family of the template as the family of all the entry's instances: port `(off, _)` of
instance `r` at word `base + off + r * n`. -/
def Entry.fam (e : Entry) (f : SlabCall.Family) : SlabCall.Family :=
  ⟨e.count, f.ins.map fun p => (e.base + p.1, e.n), f.outs.map fun p => (e.base + p.1, e.n)⟩

/-- The entry's Keccak-f calls: one family per call of the template, over all its instances. -/
def Entry.fams (e : Entry) : List SlabCall.Family :=
  e.c.calls.flatMap fun b => b.families.map e.fam

/-- The template has its call form and its shape checks; its circuit is AND rows and calls of one
instance each, with no public words; its rows read its own words. -/
def Entry.ok (e : Entry) : Bool :=
  e.called && e.t.ok && e.c.base.pubIoWords.isEmpty && e.c.base.mulRows.isEmpty &&
  e.c.base.shoutReads.isEmpty && e.c.base.blocks.isEmpty &&
  e.c.calls.all (fun b => b.families.all (·.count == 1)) &&
  e.c.base.andRows.all fun r => (SlabCall.rowWords r).all (· < e.n)

/-- The words of the lane at offset `o`. -/
def lv (w : Nat → BitVec 64) (o : Nat) : Nat → BitVec 64 := fun k => w (o + k)

/-- Every instance of every entry: its template's `Fact` of its words. -/
def LanesHold (w : Nat → BitVec 64) (L : List Entry) : Prop :=
  ∀ e ∈ L, ∀ r, r < e.count → e.t.Fact (lv w (e.base + r * e.n)) e.out

theorem block_view (e : Entry) (r : Nat) (w : Nat → BitVec 64) {k : Nat} (hk : k < e.n) :
    e.block.view r w k = lv w (e.base + r * e.n) k := by
  simp only [UniformRowBlock.view, Entry.block, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, BlockRef.value, lv]
  congr 1; omega

/-- The Keccak-f calls of a block's lanes hold. -/
def CallsHold (w : Nat → BitVec 64) (e : Entry) : Prop :=
  ∀ f ∈ e.fams, ∀ r, r < f.count → keccakFCo.Rel ((f.inWords r).map w) ((f.outWords r).map w)

/-- **An entry's calls hold of every witness of a circuit that carries them.** `c` has a block of Keccak-f calls (`b`) with every family of the
entry among its families; `CallsHold` is then that block's clause of `c.Sat`, read at the entry's families. The circuits that take
`lanesHold_of_blocks` (`BlockState.stateCircuit`, `Weth9BlockCircuit.batchCircuit`) carry the families of all their lanes as their one block
of calls, so each gets `CallsHold` from its own witness and from nothing else. -/
theorem callsHold_of_sat {c : Dsig.Compiler.SlabCall.Circuit} {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    {b : Dsig.Compiler.SlabCall.CallBlock} (hb : b ∈ c.calls) (hco : b.co = keccakFCo) {e : Entry}
    (hfam : ∀ f ∈ e.fams, f ∈ b.families) (hsat : c.Sat pubIo w) : CallsHold w e := by
  intro f hf r hr
  rw [← hco]
  exact hsat.2 b hb f (hfam f hf) r hr

/-- **Each instance satisfies its template's circuit with calls** when the entry's block and its
call families hold. -/
theorem lane_sat (w : Nat → BitVec 64) (e : Entry) (hok : e.ok = true) (hco : ∀ b ∈ e.c.calls, b.co = keccakFCo)
    (hb : e.block.Sat [] w) (hc : CallsHold w e) (r : Nat) (hr : r < e.count) :
    e.c.Sat [] (lv w (e.base + r * e.n)) := by
  simp only [Entry.ok, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hpub⟩, hmul⟩, hrd⟩, hblk⟩, hone⟩, hbd⟩ := hok
  refine ⟨(sat_iff_pubIo _ _ _).2 ⟨by rw [hpub]; rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro row hrow
    have hrow' : row ∈ e.c.base.andRows := by simpa [SlabCircuit.allAndRows, hblk] using hrow
    refine (SlabCall.row_sat_congr fun i hi => ?_).1 ((hb r hr).1 row hrow')
    exact block_view e r w (hbd row hrow' i hi)
  · intro row hrow; rw [hmul] at hrow; cases hrow
  · intro rd hrd'; simp [SlabCircuit.allShoutReads, hblk, hrd] at hrd'
  · intro b hb' f hf r' hr'
    have h1 : f.count = 1 := hone b hb' f hf
    have h0 : r' = 0 := by omega
    subst h0
    rw [hco b hb']
    have := hc (e.fam f) (List.mem_flatMap.2 ⟨b, hb', List.mem_map_of_mem hf⟩) r hr
    have e1 : ((e.fam f).inWords r).map w = (f.inWords 0).map (lv w (e.base + r * e.n)) := by
      simp only [SlabCall.Family.inWords, Entry.fam, List.map_map]
      apply List.map_congr_left; intro p _
      simp only [Function.comp_apply, lv, SlabCall.portWord, Nat.zero_mul, Nat.add_zero]; congr 1; omega
    have e2 : ((e.fam f).outWords r).map w = (f.outWords 0).map (lv w (e.base + r * e.n)) := by
      simp only [SlabCall.Family.outWords, Entry.fam, List.map_map]
      apply List.map_congr_left; intro p _
      simp only [Function.comp_apply, lv, SlabCall.portWord, Nat.zero_mul, Nat.add_zero]; congr 1; omega
    rw [← e1, ← e2]; exact this

/-- **The lanes hold when the blocks and their calls do.** -/
theorem lanesHold_of_blocks (w : Nat → BitVec 64) (s : Nat) (lib : List (Tmpl × Nat))
    (hok : ∀ e ∈ layout s lib, e.ok = true) (hb : ∀ e ∈ layout s lib, e.block.Sat [] w)
    (hc : ∀ e ∈ layout s lib, CallsHold w e) : LanesHold w (layout s lib) := by
  intro e he r hr
  have hk := hok e he
  have hl : e.called = true ∧ e.t.ok = true := by
    simp only [Entry.ok, Bool.and_eq_true] at hk
    exact ⟨hk.1.1.1.1.1.1.1, hk.1.1.1.1.1.1.2⟩
  have hm := mem_layout he hl.1
  exact Tmpl.direct_fact hl.2 hm (lane_sat w e hk (Tmpl.direct_co hm) (hb e he) (hc e he) r hr)

#assert_std_axioms lanesHold_of_blocks

/-- Instance `r` of template `t`: its offset and digest words. -/
def lane (L : List Entry) (t : Tmpl) (r : Nat) : Option (Nat × WVec 4) :=
  match L.find? (fun e => e.h == hash t && e.t == t) with
  | some e => if r < e.count then some (e.base + r * e.n, e.out) else none
  | none => none

theorem lane_fact {w : Nat → BitVec 64} {L : List Entry} (hL : LanesHold w L) {t : Tmpl} {r o : Nat}
    {d : WVec 4} (h : lane L t r = some (o, d)) : t.Fact (lv w o) d := by
  unfold lane at h
  split at h
  · next e he =>
    have hm := List.mem_of_find?_eq_some he
    have ht : e.t = t := by
      have := List.find?_some he
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this.2
    split at h
    · next hr =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [← ht]; exact hL e hm r hr
    · cases h
  · cases h

/-! ## Words of a lane as the block's words -/

def shW (o : Nat) (x : WWord) : WWord := ⟨o + x.idx⟩
def shV (o : Nat) (d : WVec 4) : WVec 4 := ⟨d.words.map (shW o), by simp [d.len_eq]⟩

theorem wordBytes_lv (w : Nat → BitVec 64) (o : Nat) (ks : List Nat) :
    wordBytes (lv w o) ks = wordBytes w (ks.map (o + ·)) := by
  show (ks.map (lv w o)).flatMap le8 = ((ks.map (o + ·)).map w).flatMap le8
  rw [List.map_map]; rfl

theorem shV_indices (o : Nat) (d : WVec 4) : (shV o d).indices = d.indices.map (o + ·) := by
  simp [shV, WVec.indices, shW, List.map_map, Function.comp_def]

theorem hashed_lv {w : Nat → BitVec 64} {o : Nat} {d : WVec 4} {n : Node} :
    Hashed (lv w o) d n ↔ Hashed w (shV o d) n := by
  unfold Hashed Digest; rw [wordBytes_lv, shV_indices]

theorem ref_lv {w : Nat → BitVec 64} {o : Nat} {d : WVec 4} {n : Node} :
    Ref (lv w o) d n ↔ Ref w (shV o d) n := by
  unfold Ref; rw [wordBytes_lv, shV_indices]

theorem vals_lv (w : Nat → BitVec 64) (o : Nat) (ws : List WWord) :
    ws.map (·.val (lv w o)) = (ws.map (shW o)).map (·.val w) := by
  simp [WWord.val, lv, shW, List.map_map, Function.comp_def]

theorem wordBytes_congr {w w' : Nat → BitVec 64} {xs ys : List WWord} (h : xs.map (·.val w) = ys.map (·.val w')) :
    wordBytes w (xs.map (·.idx)) = wordBytes w' (ys.map (·.idx)) := by
  unfold wordBytes
  rw [List.map_map, List.map_map]
  exact congrArg (List.flatMap le8) h

theorem ref_congr {w : Nat → BitVec 64} {d d' : WVec 4} {n : Node} (h : d.vals w = d'.vals w) :
    Ref w d n → Ref w d' n := by
  unfold Ref; rw [wordBytes_vals, wordBytes_vals, h]; exact id

/-- Rows saying the words `xs` and `ys` are equal, pairwise. -/
def linkRows (xs ys : List WWord) : List SlabAndRow :=
  List.zipWith SlabAndRow.eqLin (xs.map (·.lin)) (ys.map (·.lin))

/-- `linkRows` without the rows that tie a word to itself: a child whose words are its parent's
port words (a hole, whose label is the port it sits in) needs none. -/
def linkNe : List WWord → List WWord → List SlabAndRow
  | x :: xs, y :: ys => (if x.idx = y.idx then [] else [SlabAndRow.eqLin x.lin y.lin]) ++ linkNe xs ys
  | _, _ => []

theorem linkNe_vals (w : Nat → BitVec 64) : ∀ (xs ys : List WWord), xs.length = ys.length →
    (∀ r ∈ linkNe xs ys, r.Sat w) → xs.map (·.val w) = ys.map (·.val w)
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [linkNe, List.mem_append] at h
    have hr := linkNe_vals w xs ys (by simpa using hl) (fun r hr => h r (.inr hr))
    have hx : x.val w = y.val w := by
      by_cases hxy : x.idx = y.idx
      · cases x; cases y; simp only at hxy; subst hxy; rfl
      · have h1 := h (SlabAndRow.eqLin x.lin y.lin) (.inl (by simp [hxy]))
        rw [eqLin_sat_iff, WWord.eval_lin, WWord.eval_lin] at h1; exact h1
    simp only [List.map_cons, hx, hr]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- An unsatisfiable row: a lane the layout does not hold. -/
def noLane : SlabM Unit := emitRow ⟨.const 1#64, .const 1#64, .zero⟩

theorem noLane_sound (w : Nat → BitVec 64) : SlabSound w noLane (fun _ => False) :=
  (emitRow_sound w _).weaken fun _ h => by
    simp [SlabAndRow.Sat, SlabLin.eval, SlabLin.const, SlabLin.zero] at h

/-- The words of the lane at `o` from `k` on, `m` of them. -/
def laneWs (o k m : Nat) : List WWord := (List.range m).map fun i => ⟨o + k + i⟩

theorem laneWs_vals (w : Nat → BitVec 64) (o k m : Nat) :
    (laneWs o k m).map (·.val w) = (List.range m).map fun i => lv w o (k + i) := by
  unfold laneWs; rw [List.map_map]; apply List.map_congr_left; intro i _
  show w (o + k + i) = w (o + (k + i)); rw [Nat.add_assoc]

theorem ww4_vals (w : Nat → BitVec 64) (o k : Nat) :
    (ww4 k).map (·.val (lv w o)) = (laneWs o k 4).map (·.val w) := by
  rw [laneWs_vals]; rfl

/-- The path words of a lane hold the path's bytes: the words equal `packW` of them. -/
theorem pathOk_lv (w : Nat → BitVec 64) (o : Nat) (bs : Raw)
    (h : (laneWs o 0 (pwN bs.length)).map (·.val w) = packW bs) :
    PathOk (lv w o) (List.range (pwN bs.length)) bs.length bs := by
  obtain ⟨hb, hl⟩ := packW_bytes bs
  have hw : wordBytes (lv w o) (List.range (pwN bs.length)) = bs ++ List.replicate (8 * ((bs.length + 7) / 8) - bs.length) 0 := by
    rw [← hb, ← h, laneWs_vals]
    simp only [Nat.zero_add]; rfl
  refine ⟨by rw [hw]; simp, by simp [pwN]; omega, fun j hj => ?_⟩
  rw [hw, List.getD_eq_getElem?_getD]
  by_cases hj' : j < bs.length + (8 * ((bs.length + 7) / 8) - bs.length)
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate]; split <;> rfl
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-! ## Taking one instance -/

/-- Rows tying each child's words to a branch lane's ports, the first at word `k`. -/
def kidLinks (o : Nat) : Nat → List (Nat × WVec 4) → List SlabAndRow
  | _, [] => []
  | k, (_, d) :: ds => linkNe (laneWs o k 4) d.words ++ kidLinks o (k + 4) ds

theorem kidLinks_rel (w : Nat → BitVec 64) (o : Nat) : ∀ (k : Nat) (ds : List (Nat × WVec 4)) (ns : List (Nat × Node)),
    (∀ r ∈ kidLinks o k ds, r.Sat w) → KidsRel w ds ns → KidsRel (lv w o) (kidPorts k (ds.map (·.1))) ns
  | _, [], [], _, _ => trivial
  | k, (j, d) :: ds, (j', n) :: ns, hr, ⟨hj, hd, hrest⟩ => by
    simp only [kidLinks, List.mem_append] at hr
    have hv := linkNe_vals w (laneWs o k 4) d.words (by simp [laneWs, d.len_eq]) (fun r h => hr r (.inl h))
    refine ⟨hj, ref_lv.2 (ref_congr ?_ hd), kidLinks_rel w o (k + 4) ds ns (fun r h => hr r (.inr h)) hrest⟩
    show d.words.map (·.val w) = ((ww4 k).map (shW o)).map (·.val w)
    rw [← vals_lv, ww4_vals, hv]
  | _, [], _ :: _, _, h => absurd h id
  | _, _ :: _, [], _, h => absurd h id

/-- **A branch node, by its template.** Lane `r` of `.br` (the children's indices), its child
ports tied to the words `ds`. -/
def brUse (L : List Entry) (r : Nat) (ds : List (Nat × WVec 4)) : SlabM (WVec 4) :=
  match lane L (.br (ds.map (·.1))) r with
  | none => do noLane; pure (wv4 0)
  | some (o, d) => do
    emitRows (kidLinks o 0 ds)
    pure (shV o d)

theorem brUse_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (r : Nat) (ds : List (Nat × WVec 4)) :
    SlabSound w (brUse L r ds) (fun d => ∀ ns, KidsRel w ds ns →
      Hashed w d (.branch ((List.range 16).map fun j => (ns.lookup j).getD .empty))) := by
  unfold brUse
  split
  · exact (noLane_sound w).step fun _ h => h.elim
  · next o d he =>
    have hf := lane_fact hL he
    refine (emitRows_sound w _).step fun _ hr => SlabSound.pure w _ fun ns hds => ?_
    exact hashed_lv.1 (hf ns (kidLinks_rel w o 0 ds ns hr hds))

/-- **An extension node, by its template.** Lane `r` of `.ext` (its path's hex-prefix length), its
path words the constant bytes of `p`, its child port tied to `c`. -/
def extUse (L : List Entry) (r : Nat) (p : List Nat) (c : WVec 4) : SlabM (WVec 4) :=
  let l := (hp p false).length
  match lane L (.ext l) r with
  | none => do noLane; pure (wv4 0)
  | some (o, d) => do
    emitRows (eqConstRows (laneWs o 0 (pwN l)) (packW (hp p false)))
    emitRows (linkNe (laneWs o (pwN l) 4) c.words)
    pure (shV o d)

theorem extUse_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (r : Nat) (p : List Nat)
    (c : WVec 4) (hnp : Nibs p) :
    SlabSound w (extUse L r p c) (fun d => ∀ n, Ref w c n → Hashed w d (.ext p n)) := by
  unfold extUse
  dsimp only
  split
  · exact (noLane_sound w).step fun _ h => h.elim
  · next o d he =>
    have hf := lane_fact hL he
    apply (emitRows_sound w _).step; intro _ h1
    refine (emitRows_sound w _).step fun _ h2 => SlabSound.pure w _ fun n hn => ?_
    have hp1 := eqConstRows_vals w _ _ (by simp [laneWs, (packW_bytes _).2, pwN]) h1
    have hp2 := linkNe_vals w (laneWs o (pwN (hp p false).length) 4) c.words (by simp [laneWs, c.len_eq]) h2
    refine hashed_lv.1 (hf p n hnp (pathOk_lv w o _ hp1) (ref_lv.2 (ref_congr ?_ hn)))
    show c.words.map (·.val w) = ((ww4 _).map (shW o)).map (·.val w)
    rw [← vals_lv, ww4_vals, hp2]

/-- **An account leaf, by its template.** Lane `r` of `.aleaf`, its path words the constant
bytes of `p`, its field ports tied to the nonce and balance limbs `n`, `b` and the storage root
and code hash words `s`, `c`. -/
def aleafUse (L : List Entry) (r : Nat) (p : List Nat) (cn cb : Cls) (n b : List WWord) (s c : List Nat) :
    SlabM (WVec 4) :=
  let l := (hp p true).length
  match lane L (.aleaf l cn cb) r with
  | none => do noLane; pure (wv4 0)
  | some (o, d) => do
    emitRows (eqConstRows (laneWs o 0 (pwN l)) (packW (hp p true)))
    emitRows (linkRows (laneWs o (pwN l) 4) n)
    emitRows (linkRows (laneWs o (pwN l + 4) 4) b)
    emitRows (linkRows (laneWs o (pwN l + 8) 4) (s.map WWord.mk))
    emitRows (linkRows (laneWs o (pwN l + 12) 4) (c.map WWord.mk))
    pure (shV o d)

theorem link4 (w : Nat → BitVec 64) (o k : Nat) (ys : List WWord) (hy : ys.length = 4)
    (h : ∀ r ∈ linkRows (laneWs o k 4) ys, r.Sat w) : (ww4 k).map (·.val (lv w o)) = ys.map (·.val w) := by
  rw [ww4_vals]; exact eqRows_vals w _ _ (by simp [laneWs, hy]) h

theorem idx_map_mk (s : List Nat) : (s.map WWord.mk).map (·.idx) = s := by simp [Function.comp_def]

theorem aleafUse_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (r : Nat) (p : List Nat)
    (cn cb : Cls) (n b : List WWord) (s c : List Nat) (hn : n.length = 4) (hb : b.length = 4)
    (hs : s.length = 4) (hc : c.length = 4) (hnp : Nibs p) :
    SlabSound w (aleafUse L r p cn cb n b s c) (fun d =>
      Hashed w d (.leaf p (acctVal (valOf w n) (valOf w b) (wordBytes w s) (wordBytes w c)))) := by
  unfold aleafUse
  dsimp only
  split
  · exact (noLane_sound w).step fun _ h => h.elim
  · next o d he =>
    have hf := lane_fact hL he
    apply (emitRows_sound w _).step; intro _ h1
    apply (emitRows_sound w _).step; intro _ h2
    apply (emitRows_sound w _).step; intro _ h3
    apply (emitRows_sound w _).step; intro _ h4
    refine (emitRows_sound w _).step fun _ h5 => SlabSound.pure w _ ?_
    have hp1 := eqConstRows_vals w _ _ (by simp [laneWs, (packW_bytes _).2, pwN]) h1
    have h := hashed_lv.1 (hf p hnp (pathOk_lv w o _ hp1))
    rw [valOf_congr (link4 w o _ n hn h2), valOf_congr (link4 w o _ b hb h3)] at h
    have hS := wordBytes_congr (link4 w o _ (s.map WWord.mk) (by simp [hs]) h4)
    have hC := wordBytes_congr (link4 w o _ (c.map WWord.mk) (by simp [hc]) h5)
    rw [idx_map_mk] at hS hC
    simpa only [WVec.indices, wv4, hS, hC] using h

/-- The storage-leaf template of a path of `l` hex-prefix bytes: a word of `len` bytes, or a word
below 128 (`sm`). -/
def sleafT (l len : Nat) (sm : Bool) : Tmpl := if sm then .sleafS l else .sleaf l len

theorem sleafT_fact {w : Nat → BitVec 64} {d : WVec 4} (l len : Nat) (sm : Bool) :
    (sleafT l len sm).Fact w d → valOf w (ww4 (pwN l)) ≠ 0 ∧ ∀ p, Nibs p →
      PathOk w (List.range (pwN l)) l (hp p true) → Hashed w d (.leaf p (rlpBytes (beBytes (valOf w (ww4 (pwN l)))))) := by
  cases sm <;> exact id

/-- **A storage leaf, by its template.** -/
def sleafUse (L : List Entry) (r : Nat) (p : List Nat) (len : Nat) (sm : Bool) (v : List WWord) : SlabM (WVec 4) :=
  let l := (hp p true).length
  match lane L (sleafT l len sm) r with
  | none => do noLane; pure (wv4 0)
  | some (o, d) => do
    emitRows (eqConstRows (laneWs o 0 (pwN l)) (packW (hp p true)))
    emitRows (linkRows (laneWs o (pwN l) 4) v)
    pure (shV o d)

theorem sleafUse_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (r : Nat) (p : List Nat)
    (len : Nat) (sm : Bool) (v : List WWord) (hv : v.length = 4) (hnp : Nibs p) :
    SlabSound w (sleafUse L r p len sm v) (fun d =>
      valOf w v ≠ 0 ∧ Hashed w d (.leaf p (rlpBytes (beBytes (valOf w v))))) := by
  unfold sleafUse
  dsimp only
  split
  · exact (noLane_sound w).step fun _ h => h.elim
  · next o d he =>
    have hf := sleafT_fact _ _ _ (lane_fact hL he)
    apply (emitRows_sound w _).step; intro _ h1
    refine (emitRows_sound w _).step fun _ h2 => SlabSound.pure w _ ?_
    have hp1 := eqConstRows_vals w _ _ (by simp [laneWs, (packW_bytes _).2, pwN]) h1
    have hv' := valOf_congr (link4 w o _ v hv h2)
    rw [← hv']
    exact ⟨hf.1, hashed_lv.1 (hf.2 p hnp (pathOk_lv w o _ hp1))⟩

/-- **An address's key, by its template**: tied to the limbs `a` and to the constant key words. -/
def akeyUse (L : List Entry) (r : Nat) (a : List WWord) (key : List (BitVec 64)) : SlabM Unit :=
  match lane L .akey r with
  | none => noLane
  | some (o, d) => do
    emitRows (linkRows (laneWs o 0 4) a)
    emitRows (eqConstRows (shV o d).words key)

theorem akeyUse_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (r : Nat) (a : List WWord)
    (key : List (BitVec 64)) (ha : a.length = 4) (hk : key.length = 4) :
    SlabSound w (akeyUse L r a key) (fun _ =>
      valOf w a < 2 ^ 160 ∧ (addrOf w a).toNat = valOf w a ∧ addrKey (addrOf w a) = keyNibsOf key) := by
  unfold akeyUse
  split
  · exact (noLane_sound w).weaken fun _ h => h.elim
  · next o d he =>
    have hf := lane_fact hL he
    apply (emitRows_sound w _).step; intro _ h1
    refine (emitRows_sound w _).weaken fun _ h2 => ?_
    have hva := valOf_congr (link4 w o 0 a ha h1)
    have hkv := eqConstRows_vals w _ key (by rw [(shV o d).len_eq, hk]) h2
    obtain ⟨h1', h2', h3'⟩ := hf
    have hao : addrOf (lv w o) (ww4 0) = addrOf w a := by unfold addrOf; rw [hva]
    refine ⟨hva ▸ h1', by rw [← hao, ← hva]; exact h2', ?_⟩
    rw [← hao, h3', wordBytes_lv, ← shV_indices, wordBytes_vals]
    show keyNibs (((shV o d).words.map (·.val w)).flatMap le8) = _
    rw [hkv]; rfl

/-- **A slot's key, by its template.** -/
def skeyUse (L : List Entry) (r : Nat) (x : List WWord) (key : List (BitVec 64)) : SlabM Unit :=
  match lane L .skey r with
  | none => noLane
  | some (o, d) => do
    emitRows (linkRows (laneWs o 0 4) x)
    emitRows (eqConstRows (shV o d).words key)

theorem skeyUse_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (r : Nat) (x : List WWord)
    (key : List (BitVec 64)) (hx : x.length = 4) (hk : key.length = 4) :
    SlabSound w (skeyUse L r x key) (fun _ => slotKey (slotOf w x).toNat = keyNibsOf key) := by
  unfold skeyUse
  split
  · exact (noLane_sound w).weaken fun _ h => h.elim
  · next o d he =>
    have hf := lane_fact hL he
    apply (emitRows_sound w _).step; intro _ h1
    refine (emitRows_sound w _).weaken fun _ h2 => ?_
    have hvx := link4 w o 0 x hx h1
    have hkv := eqConstRows_vals w _ key (by rw [(shV o d).len_eq, hk]) h2
    have hso : slotOf (lv w o) (ww4 0) = slotOf w x := by
      unfold slotOf linsOf
      rw [List.map_map, List.map_map]
      simp only [Function.comp_def, WWord.eval_lin]
      rw [hvx]
    show slotKey (slotOf w x).toNat = keyNibs _
    rw [← hso, hf, wordBytes_lv, ← shV_indices, wordBytes_vals]
    show keyNibs (((shV o d).words.map (·.val w)).flatMap le8) = _
    rw [hkv]

/-- **A constant's digest, by its template**: lane `r` of `.lit bs`, whose digest words hold
Keccak-256 of `bs`; no rows of the block's own. -/
def litUse (L : List Entry) (r : Nat) (bs : Raw) : SlabM (WVec 4) :=
  match lane L (.lit bs) r with
  | none => do noLane; pure (wv4 0)
  | some (o, d) => pure (shV o d)

theorem litUse_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (r : Nat) (bs : Raw) :
    SlabSound w (litUse L r bs) (fun d => wordBytes w d.indices = kec bs) := by
  unfold litUse
  split
  · exact (noLane_sound w).step fun _ h => h.elim
  · next o d he =>
    have hf : wordBytes (lv w o) d.indices = kec bs := lane_fact hL he
    refine SlabSound.pure w _ ?_
    rw [shV_indices, ← wordBytes_lv]; exact hf

/-- **A mapping's slot, by its template**: lane `r` of `.mapkey p`, its key word tied to the limbs
`x`; its digest words hold Keccak-256 of the key word and `p`. -/
def mapUse (L : List Entry) (r p : Nat) (x : List SlabLin) : SlabM (WVec 4) :=
  match lane L (.mapkey p) r with
  | none => do noLane; pure (wv4 0)
  | some (o, d) => do
    TxWords.eqW (linsOf (laneWs o 0 4)) x
    pure (shV o d)

theorem mapUse_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (r p : Nat) (x : List SlabLin)
    (hx : x.length = 4) :
    SlabSound w (mapUse L r p x) (fun d =>
      wordBytes w d.indices = kec ((u256Of (x.map (·.eval w))).toBytes ++ (Nat.toU256 p).toBytes)) := by
  unfold mapUse
  split
  · exact (noLane_sound w).step fun _ h => h.elim
  · next o d he =>
    have hf : wordBytes (lv w o) d.indices = _ := lane_fact hL he
    refine (emitRows_sound w _).step fun _ h1 => SlabSound.pure w _ ?_
    have hv := TxWords.eqRowsLin_vals w (linsOf (laneWs o 0 4)) x (by simp [linsOf, laneWs, hx]) h1
    have hso : slotOf (lv w o) (ww4 0) = u256Of (x.map (·.eval w)) := by
      rw [← hv]
      unfold slotOf linsOf
      rw [List.map_map, List.map_map]
      simp only [Function.comp_def, WWord.eval_lin]
      rw [ww4_vals]
    rw [shV_indices, ← wordBytes_lv, hf, hso]

/-- **The bytes of `n` words hashed, by their template**: the digest words of lane `r` of `.raw n`
hold Keccak-256 of the lane's first `n` words. -/
theorem raw_lane {w : Nat → BitVec 64} {L : List Entry} (hL : LanesHold w L) {r n o : Nat} {d : WVec 4}
    (h : lane L (.raw n) r = some (o, d)) :
    wordBytes w (shV o d).indices = kec ((List.range n).flatMap fun j => le8 (w (o + j))) := by
  have hf : wordBytes (lv w o) d.indices = kec (wordBytes (lv w o) (List.range n)) := lane_fact hL h
  rw [shV_indices, ← wordBytes_lv, hf]
  unfold wordBytes
  rw [List.flatMap_map]
  rfl

theorem mapUse_noPub (L : List Entry) (r p : Nat) (x : List SlabLin) : Sym.NoPub (mapUse L r p x) := by
  unfold mapUse; split <;> exact Sym.NoPub.of fun _ => rfl

#assert_std_axioms mapUse_sound

#assert_std_axioms brUse_sound extUse_sound aleafUse_sound sleafUse_sound akeyUse_sound skeyUse_sound litUse_sound

theorem brUse_noPub (L : List Entry) (r : Nat) (ds : List (Nat × WVec 4)) : Sym.NoPub (brUse L r ds) := by
  unfold brUse; split
  · exact Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _
  · exact Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _

theorem extUse_noPub (L : List Entry) (r : Nat) (p : List Nat) (c : WVec 4) : Sym.NoPub (extUse L r p c) := by
  unfold extUse; dsimp only; split
  · exact Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _
  · exact Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ =>
      Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _

theorem aleafUse_noPub (L : List Entry) (r : Nat) (p : List Nat) (cn cb : Cls) (n b : List WWord) (s c : List Nat) :
    Sym.NoPub (aleafUse L r p cn cb n b s c) := by
  unfold aleafUse; dsimp only; split
  · exact Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _
  · exact Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ =>
      Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ =>
      Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _

theorem sleafUse_noPub (L : List Entry) (r : Nat) (p : List Nat) (len : Nat) (sm : Bool) (v : List WWord) :
    Sym.NoPub (sleafUse L r p len sm v) := by
  unfold sleafUse; dsimp only; split
  · exact Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _
  · exact Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ =>
      Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _

theorem akeyUse_noPub (L : List Entry) (r : Nat) (a : List WWord) (key : List (BitVec 64)) :
    Sym.NoPub (akeyUse L r a key) := by
  unfold akeyUse; split
  · exact Sym.NoPub.of fun _ => rfl
  · exact Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.of fun _ => rfl

theorem litUse_noPub (L : List Entry) (r : Nat) (bs : Raw) : Sym.NoPub (litUse L r bs) := by
  unfold litUse; split
  · exact Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.pure _
  · exact Sym.NoPub.pure _

theorem skeyUse_noPub (L : List Entry) (r : Nat) (x : List WWord) (key : List (BitVec 64)) :
    Sym.NoPub (skeyUse L r x key) := by
  unfold skeyUse; split
  · exact Sym.NoPub.of fun _ => rfl
  · exact Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.of fun _ => rfl

/-! ## An opened trie, hashed by its node templates -/

mutual
/-- The reference words of a tree's top: each extension and branch its template's lane `r`. -/
def digT (L : List Entry) (bots : Nat → WVec 4) : OT → SlabM (WVec 4)
  | .leaf i => pure (bots i)
  | .hole h => pure (holeV h)
  | .ext r p c => do
    let d ← digT L bots c
    extUse L r p d
  | .br r kids => do
    let ds ← digKids L bots kids
    brUse L r ds
def digKids (L : List Entry) (bots : Nat → WVec 4) : OKids → SlabM (List (Nat × WVec 4))
  | .nil => pure []
  | .cons j t rest => do
    let d ← digT L bots t
    let r ← digKids L bots rest
    pure ((j, d) :: r)
end

mutual
/-- **The reference words of an opened trie.** If every leaf of `t` is hashed by its parent with
the words `bots i`, every accepted witness of `digT L bots t` whose lanes hold gives words that
are the reference of the node `t` spells over the hole references `holeRef w`, and its digest
when the top is not a hole. -/
theorem digT_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L)
    (bots : Nat → WVec 4) (lf : Nat → Node) :
    ∀ t : OT, t.NibsOk → (∀ i ∈ t.bots, Hashed w (bots i) (lf i)) →
      SlabSound w (digT L bots t) (fun d => Ref w d (t.build (holeRef w) lf) ∧
        (t.isHole = false → Hashed w d (t.build (holeRef w) lf)))
  | .leaf i, _, hb => SlabSound.pure w _ ⟨(hb i (by simp [OT.bots])).ref, fun _ => hb i (by simp [OT.bots])⟩
  | .hole h, _, _ => SlabSound.pure w _ ⟨rfl, fun h' => by simp [OT.isHole] at h'⟩
  | .ext r p c, hn, hb => by
    unfold digT
    apply (digT_sound w L hL bots lf c hn.2.2 (fun i hi => hb i (by simpa [OT.bots] using hi))).step
    intro d ⟨hd, _⟩
    refine (extUse_sound w L hL r p d hn.1).weaken fun out hout => ?_
    have hH : Hashed w out (OT.build (holeRef w) lf (.ext r p c)) := hout _ hd
    exact ⟨hH.ref, fun _ => hH⟩
  | .br r kids, hn, hb => by
    unfold digT
    constructor
    intro st rows
    simp only [SlabM.run_bind] at rows ⊢
    let res := (digKids L bots kids).run st
    have kidRows : res.2.RowsSat w := sat_mono ((brUse L r res.1).lawful res.2) rows
    have hds := digKids_rows w L hL bots lf kids hn
      (fun i hi => hb i (by simpa [OT.bots] using hi)) st kidRows
    have hH := (brUse_sound w L hL r res.1).hold res.2 rows _ hds
    exact ⟨hH.ref, fun _ => hH⟩
/-- Recover every child reference at the exact state just before the
branch consumes its ports. No assumption about those references is needed. -/
theorem digKids_rows (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L)
    (bots : Nat → WVec 4) (lf : Nat → Node) (ks : OKids) (hn : ks.NibsOk)
    (hb : ∀ i ∈ ks.bots, Hashed w (bots i) (lf i))
    (st : SlabSt) (rows : ((digKids L bots ks).run st).2.RowsSat w) :
    KidsRel w ((digKids L bots ks).run st).1 (ks.build (holeRef w) lf) := by
  suffices SlabSound w (digKids L bots ks) (fun ds => KidsRel w ds (ks.build (holeRef w) lf))
      from this.hold st rows
  cases ks with
  | nil => exact SlabSound.pure w _ trivial
  | cons j t rest =>
    unfold digKids
    apply (digT_sound w L hL bots lf t hn.1 (fun i hi => hb i (by simp [OKids.bots, hi]))).step
    intro d hd
    have tail : SlabSound w (digKids L bots rest) (fun ds => KidsRel w ds (rest.build (holeRef w) lf)) :=
      ⟨digKids_rows w L hL bots lf rest hn.2 (fun i hi => hb i (by simp [OKids.bots, hi]))⟩
    apply tail.step
    intro r hr
    exact SlabSound.pure w _ ⟨rfl, hd.1, hr⟩
end

theorem digKids_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L)
    (bots : Nat → WVec 4) (lf : Nat → Node) :
    ∀ ks : OKids, ks.NibsOk → (∀ i ∈ ks.bots, Hashed w (bots i) (lf i)) →
      SlabSound w (digKids L bots ks) (fun ds => KidsRel w ds (ks.build (holeRef w) lf)) :=
  fun ks hn hb => ⟨digKids_rows w L hL bots lf ks hn hb⟩

#assert_std_axioms digT_sound

mutual
theorem digT_noPub (L : List Entry) (bots : Nat → WVec 4) : ∀ t : OT, Sym.NoPub (digT L bots t)
  | .leaf _ => Sym.NoPub.pure _
  | .hole _ => Sym.NoPub.pure _
  | .ext _ _ c => Sym.NoPub.bind (digT_noPub L bots c) fun _ => extUse_noPub _ _ _ _
  | .br _ kids => Sym.NoPub.bind (digKids_noPub L bots kids) fun _ => brUse_noPub _ _ _
theorem digKids_noPub (L : List Entry) (bots : Nat → WVec 4) : ∀ k : OKids, Sym.NoPub (digKids L bots k)
  | .nil => Sym.NoPub.pure _
  | .cons _ t rest => Sym.NoPub.bind (digT_noPub L bots t) fun _ =>
      Sym.NoPub.bind (digKids_noPub L bots rest) fun _ => Sym.NoPub.pure _
end

/-! ## Which template a node uses -/

mutual
/-- The templates of a tree's extensions and branches, each with its lane. -/
def lanesT : OT → List (Tmpl × Nat)
  | .leaf _ => []
  | .hole _ => []
  | .ext r p c => (.ext (hp p false).length, r) :: lanesT c
  | .br r kids => (.br kids.idxs, r) :: lanesKids kids
def lanesKids : OKids → List (Tmpl × Nat)
  | .nil => []
  | .cons _ t rest => lanesT t ++ lanesKids rest
end

end Dreggference.Evm.NodeTmpl
