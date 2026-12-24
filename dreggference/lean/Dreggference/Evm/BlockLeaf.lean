-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TrieOpen
import Dreggference.Evm.TxWords

/-!
# The leaves of a block's state circuit, from their words

The pieces `BlockState` puts under the opened tries, each one a gadget over witness words whose
soundness theorem says what node its digest words hash:

* `slotLeafW pw l L v`: a storage leaf holding the word `v` (four limbs), whose minimal big-endian
  bytes number `L` (`1 ≤ L ≤ 32`, checked on the word: `valCheckW`), at any path whose `l`
  hex-prefix bytes the words `pw` hold (`PathOk`). The word is not zero.
* `acctLeafW pw l cn cb n b s c`: an account leaf at any path whose `l` hex-prefix bytes `pw`
  holds, holding `acctVal` of the nonce `n` and balance `b` (limbs; the shapes of their RLP
  strings `cn`, `cb` are checked on the words: `fieldCheckW`), the storage root and code hash held
  by `s` and `c` (four words of 32 bytes).
* `addrKeyT a`: the address held by the limbs `a` is below `2 ^ 160`; its key words, Keccak-256
  of its 20 bytes computed in the circuit.
* `slotKeyT x`: the key words of the slot word `x`, Keccak-256 of its 32 big-endian bytes.
* `acctEmptyW`, `acctNotEmptyW`: an account's nonce, balance and code hash words are those of an
  empty account, or are not (by the one field the prover names).

No gadget holds a path or a key as a constant: each is the same circuit for every block
(`NodeTmpl` makes them templates), and a block's paths and keys are words.
-/

namespace Dreggference.Evm.BlockLeaf
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds
open Dreggference.Evm.TrieOpen Dreggference.Evm.TxWords
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
open PanZk.Zkvm.Word256 (linsVal)
set_option autoImplicit false

/-! ## Words -/

/-- Four words from position `o` of `ins` (defaults past the end). -/
def in4 (ins : List WWord) (o : Nat) : List WWord := (vec4 (ins.drop o)).words

theorem in4_length (ins : List WWord) (o : Nat) : (in4 ins o).length = 4 := rfl

def linsOf (ws : List WWord) : List SlabLin := ws.map (·.lin)

/-- The number four limbs hold. -/
def valOf (w : Nat → BitVec 64) (ws : List WWord) : Nat := linsVal w (linsOf ws)

/-- The bytes four words hold, eight little-endian bytes each. -/
def bytesOf (w : Nat → BitVec 64) (ws : List WWord) : Raw := wordBytes w (ws.map (·.idx))

/-- The key nibbles of constant key words. -/
def keyNibsOf (key : List (BitVec 64)) : List Nat := keyNibs (key.flatMap le8)

/-- The length of a path's RLP string of `l` hex-prefix bytes. -/
def pathStrLen (l : Nat) : Nat := if l = 1 then 1 else l + 1

/-- A path's RLP string, its `l` hex-prefix bytes the first bytes of the words `pw`. -/
def pathSegsW (pw : List Nat) (l : Nat) : List Seg :=
  if l = 1 then [.r pw 0 1] else [.c [UInt8.ofNat (128 + l)], .r pw 0 l]

/-- The words `pw` hold the `l` bytes `bs`, then zeros. -/
def PathOk (w : Nat → BitVec 64) (pw : List Nat) (l : Nat) (bs : Raw) : Prop :=
  (wordBytes w pw).take l = bs ∧ l ≤ 8 * pw.length ∧ ∀ j, l ≤ j → (wordBytes w pw).getD j 0 = 0

def zeros4 : List SlabLin := [.zero, .zero, .zero, .zero]

theorem linsVal_zeros4 (w : Nat → BitVec 64) : linsVal w zeros4 = 0 := by
  simp [zeros4, Sym.linsVal_eq_natLE, Sym.natLE, eval_zero]

theorem valOf_lt (w : Nat → BitVec 64) (ws : List WWord) (h : ws.length = 4) : valOf w ws < 2 ^ 256 := by
  have := PanZk.Zkvm.Word256.linsVal_lt w (linsOf ws); simpa [valOf, linsOf, h] using this

theorem bytesOf_length (w : Nat → BitVec 64) (ws : List WWord) (h : ws.length = 4) : (bytesOf w ws).length = 32 := by
  simp [bytesOf, wordBytes_length, h]

theorem pathSegsW_len (pw : List Nat) (l : Nat) : segsLen (pathSegsW pw l) = pathStrLen l := by
  unfold pathSegsW pathStrLen
  split <;> simp [segsLen, Seg.len] <;> omega

theorem pathSegsW_ok (w : Nat → BitVec 64) (pw : List Nat) (l : Nat) (hl : l ≤ 8 * pw.length)
    (hz : ∀ j, l ≤ j → (wordBytes w pw).getD j 0 = 0) : ∀ pos, segsOk w pos (pathSegsW pw l) := by
  intro pos
  unfold pathSegsW
  split
  · next h => subst h; exact ⟨⟨Nat.zero_le _, by omega, fun j hj => hz j (by omega)⟩, trivial⟩
  · exact ⟨trivial, ⟨Nat.zero_le _, by omega, fun j hj => hz j (by omega)⟩, trivial⟩

theorem hp_head_lt (p : List Nat) (hn : Nibs p) (leaf : Bool) : ((hp p leaf).headD 0).toNat < 128 := by
  have hx : p.headD 0 < 16 := by
    cases p with
    | nil => simp
    | cons a _ => exact hn a (List.mem_cons_self ..)
  have hx' : p.head?.getD 0 < 16 := by
    cases p with
    | nil => simp
    | cons a _ => exact hn a (List.mem_cons_self ..)
  cases leaf <;> by_cases ho : p.length % 2 = 1 <;>
    simp only [hp, ho, ↓reduceIte, List.headD_cons, Bool.false_eq_true] <;>
    simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat] <;> omega

theorem pathSegsW_eval (w : Nat → BitVec 64) (pw : List Nat) (l : Nat) (bs : Raw) (h : PathOk w pw l bs)
    (hl1 : 1 ≤ l) (hl : l < 56) (hb : l = 1 → (bs.headD 0).toNat < 128) :
    (pathSegsW pw l).flatMap (Seg.eval w) = rlpBytes bs := by
  obtain ⟨ht, hle, _⟩ := h
  have hlen : bs.length = l := by rw [← ht, List.length_take, wordBytes_length]; omega
  unfold pathSegsW rlpBytes
  split
  · next h1 =>
    subst h1
    simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.drop_zero, List.append_nil, ht]
    rw [if_pos ⟨hlen, hb rfl⟩]
  · next h1 =>
    simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.drop_zero, List.append_nil, ht]
    rw [if_neg (fun h => h1 (by rw [← hlen]; exact h.1))]
    simp [rlpHeader, hlen, hl]

theorem flatMap_le8_inj : ∀ {xs ys : List (BitVec 64)}, xs.length = ys.length →
    xs.flatMap le8 = ys.flatMap le8 → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h rfl
    rw [Sym.le8_inj h1, flatMap_le8_inj (by simpa using hl) h2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

/-- Rows saying the words `xs` hold the constants `cs`. -/
def eqConstRows (xs : List WWord) (cs : List (BitVec 64)) : List SlabAndRow :=
  List.zipWith SlabAndRow.eqLin (linsOf xs) (cs.map SlabLin.const)

theorem eqConstRows_vals (w : Nat → BitVec 64) (xs : List WWord) (cs : List (BitVec 64))
    (hl : xs.length = cs.length) (h : ∀ r ∈ eqConstRows xs cs, r.Sat w) : xs.map (·.val w) = cs := by
  have := eqRowsLin_vals w (linsOf xs) (cs.map SlabLin.const) (by simp [linsOf, hl]) h
  simpa [linsOf, List.map_map, Function.comp_def, eval_const] using this

/-! ## Distinct keys

A shape names its touched keys as constants, and whoever checks the shape finds them distinct by
sorting them and comparing neighbours: `n - 1` comparisons of 256-bit numbers after the sort, where
comparing every pair makes `n (n - 1) / 2`. -/

/-- Every element is below the next. -/
def chainLt : List Nat → Bool
  | a :: b :: rest => decide (a < b) && chainLt (b :: rest)
  | _ => true

/-- **A strictly increasing chain has no two equal elements**: comparing neighbours is comparing all
pairs. -/
theorem sorted_lt_implies_pairwise_ne : ∀ {l : List Nat}, chainLt l = true → l.Pairwise (· ≠ ·) := by
  have lt : ∀ {l : List Nat}, chainLt l = true → l.Pairwise (· < ·) := by
    intro l
    induction l with
    | nil => intro _; exact List.Pairwise.nil
    | cons a l ih =>
      cases l with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons b r =>
        intro h
        simp only [chainLt, Bool.and_eq_true, decide_eq_true_eq] at h
        have hr := ih h.2
        refine List.pairwise_cons.2 ⟨fun c hc => ?_, hr⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact h.1
        · exact Nat.lt_trans h.1 ((List.pairwise_cons.1 hr).1 c hc)
  intro l h
  exact (lt h).imp fun h => Nat.ne_of_lt h

/-- The keys are pairwise different, found by sorting them. -/
def keysDistinct (ks : List (List (BitVec 64))) : Bool := chainLt ((ks.map Sym.natLE).mergeSort)

theorem keysDistinct_nodup {ks : List (List (BitVec 64))} (h : keysDistinct ks = true) :
    (ks.map keyNibsOf).Nodup := by
  have h1 : (ks.map Sym.natLE).Nodup :=
    (List.mergeSort_perm (ks.map Sym.natLE) _).nodup_iff.1 (sorted_lt_implies_pairwise_ne h)
  have h2 : ks.Pairwise fun a b => Sym.natLE a ≠ Sym.natLE b := List.pairwise_map.1 h1
  refine List.pairwise_map.2 (h2.imp fun {a b} hab he => hab ?_)
  have hb : a.flatMap le8 = b.flatMap le8 := keyNibs_inj he
  have hl : a.length = b.length := by
    have := congrArg List.length hb
    rw [flatMap_le8_length, flatMap_le8_length] at this
    omega
  rw [flatMap_le8_inj hl hb]

#assert_std_axioms sorted_lt_implies_pairwise_ne keysDistinct_nodup

/-! ## A storage leaf -/

/-- A storage leaf holding the nonzero word `v` of `L` minimal bytes, its path's `l` hex-prefix
bytes in the words `pw`. -/
def slotLeafW (pw : List Nat) (l L : Nat) (v : List WWord) : SlabM (WVec 4) := do
  let vm ← Sym.wordMsgW (linsOf v)
  valCheckW L vm
  keccakLayW (segsLen (leafSegsG (pathSegsW pw l) L (vm.map (·.idx))))
    (segLay 0 (leafSegsG (pathSegsW pw l) L (vm.map (·.idx))))

/-- The shape facts of a storage leaf, decided on its two sizes. -/
def slotLeafOk (l L : Nat) : Bool :=
  decide (1 ≤ l) && decide (l < 56) && decide (1 ≤ L) && decide (L ≤ 32) &&
    decide (32 - L ≤ leafValPosK (pathStrLen l) L) && decide (32 ≤ leafLenK (pathStrLen l) L)

theorem slotLeafW_noPub (pw : List Nat) (l L : Nat) (v : List WWord) : Sym.NoPub (slotLeafW pw l L v) :=
  Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ =>
    Sym.NoPub.bind (valCheckW_noPub _ _) fun _ => Sym.NoPub.of (keccakLayW_pubIoRev _ _)

/-- The word is not zero, and the digest words name the leaf holding it at every nibble path
whose hex-prefix bytes `pw` holds. -/
theorem slotLeafW_sound (w : Nat → BitVec 64) (pw : List Nat) (l L : Nat) (v : List WWord) (hv : v.length = 4)
    (hok : slotLeafOk l L = true) :
    SlabSound w (slotLeafW pw l L v) (fun d => valOf w v ≠ 0 ∧
      ∀ p, Nibs p → PathOk w pw l (hp p true) → Hashed w d (.leaf p (rlpBytes (beBytes (valOf w v))))) := by
  simp only [slotLeafOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hl1, hl56⟩, hL1⟩, hL⟩, hpos⟩, h32⟩ := hok
  unfold slotLeafW
  apply (wordMsg_bytes w _ (by simp [linsOf, hv])).step; intro vm ⟨hvm, hvmx⟩
  apply (valCheckW_sound w L hL1 hL vm hvm).step; intro _ hvo
  rw [hvmx] at hvo
  have hvl : (vm.map (·.idx)).length = 4 := by simp [hvm]
  have hx : valOf w v = (u256Of ((linsOf v).map (·.eval w))).toNat :=
    (holds_u256Of w (linsOf v) (by simp [linsOf, hv])).2
  have hne : valOf w v ≠ 0 := by
    rw [hx]
    intro h0
    have := beBytes_toBytes _ L hL1 hL hvo.zero hvo.lead
    rw [h0] at this
    have hl := congrArg List.length this
    simp [beBytes, Jaune.U256.length_toBytes] at hl
    omega
  by_cases hz : l ≤ 8 * pw.length ∧ ∀ j, l ≤ j → (wordBytes w pw).getD j 0 = 0
  · have hps := pathSegsW_ok w pw l hz.1 hz.2
    rw [← pathSegsW_len pw l] at hpos h32
    have hok := leafSegsG_ok w (pathSegsW pw l) hps L _ hvl hL hpos (hvmx ▸ hvo.zero)
    refine (keccakLayW_bytes w _ hok).weaken fun d hd => ⟨hne, fun p hnp hpo => ?_⟩
    have he := leafSegsG_eval w (pathSegsW pw l) hps p
      (pathSegsW_eval w pw l _ hpo hl1 hl56 (fun _ => hp_head_lt p hnp true)) L _ hvl _ hvmx hL1 hL hpos hvo
    refine ⟨?_, rfl, ?_⟩
    · show wordBytes w d.indices = kec (Node.leaf p _).enc
      rw [hd, he, hx]; rfl
    · rw [hx]
      show 32 ≤ (leafNode p _).enc.length
      rw [← he, eval_length w _ 0 hok]
      simpa only [leafSegsG, listSegs, segsLen, Seg.len, leafSegsG_body_len, leafLenK] using h32
  · exact ⟨fun _ _ => ⟨hne, fun p _ hpo => absurd ⟨hpo.2.1, hpo.2.2⟩ hz⟩⟩

#assert_std_axioms slotLeafW_sound

/-! ## A storage leaf of a word below 128

A word `v` with `0 < v < 128` is the one byte `v` as an RLP string, and that byte is again its own
RLP string, so the leaf's value item is the byte alone (where `slotLeafW` writes two headers). -/

/-- The segments of a storage leaf whose value item is the last of the 32 bytes in `vw`. -/
def leafSegsS (ps : List Seg) (vw : List Nat) : List Seg := listSegs (ps ++ fieldSegs vw .small)

/-- A storage leaf holding a word below 128, not zero; its path's `l` hex-prefix bytes in `pw`. -/
def slotLeafSW (pw : List Nat) (l : Nat) (v : List WWord) : SlabM (WVec 4) := do
  let vm ← Sym.wordMsgW (linsOf v)
  fieldCheckW vm .small
  keccakLayW (segsLen (leafSegsS (pathSegsW pw l) (vm.map (·.idx))))
    (segLay 0 (leafSegsS (pathSegsW pw l) (vm.map (·.idx))))

/-- Its shape facts: the value byte is at byte 31 of the encoding or later, and the encoding has at
least 32 bytes. -/
def slotLeafSOk (l : Nat) : Bool :=
  decide (1 ≤ l) && decide (l < 56) &&
    decide (31 ≤ (rlpHeader 192 (pathStrLen l + 1)).length + pathStrLen l) &&
    decide (32 ≤ (rlpHeader 192 (pathStrLen l + 1)).length + (pathStrLen l + 1))

theorem beBytes_small (x : Jaune.U256) (hz : ∀ i, i < 31 → x.toBytes.getD i 0 = 0)
    (hnz : x.toBytes.getD 31 0 ≠ 0) : beBytes x.toNat = x.toBytes.drop 31 :=
  beBytes_toBytes x 1 (by decide) (by decide) hz hnz

theorem slotLeafSW_noPub (pw : List Nat) (l : Nat) (v : List WWord) : Sym.NoPub (slotLeafSW pw l v) :=
  Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ =>
    Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => Sym.NoPub.of (keccakLayW_pubIoRev _ _)

/-- The word is not zero, and the digest words name the leaf holding it at every nibble path
whose hex-prefix bytes `pw` holds: `slotLeafW_sound`'s statement for a word below 128. -/
theorem slotLeafSW_sound (w : Nat → BitVec 64) (pw : List Nat) (l : Nat) (v : List WWord) (hv : v.length = 4)
    (hok : slotLeafSOk l = true) :
    SlabSound w (slotLeafSW pw l v) (fun d => valOf w v ≠ 0 ∧
      ∀ p, Nibs p → PathOk w pw l (hp p true) → Hashed w d (.leaf p (rlpBytes (beBytes (valOf w v))))) := by
  simp only [slotLeafSOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hl1, hl56⟩, hpos⟩, h32⟩ := hok
  unfold slotLeafSW
  apply (wordMsg_bytes w _ (by simp [linsOf, hv])).step; intro vm ⟨hvm, hvmx⟩
  apply (fieldCheckW_sound w vm hvm .small rfl).step; intro _ hc
  have hvl : (vm.map (·.idx)).length = 4 := by simp [hvm]
  have hx : valOf w v = (u256Of ((linsOf v).map (·.eval w))).toNat :=
    (holds_u256Of w (linsOf v) (by simp [linsOf, hv])).2
  have hc' : ClsOk (u256Of ((linsOf v).map (·.eval w))).toBytes .small := by rw [← hvmx]; exact hc
  have hfe := fieldSegs_eval w (vm.map (·.idx)) _ hvmx .small rfl hc'
  obtain ⟨hz0, hnz, hlt⟩ : (∀ i, i < 31 → (u256Of ((linsOf v).map (·.eval w))).toBytes.getD i 0 = 0) ∧
      (u256Of ((linsOf v).map (·.eval w))).toBytes.getD 31 0 ≠ 0 ∧
      ((u256Of ((linsOf v).map (·.eval w))).toBytes.getD 31 0).toNat < 128 := hc'
  have hbe := beBytes_small _ hz0 hnz
  have hne : valOf w v ≠ 0 := by
    rw [hx]
    intro h0
    rw [h0] at hbe
    have hl := congrArg List.length hbe
    simp [beBytes, Jaune.U256.length_toBytes] at hl
  have hone : rlpBytes (rlpBytes (beBytes (valOf w v))) = rlpBytes (beBytes (valOf w v)) := by
    rw [← hx] at hfe
    rw [← hfe]
    simp only [fieldSegs, List.flatMap_cons, List.flatMap_nil, Seg.eval, List.append_nil, hvmx]
    have hd : (u256Of ((linsOf v).map (·.eval w))).toBytes.drop 31 =
        [(u256Of ((linsOf v).map (·.eval w))).toBytes.getD 31 0] := by
      apply List.ext_getElem (by simp [Jaune.U256.length_toBytes])
      intro i h1 _
      have : i = 0 := by simp [Jaune.U256.length_toBytes] at h1; omega
      subst this
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (show 31 < (u256Of ((linsOf v).map (·.eval w))).toBytes.length by simp [Jaune.U256.length_toBytes])]
    rw [hd]
    unfold rlpBytes; rw [if_pos ⟨rfl, by simpa using hlt⟩]
  by_cases hz : l ≤ 8 * pw.length ∧ ∀ j, l ≤ j → (wordBytes w pw).getD j 0 = 0
  · have hps := pathSegsW_ok w pw l hz.1 hz.2
    have hok : segsOk w 0 (leafSegsS (pathSegsW pw l) (vm.map (·.idx))) := by
      refine listSegs_ok w _ _ ?_
      rw [segsOk_append]
      refine ⟨hps _, fieldSegs_ok w _ hvl .small rfl hc _ ?_⟩
      simp only [segsLen_append, pathSegsW_len, fieldSegs_len, Cls.len]
      omega
    refine (keccakLayW_bytes w _ hok).weaken fun d hd => ⟨hne, fun p hnp hpo => ?_⟩
    have he : (leafSegsS (pathSegsW pw l) (vm.map (·.idx))).flatMap (Seg.eval w) =
        (Node.leaf p (rlpBytes (beBytes (valOf w v)))).enc := by
      simp only [Node.enc]
      refine listSegs_eval w _ _ hok.2 _ ?_
      rw [List.flatMap_append, pathSegsW_eval w pw l _ hpo hl1 hl56 (fun _ => hp_head_lt p hnp true), hfe,
        ← hx, hone]
      simp
    refine ⟨?_, rfl, ?_⟩
    · show wordBytes w d.indices = kec (Node.leaf p (rlpBytes (beBytes (valOf w v)))).enc
      rw [hd, he]
    · show 32 ≤ (Node.leaf p (rlpBytes (beBytes (valOf w v)))).enc.length
      rw [← he, eval_length w _ 0 hok]
      simp only [leafSegsS, listSegs, segsLen, Seg.len, segsLen_append, pathSegsW_len, fieldSegs_len, Cls.len]
      omega
  · exact ⟨fun _ _ => ⟨hne, fun p _ hpo => absurd ⟨hpo.2.1, hpo.2.2⟩ hz⟩⟩

#assert_std_axioms slotLeafSW_sound

/-! ## An account leaf -/

/-- An account leaf holding `acctVal` of the nonce and balance limbs `n`, `b` (their RLP strings
of shapes `cn`, `cb`) and the storage root and code hash words `s`, `c`, its path's `l`
hex-prefix bytes in the words `pw`. -/
def acctLeafW (pw : List Nat) (l : Nat) (cn cb : Cls) (n b : List WWord) (s c : List Nat) : SlabM (WVec 4) := do
  let nm ← Sym.wordMsgW (linsOf n)
  let bm ← Sym.wordMsgW (linsOf b)
  fieldCheckW nm cn
  fieldCheckW bm cb
  keccakLayW (segsLen (acctLeafSegs (pathSegsW pw l) cn cb (nm.map (·.idx)) (bm.map (·.idx)) s c))
    (segLay 0 (acctLeafSegs (pathSegsW pw l) cn cb (nm.map (·.idx)) (bm.map (·.idx)) s c))

def acctLeafOk (l : Nat) (cn cb : Cls) : Bool :=
  decide (1 ≤ l) && decide (l < 56) && cn.ok && cb.ok && decide (31 ≤ acctPos (pathStrLen l) cn cb) &&
    decide (32 ≤ acctLeafLen (pathStrLen l) cn cb)

theorem acctLeafW_noPub (pw : List Nat) (l : Nat) (cn cb : Cls) (n b : List WWord) (s c : List Nat) :
    Sym.NoPub (acctLeafW pw l cn cb n b s c) :=
  Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ =>
  Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ =>
  Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ =>
  Sym.NoPub.bind (fieldCheckW_noPub _ _) fun _ => Sym.NoPub.of (keccakLayW_pubIoRev _ _)

/-- The digest words name the account leaf at every nibble path whose hex-prefix bytes `pw`
holds. -/
theorem acctLeafW_sound (w : Nat → BitVec 64) (pw : List Nat) (l : Nat) (cn cb : Cls) (n b : List WWord)
    (s c : List Nat) (hn : n.length = 4) (hb : b.length = 4) (hs : s.length = 4) (hc : c.length = 4)
    (hok : acctLeafOk l cn cb = true) :
    SlabSound w (acctLeafW pw l cn cb n b s c) (fun d => ∀ p, Nibs p → PathOk w pw l (hp p true) →
      Hashed w d (.leaf p (acctVal (valOf w n) (valOf w b) (wordBytes w s) (wordBytes w c)))) := by
  simp only [acctLeafOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hl1, hl56⟩, hcn⟩, hcb⟩, hpos⟩, h32⟩ := hok
  unfold acctLeafW
  apply (wordMsg_bytes w _ (by simp [linsOf, hn])).step; intro nm ⟨hnm, hnmx⟩
  apply (wordMsg_bytes w _ (by simp [linsOf, hb])).step; intro bm ⟨hbm, hbmx⟩
  apply (fieldCheckW_sound w nm hnm _ hcn).step; intro _ hN
  apply (fieldCheckW_sound w bm hbm _ hcb).step; intro _ hB
  rw [hnmx] at hN; rw [hbmx] at hB
  have hl4 : ∀ m : List WWord, m.length = 4 → (m.map (·.idx)).length = 4 := fun m h => by simp [h]
  have hxn : valOf w n = (u256Of ((linsOf n).map (·.eval w))).toNat :=
    (holds_u256Of w (linsOf n) (by simp [linsOf, hn])).2
  have hxb : valOf w b = (u256Of ((linsOf b).map (·.eval w))).toNat :=
    (holds_u256Of w (linsOf b) (by simp [linsOf, hb])).2
  by_cases hex : ∃ p0, Nibs p0 ∧ PathOk w pw l (hp p0 true)
  · obtain ⟨p0, hn0, hpo0⟩ := hex
    have hps := pathSegsW_ok w pw l hpo0.2.1 hpo0.2.2
    rw [← pathSegsW_len pw l] at hpos h32
    have hev := fun p (hnp : Nibs p) (hpo : PathOk w pw l (hp p true)) =>
      acctLeafSegs_eval w (pathSegsW pw l) hps p (pathSegsW_eval w pw l _ hpo hl1 hl56 (fun _ => hp_head_lt p hnp true))
        cn cb hcn hcb _ _ s c (hl4 _ hnm) (hl4 _ hbm) hs hc _ _ hnmx hbmx hN hB hpos
    refine (keccakLayW_bytes w _ (hev p0 hn0 hpo0).1).weaken fun d hd p hnp hpo => ?_
    obtain ⟨hokp, he⟩ := hev p hnp hpo
    rw [hxn, hxb]
    refine ⟨?_, rfl, ?_⟩
    · show wordBytes w d.indices = kec _
      rw [hd, he]
    · rw [← he, eval_length w _ 0 hokp, acctLeafSegs_len]
      exact h32
  · exact ⟨fun _ _ p hnp hpo => absurd ⟨p, hnp, hpo⟩ hex⟩

#assert_std_axioms acctLeafW_sound

/-! ## Keys -/

/-- The limbs of `2 ^ 160 - 1`. -/
def addrMax : List SlabLin :=
  [.const (BitVec.allOnes 64), .const (BitVec.allOnes 64), .const (BitVec.ofNat 64 (2 ^ 32 - 1)), .zero]

theorem linsVal_addrMax (w : Nat → BitVec 64) : linsVal w addrMax = 2 ^ 160 - 1 := by
  simp [addrMax, Sym.linsVal_eq_natLE, Sym.natLE, eval_const, eval_zero]

/-- The address the limbs `a` hold. -/
def addrOf (w : Nat → BitVec 64) (a : List WWord) : Address := (valOf w a).toAddress

/-- The address held by `a` is below `2 ^ 160`; its key words: Keccak-256 of its 20 bytes. -/
def addrKeyT (a : List WWord) : SlabM (WVec 4) := do
  leW (linsOf a) addrMax
  addrKeyW (linsOf a)

theorem addrKeyT_noPub (a : List WWord) : Sym.NoPub (addrKeyT a) :=
  Sym.NoPub.bind (leW_noPub _ _) fun _ => addrKeyW_noPub _

theorem addrKeyT_sound (w : Nat → BitVec 64) (a : List WWord) (ha : a.length = 4) :
    SlabSound w (addrKeyT a) (fun kw => valOf w a < 2 ^ 160 ∧ (addrOf w a).toNat = valOf w a ∧
      addrKey (addrOf w a) = keyNibs (wordBytes w kw.indices)) := by
  unfold addrKeyT
  apply (leW_sound w _ _ (by simp [linsOf, ha, addrMax])).step; intro _ hle
  rw [linsVal_addrMax] at hle
  refine (addrKeyW_sound w _ (by simp [linsOf, ha])).weaken fun kw hkw => ?_
  have hlt : valOf w a < 2 ^ 160 := by
    have : (2 : Nat) ^ 160 - 1 < 2 ^ 160 := by decide
    unfold valOf; omega
  have hto : (addrOf w a).toNat = valOf w a := by
    rw [addrOf, Nat.toNat_toAddress, Nat.lowBits_eq_of_lt hlt]
  refine ⟨hlt, hto, ?_⟩
  have hx : (u256Of ((linsOf a).map (·.eval w))).toNat = (addrOf w a).toNat := by
    rw [hto]; exact ((holds_u256Of w (linsOf a) (by simp [linsOf, ha])).2).symm
  rw [hkw, addr_word_bytes _ _ hx]
  rfl

/-- The key words of the slot word the limbs `x` hold: Keccak-256 of its 32 big-endian bytes. -/
def slotKeyT (x : List WWord) : SlabM (WVec 4) := do
  let m ← Sym.wordMsgW (linsOf x)
  keccakLayW (segsLen [.r (m.map (·.idx)) 0 32]) (segLay 0 [.r (m.map (·.idx)) 0 32])

theorem slotKeyT_noPub (x : List WWord) : Sym.NoPub (slotKeyT x) :=
  Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => Sym.NoPub.of (keccakLayW_pubIoRev _ _)

/-- The slot word the limbs `x` hold. -/
def slotOf (w : Nat → BitVec 64) (x : List WWord) : U256 := u256Of ((linsOf x).map (·.eval w))

theorem slotKeyT_sound (w : Nat → BitVec 64) (x : List WWord) (hx : x.length = 4) :
    SlabSound w (slotKeyT x) (fun kw => slotKey (slotOf w x).toNat = keyNibs (wordBytes w kw.indices)) := by
  unfold slotKeyT
  apply (wordMsg_bytes w _ (by simp [linsOf, hx])).step; intro m ⟨hm, hmx⟩
  have hml : (m.map (·.idx)).length = 4 := by simp [hm]
  have hok : segsOk w 0 [.r (m.map (·.idx)) 0 32] := by
    refine ⟨⟨Nat.le_refl _, by rw [hml], fun j hj => ?_⟩, trivial⟩
    rcases hj with hj | hj
    · omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [wordBytes_length, hml]; omega)]; rfl
  refine (keccakLayW_bytes w _ hok).weaken fun kw hkw => ?_
  simp only [List.flatMap_cons, List.flatMap_nil, Seg.eval, List.drop_zero, List.append_nil, hmx] at hkw
  rw [List.take_of_length_le (by simp [Jaune.U256.length_toBytes])] at hkw
  rw [slotOf, slotKey_eq, hkw]

#assert_std_axioms addrKeyT_sound slotKeyT_sound

/-! ## Empty accounts -/

/-- The nonce and balance are zero and the code hash is `ec`'s. -/
def acctEmptyW (n b c : List WWord) (ec : WVec 4) : SlabM Unit := do
  eqW (linsOf n) zeros4
  eqW (linsOf b) zeros4
  emitRows (List.zipWith SlabAndRow.eqLin (linsOf c) (linsOf ec.words))

theorem acctEmptyW_noPub (n b c : List WWord) (ec : WVec 4) : Sym.NoPub (acctEmptyW n b c ec) :=
  Sym.NoPub.bind (eqW_noPub _ _) fun _ => Sym.NoPub.bind (eqW_noPub _ _) fun _ => Sym.NoPub.of fun _ => rfl

theorem acctEmptyW_sound (w : Nat → BitVec 64) (n b c : List WWord) (ec : WVec 4) (hn : n.length = 4)
    (hb : b.length = 4) (hc : c.length = 4) :
    SlabSound w (acctEmptyW n b c ec) (fun _ =>
      valOf w n = 0 ∧ valOf w b = 0 ∧ bytesOf w c = wordBytes w ec.indices) := by
  unfold acctEmptyW
  apply (eqW_sound w _ _ (by simp [linsOf, hn, zeros4])).step; intro _ h1
  apply (eqW_sound w _ _ (by simp [linsOf, hb, zeros4])).step; intro _ h2
  refine (emitRows_sound w _).weaken fun _ h3 => ?_
  rw [linsVal_zeros4] at h1 h2
  refine ⟨h1, h2, ?_⟩
  have := eqRows_vals w c ec.words (by rw [hc, ec.len_eq]) h3
  rw [bytesOf, WVec.indices, wordBytes_idx, wordBytes_idx, this]

/-- The account is not empty: by its nonce (`why = 0`), its balance (`1`) or its code hash
(otherwise). -/
def acctNotEmptyW (why : Nat) (n b c : List WWord) (ec : WVec 4) : SlabM Unit :=
  match why with
  | 0 => neW (linsOf n) zeros4
  | 1 => neW (linsOf b) zeros4
  | _ => neW (linsOf c) (linsOf ec.words)

theorem acctNotEmptyW_noPub (why : Nat) (n b c : List WWord) (ec : WVec 4) :
    Sym.NoPub (acctNotEmptyW why n b c ec) := by
  unfold acctNotEmptyW; split <;> exact neW_noPub _ _

theorem acctNotEmptyW_sound (w : Nat → BitVec 64) (why : Nat) (n b c : List WWord) (ec : WVec 4)
    (hn : n.length = 4) (hb : b.length = 4) (hc : c.length = 4) :
    SlabSound w (acctNotEmptyW why n b c ec) (fun _ =>
      valOf w n ≠ 0 ∨ valOf w b ≠ 0 ∨ bytesOf w c ≠ wordBytes w ec.indices) := by
  unfold acctNotEmptyW
  split
  · refine (neW_sound w _ _ (by simp [linsOf, hn, zeros4])).weaken fun _ h => .inl ?_
    rwa [linsVal_zeros4] at h
  · refine (neW_sound w _ _ (by simp [linsOf, hb, zeros4])).weaken fun _ h => .inr (.inl ?_)
    rwa [linsVal_zeros4] at h
  · refine (neW_sound w _ _ (by simp [linsOf, hc, ec.len_eq])).weaken fun _ h => .inr (.inr fun he => h ?_)
    have hv : c.map (·.val w) = ec.words.map (·.val w) := by
      rw [bytesOf, WVec.indices, wordBytes_idx, wordBytes_idx] at he
      exact flatMap_le8_inj (by simp [hc, ec.len_eq]) he
    simp only [linsOf, Sym.linsVal_eq_natLE, List.map_map, Function.comp_def, WWord.eval_lin]
    exact congrArg Sym.natLE hv

#assert_std_axioms acctEmptyW_sound acctNotEmptyW_sound

end Dreggference.Evm.BlockLeaf
