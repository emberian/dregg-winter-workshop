-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.NodeTmpl

/-!
# One account's storage trie in a block's state circuit

The touched slots of one account (and any untouched leaves the writes need opened beside them)
are the leaves of an opened storage trie before the block (`StorS.tB`) and of one after it
(`StorS.tA`), two shapes over the same holes; either may be the empty trie. `storW` hashes each
leaf from its words by a storage-leaf template (`NodeTmpl.sleafUse`; a slot whose word is zero has
no leaf and its word is checked zero), checks each touched slot's key is Keccak-256 of its slot
word (`NodeTmpl.skeyUse`), and hashes both tries by node templates (`NodeTmpl.digT`), returning
their roots. Each leaf and key names its template lane (`SlotS.lk`, `lB`, `lA`).

What the shape promises is checked on symbols (`StorS.ok`, with `TrieOpen.SymOk`): the slot
writes in order take the trie before to the trie after, and each touched slot reads as its word
says. `storW_sound`: for every accepted witness there are tries `SB` and `SA` with the two root
words, `SB` opened as `BlockTrie.Opened` asks, reading every touched slot's word before, and the
slot writes (each slot's word after, a zero word a removal) take `SB` to `SA`.
`StorS.ok` also checks the touched slots' keys are distinct (`BlockLeaf.keysDistinct`: sorted, each below the next).
-/

namespace Dreggference.Evm.BlockStor
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds
open Dreggference.Evm.TrieOpen Dreggference.Evm.BlockLeaf Dreggference.Evm.BlockTrie Dreggference.Evm.NodeTmpl
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
set_option autoImplicit false

/-! ## Shapes -/

mutual
/-- Each leaf's depth in an opened trie (the nibbles above it), the top at depth `d`, added to
`m`; a leaf already in `m` keeps its depth. One walk of the trie. -/
def depthsOT (d : Nat) (m : Std.HashMap Nat Nat) : OT → Std.HashMap Nat Nat
  | .leaf i => if m.contains i then m else m.insert i d
  | .hole _ => m
  | .ext _ p c => depthsOT (d + p.length) m c
  | .br _ kids => depthsKids (d + 1) m kids
def depthsKids (d : Nat) (m : Std.HashMap Nat Nat) : OKids → Std.HashMap Nat Nat
  | .nil => m
  | .cons _ t rest => depthsKids d (depthsOT d m t) rest
end

/-- The depth of each leaf of a trie, by its number (none for the empty trie). -/
def depthMap : Option OT → Std.HashMap Nat Nat
  | some t => depthsOT 0 {} t
  | none => {}

/-- The path below its place of the leaf with key `key` at depth `d`. -/
def pathAt (key : List (BitVec 64)) (d : Nat) : List Nat := (keyNibsOf key).drop d

/-- A tree that is opened and checks: its paths nibbles, its top not a hole, each of its leaves
one of `ok`. -/
def treeOk (t : Option OT) (ok : Nat → Bool) : Bool :=
  match t with
  | none => true
  | some t => t.nibsB && !t.isHole && t.bots.all ok

/-- A leaf of a storage trie: a touched slot (its slot word at input `o`, its word before at
`o + 4` and after at `o + 8`, their minimal byte lengths `len`, `len'`, zero for a zero word), or
a leaf opened beside them (`extra`: its word at `o + 4`, kept). Its key: four constant words. Its
lanes: of the key template (`lk`), of the leaf templates before and after (`lB`, `lA`). -/
structure SlotS where
  key : List (BitVec 64)
  o : Nat
  len : Nat
  len' : Nat
  extra : Bool
  /-- Whether the word before (after) is below 128: its leaf's value item is its one byte
  (`NodeTmpl.Tmpl.sleafS`). -/
  sm : Bool := false
  sm' : Bool := false
  lk : Nat := 0
  lB : Nat := 0
  lA : Nat := 0
  /-- Its leaf's depth in the trie before and after (`setDepths`). -/
  dB : Nat := 0
  dA : Nat := 0
  deriving Repr, Inhabited

/-- One account's storage trie: before and after (`none`: the empty trie; a hole's label is its
first witness word, `TrieOpen.holeV`), the leaves (bottom node `i` is slot `i`). -/
structure StorS where
  tB : Option OT
  tA : Option OT
  slots : List SlotS

def StorS.slot (T : StorS) (i : Nat) : SlotS := T.slots.getD i default

def StorS.pB (T : StorS) (i : Nat) : List Nat := pathAt (T.slot i).key (T.slot i).dB
def StorS.pA (T : StorS) (i : Nat) : List Nat := pathAt (T.slot i).key (T.slot i).dA

/-- Each slot's leaf depths, from the tries before and after. -/
def StorS.setDepths (T : StorS) : StorS :=
  let mB := depthMap T.tB
  let mA := depthMap T.tA
  { T with slots := T.slots.zipIdx.map fun (S, i) => { S with dB := mB.getD i 0, dA := mA.getD i 0 } }

/-- The touched slots, by number. -/
def StorS.touched (T : StorS) : List Nat := (List.range T.slots.length).filter fun i => !(T.slot i).extra

/-- The symbols: leaf `i`'s value before is the number `2 i`, after `2 i + 1` (kept: `2 i`). -/
def StorS.lfB (T : StorS) (i : Nat) : Node := .leaf (T.pB i) (beBytes (2 * i))
def StorS.lfA (T : StorS) (i : Nat) : Node :=
  .leaf (T.pA i) (beBytes (if (T.slot i).extra then 2 * i else 2 * i + 1))

def StorS.ws (T : StorS) : List (List Nat × Option Raw) :=
  T.touched.map fun i => (keyNibsOf (T.slot i).key, if (T.slot i).len' = 0 then none else some (beBytes (2 * i + 1)))

def StorS.reads (T : StorS) : List (List Nat × Option Raw) :=
  T.touched.map fun i => (keyNibsOf (T.slot i).key, if (T.slot i).len = 0 then none else some (beBytes (2 * i)))

/-- One leaf's checks. -/
def SlotS.ok (S : SlotS) : Bool := decide (S.key.length = 4)

/-- What the shape promises, checked on the constants and on symbols. -/
def StorS.ok (T : StorS) : Bool :=
  (List.range T.slots.length).all (fun i => (T.slot i).ok) &&
  treeOk T.tB (fun i => decide (i < T.slots.length) && ((T.slot i).extra || (T.slot i).len != 0)) &&
  treeOk T.tA (fun i => decide (i < T.slots.length) && ((T.slot i).extra || (T.slot i).len' != 0)) &&
  SymOk (optBuild symHole T.lfB T.tB) (optBuild symHole T.lfA T.tA) T.ws T.reads &&
  keysDistinct (T.touched.map fun i => (T.slot i).key)

/-! ## The circuit -/

/-- A slot's word as a leaf: a leaf of `len` bytes at `p` (lane `r` of its template), or zero when
`len = 0` (no leaf; the digest returned is `dflt`, unused). -/
def cellLeafW (L : List Entry) (r : Nat) (p : List Nat) (len : Nat) (sm : Bool) (v : List WWord) (dflt : WVec 4) :
    SlabM (WVec 4) :=
  if len = 0 then do
    TxWords.eqW (linsOf v) zeros4
    pure dflt
  else sleafUse L r p len sm v

/-- The digest already computed, when the leaf is the same node again. -/
def againW (same : Bool) (d : WVec 4) (m : SlabM (WVec 4)) : SlabM (WVec 4) := if same then pure d else m

def slotW (L : List Entry) (T : StorS) (ins : List WWord) (dflt : WVec 4) (i : Nat) (S : SlotS) :
    SlabM (WVec 4 × WVec 4) :=
  if S.extra then do
    let dB ← sleafUse L S.lB (T.pB i) S.len S.sm (in4 ins (S.o + 4))
    let dA ← againW (T.pA i == T.pB i) dB (sleafUse L S.lA (T.pA i) S.len S.sm (in4 ins (S.o + 4)))
    pure (dB, dA)
  else do
    skeyUse L S.lk (in4 ins S.o) S.key
    let dB ← cellLeafW L S.lB (T.pB i) S.len S.sm (in4 ins (S.o + 4)) dflt
    let dA ← cellLeafW L S.lA (T.pA i) S.len' S.sm' (in4 ins (S.o + 8)) dflt
    pure (dB, dA)

def slotsW (L : List Entry) (T : StorS) (ins : List WWord) (dflt : WVec 4) :
    Nat → List SlotS → SlabM (List (WVec 4 × WVec 4))
  | _, [] => pure []
  | i, S :: Ss => do
    let d ← slotW L T ins dflt i S
    let r ← slotsW L T ins dflt (i + 1) Ss
    pure (d :: r)

def optDigW (L : List Entry) (t : Option OT) (bots : Nat → WVec 4) (er : WVec 4) : SlabM (WVec 4) :=
  match t with
  | none => pure er
  | some t => digT L bots t

/-- The storage trie's roots before and after. `er` holds Keccak-256 of `0x80`, the empty trie's
root. -/
def storW (L : List Entry) (T : StorS) (ins : List WWord) (er : WVec 4) : SlabM (WVec 4 × WVec 4) := do
  let r ← slotsW L T ins er 0 T.slots
  let rB ← optDigW L T.tB (fun i => ((r[i]?).map (·.1)).getD er) er
  let rA ← optDigW L T.tA (fun i => ((r[i]?).map (·.2)).getD er) er
  pure (rB, rA)

theorem cellLeafW_noPub (L : List Entry) (r : Nat) (p : List Nat) (len : Nat) (sm : Bool) (v : List WWord)
    (dflt : WVec 4) : Sym.NoPub (cellLeafW L r p len sm v dflt) := by
  unfold cellLeafW; split
  · exact Sym.NoPub.bind (TxWords.eqW_noPub _ _) fun _ => Sym.NoPub.pure _
  · exact sleafUse_noPub _ _ _ _ _ _

theorem slotW_noPub (L : List Entry) (T : StorS) (ins : List WWord) (dflt : WVec 4) (i : Nat) (S : SlotS) :
    Sym.NoPub (slotW L T ins dflt i S) := by
  unfold slotW; split
  · refine Sym.NoPub.bind (sleafUse_noPub _ _ _ _ _ _) fun _ => Sym.NoPub.bind ?_ fun _ => Sym.NoPub.pure _
    unfold againW; split
    · exact Sym.NoPub.pure _
    · exact sleafUse_noPub _ _ _ _ _ _
  · exact Sym.NoPub.bind (skeyUse_noPub _ _ _ _) fun _ => Sym.NoPub.bind (cellLeafW_noPub _ _ _ _ _ _ _) fun _ =>
      Sym.NoPub.bind (cellLeafW_noPub _ _ _ _ _ _ _) fun _ => Sym.NoPub.pure _

theorem slotsW_noPub (L : List Entry) (T : StorS) (ins : List WWord) (dflt : WVec 4) : ∀ (i : Nat) (Ss : List SlotS),
    Sym.NoPub (slotsW L T ins dflt i Ss)
  | _, [] => Sym.NoPub.pure _
  | i, _ :: Ss => Sym.NoPub.bind (slotW_noPub _ _ _ _ _ _) fun _ =>
      Sym.NoPub.bind (slotsW_noPub L T ins dflt (i + 1) Ss) fun _ => Sym.NoPub.pure _

theorem optDigW_noPub (L : List Entry) (t : Option OT) (bots : Nat → WVec 4) (er : WVec 4) :
    Sym.NoPub (optDigW L t bots er) := by
  cases t with
  | none => exact Sym.NoPub.pure _
  | some t => exact digT_noPub L bots t

theorem storW_noPub (L : List Entry) (T : StorS) (ins : List WWord) (er : WVec 4) : Sym.NoPub (storW L T ins er) :=
  Sym.NoPub.bind (slotsW_noPub _ _ _ _ _ _) fun _ => Sym.NoPub.bind (optDigW_noPub _ _ _ _) fun _ =>
    Sym.NoPub.bind (optDigW_noPub _ _ _ _) fun _ => Sym.NoPub.pure _

/-! ## Soundness of the leaves -/

/-- A slot's word before and after, and its value bytes. -/
def SlotS.vB (w : Nat → BitVec 64) (ins : List WWord) (S : SlotS) : Nat := valOf w (in4 ins (S.o + 4))
def SlotS.vA (w : Nat → BitVec 64) (ins : List WWord) (S : SlotS) : Nat :=
  if S.extra then S.vB w ins else valOf w (in4 ins (S.o + 8))

theorem pathAt_nibs (key : List (BitVec 64)) (d : Nat) : Nibs (pathAt key d) :=
  fun a ha => keyNibs_nibs _ a (List.mem_of_mem_drop ha)

theorem cellLeafW_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (r : Nat) (p : List Nat)
    (len : Nat) (sm : Bool) (v : List WWord) (dflt : WVec 4) (hv : v.length = 4) (hp : Nibs p) :
    SlabSound w (cellLeafW L r p len sm v dflt) (fun d => (len = 0 ↔ valOf w v = 0) ∧
      (len ≠ 0 → Hashed w d (.leaf p (rlpBytes (beBytes (valOf w v)))))) := by
  unfold cellLeafW
  split
  · next hL0 =>
    apply (TxWords.eqW_sound w _ _ (by simp [linsOf, hv, zeros4])).step; intro _ h
    rw [linsVal_zeros4] at h
    exact SlabSound.pure w _ ⟨⟨fun _ => h, fun _ => hL0⟩, fun h' => absurd hL0 h'⟩
  · next hL0 =>
    exact (sleafUse_sound w L hL r p len sm v hv hp).weaken fun d h =>
      ⟨⟨fun h0 => absurd h0 hL0, fun h0 => absurd h0 h.1⟩, fun _ => h.2⟩

/-- What one slot's piece says. -/
def SlotFacts (w : Nat → BitVec 64) (T : StorS) (ins : List WWord) (i : Nat) (S : SlotS) (d : WVec 4 × WVec 4) : Prop :=
  (S.extra = true → Hashed w d.1 (.leaf (T.pB i) (rlpBytes (beBytes (S.vB w ins)))) ∧
    Hashed w d.2 (.leaf (T.pA i) (rlpBytes (beBytes (S.vA w ins))))) ∧
  (S.extra = false → slotKey (slotOf w (in4 ins S.o)).toNat = keyNibsOf S.key ∧
    (S.len = 0 ↔ S.vB w ins = 0) ∧ (S.len ≠ 0 → Hashed w d.1 (.leaf (T.pB i) (rlpBytes (beBytes (S.vB w ins))))) ∧
    (S.len' = 0 ↔ S.vA w ins = 0) ∧ (S.len' ≠ 0 → Hashed w d.2 (.leaf (T.pA i) (rlpBytes (beBytes (S.vA w ins))))))

theorem slotW_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (T : StorS) (ins : List WWord)
    (dflt : WVec 4) (i : Nat) (S : SlotS) (hS : S.ok = true) :
    SlabSound w (slotW L T ins dflt i S) (fun d => SlotFacts w T ins i S d) := by
  simp only [SlotS.ok, decide_eq_true_eq] at hS
  have hpB : Nibs (T.pB i) := pathAt_nibs _ _
  have hpA : Nibs (T.pA i) := pathAt_nibs _ _
  unfold slotW
  cases hx : S.extra
  · simp only [Bool.false_eq_true, ite_false]
    apply (skeyUse_sound w L hL _ _ _ (in4_length _ _) hS).step; intro _ hkey
    apply (cellLeafW_sound w L hL _ _ _ _ _ dflt (in4_length _ _) hpB).step; intro dB hB
    apply (cellLeafW_sound w L hL _ _ _ _ _ dflt (in4_length _ _) hpA).step; intro dA hA
    refine SlabSound.pure w _ ⟨(fun h => by rw [hx] at h; cases h), fun _ => ?_⟩
    simp only [SlotS.vB, SlotS.vA, hx, Bool.false_eq_true, ite_false]
    exact ⟨hkey, hB.1, hB.2, hA.1, hA.2⟩
  · simp only [ite_true]
    apply (sleafUse_sound w L hL _ _ _ _ _ (in4_length _ _) hpB).step; intro dB hB
    have hvA : S.vA w ins = S.vB w ins := by simp [SlotS.vA, hx]
    unfold againW
    split
    · next he =>
      have he : T.pA i = T.pB i := by simpa using he
      apply (SlabSound.pure w dB (P := fun d => d = dB) rfl).step; intro dA hdA; subst hdA
      refine SlabSound.pure w _ ⟨fun _ => ⟨hB.2, ?_⟩, (fun h => by rw [hx] at h; cases h)⟩
      show Hashed w dA _
      rw [hvA, he]; exact hB.2
    · apply (sleafUse_sound w L hL _ _ _ _ _ (in4_length _ _) hpA).step; intro dA hA
      refine SlabSound.pure w _ ⟨fun _ => ⟨hB.2, ?_⟩, (fun h => by rw [hx] at h; cases h)⟩
      show Hashed w dA _
      rw [hvA]; exact hA.2

theorem slotsW_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (T : StorS) (ins : List WWord)
    (dflt : WVec 4) :
    ∀ (i : Nat) (Ss : List SlotS), (∀ (k : Nat) (S : SlotS), Ss[k]? = some S → S.ok = true) →
      SlabSound w (slotsW L T ins dflt i Ss) (fun r => r.length = Ss.length ∧
        ∀ (k : Nat) (S : SlotS) (d : WVec 4 × WVec 4), Ss[k]? = some S → r[k]? = some d →
          SlotFacts w T ins (i + k) S d)
  | _, [], _ => SlabSound.pure w _ ⟨rfl, fun _ _ _ h => by simp at h⟩
  | i, S :: Ss, hS => by
    unfold slotsW
    apply (slotW_sound w L hL T ins dflt i S (hS 0 S rfl)).step; intro d hd
    apply (slotsW_sound w L hL T ins dflt (i + 1) Ss (fun k S' h => hS (k + 1) S' (by simpa using h))).step
    intro r ⟨hl, hr⟩
    refine SlabSound.pure w _ ⟨by simp [hl], fun k S' d' h1 h2 => ?_⟩
    cases k with
    | zero => simp at h1 h2; subst h1; subst h2; simpa using hd
    | succ k =>
      have := hr k S' d' (by simpa using h1) (by simpa using h2)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this

#assert_std_axioms slotsW_sound

/-! ## The storage trie -/

/-- The touched slots as the log names them: slot, word before, word after. -/
def slotsLog (w : Nat → BitVec 64) (T : StorS) (ins : List WWord) : List (U256 × Nat × Nat) :=
  T.touched.map fun i => (slotOf w (in4 ins (T.slot i).o), (T.slot i).vB w ins, (T.slot i).vA w ins)

/-- Leaf `i` before and after, its value the RLP string of its word. -/
def StorS.lfBR (w : Nat → BitVec 64) (T : StorS) (ins : List WWord) (i : Nat) : Node :=
  .leaf (T.pB i) (rlpBytes (beBytes ((T.slot i).vB w ins)))
def StorS.lfAR (w : Nat → BitVec 64) (T : StorS) (ins : List WWord) (i : Nat) : Node :=
  .leaf (T.pA i) (rlpBytes (beBytes ((T.slot i).vA w ins)))

/-- The storage tries the witness spells, before and after. -/
def StorS.SB (w : Nat → BitVec 64) (T : StorS) (ins : List WWord) : Node :=
  optBuild (holeRef w) (T.lfBR w ins) T.tB
def StorS.SA (w : Nat → BitVec 64) (T : StorS) (ins : List WWord) : Node :=
  optBuild (holeRef w) (T.lfAR w ins) T.tA

/-- What an accepted storage piece says. -/
def StorFacts (w : Nat → BitVec 64) (T : StorS) (ins : List WWord) (rB rA : WVec 4) : Prop :=
  Wf true (T.SB w ins) ∧ (T.SB w ins).isStub = false ∧ rootOf (T.SB w ins) = wordBytes w rB.indices ∧
    rootOf (T.SA w ins) = wordBytes w rA.indices ∧ (T.tB = none → T.SB w ins = .empty) ∧
    (∀ e ∈ slotsLog w T ins, (T.SB w ins).get (slotKey e.1.toNat) = some (cell e.2.1)) ∧
    setAll (T.SB w ins) ((slotsLog w T ins).map fun e => (slotKey e.1.toNat, cell e.2.2)) = some (T.SA w ins) ∧
    ((slotsLog w T ins).map (·.1)).Nodup

theorem treeOk_some {t : OT} {ok : Nat → Bool} (h : treeOk (some t) ok = true) :
    t.NibsOk ∧ t.isHole = false ∧ ∀ i ∈ t.bots, ok i = true := by
  simp only [treeOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  exact ⟨OT.nibsOk_of t h.1.1, h.1.2, h.2⟩

/-- A tree's root words and node: digest of the node it spells, or the empty trie's root. -/
theorem optDigW_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (t : Option OT) (ok : Nat → Bool)
    (ht : treeOk t ok = true) (bots : Nat → WVec 4) (er : WVec 4) (her : wordBytes w er.indices = kec [0x80])
    (lf : Nat → Node) (hb : ∀ i, ok i = true → Hashed w (bots i) (lf i)) :
    SlabSound w (optDigW L t bots er) (fun d => rootOf (optBuild (holeRef w) lf t) = wordBytes w d.indices) := by
  cases t with
  | none => exact SlabSound.pure w _ (by rw [her]; rfl)
  | some t =>
    obtain ⟨hn, hh, hbots⟩ := treeOk_some ht
    refine (digT_sound w L hL bots lf t hn (fun i hi => hb i (hbots i hi))).weaken fun d h => ?_
    exact (h.2 hh).1.symm

/-- The value relabelling of a storage trie: symbol `2 i` is slot `i`'s word before, `2 i + 1`
its word after, as the bytes a storage trie holds. -/
def StorS.valOfSym (w : Nat → BitVec 64) (T : StorS) (ins : List WWord) (r : Raw) : Raw :=
  let k := Osaka.big r
  rlpBytes (beBytes (if k % 2 = 0 then (T.slot (k / 2)).vB w ins else (T.slot (k / 2)).vA w ins))

theorem valOfSym_B (w : Nat → BitVec 64) (T : StorS) (ins : List WWord) (i : Nat) :
    T.valOfSym w ins (beBytes (2 * i)) = rlpBytes (beBytes ((T.slot i).vB w ins)) := by
  simp [StorS.valOfSym, big_beBytes]

theorem valOfSym_A (w : Nat → BitVec 64) (T : StorS) (ins : List WWord) (i : Nat) :
    T.valOfSym w ins (beBytes (2 * i + 1)) = rlpBytes (beBytes ((T.slot i).vA w ins)) := by
  simp only [StorS.valOfSym, big_beBytes]
  rw [if_neg (by omega), show (2 * i + 1) / 2 = i by omega]

theorem cell_of (v : Nat) (L : Nat) (h : L = 0 ↔ v = 0) :
    (if L = 0 then none else some (rlpBytes (beBytes v))) = cell v := by
  unfold cell; by_cases hL : L = 0
  · rw [if_pos hL, if_pos (h.mp hL)]
  · rw [if_neg hL, if_neg (fun h0 => hL (h.mpr h0))]

theorem touched_lt {T : StorS} {i : Nat} (h : i ∈ T.touched) : i < T.slots.length ∧ (T.slot i).extra = false := by
  simp only [StorS.touched, List.mem_filter, List.mem_range, Bool.not_eq_true'] at h
  exact h

/-- **One account's storage trie.** Every accepted witness of `storW T ins er`, whose shape
checks (`T.ok`, which the emitter evaluates) and where `er` holds Keccak-256 of `0x80`, gives
tries `SB` (opened, `Wf true`, not a stub, the empty trie when there is no tree before) and `SA`
whose roots are the two words it returns, `SB` reading every touched slot's word before at the
slot's key, and the slot writes of the words after, in order, taking `SB` to `SA`. -/
theorem storW_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (T : StorS) (hT : T.ok = true)
    (ins : List WWord) (er : WVec 4) (her : wordBytes w er.indices = kec [0x80]) :
    SlabSound w (storW L T ins er) (fun r => StorFacts w T ins r.1 r.2) := by
  simp only [StorS.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hT
  obtain ⟨⟨⟨⟨hslots, htB⟩, htA⟩, hsym⟩, hnd⟩ := hT
  unfold storW
  apply (slotsW_sound w L hL T ins er 0 T.slots (fun k S h => by
    have hk : k < T.slots.length := (List.getElem?_eq_some_iff.mp h).1
    have hS : T.slot k = S := by simp [StorS.slot, List.getD_eq_getElem?_getD, h]
    simpa [hS] using hslots k hk)).step
  intro r ⟨hrl, hr⟩
  -- each slot's facts by number
  have hfact : ∀ i, i < T.slots.length → ∃ d, r[i]? = some d ∧ SlotFacts w T ins i (T.slot i) d := by
    intro i hi
    obtain ⟨d, hd⟩ : ∃ d, r[i]? = some d := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨d, hd, ?_⟩
    have h1 : T.slots[i]? = some (T.slot i) := by simp [StorS.slot, List.getD_eq_getElem?_getD, hi]
    simpa using hr i (T.slot i) d h1 hd
  let lfB : Nat → Node := T.lfBR w ins
  let lfA : Nat → Node := T.lfAR w ins
  apply (optDigW_sound w L hL T.tB _ htB _ er her lfB (fun i hi => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hi
    obtain ⟨d, hd, hf⟩ := hfact i hi.1
    simp only [hd, Option.map_some, Option.getD_some]
    cases hx : (T.slot i).extra
    · exact (hf.2 hx).2.2.1 (by simpa [hx] using hi.2)
    · exact (hf.1 hx).1)).step
  intro rB hrB
  apply (optDigW_sound w L hL T.tA _ htA _ er her lfA (fun i hi => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hi
    obtain ⟨d, hd, hf⟩ := hfact i hi.1
    simp only [hd, Option.map_some, Option.getD_some]
    cases hx : (T.slot i).extra
    · exact (hf.2 hx).2.2.2.2 (by simpa [hx] using hi.2)
    · exact (hf.1 hx).2)).step
  intro rA hrA
  apply SlabSound.pure
  -- the relabelling
  let f := T.valOfSym w ins
  let g := holeOf w
  have hrelB : relabel f g (optBuild symHole T.lfB T.tB) = optBuild (holeRef w) lfB T.tB := by
    rw [relabel_optBuild]
    congr 1
    · funext h; exact holeOf_sym w h
    · funext i; simp only [StorS.lfB, relabel, lfB, StorS.lfBR, f, valOfSym_B]
  have hrelA : relabel f g (optBuild symHole T.lfA T.tA) = optBuild (holeRef w) lfA T.tA := by
    rw [relabel_optBuild]
    congr 1
    · funext h; exact holeOf_sym w h
    · funext i
      simp only [StorS.lfA, relabel, lfA, StorS.lfAR]
      cases hx : (T.slot i).extra
      · simp only [Bool.false_eq_true, ite_false, f, valOfSym_A]
      · simp only [ite_true, f, valOfSym_B]; simp [SlotS.vA, hx]
  obtain ⟨hset, hget⟩ := symOk_transport f g hsym
  rw [hrelB, hrelA] at hset
  rw [hrelB] at hget
  -- the slot keys and words
  have hkey : ∀ i ∈ T.touched, keyNibsOf (T.slot i).key = slotKey (slotOf w (in4 ins (T.slot i).o)).toNat ∧
      ((T.slot i).len = 0 ↔ (T.slot i).vB w ins = 0) ∧ ((T.slot i).len' = 0 ↔ (T.slot i).vA w ins = 0) := by
    intro i hi
    obtain ⟨hlt, hx⟩ := touched_lt hi
    obtain ⟨d, _, hf⟩ := hfact i hlt
    obtain ⟨h1, h2, _, h4, _⟩ := hf.2 hx
    exact ⟨h1.symm, h2, h4⟩
  refine ⟨?_, ?_, hrB, hrA, ?_, ?_, ?_, ?_⟩
  · show Wf true (optBuild (holeRef w) lfB T.tB)
    cases htb : T.tB with
    | none => exact .empty true
    | some t =>
      rw [htb] at htB
      obtain ⟨hn, _, hbots⟩ := treeOk_some htB
      refine OT.wf_build _ lfB (holeRef_wf w) t hn fun i hi => .leaf ?_ ?_ ?_
      · exact fun a ha => keyNibs_nibs _ a (List.mem_of_mem_drop ha)
      · have hlt : i < T.slots.length := by
          have := hbots i hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
        have hk4 : (T.slot i).key.length = 4 := by
          have := hslots i hlt; simpa only [SlotS.ok, decide_eq_true_eq] using this
        simp only [StorS.pB, pathAt]
        rw [List.length_drop, keyNibsOf, keyNibs_length, flatMap_le8_length, hk4]
        omega
      · have := beBytes_length_le 32 ((T.slot i).vB w ins) (by
          have := valOf_lt w (in4 ins ((T.slot i).o + 4)) (in4_length _ _); simpa [SlotS.vB] using this)
        have h2 := rlpBytes_length_le (beBytes ((T.slot i).vB w ins)) (by omega)
        omega
  · show (optBuild (holeRef w) lfB T.tB).isStub = false
    cases htb : T.tB with
    | none => rfl
    | some t =>
      rw [htb] at htB
      exact OT.build_not_stub _ lfB (fun _ => rfl) t (treeOk_some htB).2.1
  · intro h; show optBuild (holeRef w) lfB T.tB = .empty; simp [h, optBuild]
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have hr := hget (keyNibsOf (T.slot i).key, if (T.slot i).len = 0 then none else some (beBytes (2 * i)))
      (List.mem_map.mpr ⟨i, hi, rfl⟩)
    obtain ⟨hk, hb, _⟩ := hkey i hi
    rw [hk] at hr
    show (optBuild (holeRef w) lfB T.tB).get _ = _
    rw [hr]
    congr 1
    split
    · next h0 => simp [cell, hb.mp h0]
    · next h0 =>
      simp only [Option.map_some, f, valOfSym_B]
      exact cell_of _ _ hb ▸ by rw [if_neg h0]
  · show setAll (optBuild (holeRef w) lfB T.tB) _ = some (optBuild (holeRef w) lfA T.tA)
    rw [← hset]
    congr 1
    simp only [StorS.ws, slotsLog, List.map_map]
    apply List.map_congr_left
    intro i hi
    obtain ⟨hk, _, ha⟩ := hkey i hi
    simp only [Function.comp, hk]
    congr 1
    split
    · next h0 => simp [cell, ha.mp h0]
    · next h0 =>
      simp only [Option.map_some, f, valOfSym_A]
      exact cell_of _ _ ha ▸ by rw [if_neg h0]
  · have he : (T.touched.map fun i => keyNibsOf (T.slot i).key) =
        (T.touched.map fun i => slotOf w (in4 ins (T.slot i).o)).map fun x => slotKey x.toNat :=
      by rw [List.map_map]; exact List.map_congr_left fun i hi => (hkey i hi).1
    have hnd' : (T.touched.map fun i => keyNibsOf (T.slot i).key).Nodup := by
      simpa [List.map_map, Function.comp_def] using keysDistinct_nodup hnd
    rw [he] at hnd'
    have h2 : (T.touched.map fun i => slotOf w (in4 ins (T.slot i).o)).Nodup :=
      List.Pairwise.of_map (S := fun x y : List Nat => x ≠ y) (fun x : Jaune.U256 => slotKey x.toNat)
        (fun a b (h : slotKey a.toNat ≠ slotKey b.toNat) (e : a = b) => h (by rw [e])) hnd'
    simpa only [slotsLog, List.map_map, Function.comp_def] using h2

#assert_std_axioms storW_sound

end Dreggference.Evm.BlockStor
