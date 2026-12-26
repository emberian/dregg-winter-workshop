-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockStor

/-!
# A block's state access as one circuit

The circuit `stateCircuit B` for a block whose touched keys and trie shapes are `B` (a
`BlockS`, emitted for one block): eight public words, the state root before and after; its
input words hold each touched account's address, nonce, balance and code hash before and after
(and the storage root of an account whose storage is not opened), each touched slot's word and
its words before and after. A hole of an opened trie has no input words: its digest is the child
port of its parent's lane in the trie before, the words its label names (`TrieOpen.holeV`).

* Every node is an instance of a node template (`NodeTmpl.Tmpl`), the same circuit for every
  block: the block's templates with their counts (`BlockS.lib`) are uniform row blocks of their
  glue rows after the input words (`NodeTmpl.layout`), each template's Keccak-f permutations one
  call family over its instances, and the circuit's own rows tie the instances to each other and
  to the input words. Each extension, branch, leaf and key names its instance (its lane).
* Each touched account's key is Keccak-256 of its address, computed in the circuit
  (`NodeTmpl.akeyUse`), and is the key the shape names; each touched slot's likewise
  (`NodeTmpl.skeyUse`).
* Each account's leaf before and after is hashed from its words (`NodeTmpl.aleafUse`: the
  shapes of the nonce's and balance's RLP strings checked on the words); an account absent before
  or after has the words of an empty account (`acctEmptyW`), one present after is shown not empty
  (`acctNotEmptyW`). Its storage root before and after are the roots of its storage tries
  (`BlockStor.storW`) when its slots are touched, its witness word otherwise (and the empty
  trie's root for an account absent before).
* The state trie before and after are two opened tries (`TrieOpen.OT`) over the account leaves
  and shared holes, hashed by node templates (`NodeTmpl.digT`); their roots are the public words.

`BlockS.ok` (decided by the emitter on the shape) checks every constant fact (each template's
shape: `NodeTmpl.Entry.ok`) and, on symbols,
that the writes of every touched account's leaf after (in order; removed when empty) take the
state trie before to the one after and that each key reads as the account's words before say.

`state_proved`: every accepted witness (its template blocks give `NodeTmpl.LanesHold`,
`lanesHold_of_blocks`) gives an access log `L` whose entries before and after
are the input words' (`BlockS.log`) and opened tries with `BlockTrie.Opened` under the public
root before and `BlockTrie.Closed` with the public root after; the log and the tries are the
ones the witness's words spell (`BlockS.openLog`, `BlockS.openB`, `BlockS.openA`).
`block_state`: with `BlockTrie.block_root`, for every parent state held by a trie with the
public root before and statements for the block's operations that fit the log, Jaune's
`Block.runBody` succeeds and every trie holding the state after has the public root after; or
two of the byte strings the block's statements hash collide, among the openings the witness
spells.
-/

namespace Dreggference.Evm.BlockState

variable {X : Jaune.Address → Prop}
open Jaune
open Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds
open Dreggference.Evm.TrieOpen Dreggference.Evm.BlockLeaf Dreggference.Evm.BlockTrie Dreggference.Evm.BlockStor
open Dreggference.Evm.BlockLog Dreggference.Evm.NodeTmpl
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
set_option autoImplicit false

/-! ## Shapes -/

/-- A leaf of the state trie: a touched account, or a leaf opened beside the touched ones
(`extra`: an account whose address the circuit does not know, kept). Its input words from `o`:
address, nonce, balance, code hash before, nonce, balance, code hash after, storage root (each
four words). The shapes of its nonce's and balance's RLP strings before and after (`none`:
absent), which field shows it is not empty after (`why`), its storage trie when its slots are
touched; its lanes of the key template (`lk`) and of the leaf templates before and after (`lB`,
`lA`). -/
structure AcctS where
  key : List (BitVec 64)
  o : Nat
  pre : Option (Cls × Cls)
  post : Option (Cls × Cls)
  why : Nat
  extra : Bool
  sto : Option StorS
  lk : Nat := 0
  lB : Nat := 0
  lA : Nat := 0
  /-- Its leaf's depth in the trie before and after (`BlockS.setDepths`). -/
  dB : Nat := 0
  dA : Nat := 0
  deriving Inhabited

def AcctS.a (A : AcctS) (ins : List WWord) : List WWord := in4 ins A.o
def AcctS.n (A : AcctS) (ins : List WWord) : List WWord := in4 ins (A.o + 4)
def AcctS.b (A : AcctS) (ins : List WWord) : List WWord := in4 ins (A.o + 8)
def AcctS.c (A : AcctS) (ins : List WWord) : List WWord := in4 ins (A.o + 12)
def AcctS.n' (A : AcctS) (ins : List WWord) : List WWord := in4 ins (A.o + 16)
def AcctS.b' (A : AcctS) (ins : List WWord) : List WWord := in4 ins (A.o + 20)
def AcctS.c' (A : AcctS) (ins : List WWord) : List WWord := in4 ins (A.o + 24)
def AcctS.s (A : AcctS) (ins : List WWord) : WVec 4 := vec4 (ins.drop (A.o + 28))

/-- The block: the state trie before and after (a hole's label is its first witness word,
`TrieOpen.holeV`: the receiver labels each hole by the port of its parent's lane in the trie
before, `BlockStateKey.labelHoles`), the leaves (bottom node `i` is account `i`), the number of
input words, the node templates it uses with the number of instances of each. -/
structure BlockS where
  tB : OT
  tA : OT
  accts : List AcctS
  nIns : Nat
  lib : List (Tmpl × Nat)

/-- The block's template lanes: from the word after the eight public words and the inputs. -/
def BlockS.lanes (B : BlockS) : List Entry := layout (8 + B.nIns) B.lib

def BlockS.acct (B : BlockS) (i : Nat) : AcctS := B.accts.getD i default
def BlockS.pB (B : BlockS) (i : Nat) : List Nat := pathAt (B.acct i).key (B.acct i).dB
def BlockS.pA (B : BlockS) (i : Nat) : List Nat := pathAt (B.acct i).key (B.acct i).dA

/-- Each leaf's depth in the tries before and after, the storage tries' too: one walk of each
trie. The receiver sets them before deriving the tries after and again after
(`BlockStateKey.receive`). -/
def BlockS.setDepths (B : BlockS) : BlockS :=
  let mB := depthMap (some B.tB)
  let mA := depthMap (some B.tA)
  { B with accts := B.accts.zipIdx.map fun (A, i) =>
      { A with dB := mB.getD i 0, dA := mA.getD i 0, sto := A.sto.map StorS.setDepths } }

def BlockS.touched (B : BlockS) : List Nat :=
  (List.range B.accts.length).filter fun i => !(B.acct i).extra

def BlockS.lfB (B : BlockS) (i : Nat) : Node := .leaf (B.pB i) (beBytes (2 * i))
def BlockS.lfA (B : BlockS) (i : Nat) : Node :=
  .leaf (B.pA i) (beBytes (if (B.acct i).extra then 2 * i else 2 * i + 1))

def BlockS.ws (B : BlockS) : List (List Nat × Option Raw) :=
  B.touched.map fun i => (keyNibsOf (B.acct i).key,
    if (B.acct i).post.isSome then some (beBytes (2 * i + 1)) else none)

def BlockS.reads (B : BlockS) : List (List Nat × Option Raw) :=
  B.touched.map fun i => (keyNibsOf (B.acct i).key,
    if (B.acct i).pre.isSome then some (beBytes (2 * i)) else none)

/-- One account's checks. -/
def AcctS.ok (A : AcctS) : Bool :=
  decide (A.key.length = 4) &&
  (!A.extra || (A.pre.isSome && A.sto.isNone)) &&
  (match A.sto with
   | some T => T.ok && (A.pre.isSome || T.tB.isNone)
   | none => true) &&
  (A.post.isSome ||
    match A.sto with
    | some T => T.tA.isNone
    | none => A.pre.isNone)

/-- What the shape promises, checked on the constants and on symbols, with its lanes `L`. -/
def BlockS.okWith (B : BlockS) (L : List Entry) : Bool :=
  (List.range B.accts.length).all (fun i => (B.acct i).ok) &&
  treeOk (some B.tB) (fun i => decide (i < B.accts.length) && ((B.acct i).extra || (B.acct i).pre.isSome)) &&
  treeOk (some B.tA) (fun i => decide (i < B.accts.length) && ((B.acct i).extra || (B.acct i).post.isSome)) &&
  SymOk (B.tB.build symHole B.lfB) (B.tA.build symHole B.lfA) B.ws B.reads &&
  keysDistinct (B.touched.map fun i => (B.acct i).key) &&
  L.all Entry.ok

/-- What the shape promises. -/
def BlockS.ok (B : BlockS) : Bool := B.okWith B.lanes

/-! ## The circuit -/

/-- An account piece's words: its leaf digests and its storage roots before and after. -/
structure AOut where
  dB : WVec 4
  dA : WVec 4
  sB : WVec 4
  sA : WVec 4

def AOut.dflt : AOut := ⟨vec4 [], vec4 [], vec4 [], vec4 []⟩

/-- The storage root before when the storage is not opened: the witness word, or the empty
trie's for an account absent before. -/
def AcctS.sB0 (A : AcctS) (ins : List WWord) (er : WVec 4) : WVec 4 := if A.pre.isSome then A.s ins else er

def storRootsW (L : List Entry) (A : AcctS) (ins : List WWord) (er : WVec 4) : SlabM (WVec 4 × WVec 4) :=
  match A.sto with
  | some T => storW L T ins er
  | none => pure (A.sB0 ins er, A.sB0 ins er)

def preLeafW (L : List Entry) (A : AcctS) (p : List Nat) (ins : List WWord) (sB ec : WVec 4) : SlabM (WVec 4) :=
  match A.pre with
  | none => do
    acctEmptyW (A.n ins) (A.b ins) (A.c ins) ec
    pure ec
  | some (cn, cb) => aleafUse L A.lB p cn cb (A.n ins) (A.b ins) sB.indices ((A.c ins).map (·.idx))

def postLeafW (L : List Entry) (A : AcctS) (p : List Nat) (ins : List WWord) (sA ec : WVec 4) : SlabM (WVec 4) :=
  match A.post with
  | none => do
    acctEmptyW (A.n' ins) (A.b' ins) (A.c' ins) ec
    pure ec
  | some (cn, cb) => do
    acctNotEmptyW A.why (A.n' ins) (A.b' ins) (A.c' ins) ec
    aleafUse L A.lA p cn cb (A.n' ins) (A.b' ins) sA.indices ((A.c' ins).map (·.idx))

def touchedW (L : List Entry) (A : AcctS) (pB pA : List Nat) (ins : List WWord) (ec er : WVec 4) : SlabM AOut := do
  akeyUse L A.lk (A.a ins) A.key
  let ss ← storRootsW L A ins er
  let dB ← preLeafW L A pB ins ss.1 ec
  let dA ← postLeafW L A pA ins ss.2 ec
  pure ⟨dB, dA, ss.1, ss.2⟩

def extraW (L : List Entry) (A : AcctS) (pB pA : List Nat) (ins : List WWord) (ec : WVec 4) : SlabM AOut :=
  match A.pre with
  | none => pure ⟨ec, ec, ec, ec⟩
  | some (cn, cb) => do
    let dB ← aleafUse L A.lB pB cn cb (A.n ins) (A.b ins) (A.s ins).indices ((A.c ins).map (·.idx))
    let dA ← againW (pA == pB) dB
      (aleafUse L A.lA pA cn cb (A.n ins) (A.b ins) (A.s ins).indices ((A.c ins).map (·.idx)))
    pure ⟨dB, dA, A.s ins, A.s ins⟩

def acctW (L : List Entry) (A : AcctS) (pB pA : List Nat) (ins : List WWord) (ec er : WVec 4) : SlabM AOut :=
  if A.extra then extraW L A pB pA ins ec else touchedW L A pB pA ins ec er

def acctsW (B : BlockS) (L : List Entry) (ins : List WWord) (ec er : WVec 4) : Nat → List AcctS → SlabM (List AOut)
  | _, [] => pure []
  | i, A :: As => do
    let o ← acctW L A (B.pB i) (B.pA i) ins ec er
    let r ← acctsW B L ins ec er (i + 1) As
    pure (o :: r)

/-- The input words: eight public words come first. -/
def insOf (n : Nat) : List WWord := allocRangeWords 8 n

def stateBody (B : BlockS) (L : List Entry) (pub : WVec 8) : SlabM Unit := do
  let ins := insOf B.nIns
  let ec ← litUse L 0 []
  let er ← litUse L 0 [0x80]
  let r ← acctsW B L ins ec er 0 B.accts
  let rB ← digT L (fun i => ((r[i]?).map (·.dB)).getD ec) B.tB
  let rA ← digT L (fun i => ((r[i]?).map (·.dA)).getD ec) B.tA
  emitRows (List.zipWith SlabAndRow.eqLin (linsOf rB.words) (linsOf (pub.words.take 4)))
  emitRows (List.zipWith SlabAndRow.eqLin (linsOf rA.words) (linsOf (pub.words.drop 4)))

/-- The circuit's own rows: the public words, the inputs, every template lane, then the rows that
tie them together. -/
def stateM (B : BlockS) (L : List Entry) : SlabM (WVec 8) := do
  let pub ← allocPubVec 8
  let _ ← allocPrivVec B.nIns
  skipWords (laneWords L)
  stateBody B L pub
  pure pub

/-- The block's state circuit: its own rows, one uniform row block per node template (the
template's glue rows), and one Keccak-f call family per permutation of each template, over all of
its instances. -/
def stateOf (B : BlockS) (L : List Entry) : Dsig.Compiler.SlabCall.Circuit :=
  { base := { SlabM.build (stateM B L) with blocks := L.map Entry.block }
    calls := [⟨Dsig.Compiler.SlabCall.keccakFCo, L.flatMap Entry.fams⟩] }

def stateCircuit (B : BlockS) : Dsig.Compiler.SlabCall.Circuit := stateOf B B.lanes

/-! ## No public words past the first eight -/

theorem storRootsW_noPub (L : List Entry) (A : AcctS) (ins : List WWord) (er : WVec 4) :
    Sym.NoPub (storRootsW L A ins er) := by
  unfold storRootsW; split
  · exact storW_noPub _ _ _ _
  · exact Sym.NoPub.pure _

theorem preLeafW_noPub (L : List Entry) (A : AcctS) (p : List Nat) (ins : List WWord) (sB ec : WVec 4) :
    Sym.NoPub (preLeafW L A p ins sB ec) := by
  unfold preLeafW; split
  · exact Sym.NoPub.bind (acctEmptyW_noPub _ _ _ _) fun _ => Sym.NoPub.pure _
  · exact aleafUse_noPub _ _ _ _ _ _ _ _ _

theorem postLeafW_noPub (L : List Entry) (A : AcctS) (p : List Nat) (ins : List WWord) (sA ec : WVec 4) :
    Sym.NoPub (postLeafW L A p ins sA ec) := by
  unfold postLeafW; split
  · exact Sym.NoPub.bind (acctEmptyW_noPub _ _ _ _) fun _ => Sym.NoPub.pure _
  · exact Sym.NoPub.bind (acctNotEmptyW_noPub _ _ _ _ _) fun _ => aleafUse_noPub _ _ _ _ _ _ _ _ _

theorem acctW_noPub (L : List Entry) (A : AcctS) (pB pA : List Nat) (ins : List WWord) (ec er : WVec 4) :
    Sym.NoPub (acctW L A pB pA ins ec er) := by
  unfold acctW; split
  · unfold extraW; split
    · exact Sym.NoPub.pure _
    · refine Sym.NoPub.bind (aleafUse_noPub _ _ _ _ _ _ _ _ _) fun _ => Sym.NoPub.bind ?_ fun _ => Sym.NoPub.pure _
      unfold againW; split
      · exact Sym.NoPub.pure _
      · exact aleafUse_noPub _ _ _ _ _ _ _ _ _
  · exact Sym.NoPub.bind (akeyUse_noPub _ _ _ _) fun _ => Sym.NoPub.bind (storRootsW_noPub _ _ _ _) fun _ =>
      Sym.NoPub.bind (preLeafW_noPub _ _ _ _ _ _) fun _ => Sym.NoPub.bind (postLeafW_noPub _ _ _ _ _ _) fun _ =>
      Sym.NoPub.pure _

theorem acctsW_noPub (B : BlockS) (L : List Entry) (ins : List WWord) (ec er : WVec 4) :
    ∀ (i : Nat) (As : List AcctS), Sym.NoPub (acctsW B L ins ec er i As)
  | _, [] => Sym.NoPub.pure _
  | i, _ :: As => Sym.NoPub.bind (acctW_noPub _ _ _ _ _ _ _) fun _ =>
      Sym.NoPub.bind (acctsW_noPub B L ins ec er (i + 1) As) fun _ => Sym.NoPub.pure _

theorem stateBody_noPub (B : BlockS) (L : List Entry) (pub : WVec 8) : Sym.NoPub (stateBody B L pub) :=
  Sym.NoPub.bind (litUse_noPub _ _ _) fun _ =>
  Sym.NoPub.bind (litUse_noPub _ _ _) fun _ =>
  Sym.NoPub.bind (acctsW_noPub _ _ _ _ _ _ _) fun _ =>
  Sym.NoPub.bind (digT_noPub _ _ _) fun _ =>
  Sym.NoPub.bind (digT_noPub _ _ _) fun _ =>
  Sym.NoPub.bind (Sym.NoPub.of fun _ => rfl) fun _ => Sym.NoPub.of fun _ => rfl

/-! ## One account -/

/-- An account's words before and after. -/
def AcctS.nB (A : AcctS) (w : Nat → BitVec 64) (ins : List WWord) : Nat := valOf w (A.n ins)
def AcctS.bB (A : AcctS) (w : Nat → BitVec 64) (ins : List WWord) : Nat := valOf w (A.b ins)
def AcctS.cB (A : AcctS) (w : Nat → BitVec 64) (ins : List WWord) : Raw := bytesOf w (A.c ins)
def AcctS.nA (A : AcctS) (w : Nat → BitVec 64) (ins : List WWord) : Nat := valOf w (A.n' ins)
def AcctS.bA (A : AcctS) (w : Nat → BitVec 64) (ins : List WWord) : Nat := valOf w (A.b' ins)
def AcctS.cA (A : AcctS) (w : Nat → BitVec 64) (ins : List WWord) : Raw := bytesOf w (A.c' ins)

/-- An account's storage root before, as its words spell it: the root of the storage trie they
spell when its slots are touched, its witness word when it is present, the empty trie's root
otherwise. -/
def AcctS.sRootB (A : AcctS) (w : Nat → BitVec 64) (ins : List WWord) : Raw :=
  match A.sto with
  | some T => rootOf (T.SB w ins)
  | none => if A.pre.isSome then wordBytes w (A.s ins).indices else kec [0x80]

/-- An account's storage root after: the root of the storage trie after when its slots are
touched, the root before otherwise. -/
def AcctS.sRootA (A : AcctS) (w : Nat → BitVec 64) (ins : List WWord) : Raw :=
  match A.sto with
  | some T => rootOf (T.SA w ins)
  | none => A.sRootB w ins

/-- What one account's piece says. -/
def AcctFacts (w : Nat → BitVec 64) (A : AcctS) (pB pA : List Nat) (ins : List WWord) (o : AOut) : Prop :=
  (A.extra = true → A.pre.isSome = true ∧
    Hashed w o.dB (.leaf pB (acctVal (A.nB w ins) (A.bB w ins) (wordBytes w o.sB.indices) (A.cB w ins))) ∧
    Hashed w o.dA (.leaf pA (acctVal (A.nB w ins) (A.bB w ins) (wordBytes w o.sB.indices) (A.cB w ins)))) ∧
  (A.extra = false →
    (addrOf w (A.a ins)).toNat = valOf w (A.a ins) ∧ addrKey (addrOf w (A.a ins)) = keyNibsOf A.key ∧
    (A.pre = none → A.nB w ins = 0 ∧ A.bB w ins = 0 ∧ A.cB w ins = kec []) ∧
    (A.pre.isSome = true →
      Hashed w o.dB (.leaf pB (acctVal (A.nB w ins) (A.bB w ins) (wordBytes w o.sB.indices) (A.cB w ins)))) ∧
    (A.post = none → A.nA w ins = 0 ∧ A.bA w ins = 0 ∧ A.cA w ins = kec []) ∧
    (A.post.isSome = true → (A.nA w ins ≠ 0 ∨ A.bA w ins ≠ 0 ∨ A.cA w ins ≠ kec []) ∧
      Hashed w o.dA (.leaf pA (acctVal (A.nA w ins) (A.bA w ins) (wordBytes w o.sA.indices) (A.cA w ins)))) ∧
    (match A.sto with
     | some T => StorFacts w T ins o.sB o.sA
     | none => o.sA = o.sB ∧ (A.pre = none → wordBytes w o.sB.indices = kec [0x80])))

theorem acctW_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (A : AcctS) (pB pA : List Nat)
    (hA : A.ok = true) (hpB : Nibs pB) (hpA : Nibs pA)
    (ins : List WWord) (ec er : WVec 4) (hec : wordBytes w ec.indices = kec []) (her : wordBytes w er.indices = kec [0x80]) :
    SlabSound w (acctW L A pB pA ins ec er) (fun o => AcctFacts w A pB pA ins o ∧
      wordBytes w o.sB.indices = A.sRootB w ins ∧ wordBytes w o.sA.indices = A.sRootA w ins) := by
  simp only [AcctS.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hA
  obtain ⟨⟨⟨hk, hext⟩, hsto⟩, hemp⟩ := hA
  have h4 : ∀ ws : List WWord, ws.length = 4 → (ws.map (·.idx)).length = 4 := fun ws h => by simp [h]
  unfold acctW
  cases hx : A.extra
  · simp only [Bool.false_eq_true, ite_false]
    unfold touchedW
    apply (akeyUse_sound w L hL _ _ _ (in4_length _ _) hk).step; intro _ ⟨_, hto, hkey⟩
    -- the storage roots
    apply (show SlabSound w (storRootsW L A ins er) (fun ss => (match A.sto with
        | some T => StorFacts w T ins ss.1 ss.2
        | none => ss.2 = ss.1 ∧ (A.pre = none → wordBytes w ss.1.indices = kec [0x80])) ∧
        wordBytes w ss.1.indices = A.sRootB w ins ∧ wordBytes w ss.2.indices = A.sRootA w ins) by
      unfold storRootsW
      cases hs : A.sto with
      | some T =>
        simp only [hs, Bool.and_eq_true] at hsto
        refine (storW_sound w L hL T hsto.1 ins er her).weaken fun r hr => ⟨hr, ?_, ?_⟩
        · unfold AcctS.sRootB; rw [hs]; exact hr.2.2.1.symm
        · unfold AcctS.sRootA; rw [hs]; exact hr.2.2.2.1.symm
      | none =>
        have hb : wordBytes w (A.sB0 ins er).indices = A.sRootB w ins := by
          unfold AcctS.sRootB AcctS.sB0; rw [hs]
          by_cases hp : A.pre.isSome = true <;> simp [hp, her]
        exact SlabSound.pure w _ ⟨⟨rfl, fun h => by simp [AcctS.sB0, h, her]⟩, hb,
          by unfold AcctS.sRootA; rw [hs]; exact hb⟩).step
    intro ss hss
    -- before
    apply (show SlabSound w (preLeafW L A pB ins ss.1 ec) (fun dB =>
        (A.pre = none → A.nB w ins = 0 ∧ A.bB w ins = 0 ∧ A.cB w ins = kec []) ∧
        (A.pre.isSome = true →
          Hashed w dB (.leaf pB (acctVal (A.nB w ins) (A.bB w ins) (wordBytes w ss.1.indices) (A.cB w ins))))) by
      unfold preLeafW
      cases hp : A.pre with
      | none =>
        apply (acctEmptyW_sound w _ _ _ ec (in4_length _ _) (in4_length _ _) (in4_length _ _)).step
        intro _ ⟨h1, h2, h3⟩
        exact SlabSound.pure w _ ⟨fun _ => ⟨h1, h2, h3.trans hec⟩, fun h => by simp at h⟩
      | some cc =>
        obtain ⟨cn, cb⟩ := cc
        refine (aleafUse_sound w L hL _ pB cn cb _ _ _ _ (in4_length _ _) (in4_length _ _)
          (WVec.indices_length _) (h4 _ (in4_length _ _)) hpB).weaken fun d hd => ⟨fun h => by simp at h, fun _ => hd⟩).step
    intro dB hdB
    -- after
    apply (show SlabSound w (postLeafW L A pA ins ss.2 ec) (fun dA =>
        (A.post = none → A.nA w ins = 0 ∧ A.bA w ins = 0 ∧ A.cA w ins = kec []) ∧
        (A.post.isSome = true → (A.nA w ins ≠ 0 ∨ A.bA w ins ≠ 0 ∨ A.cA w ins ≠ kec []) ∧
          Hashed w dA (.leaf pA (acctVal (A.nA w ins) (A.bA w ins) (wordBytes w ss.2.indices) (A.cA w ins))))) by
      unfold postLeafW
      cases hp : A.post with
      | none =>
        apply (acctEmptyW_sound w _ _ _ ec (in4_length _ _) (in4_length _ _) (in4_length _ _)).step
        intro _ ⟨h1, h2, h3⟩
        exact SlabSound.pure w _ ⟨fun _ => ⟨h1, h2, h3.trans hec⟩, fun h => by simp at h⟩
      | some cc =>
        obtain ⟨cn, cb⟩ := cc
        apply (acctNotEmptyW_sound w A.why _ _ _ ec (in4_length _ _) (in4_length _ _) (in4_length _ _)).step
        intro _ hne
        rw [hec] at hne
        refine (aleafUse_sound w L hL _ pA cn cb _ _ _ _ (in4_length _ _) (in4_length _ _)
          (WVec.indices_length _) (h4 _ (in4_length _ _)) hpA).weaken fun d hd =>
            ⟨fun h => by simp at h, fun _ => ⟨hne, hd⟩⟩).step
    intro dA hdA
    refine SlabSound.pure w _ ⟨⟨(fun h => by rw [hx] at h; cases h), fun _ => ⟨hto, hkey, hdB.1, hdB.2, hdA.1, hdA.2, ?_⟩⟩,
      hss.2⟩
    cases hs : A.sto with
    | some T => simpa [hs] using hss.1
    | none => simpa [hs] using hss.1
  · simp only [ite_true]
    obtain ⟨hps, hsn⟩ : A.pre.isSome = true ∧ A.sto.isNone = true := by
      rcases hext with h | h
      · rw [hx] at h; cases h
      · exact h
    have hsn' : A.sto = none := Option.isNone_iff_eq_none.mp hsn
    have hrB : wordBytes w (A.s ins).indices = A.sRootB w ins := by
      unfold AcctS.sRootB; rw [hsn']; simp [hps]
    have hrA : wordBytes w (A.s ins).indices = A.sRootA w ins := by
      unfold AcctS.sRootA; rw [hsn']; exact hrB
    unfold extraW
    cases hp : A.pre with
    | none => simp [hp] at hps
    | some cc =>
      obtain ⟨cn, cb⟩ := cc
      apply (aleafUse_sound w L hL _ pB cn cb _ _ _ _ (in4_length _ _) (in4_length _ _)
        (WVec.indices_length _) (h4 _ (in4_length _ _)) hpB).step; intro dB hdB
      unfold againW
      split
      · next he =>
        have he : pA = pB := by simpa using he
        apply (SlabSound.pure w dB (P := fun d => d = dB) rfl).step; intro dA hdA; subst hdA
        refine SlabSound.pure w _ ⟨⟨fun _ => ⟨by simp [hp], hdB, ?_⟩, (fun h => by rw [hx] at h; cases h)⟩, hrB, hrA⟩
        show Hashed w dA _
        rw [he]; exact hdB
      · apply (aleafUse_sound w L hL _ pA cn cb _ _ _ _ (in4_length _ _) (in4_length _ _)
          (WVec.indices_length _) (h4 _ (in4_length _ _)) hpA).step; intro dA hdA
        exact SlabSound.pure w _ ⟨⟨fun _ => ⟨by simp [hp], hdB, hdA⟩, (fun h => by rw [hx] at h; cases h)⟩, hrB, hrA⟩

#assert_std_axioms acctW_sound

theorem acctsW_sound (w : Nat → BitVec 64) (B : BlockS) (L : List Entry) (hL : LanesHold w L) (ins : List WWord)
    (ec er : WVec 4) (hec : wordBytes w ec.indices = kec []) (her : wordBytes w er.indices = kec [0x80]) :
    ∀ (i : Nat) (As : List AcctS), (∀ (k : Nat) (A : AcctS), As[k]? = some A → A.ok = true) →
      SlabSound w (acctsW B L ins ec er i As) (fun r => r.length = As.length ∧
        ∀ (k : Nat) (A : AcctS) (o : AOut), As[k]? = some A → r[k]? = some o →
          AcctFacts w A (B.pB (i + k)) (B.pA (i + k)) ins o ∧
            wordBytes w o.sB.indices = A.sRootB w ins ∧ wordBytes w o.sA.indices = A.sRootA w ins)
  | _, [], _ => SlabSound.pure w _ ⟨rfl, fun _ _ _ h => by simp at h⟩
  | i, A :: As, hA => by
    unfold acctsW
    apply (acctW_sound w L hL A (B.pB i) (B.pA i) (hA 0 A rfl) (pathAt_nibs _ _) (pathAt_nibs _ _) ins ec er hec her).step
    intro o ho
    apply (acctsW_sound w B L hL ins ec er hec her (i + 1) As (fun k A' h => hA (k + 1) A' (by simpa using h))).step
    intro r ⟨hl, hr⟩
    refine SlabSound.pure w _ ⟨by simp [hl], fun k A' o' h1 h2 => ?_⟩
    cases k with
    | zero => simp at h1 h2; subst h1; subst h2; simpa using ho
    | succ k =>
      have := hr k A' o' (by simpa using h1) (by simpa using h2)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this

/-! ## The block -/

/-- A log entry: an account's address, its nonce, balance and code hash before, its touched
slots (slot, word before, word after), and its words after. -/
abbrev Ent := Address × AcctW × List (U256 × Nat × Nat) × AcctW

def entBefore (e : Ent) : List (Key × Val) :=
  (.acct e.1, .acct e.2.1) :: e.2.2.1.map fun s => (.slot e.1 s.1, .word s.2.1)

def entAfter (e : Ent) : List (Key × Val) :=
  (.acct e.1, .acct e.2.2.2) :: e.2.2.1.map fun s => (.slot e.1 s.1, .word s.2.2)

def AcctS.slotsOf (A : AcctS) (w : Nat → BitVec 64) (ins : List WWord) : List (U256 × Nat × Nat) :=
  match A.sto with
  | some T => slotsLog w T ins
  | none => []

/-- **The log the circuit's input words name**: each touched account's entry, in order. -/
def BlockS.log (B : BlockS) (w : Nat → BitVec 64) : List Ent :=
  B.touched.map fun i =>
    (addrOf w ((B.acct i).a (insOf B.nIns)),
     ⟨(B.acct i).nB w (insOf B.nIns), (B.acct i).bB w (insOf B.nIns), (B.acct i).cB w (insOf B.nIns)⟩,
     (B.acct i).slotsOf w (insOf B.nIns),
     ⟨(B.acct i).nA w (insOf B.nIns), (B.acct i).bA w (insOf B.nIns), (B.acct i).cA w (insOf B.nIns)⟩)

/-- Account `i`'s leaf value before, as the witness's words spell it (its storage root
`AcctS.sRootB`). -/
def BlockS.valBW (B : BlockS) (w : Nat → BitVec 64) (i : Nat) : Raw :=
  acctVal ((B.acct i).nB w (insOf B.nIns)) ((B.acct i).bB w (insOf B.nIns)) ((B.acct i).sRootB w (insOf B.nIns))
    ((B.acct i).cB w (insOf B.nIns))

/-- Account `i`'s leaf value after: a kept leaf's value before, a touched account's words after
with its storage root after (`AcctS.sRootA`). -/
def BlockS.valAW (B : BlockS) (w : Nat → BitVec 64) (i : Nat) : Raw :=
  if (B.acct i).extra then B.valBW w i else
    acctVal ((B.acct i).nA w (insOf B.nIns)) ((B.acct i).bA w (insOf B.nIns)) ((B.acct i).sRootA w (insOf B.nIns))
      ((B.acct i).cA w (insOf B.nIns))

/-- **The state trie the witness opens before**: the shape's tree before, its holes the
references in the witness's words (`TrieOpen.holeRef`), its leaves the accounts' values before
(`BlockS.valBW`). -/
def BlockS.openB (B : BlockS) (w : Nat → BitVec 64) : Node :=
  B.tB.build (holeRef w) fun i => .leaf (B.pB i) (B.valBW w i)

/-- The state trie the witness opens after: the shape's tree after with the same hole references,
its leaves the accounts' values after (`BlockS.valAW`). -/
def BlockS.openA (B : BlockS) (w : Nat → BitVec 64) : Node :=
  B.tA.build (holeRef w) fun i => .leaf (B.pA i) (B.valAW w i)

/-- Account `i`'s entry of the log the witness opens: its address, its words before (with the
storage root `AcctS.sRootB`) when it was present, its touched slots, its words after, and the
storage tries before and after that its words spell (`StorS.SB`, `StorS.SA`). -/
def BlockS.logW (B : BlockS) (w : Nat → BitVec 64) (i : Nat) : AcctLog :=
  { addr := addrOf w ((B.acct i).a (insOf B.nIns))
    pre := if (B.acct i).pre.isSome then
      some ((B.acct i).nB w (insOf B.nIns), (B.acct i).bB w (insOf B.nIns), (B.acct i).sRootB w (insOf B.nIns),
        (B.acct i).cB w (insOf B.nIns))
      else none
    slots := (B.acct i).slotsOf w (insOf B.nIns)
    post := ⟨(B.acct i).nA w (insOf B.nIns), (B.acct i).bA w (insOf B.nIns), (B.acct i).cA w (insOf B.nIns)⟩
    sto := match (B.acct i).sto with
      | some T => some (T.SB w (insOf B.nIns), T.SA w (insOf B.nIns))
      | none => none }

/-- **The log the witness opens**: each touched account's entry (`BlockS.logW`), in order. -/
def BlockS.openLog (B : BlockS) (w : Nat → BitVec 64) : List AcctLog := B.touched.map (B.logW w)

/-- **The openings spell the shape.** The state trie before and after are the shape's trees with
hole references `hr` and leaves `lfB`, `lfA` (`OT.build`), and each touched account's storage tries
before and after are its storage shape's trees with the same hole references (`optBuild`). -/
def BlockS.Spells (B : BlockS) (L : List AcctLog) (P P' : Node) : Prop :=
  ∃ (hr : Nat → Raw) (lfB lfA : Nat → Node) (sB sA : StorS → Nat → Node),
    P = B.tB.build hr lfB ∧ P' = B.tA.build hr lfA ∧
    L.map (·.sto) = B.touched.map fun i =>
      (B.acct i).sto.map fun T => (optBuild hr (sB T) T.tB, optBuild hr (sA T) T.tA)

/-- What an accepted state circuit says of its public words: the openings, which are the ones
its witness spells (`BlockS.openLog`, `BlockS.openB`, `BlockS.openA`) and spell the shape
(`BlockS.Spells`), and their log. -/
def StateOk (B : BlockS) (w : Nat → BitVec 64) (pubIo : List (BitVec 64)) : Prop :=
  ∃ (L : List AcctLog) (P P' : Node), L = B.openLog w ∧ P = B.openB w ∧ P' = B.openA w ∧
    Opened (pubBytes pubIo 0) P L ∧ Closed P P' L ∧
    rootOf P' = pubBytes pubIo 1 ∧ before L = (B.log w).flatMap entBefore ∧
    after L = (B.log w).flatMap entAfter ∧ B.Spells L P P'

theorem touched_mem {B : BlockS} {i : Nat} (h : i ∈ B.touched) : i < B.accts.length ∧ (B.acct i).extra = false := by
  simp only [BlockS.touched, List.mem_filter, List.mem_range, Bool.not_eq_true'] at h
  exact h

theorem big_even (i : Nat) : Osaka.big (beBytes (2 * i)) % 2 = 0 ∧ Osaka.big (beBytes (2 * i)) / 2 = i := by
  rw [big_beBytes]; omega

theorem big_odd (i : Nat) : Osaka.big (beBytes (2 * i + 1)) % 2 = 1 ∧ Osaka.big (beBytes (2 * i + 1)) / 2 = i := by
  rw [big_beBytes]; omega

theorem flatMap_congr' {α β : Type} : ∀ {l : List α} {f g : α → List β}, (∀ a ∈ l, f a = g a) →
    l.flatMap f = l.flatMap g
  | [], _, _, _ => rfl
  | a :: l, f, g, h => by
    simp only [List.flatMap_cons, h a (by simp), flatMap_congr' (l := l) (fun x hx => h x (by simp [hx]))]

mutual
/-- An opened trie spells one node from two leaf maps that agree on its bottom nodes. -/
theorem otBuild_congr (st : Nat → Raw) {f g : Nat → Node} :
    ∀ t : OT, (∀ i ∈ t.bots, f i = g i) → t.build st f = t.build st g
  | .leaf i, h => h i (by simp [OT.bots])
  | .hole _, _ => rfl
  | .ext _ _ c, h => by
    simp only [OT.build]
    rw [otBuild_congr st c fun i hi => h i (by simpa [OT.bots] using hi)]
  | .br _ kids, h => by
    simp only [OT.build]
    rw [okidsBuild_congr st kids fun i hi => h i (by simpa [OT.bots] using hi)]
theorem okidsBuild_congr (st : Nat → Raw) {f g : Nat → Node} :
    ∀ kids : OKids, (∀ i ∈ kids.bots, f i = g i) → kids.build st f = kids.build st g
  | .nil, _ => rfl
  | .cons _ t rest, h => by
    simp only [OKids.build]
    rw [otBuild_congr st t fun i hi => h i (by simp [OKids.bots, hi]),
      okidsBuild_congr st rest fun i hi => h i (by simp [OKids.bots, hi])]
end

theorem stateBody_sound (w : Nat → BitVec 64) (B : BlockS) (hB : B.ok = true) (L : List Entry) (hL : LanesHold w L)
    (pub : WVec 8) : SlabSound w (stateBody B L pub) (fun _ => StateOk B w (pub.words.map (·.val w))) := by
  simp only [BlockS.ok, BlockS.okWith, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hB
  obtain ⟨⟨⟨⟨⟨hacc, htB⟩, htA⟩, hsym⟩, hnd0⟩, _⟩ := hB
  have hnd : (B.touched.map fun i => keyNibsOf (B.acct i).key).Nodup := by
    simpa [List.map_map, Function.comp_def] using keysDistinct_nodup hnd0
  obtain ⟨hnB, hhB, hbB⟩ := treeOk_some htB
  obtain ⟨hnA, hhA, hbA⟩ := treeOk_some htA
  unfold stateBody
  apply (litUse_sound w L hL 0 []).step; intro ec hec
  apply (litUse_sound w L hL 0 [0x80]).step; intro er her
  apply (acctsW_sound w B L hL (insOf B.nIns) ec er hec her 0 B.accts (fun k A h => by
    have hk : k < B.accts.length := (List.getElem?_eq_some_iff.mp h).1
    have hA : B.acct k = A := by simp [BlockS.acct, List.getD_eq_getElem?_getD, h]
    simpa [hA] using hacc k hk)).step
  intro r ⟨hrl, hr⟩
  -- each account's facts by number
  let ins := insOf B.nIns
  let oAt : Nat → AOut := fun i => (r[i]?).getD AOut.dflt
  have hro : ∀ i, i < B.accts.length → r[i]? = some (oAt i) := fun i hi => by
    simp only [oAt]; rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hfo' : ∀ i, i < B.accts.length → AcctFacts w (B.acct i) (B.pB i) (B.pA i) ins (oAt i) ∧
      wordBytes w (oAt i).sB.indices = (B.acct i).sRootB w ins ∧
      wordBytes w (oAt i).sA.indices = (B.acct i).sRootA w ins := by
    intro i hi
    have h1 : B.accts[i]? = some (B.acct i) := by simp [BlockS.acct, List.getD_eq_getElem?_getD, hi]
    simpa using hr i (B.acct i) (oAt i) h1 (hro i hi)
  have hfo : ∀ i, i < B.accts.length → AcctFacts w (B.acct i) (B.pB i) (B.pA i) ins (oAt i) :=
    fun i hi => (hfo' i hi).1
  have hk4 : ∀ i, i < B.accts.length → (B.acct i).key.length = 4 := fun i hi => by
    have := hacc i hi; simp only [AcctS.ok, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1
  let valB : Nat → Raw := fun i => acctVal ((B.acct i).nB w ins) ((B.acct i).bB w ins)
    (wordBytes w (oAt i).sB.indices) ((B.acct i).cB w ins)
  let valA : Nat → Raw := fun i => if (B.acct i).extra then valB i else
    acctVal ((B.acct i).nA w ins) ((B.acct i).bA w ins) (wordBytes w (oAt i).sA.indices) ((B.acct i).cA w ins)
  let lfB : Nat → Node := fun i => .leaf (B.pB i) (valB i)
  let lfA : Nat → Node := fun i => .leaf (B.pA i) (valA i)
  apply (digT_sound w L hL _ lfB B.tB hnB (fun i hi => by
    have h := hbB i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    simp only [hro i h.1, Option.map_some, Option.getD_some]
    cases hx : (B.acct i).extra
    · rcases h.2 with h' | h'
      · rw [hx] at h'; cases h'
      · exact ((hfo i h.1).2 hx).2.2.2.1 h'
    · exact ((hfo i h.1).1 hx).2.1)).step
  intro rB ⟨_, hHB⟩
  apply (digT_sound w L hL _ lfA B.tA hnA (fun i hi => by
    have h := hbA i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    simp only [hro i h.1, Option.map_some, Option.getD_some]
    cases hx : (B.acct i).extra
    · rcases h.2 with h' | h'
      · rw [hx] at h'; cases h'
      · show Hashed w _ (.leaf _ (if (B.acct i).extra then _ else _))
        rw [hx, if_neg (by simp)]
        exact (((hfo i h.1).2 hx).2.2.2.2.2.1 h').2
    · show Hashed w _ (.leaf _ (if (B.acct i).extra then _ else _))
      rw [hx, if_pos rfl]
      exact ((hfo i h.1).1 hx).2.2)).step
  intro rA ⟨_, hHA⟩
  apply (emitRows_sound w _).step; intro _ he1
  refine (emitRows_sound w _).weaken fun _ he2 => ?_
  have hpl : pub.words.length = 8 := pub.len_eq
  have hroot1 : wordBytes w rB.indices = pubBytes (pub.words.map (·.val w)) 0 := by
    have := eqRows_vals w rB.words (pub.words.take 4) (by simp [rB.len_eq, hpl]) he1
    rw [wordBytes_vals, pubBytes, WVec.vals, this]; simp [List.map_take]
  have hroot2 : wordBytes w rA.indices = pubBytes (pub.words.map (·.val w)) 1 := by
    have := eqRows_vals w rA.words (pub.words.drop 4) (by simp [rA.len_eq, hpl]) he2
    rw [wordBytes_vals, pubBytes, WVec.vals, this]
    simp only [List.map_drop, Nat.mul_one]
    rw [List.take_of_length_le (by simp [hpl])]
  -- the relabelling
  let f : Raw → Raw := fun r => let k := Osaka.big r; if k % 2 = 0 then valB (k / 2) else valA (k / 2)
  let g : Raw → Raw := holeOf w
  have hfB : ∀ i, f (beBytes (2 * i)) = valB i := fun i => by
    simp only [f, (big_even i).1, (big_even i).2, ite_true]
  have hfA : ∀ i, f (beBytes (2 * i + 1)) = valA i := fun i => by
    simp only [f, (big_odd i).1, (big_odd i).2]; rfl
  have hrelB : relabel f g (B.tB.build symHole B.lfB) = B.tB.build (holeRef w) lfB := by
    rw [relabel_build]
    congr 1
    · funext h; exact holeOf_sym w h
    · funext i; simp only [BlockS.lfB, relabel, lfB, hfB]
  have hrelA : relabel f g (B.tA.build symHole B.lfA) = B.tA.build (holeRef w) lfA := by
    rw [relabel_build]
    congr 1
    · funext h; exact holeOf_sym w h
    · funext i
      simp only [BlockS.lfA, relabel, lfA]
      cases hx : (B.acct i).extra
      · simp only [Bool.false_eq_true, ite_false, hfA]
      · simp only [ite_true, hfB, valA, hx]
  obtain ⟨hset, hget⟩ := symOk_transport f g hsym
  rw [hrelB, hrelA] at hset
  rw [hrelB] at hget
  -- the log
  let logAt : Nat → AcctLog := fun i =>
    { addr := addrOf w ((B.acct i).a ins)
      pre := if (B.acct i).pre.isSome then
        some ((B.acct i).nB w ins, (B.acct i).bB w ins, wordBytes w (oAt i).sB.indices, (B.acct i).cB w ins)
        else none
      slots := (B.acct i).slotsOf w ins
      post := ⟨(B.acct i).nA w ins, (B.acct i).bA w ins, (B.acct i).cA w ins⟩
      sto := match (B.acct i).sto with
        | some T => some (T.SB w ins, T.SA w ins)
        | none => none }
  have hT : ∀ i ∈ B.touched, (addrOf w ((B.acct i).a ins)).toNat = valOf w ((B.acct i).a ins) ∧
      addrKey (addrOf w ((B.acct i).a ins)) = keyNibsOf (B.acct i).key ∧
      ((B.acct i).pre = none → (B.acct i).nB w ins = 0 ∧ (B.acct i).bB w ins = 0 ∧ (B.acct i).cB w ins = kec []) ∧
      ((B.acct i).post = none → (B.acct i).nA w ins = 0 ∧ (B.acct i).bA w ins = 0 ∧ (B.acct i).cA w ins = kec []) ∧
      ((B.acct i).post.isSome = true →
        ((B.acct i).nA w ins ≠ 0 ∨ (B.acct i).bA w ins ≠ 0 ∨ (B.acct i).cA w ins ≠ kec [])) ∧
      (match (B.acct i).sto with
       | some T => StorFacts w T ins (oAt i).sB (oAt i).sA
       | none => (oAt i).sA = (oAt i).sB ∧ ((B.acct i).pre = none → wordBytes w (oAt i).sB.indices = kec [0x80])) := by
    intro i hi
    obtain ⟨hlt, hx⟩ := touched_mem hi
    obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := (hfo i hlt).2 hx
    exact ⟨h1, h2, h3, h5, fun h => (h6 h).1, h7⟩
  -- the storage root after
  have hrootAfter : ∀ i ∈ B.touched, (logAt i).rootAfter = wordBytes w (oAt i).sA.indices := by
    intro i hi
    obtain ⟨_, _, _, _, _, hs⟩ := hT i hi
    simp only [AcctLog.rootAfter, logAt]
    cases hst : (B.acct i).sto with
    | some T => simp only [hst] at hs ⊢; exact hs.2.2.2.1
    | none =>
      simp only [hst] at hs ⊢
      simp only [AcctLog.preRoot]
      cases hp : (B.acct i).pre with
      | some _ => simp [hs.1]
      | none => simp only [Option.isSome_none, Bool.false_eq_true, ite_false]; rw [hs.1, hs.2 hp]; rfl
  have hpreW : ∀ i ∈ B.touched, (logAt i).preW = ⟨(B.acct i).nB w ins, (B.acct i).bB w ins, (B.acct i).cB w ins⟩ := by
    intro i hi
    obtain ⟨_, _, h3, _⟩ := hT i hi
    simp only [AcctLog.preW, logAt]
    cases hp : (B.acct i).pre with
    | some _ => simp
    | none => obtain ⟨a, b, c⟩ := h3 hp; simp [emptyW, a, b, c]
  have hmemL : ∀ A ∈ B.touched.map logAt, ∃ i ∈ B.touched, A = logAt i := fun A hA => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA; exact ⟨i, hi, rfl⟩
  -- the openings are the witness's: what the pieces returned is what the words spell
  have hpinL : B.touched.map logAt = B.openLog w := by
    apply List.map_congr_left
    intro i hi
    have h := (hfo' i (touched_mem hi).1).2.1
    simp only [logAt, BlockS.logW, h] <;> rfl
  have hpinB : B.tB.build (holeRef w) lfB = B.openB w := by
    refine otBuild_congr (holeRef w) B.tB fun i hi => ?_
    have h := hbB i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [lfB, valB, BlockS.valBW, (hfo' i h.1).2.1] <;> rfl
  have hpinA : B.tA.build (holeRef w) lfA = B.openA w := by
    refine otBuild_congr (holeRef w) B.tA fun i hi => ?_
    have h := hbA i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [lfA, valA, valB, BlockS.valAW, BlockS.valBW, (hfo' i h.1).2.1, (hfo' i h.1).2.2] <;> rfl
  refine ⟨B.touched.map logAt, B.tB.build (holeRef w) lfB, B.tA.build (holeRef w) lfA, hpinL, hpinB, hpinA,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the openings
    refine ⟨?_, OT.build_not_stub _ lfB (fun _ => rfl) B.tB hhB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine OT.wf_build _ lfB (holeRef_wf w) B.tB hnB fun i hi => .leaf ?_ ?_ ?_
      · exact fun a ha => keyNibs_nibs _ a (List.mem_of_mem_drop ha)
      · have hlt : i < B.accts.length := by
          have := hbB i hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
        simp only [BlockS.pB, pathAt]
        rw [List.length_drop, keyNibsOf, keyNibs_length, flatMap_le8_length, hk4 i hlt]
        omega
      · exact acctVal_small _ _ _ _ (valOf_lt w _ (in4_length _ _)) (valOf_lt w _ (in4_length _ _))
          (by rw [wordBytes_length, WVec.indices_length]) (bytesOf_length w _ (in4_length _ _))
    · rw [← hroot1]; exact (hHB hhB).1.symm
    · intro A hA
      obtain ⟨i, hi, rfl⟩ := hmemL A hA
      obtain ⟨_, hkey, _⟩ := hT i hi
      have hg := hget _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
      show (B.tB.build (holeRef w) lfB).get (addrKey (addrOf w ((B.acct i).a ins))) = _
      rw [hkey, hg]
      simp only [AcctLog.preLeaf, logAt]
      cases hp : (B.acct i).pre with
      | some _ => simp [hfB, valB]
      | none => simp
    · intro A hA n b s c hpre
      obtain ⟨i, hi, rfl⟩ := hmemL A hA
      simp only [logAt] at hpre
      split at hpre
      · cases hpre
        exact ⟨valOf_lt w _ (in4_length _ _), valOf_lt w _ (in4_length _ _),
          by rw [wordBytes_length, WVec.indices_length], bytesOf_length w _ (in4_length _ _)⟩
      · cases hpre
    · intro A hA
      obtain ⟨i, hi, rfl⟩ := hmemL A hA
      obtain ⟨hlt, _⟩ := touched_mem hi
      obtain ⟨_, _, _, _, _, hs⟩ := hT i hi
      have hok := hacc i hlt
      simp only [AcctS.ok, Bool.and_eq_true] at hok
      have hsok := hok.1.2
      simp only [StorOpened, logAt, AcctS.slotsOf]
      cases hst : (B.acct i).sto with
      | none => simp
      | some T =>
        simp only [hst] at hs hsok ⊢
        obtain ⟨hw, hns, hrt, _, hemp, hrd, _⟩ := hs
        refine ⟨hw, hns, ?_, hrd⟩
        simp only [AcctLog.preRoot]
        cases hp : (B.acct i).pre with
        | some _ => simp [hrt]
        | none =>
          simp only [hp, Option.isSome_none, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at hsok
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
          rw [hemp hsok.2]
    · intro A hA e he
      obtain ⟨i, hi, rfl⟩ := hmemL A hA
      simp only [logAt, AcctS.slotsOf] at he
      split at he
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
        exact valOf_lt w _ (in4_length _ _)
      · cases he
    · refine List.Pairwise.of_map (S := fun x y : List Nat => x ≠ y) addrKey (fun a b h e => h (by rw [e])) ?_
      have hm : ((B.touched.map logAt).map fun x => x.addr).map addrKey =
          B.touched.map fun i => keyNibsOf (B.acct i).key := by
        rw [List.map_map, List.map_map]; exact List.map_congr_left fun i hi => (hT i hi).2.1
      rw [hm]; exact hnd
    · intro A hA
      obtain ⟨i, hi, rfl⟩ := hmemL A hA
      obtain ⟨_, _, _, _, _, hs⟩ := hT i hi
      simp only [logAt, AcctS.slotsOf]
      cases hst : (B.acct i).sto with
      | none => simp
      | some T => simp only [hst] at hs; exact hs.2.2.2.2.2.2.2
  · -- the writes
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨i, hi, rfl⟩ := hmemL A hA
      obtain ⟨_, _, _, _, _, hs⟩ := hT i hi
      simp only [StorClosed, logAt]
      cases hst : (B.acct i).sto with
      | none => trivial
      | some T =>
        simp only [hst] at hs ⊢
        simpa [AcctLog.slotWrites, AcctS.slotsOf, hst] using hs.2.2.2.2.2.2.1
    · intro A hA hemp
      obtain ⟨i, hi, rfl⟩ := hmemL A hA
      obtain ⟨hlt, _⟩ := touched_mem hi
      obtain ⟨_, _, _, _, hne, _⟩ := hT i hi
      have hok := hacc i hlt
      simp only [AcctS.ok, Bool.and_eq_true, Bool.or_eq_true] at hok
      rcases hok.2 with hps | hsh
      · exfalso
        simp only [logAt, emptyW, AcctW.mk.injEq] at hemp
        rcases hne hps with h | h | h
        · exact h hemp.1
        · exact h hemp.2.1
        · exact h hemp.2.2
      · simp only [AcctLog.rootAfter, logAt]
        cases hst : (B.acct i).sto with
        | some T =>
          simp only [hst, Option.isNone_iff_eq_none] at hsh ⊢
          simp [StorS.SA, hsh, optBuild]
        | none =>
          simp only [hst, Option.isNone_iff_eq_none] at hsh ⊢
          simp [AcctLog.preRoot, hsh]
    · rw [writesOf, ← hset]
      congr 1
      simp only [BlockS.ws, List.map_map]
      apply List.map_congr_left
      intro i hi
      obtain ⟨_, hkey, _, hpost0, hpostS, _⟩ := hT i hi
      obtain ⟨_, hx⟩ := touched_mem hi
      simp only [Function.comp, hrootAfter i hi]
      simp only [logAt]
      rw [hkey]
      congr 1
      cases hp : (B.acct i).post with
      | none =>
        obtain ⟨a, b, c⟩ := hpost0 hp
        simp [leafAfter, logAt, emptyW, a, b, c]
      | some _ =>
        have hne := hpostS (by simp [hp])
        have hnw : (logAt i).post ≠ emptyW := by
          simp only [logAt, emptyW, ne_eq, AcctW.mk.injEq]
          intro h; rcases hne with h' | h' | h'
          · exact h' h.1
          · exact h' h.2.1
          · exact h' h.2.2
        have hnw' : ¬ AcctW.mk ((B.acct i).nA w ins) ((B.acct i).bA w ins) ((B.acct i).cA w ins) = emptyW := hnw
        simp only [leafAfter, hnw', ite_false, Option.isSome_some, ite_true, Option.map_some, hfA]
        simp [valA, hx]
  · rw [← hroot2]; exact (hHA hhA).1.symm
  · simp only [before, BlockS.log, List.flatMap_map]
    apply flatMap_congr'
    intro i hi
    simp only [AcctLog.before, entBefore, hpreW i hi]
    rfl
  · simp only [after, BlockS.log, List.flatMap_map]
    apply flatMap_congr'
    intro i _
    rfl
  · refine ⟨holeRef w, lfB, lfA, fun T => T.lfBR w ins, fun T => T.lfAR w ins, rfl, rfl, ?_⟩
    rw [List.map_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, logAt]
    cases (B.acct i).sto <;> rfl

#assert_std_axioms stateBody_sound

theorem stateM_sound (w : Nat → BitVec 64) (B : BlockS) (hB : B.ok = true) (hL : LanesHold w B.lanes) :
    SlabSoundPub w (stateM B B.lanes) (fun pub => pub.vals w) (fun pub => StateOk B w (pub.words.map (·.val w))) := by
  unfold stateM
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w 8) ?_ (fun _ _ => ?_) ?_
  · intro pub s
    exact (Sym.NoPub.bind (Sym.NoPub.of (allocPrivVec_pubIoRev _)) fun _ =>
      Sym.NoPub.bind (Sym.NoPub.of (skipWords_pubIoRev _)) fun _ =>
      Sym.NoPub.bind (stateBody_noPub B _ pub) fun _ => Sym.NoPub.pure _) s
  · simp only [SlabM.run_bind, SlabM.run_pure]
  · intro pub _
    exact (allocPrivVec_sound w _).step fun _ _ => (⟨fun _ _ => trivial⟩ : SlabSound w (skipWords _) fun _ => True).step fun _ _ =>
      (stateBody_sound w B hB _ hL pub).step fun _ h =>
      SlabSound.pure w pub (P := fun r : WVec 8 => StateOk B w (r.words.map (·.val w))) h

/-- **What an accepted state circuit says.** Its template blocks give every lane's `Fact`
(`NodeTmpl.lanesHold_of_blocks`), and its own rows tie them to the input words.

Who discharges `hB`: the emitter, which writes the circuit of `B` only when `B.ok` evaluates to
`true` (which includes `NodeTmpl.Entry.ok` of every template the block uses). -/
theorem state_proved (B : BlockS) (hB : B.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (stateCircuit B).Sat pubIo w) : StateOk B w pubIo := by
  obtain ⟨hio, hblk, hand, hmul, hrd⟩ := (sat_iff_blocks _ pubIo w).1 hsat.1
  have hok : ∀ e ∈ B.lanes, e.ok = true := by
    have := hB
    simp only [BlockS.ok, BlockS.okWith, Bool.and_eq_true, List.all_eq_true] at this
    exact this.2
  have hL : LanesHold w B.lanes :=
    lanesHold_of_blocks w (8 + B.nIns) B.lib hok (fun e he => hblk e.block (List.mem_map_of_mem he))
      (fun e he => callsHold_of_sat (List.mem_singleton_self _) rfl (fun f hf => List.mem_flatMap.2 ⟨e, he, hf⟩) hsat)
  have hflat : (SlabM.build (stateM B B.lanes)).Sat pubIo w :=
    (sat_iff_blocks _ pubIo w).2 ⟨hio, fun b hb => by simp [SlabM.build, SlabSt.toCircuit] at hb, hand, hmul, hrd⟩
  obtain ⟨hpub, h⟩ := SlabM.run_sound (stateM_sound w B hB hL) hflat
  rw [hpub]; exact h

/-- The very tries and account log reconstructed from the accepted witness
satisfy both sides of the state transition, with no choice of a second log. -/
theorem StateOk.openings {B : BlockS} {w : Nat → BitVec 64} {pubIo : List (BitVec 64)}
    (h : StateOk B w pubIo) :
    Opened (pubBytes pubIo 0) (B.openB w) (B.openLog w) ∧
    Closed (B.openB w) (B.openA w) (B.openLog w) ∧
    rootOf (B.openA w) = pubBytes pubIo 1 ∧
    before (B.openLog w) = (B.log w).flatMap entBefore ∧
    after (B.openLog w) = (B.log w).flatMap entAfter := by
  obtain ⟨_, _, _, rfl, rfl, rfl, ho, hc, hr, hb, ha, _⟩ := h
  exact ⟨ho, hc, hr, hb, ha⟩

#assert_std_axioms state_proved StateOk.openings

/-- **A block between two state roots, its state access one circuit.** For every accepted
witness of the block's state circuit, every parent state held by a trie whose root is the
circuit's public root before, and statements for every operation of the block body that fit the
log the circuit's input words name (`BlockS.log`) from its entries before, whose writes end at
its entries after: the witness spells the openings `P` of the touched accounts and slots under
the public root before, with their log `L` (`BlockS.openB`, `BlockS.openLog`: what its words
spell), and either two of the byte strings the block's statements hash have one Keccak-256 digest (`BlockTrie.blockSeen` of the parent's state and the
state after the body, and what the operations' statements hash along the fold), or Jaune's
`Block.runBody` succeeds, a trie holds the state after it, and every trie holding that state has
the circuit's public root after.

Who discharges the hypotheses: `hB` the emitter (`B.ok`); `hsat` the prover; `hdec` is Jaune's
decoding of the block; `ss`, `hfit`, `hP0`, `hlast` the block's operation statements and their
consistency with the log (`BlockLog`; the read/write table checks `hfit` and `hlast` as a per-key
chain, `Stmts.fits_iff`); `hT0` and `hr0` the chain's state at the parent's root. -/
theorem block_state (B : BlockS) (hB : B.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (stateCircuit B).Sat pubIo w)
    {fork : Fork} {parent : BlockChain} {blk : Block} {txs : List Jaune.Transaction}
    (hdec : blk.transactions.mapM (decodeTransaction (initBlockContext fork parent blk.header).rules) = .ok txs)
    (ss : Stmts X (initBlockContext fork parent blk.header)
      (Body.operations (initBlockContext fork parent blk.header) txs blk.ommers blk.withdrawals))
    (P0 : BlockOutput → Prop) (hfit : ss.Fits ((B.log w).flatMap entBefore) P0) (hP0 : P0 BlockOutput.init)
    (hlast : ∀ k, look ((B.log w).flatMap entBefore ++ ss.writes) k = look ((B.log w).flatMap entAfter) k)
    (T0 : Node) (hT0 : Holds T0 parent.state) (hr0 : rootOf T0 = pubBytes pubIo 0)
    (hR : StateInv.Rules (initBlockContext fork parent blk.header).rules)
    (hI : StateInv.StateOk X parent.state) :
    ∃ (L : List AcctLog) (P : Node), L = B.openLog w ∧ P = B.openB w ∧ Opened (pubBytes pubIo 0) P L ∧
      (Clash (BlockTrie.blockSeen L P T0 parent.state (BlockTrie.bodyState fork parent blk) ++
        ss.seenAlong (Body.Prefix.init parent.state)) ∨
      ∃ q, Block.runBody fork parent blk = .ok q ∧ (∃ T', Holds T' q.state) ∧
        ∀ U, Holds U q.state → rootOf U = pubBytes pubIo 1) := by
  obtain ⟨ho, hcl, hr', hbe, haf⟩ := (state_proved B hB hsat).openings
  rw [← hbe] at hfit hlast
  rw [← haf] at hlast
  refine ⟨B.openLog w, B.openB w, rfl, rfl, ho, ?_⟩
  rcases block_root hdec ss P0 (B.openLog w) hfit hP0 hlast ho hcl T0 hT0 hr0 hR hI with hc | ⟨q, T', hq, hH, _, hU⟩
  · exact .inl hc
  · exact .inr ⟨q, hq, ⟨T', hH⟩, fun U hU' => (hU U hU').trans hr'⟩

#assert_std_axioms block_state

end Dreggference.Evm.BlockState
