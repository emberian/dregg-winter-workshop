-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TokenRule
import Dreggference.Evm.Weth9BlockCircuit

/-!
# A batch of a token's transfers as one circuit between two state roots, for any token rule

`Weth9BlockCircuit` proves a batch of WETH9 transfers. This is the same batch for a token whose code is
behind proxies and asks other accounts: `batchCircuit R P` for a `TokenRule.Rule`. The seventeen public
words, the posted batch and its digest, the state access and the balances' rows are the same. What a rule
adds is opened in the same two tries and held to constants of the circuit:

* the token's account has the rule's code hash, and the rule's words of its storage are as the rule has
  them, before and after;
* each other account of the rule is at its address with its code hash and its words, unchanged by the
  batch; where the rule has a mapping that has to be clear, every holder's word of it is zero;
* where the top bit of a balance's word is a freeze, no balance reaches `2 ^ 255`, at the start or after
  any transfer.

`batch_sound`: a satisfying witness gives posted words with the public digest, and for every state held
by a trie with the root before, the state after them is held by a trie, every one of which has the root
after; and where every posted transfer is one the rule takes (`Rule.takes`, a question about the posted
words alone, which a receiver answers for itself), the transfers run the deployed bytes of the token and
of every account it calls to success, in order (`TokenRule.Batch`); or two of the byte strings the
statement hashes have one Keccak-256 digest. The bytecode is in no row: `Rule.Law` has it, once.
-/

namespace Dreggference.Evm.TokenBlockCircuit
open Jaune Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds
open Dreggference.Evm.BlockLeaf Dreggference.Evm.BlockTrie Dreggference.Evm.BlockStor
open Dreggference.Evm.BlockLog Dreggference.Evm.BlockState Dreggference.Evm.NodeTmpl Dreggference.Evm.TxWords
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
open PanZk.Zkvm.Word256
open Dreggference.Evm.Weth9 (Xfer)
open Dreggference.Evm.Weth9BlockCircuit (chunkLen digestOf batchLen chunksOf holderWord holder xfer xfers Posted wordAt chunksW
  digestW tailW postedOf finalW noLane_noPub emitRow_noPub emitRows_noPub digestW_noPub digestW_sound finalW_noPub finalW_sound
  holderWord_lt holder_toU256 toBytes_inj moveAt set2_getD amt_val SlabSound.and' look_nodup)
open Dreggference.Evm.TokenRun (mapSlot)
open Dreggference.Evm.TokenRule
set_option autoImplicit false

/-! ## The plan -/

/-- A batch's shape: the state access, whose first touched account is the token and whose others are the
rule's, in order; and each transfer's two holders. -/
structure Plan where
  B : BlockS
  steps : List (Nat × Nat)

def Plan.A (P : Plan) : AcctS := P.B.acct 0
def storOf (A : AcctS) : StorS := A.sto.getD ⟨none, none, []⟩
def Plan.T (P : Plan) : StorS := storOf P.A
/-- How many holders take part: the token's touched slots less the rule's. -/
def Plan.m (R : Rule) (P : Plan) : Nat := P.T.touched.length - R.fixed.length
/-- The balances' slots, by holder. -/
def Plan.held (R : Rule) (P : Plan) : List Nat := P.T.touched.take (P.m R)
/-- The slots of the rule's own words. -/
def Plan.own (R : Rule) (P : Plan) : List Nat := P.T.touched.drop (P.m R)
def Plan.n (P : Plan) : Nat := P.steps.length

/-- The slots an other account has open: its fixed words, then each holder's. -/
def otherOk (m : Nat) (o : Other) (A : AcctS) : Bool :=
  (storOf A).touched.length == o.fixed.length + if o.clear.isSome then m else 0

def Plan.okRest (R : Rule) (P : Plan) : Bool :=
  P.B.touched == List.range (R.others.length + 1) && P.A.sto.isSome && decide (R.fixed.length ≤ P.T.touched.length) &&
    decide (P.m R < 2 ^ 32) && decide (P.n < 2 ^ 32) &&
    (P.steps.all fun t => decide (t.1 < P.m R) && decide (t.2 < P.m R)) &&
    (R.others.zipIdx.all fun (o, j) => otherOk (P.m R) o (P.B.acct (j + 1)))

def Plan.ok (R : Rule) (P : Plan) : Bool := P.B.ok && P.okRest R

/-! ## The circuit -/

/-- The limbs of a constant. -/
def constL (n : Nat) : List SlabLin := (List.range 4).map fun i => .const (BitVec.ofNat 64 (n / 2 ^ (64 * i)))

theorem constL_length (n : Nat) : (constL n).length = 4 := rfl

theorem constL_val (w : Nat → BitVec 64) {n : Nat} (h : n < 2 ^ 256) : linsVal w (constL n) = n := by
  rw [Sym.linsVal_eq_natLE]
  simp only [constL, List.range, List.range.loop, List.map_cons, List.map_nil, eval_const, Sym.natLE, BitVec.toNat_ofNat]
  omega

/-- Slots held to constant words, before and after. -/
def fixW (ins : List WWord) (T : StorS) : List Nat → List (U256 × U256) → SlabM Unit
  | s :: ss, (k, v) :: es => do
    eqW (linsOf (in4 ins (T.slot s).o)) (constL k.toNat)
    eqW (linsOf (in4 ins ((T.slot s).o + 4))) (constL v.toNat)
    eqW (linsOf (in4 ins ((T.slot s).o + 8))) (constL v.toNat)
    fixW ins T ss es
  | _, _ => pure ()

/-- Holder `i` and those after it: an address whose slot of the mapping at `b` is touched slot `s`. -/
def partyW (L : List Entry) (ins : List WWord) (T : StorS) (b : Nat) : Nat → List Nat → SlabM Unit
  | _, [] => pure ()
  | i, s :: ss => do
    emitRow (SlabAndRow.eqLin ((wordAt L (3 + 3 * i)).shift (.srl 32)) .zero)
    let d ← mapUse L i b (linsOf [wordAt L (1 + 3 * i), wordAt L (2 + 3 * i), wordAt L (3 + 3 * i)] ++ [.zero])
    let m ← Sym.wordMsgW (linsOf (in4 ins (T.slot s).o))
    emitRows (linkRows m d.words)
    partyW L ins T b (i + 1) ss

/-- Slots whose word is zero before and after. -/
def clearW (ins : List WWord) (T : StorS) : List Nat → SlabM Unit
  | [] => pure ()
  | s :: ss => do
    eqW (linsOf (in4 ins ((T.slot s).o + 4))) (constL 0)
    eqW (linsOf (in4 ins ((T.slot s).o + 8))) (constL 0)
    clearW ins T ss

/-- An account keeps its nonce and balance, and has the code hash `c` before and after. -/
def codeW (ins : List WWord) (A : AcctS) (c : Raw) : SlabM Unit := do
  eqW (linsOf (A.n' ins)) (linsOf (A.n ins))
  eqW (linsOf (A.b' ins)) (linsOf (A.b ins))
  emitRows (linkRows (A.c' ins) (A.c ins))
  emitRows (eqConstRows (A.c ins) (packW c))

def otherW (L : List Entry) (ins : List WWord) (o : Other) (A : AcctS) : SlabM Unit := do
  eqW (linsOf (A.a ins)) (constL o.addr.toU256.toNat)
  codeW ins A (kec o.code.data.toList)
  fixW ins (storOf A) ((storOf A).touched.take o.fixed.length) o.fixed
  match o.clear with
  | none => pure ()
  | some b => do
    partyW L ins (storOf A) b 0 ((storOf A).touched.drop o.fixed.length)
    clearW ins (storOf A) ((storOf A).touched.drop o.fixed.length)

def othersW (L : List Entry) (ins : List WWord) (B : BlockS) : Nat → List Other → SlabM Unit
  | _, [] => pure ()
  | j, o :: os => do
    otherW L ins o (B.acct (j + 1))
    othersW L ins B (j + 1) os

/-- Where a freeze is a balance's top bit: the balance is below `2 ^ 255`. -/
def belowW (z : Bool) (x : List SlabLin) : SlabM Unit :=
  if z then do let _ ← subExactW (constL (2 ^ 255 - 1)) x else pure ()

def belowsW (z : Bool) : List (List SlabLin) → SlabM Unit
  | [] => pure ()
  | x :: xs => do belowW z x; belowsW z xs

/-- `Weth9BlockCircuit.stepsW`, each balance that grew held to its bound. -/
def stepsW (z : Bool) (L : List Entry) : Nat → List (Nat × Nat) → Array (List SlabLin) → SlabM (Array (List SlabLin))
  | _, [], cur => pure cur
  | o, (a, b) :: ss, cur => do
    emitRow (SlabAndRow.eqLin (wordAt L o).lin (.const (BitVec.ofNat 64 (a + b * 2 ^ 32))))
    let amt := linsOf [wordAt L (o + 1), wordAt L (o + 2), wordAt L (o + 3), wordAt L (o + 4)]
    let x ← subExactW (cur.getD a zeros4) amt
    if a = b then stepsW z L (o + 5) ss cur
    else do
      let y ← addW (cur.getD b zeros4) amt
      belowW z y
      stepsW z L (o + 5) ss ((cur.setIfInBounds a x).setIfInBounds b y)

/-- The balances before, by holder. -/
def startOf (R : Rule) (P : Plan) (ins : List WWord) : List (List SlabLin) :=
  (P.held R).map fun s => linsOf (in4 ins ((P.T.slot s).o + 4))

def batchBody (R : Rule) (P : Plan) (L : List Entry) (q : WVec 9) : SlabM Unit := do
  let ins := insOf P.B.nIns
  eqW (linsOf (q.words.take 4)) (linsOf (P.A.a ins))
  codeW ins P.A (kec R.code.data.toList)
  emitRow (SlabAndRow.eqLin (wordAt L 0).lin (.const (BitVec.ofNat 64 (P.m R + P.n * 2 ^ 32))))
  tailW L (batchLen (P.m R) P.n) (chunkLen * chunksOf (P.m R) P.n)
  partyW L ins P.T R.base 0 (P.held R)
  fixW ins P.T (P.own R) R.fixed
  othersW L ins P.B 0 R.others
  belowsW R.frozen (startOf R P ins)
  let fin ← stepsW R.frozen L (1 + 3 * P.m R) P.steps (startOf R P ins).toArray
  finalW ins P.T fin 0 (P.held R)
  digestW L (chunksOf (P.m R) P.n) ((q.words.drop 4).take 4)
  emitRow (SlabAndRow.eqLin (q.words.getD 8 ⟨0⟩).lin (.const (BitVec.ofNat 64 P.n)))

def batchM (R : Rule) (P : Plan) (L : List Entry) : SlabM (WVec 17) := do
  let pub ← stateM P.B L
  let q ← allocPubVec 9
  batchBody R P L q
  pure (pub.append q)

/-- The circuit over the lanes `L`. -/
def batchOf (R : Rule) (P : Plan) (L : List Entry) : Dsig.Compiler.SlabCall.Circuit :=
  { base := { SlabM.build (batchM R P L) with blocks := L.map Entry.block }
    calls := [⟨Dsig.Compiler.SlabCall.keccakFCo, L.flatMap Entry.fams⟩] }

def batchCircuit (R : Rule) (P : Plan) : Dsig.Compiler.SlabCall.Circuit := batchOf R P P.B.lanes

/-! ## No public words after the seventeen -/

theorem fixW_noPub (ins : List WWord) (T : StorS) : ∀ (ss : List Nat) (es : List (U256 × U256)), Sym.NoPub (fixW ins T ss es)
  | [], _ => Sym.NoPub.pure _
  | _ :: _, [] => Sym.NoPub.pure _
  | _ :: ss, (_, _) :: es => Sym.NoPub.bind (eqW_noPub _ _) fun _ => Sym.NoPub.bind (eqW_noPub _ _) fun _ =>
      Sym.NoPub.bind (eqW_noPub _ _) fun _ => fixW_noPub ins T ss es

theorem partyW_noPub (L : List Entry) (ins : List WWord) (T : StorS) (b : Nat) : ∀ (i : Nat) (ss : List Nat),
    Sym.NoPub (partyW L ins T b i ss)
  | _, [] => Sym.NoPub.pure _
  | _, _ :: ss => Sym.NoPub.bind (emitRow_noPub _) fun _ => Sym.NoPub.bind (mapUse_noPub _ _ _ _) fun _ =>
      Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => Sym.NoPub.bind (emitRows_noPub _) fun _ =>
      partyW_noPub L ins T b _ ss

theorem clearW_noPub (ins : List WWord) (T : StorS) : ∀ ss : List Nat, Sym.NoPub (clearW ins T ss)
  | [] => Sym.NoPub.pure _
  | _ :: ss => Sym.NoPub.bind (eqW_noPub _ _) fun _ => Sym.NoPub.bind (eqW_noPub _ _) fun _ => clearW_noPub ins T ss

theorem codeW_noPub (ins : List WWord) (A : AcctS) (c : Raw) : Sym.NoPub (codeW ins A c) :=
  Sym.NoPub.bind (eqW_noPub _ _) fun _ => Sym.NoPub.bind (eqW_noPub _ _) fun _ => Sym.NoPub.bind (emitRows_noPub _) fun _ =>
    emitRows_noPub _

theorem otherW_noPub (L : List Entry) (ins : List WWord) (o : Other) (A : AcctS) : Sym.NoPub (otherW L ins o A) := by
  unfold otherW
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => Sym.NoPub.bind (codeW_noPub _ _ _) fun _ =>
    Sym.NoPub.bind (fixW_noPub _ _ _ _) fun _ => ?_
  split
  · exact Sym.NoPub.pure _
  · exact Sym.NoPub.bind (partyW_noPub _ _ _ _ _ _) fun _ => clearW_noPub _ _ _

theorem othersW_noPub (L : List Entry) (ins : List WWord) (B : BlockS) : ∀ (j : Nat) (os : List Other),
    Sym.NoPub (othersW L ins B j os)
  | _, [] => Sym.NoPub.pure _
  | _, _ :: os => Sym.NoPub.bind (otherW_noPub _ _ _ _) fun _ => othersW_noPub L ins B _ os

theorem belowW_noPub (z : Bool) (x : List SlabLin) : Sym.NoPub (belowW z x) := by
  unfold belowW; split
  · exact Sym.NoPub.bind (subExactW_noPub _ _) fun _ => Sym.NoPub.pure _
  · exact Sym.NoPub.pure _

theorem belowsW_noPub (z : Bool) : ∀ xs : List (List SlabLin), Sym.NoPub (belowsW z xs)
  | [] => Sym.NoPub.pure _
  | _ :: xs => Sym.NoPub.bind (belowW_noPub _ _) fun _ => belowsW_noPub z xs

theorem stepsW_noPub (z : Bool) (L : List Entry) : ∀ (o : Nat) (ss : List (Nat × Nat)) (cur : Array (List SlabLin)),
    Sym.NoPub (stepsW z L o ss cur)
  | _, [], _ => Sym.NoPub.pure _
  | _, (a, b) :: ss, _ => by
    unfold stepsW
    refine Sym.NoPub.bind (emitRow_noPub _) fun _ => Sym.NoPub.bind (subExactW_noPub _ _) fun _ => ?_
    split
    · exact stepsW_noPub z L _ ss _
    · exact Sym.NoPub.bind (Sym.NoPub.of (addW_pubIoRev _ _)) fun _ => Sym.NoPub.bind (belowW_noPub _ _) fun _ =>
        stepsW_noPub z L _ ss _

theorem batchBody_noPub (R : Rule) (P : Plan) (L : List Entry) (q : WVec 9) : Sym.NoPub (batchBody R P L q) := by
  unfold batchBody
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => Sym.NoPub.bind (codeW_noPub _ _ _) fun _ =>
    Sym.NoPub.bind (emitRow_noPub _) fun _ => Sym.NoPub.bind (emitRows_noPub _) fun _ =>
    Sym.NoPub.bind (partyW_noPub _ _ _ _ _ _) fun _ => Sym.NoPub.bind (fixW_noPub _ _ _ _) fun _ =>
    Sym.NoPub.bind (othersW_noPub _ _ _ _ _) fun _ => Sym.NoPub.bind (belowsW_noPub _ _) fun _ =>
    Sym.NoPub.bind (stepsW_noPub _ _ _ _ _) fun _ =>
    Sym.NoPub.bind (finalW_noPub _ _ _ _ _) fun _ => Sym.NoPub.bind (digestW_noPub _ _ _) fun _ =>
    emitRow_noPub _

/-! ## What the rows say -/

theorem slotOf_val (w : Nat → BitVec 64) (ws : List WWord) (h : ws.length = 4) : (slotOf w ws).toNat = valOf w ws :=
  (holds_u256Of w (linsOf ws) (by simp [linsOf, h])).2.symm

theorem word_lt (x : U256) : x.toNat < 2 ^ 256 := U256.toNat_lt x

theorem fixW_sound (w : Nat → BitVec 64) (ins : List WWord) (T : StorS) : ∀ (ss : List Nat) (es : List (U256 × U256)),
    SlabSound w (fixW ins T ss es) (fun _ => ∀ (q s : Nat) (e : U256 × U256), ss[q]? = some s → es[q]? = some e →
      slotOf w (in4 ins (T.slot s).o) = e.1 ∧ valOf w (in4 ins ((T.slot s).o + 4)) = e.2.toNat ∧
        valOf w (in4 ins ((T.slot s).o + 8)) = e.2.toNat)
  | [], _ => SlabSound.pure w _ fun _ _ _ h => by simp at h
  | _ :: _, [] => SlabSound.pure w _ fun _ _ _ _ h => by simp at h
  | s :: ss, (k, v) :: es => by
    have hl : ∀ o, (linsOf (in4 ins o)).length = 4 := fun o => by simp [linsOf, in4_length]
    unfold fixW
    apply (eqW_sound w _ _ (by rw [hl, constL_length])).step; intro _ h1
    apply (eqW_sound w _ _ (by rw [hl, constL_length])).step; intro _ h2
    apply (eqW_sound w _ _ (by rw [hl, constL_length])).step; intro _ h3
    rw [constL_val w (word_lt _)] at h1 h2 h3
    refine (fixW_sound w ins T ss es).weaken fun _ ih q s' e hq he => ?_
    cases q with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hq he
      subst hq he
      exact ⟨U256.toNat_inj _ _ ((slotOf_val w _ (in4_length _ _)).trans h1), h2, h3⟩
    | succ q => exact ih q s' e (by simpa using hq) (by simpa using he)

theorem partyW_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (ins : List WWord) (T : StorS) (b : Nat) :
    ∀ (i : Nat) (ss : List Nat), SlabSound w (partyW L ins T b i ss) (fun _ => ∀ k s, ss[k]? = some s →
      (postedOf w L (3 + 3 * (i + k))).toNat < 2 ^ 32 ∧
        slotOf w (in4 ins (T.slot s).o) = mapSlot (Nat.toU256 b) (holder (postedOf w L) (i + k)).toU256)
  | _, [] => SlabSound.pure w _ fun _ _ h => by simp at h
  | i, s :: ss => by
    unfold partyW
    apply (emitRow_sound w _).step; intro _ htop
    apply (mapUse_sound w L hL i b _ (by simp [linsOf])).step; intro d hd
    apply (wordMsg_bytes w _ (by simp [linsOf, in4_length])).step; intro m ⟨hml, hm⟩
    apply (emitRows_sound w _).step; intro _ hlink
    refine (partyW_sound w L hL ins T b (i + 1) ss).weaken fun _ ih k s' hk => ?_
    cases k with
    | succ k =>
      have := ih k s' (by simpa using hk)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      have h32 : (postedOf w L (3 + 3 * i)).toNat < 2 ^ 32 := by
        rw [eqLin_sat_iff, eval_zero] at htop
        have h1 : ((wordAt L (3 + 3 * i)).shift (.srl 32)).eval w = postedOf w L (3 + 3 * i) >>> 32 := by
          unfold WWord.shift; rw [eval_shift, eval_srl _ _ (by decide)]; rfl
        rw [h1] at htop
        have h2 := congrArg BitVec.toNat htop
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h2
        have h3 : (postedOf w L (3 + 3 * i)).toNat / 2 ^ 32 = 0 := h2
        have := Nat.div_add_mod (postedOf w L (3 + 3 * i)).toNat (2 ^ 32)
        have := Nat.mod_lt (postedOf w L (3 + 3 * i)).toNat (show 0 < 2 ^ 32 by decide)
        omega
      refine ⟨h32, ?_⟩
      have hx : (linsOf [wordAt L (1 + 3 * i), wordAt L (2 + 3 * i), wordAt L (3 + 3 * i)] ++ [SlabLin.zero]).map
          (·.eval w) = [postedOf w L (1 + 3 * i), postedOf w L (2 + 3 * i), postedOf w L (3 + 3 * i), 0#64] := by
        simp [linsOf, WWord.eval_lin, eval_zero, postedOf, WWord.val]
      rw [hx] at hd
      have hv := eqRows_vals w m d.words (by rw [hml, d.len_eq]) hlink
      have h1 : wordBytes w (m.map (·.idx)) = wordBytes w d.indices := by
        rw [wordBytes_idx, hv, wordBytes_vals]; rfl
      rw [hm, hd] at h1
      show slotOf w _ = mapSlot (Nat.toU256 b) (holder (postedOf w L) i).toU256
      rw [holder_toU256 h32]
      exact toBytes_inj h1

theorem clearW_sound (w : Nat → BitVec 64) (ins : List WWord) (T : StorS) : ∀ ss : List Nat,
    SlabSound w (clearW ins T ss) (fun _ => ∀ s ∈ ss, valOf w (in4 ins ((T.slot s).o + 4)) = 0 ∧
      valOf w (in4 ins ((T.slot s).o + 8)) = 0)
  | [] => SlabSound.pure w _ fun _ h => by simp at h
  | s :: ss => by
    have hl : ∀ o, (linsOf (in4 ins o)).length = 4 := fun o => by simp [linsOf, in4_length]
    unfold clearW
    apply (eqW_sound w _ _ (by rw [hl, constL_length])).step; intro _ h1
    apply (eqW_sound w _ _ (by rw [hl, constL_length])).step; intro _ h2
    rw [constL_val w (by decide)] at h1 h2
    refine (clearW_sound w ins T ss).weaken fun _ ih s' hs => ?_
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨h1, h2⟩
    · exact ih s' hs

/-- What `codeW` says: the account's words after are those before, its code hash is `c`. -/
def KeepsCode (w : Nat → BitVec 64) (ins : List WWord) (A : AcctS) (c : Raw) : Prop :=
  A.nA w ins = A.nB w ins ∧ A.bA w ins = A.bB w ins ∧ A.cA w ins = A.cB w ins ∧ A.cB w ins = c

theorem codeW_sound (w : Nat → BitVec 64) (ins : List WWord) (A : AcctS) (x : Raw) :
    SlabSound w (codeW ins A (kec x)) (fun _ => KeepsCode w ins A (kec x)) := by
  unfold codeW
  apply (eqW_sound w _ _ (by simp [AcctS.n', AcctS.n, linsOf, in4_length])).step; intro _ hnn
  apply (eqW_sound w _ _ (by simp [AcctS.b', AcctS.b, linsOf, in4_length])).step; intro _ hbb
  apply (emitRows_sound w _).step; intro _ hcc
  refine (emitRows_sound w _).weaken fun _ hch => ⟨hnn, hbb, ?_, ?_⟩
  · have := eqRows_vals w (A.c' ins) (A.c ins) (by rw [AcctS.c', AcctS.c, in4_length, in4_length]) hcc
    unfold AcctS.cA AcctS.cB bytesOf
    rw [wordBytes_idx, wordBytes_idx, this]
  · obtain ⟨hb, hl⟩ := packW_bytes (kec x)
    rw [kec_length] at hb hl
    have := eqConstRows_vals w (A.c ins) _ (by rw [AcctS.c, in4_length, hl]) hch
    unfold AcctS.cB bytesOf
    rw [wordBytes_idx, this, hb]
    simp

/-- Read the pinned code and unchanged account fields at the end of the code rows. -/
theorem keepsCode_of_rows (w : Nat → BitVec 64) (ins : List WWord) (A : AcctS) (x : Raw)
    (s : SlabSt) (hs : ((codeW ins A (kec x)).run s).2.RowsSat w) :
    KeepsCode w ins A (kec x) :=
  (codeW_sound w ins A x).hold s hs

/-- What the rows of an other account say. -/
def OtherSays (w : Nat → BitVec 64) (L : List Entry) (ins : List WWord) (o : Other) (A : AcctS) : Prop :=
  addrOf w (A.a ins) = o.addr ∧ KeepsCode w ins A (kec o.code.data.toList) ∧
  (∀ (q s : Nat) (e : U256 × U256), ((storOf A).touched.take o.fixed.length)[q]? = some s → o.fixed[q]? = some e →
    slotOf w (in4 ins ((storOf A).slot s).o) = e.1 ∧ valOf w (in4 ins (((storOf A).slot s).o + 4)) = e.2.toNat ∧
      valOf w (in4 ins (((storOf A).slot s).o + 8)) = e.2.toNat) ∧
  ∀ b, o.clear = some b → ∀ k s : Nat, ((storOf A).touched.drop o.fixed.length)[k]? = some s →
    slotOf w (in4 ins ((storOf A).slot s).o) = mapSlot (Nat.toU256 b) (holder (postedOf w L) k).toU256 ∧
      valOf w (in4 ins (((storOf A).slot s).o + 4)) = 0 ∧ valOf w (in4 ins (((storOf A).slot s).o + 8)) = 0

theorem otherW_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (ins : List WWord) (o : Other) (A : AcctS) :
    SlabSound w (otherW L ins o A) (fun _ => OtherSays w L ins o A) := by
  unfold otherW
  apply (eqW_sound w _ _ (by simp [AcctS.a, linsOf, in4_length, constL_length])).step; intro _ ha
  rw [constL_val w (word_lt _)] at ha
  have ha' : addrOf w (A.a ins) = o.addr := by
    unfold addrOf valOf; rw [ha, StateHolds.addr_toU256_toNat]; exact toAddress_toNat _
  apply (codeW_sound w ins A _).step; intro _ hc
  apply (fixW_sound w ins (storOf A) _ _).step; intro _ hf
  split
  · next h0 => exact SlabSound.pure w _ ⟨ha', hc, hf, fun b hb => by rw [h0] at hb; cases hb⟩
  · next b hb0 =>
    apply (partyW_sound w L hL ins (storOf A) b 0 _).step; intro _ hp
    refine (clearW_sound w ins (storOf A) _).weaken fun _ hz => ⟨ha', hc, hf, fun b' hb k s hk => ?_⟩
    rw [hb0] at hb; cases hb
    have h1 := (hp k s hk).2
    rw [Nat.zero_add] at h1
    exact ⟨h1, hz s (List.mem_of_getElem? hk)⟩

theorem othersW_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (ins : List WWord) (B : BlockS) :
    ∀ (j : Nat) (os : List Other), SlabSound w (othersW L ins B j os) (fun _ => ∀ i o, os[i]? = some o →
      OtherSays w L ins o (B.acct (j + i + 1)))
  | _, [] => SlabSound.pure w _ fun _ _ h => by simp at h
  | j, o :: os => by
    unfold othersW
    apply (otherW_sound w L hL ins o _).step; intro _ h0
    refine (othersW_sound w L hL ins B (j + 1) os).weaken fun _ ih i o' hi => ?_
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact h0
    | succ i =>
      have := ih i o' (by simpa using hi)
      rwa [show j + 1 + i + 1 = j + (i + 1) + 1 by omega] at this

/-- Index the rule's other accounts at their actual positions in the block. -/
theorem otherSays_of_rows (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L)
    (ins : List WWord) (B : BlockS) (os : List Other)
    (s : SlabSt) (hs : ((othersW L ins B 0 os).run s).2.RowsSat w)
    (i : Nat) (o : Other) (hi : os[i]? = some o) :
    OtherSays w L ins o (B.acct (i + 1)) := by
  have h := (othersW_sound w L hL ins B 0 os).hold s hs i o hi
  rwa [Nat.zero_add] at h

#assert_std_axioms keepsCode_of_rows otherSays_of_rows

theorem belowW_sound (w : Nat → BitVec 64) (z : Bool) (x : List SlabLin) (hx : x.length = 4) :
    SlabSound w (belowW z x) (fun _ => z = true → linsVal w x < 2 ^ 255) := by
  unfold belowW
  split
  · apply (subExactW_sound w _ _ (by rw [constL_length, hx])).step; intro _ ⟨_, h, _⟩
    refine SlabSound.pure w _ fun _ => ?_
    rw [constL_val w (by decide)] at h; omega
  · next h => exact SlabSound.pure w _ fun h' => absurd h' h

theorem belowsW_sound (w : Nat → BitVec 64) (z : Bool) : ∀ xs : List (List SlabLin), (∀ x ∈ xs, x.length = 4) →
    SlabSound w (belowsW z xs) (fun _ => z = true → ∀ x ∈ xs, linsVal w x < 2 ^ 255)
  | [], _ => SlabSound.pure w _ fun _ _ h => by simp at h
  | x :: xs, hl => by
    unfold belowsW
    apply (belowW_sound w z x (hl x List.mem_cons_self)).step; intro _ h0
    refine (belowsW_sound w z xs fun y hy => hl y (List.mem_cons_of_mem _ hy)).weaken fun _ ih hz y hy => ?_
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h0 hz
    · exact ih hz y hy

/-- `Weth9BlockCircuit.Moves`, with the bound of a balance that grew. -/
def Moves (z : Bool) (f : Nat → BitVec 64) (m : Nat) : Nat → List (Nat × Nat) → (Nat → Nat) → (Nat → Nat) → Prop
  | _, [], cur, fin => ∀ j < m, fin j = cur j
  | o, (a, b) :: ss, cur, fin => f o = BitVec.ofNat 64 (a + b * 2 ^ 32) ∧
      (u256Of [f (o + 1), f (o + 2), f (o + 3), f (o + 4)]).toNat ≤ cur a ∧
      (z = true → a ≠ b → (cur b + (u256Of [f (o + 1), f (o + 2), f (o + 3), f (o + 4)]).toNat) % 2 ^ 256 < 2 ^ 255) ∧
      Moves z f m (o + 5) ss (moveAt a b (u256Of [f (o + 1), f (o + 2), f (o + 3), f (o + 4)]).toNat cur) fin

theorem Moves.weth {z : Bool} {f : Nat → BitVec 64} {m : Nat} : ∀ {ss : List (Nat × Nat)} {o : Nat} {cur fin : Nat → Nat},
    Moves z f m o ss cur fin → Weth9BlockCircuit.Moves f m o ss cur fin
  | [], _, _, _, h => h
  | (_, _) :: _, _, _, _, ⟨h1, h2, _, h4⟩ => ⟨h1, h2, h4.weth⟩

theorem stepsW_sound (w : Nat → BitVec 64) (z : Bool) (L : List Entry) (m : Nat) :
    ∀ (ss : List (Nat × Nat)) (o : Nat) (cur : Array (List SlabLin)) (cv : Nat → Nat),
      (∀ t ∈ ss, t.1 < m ∧ t.2 < m) → cur.size = m →
      (∀ j < m, (cur.getD j zeros4).length = 4 ∧ linsVal w (cur.getD j zeros4) = cv j) →
      SlabSound w (stepsW z L o ss cur) (fun r => ∀ fin : Nat → Nat,
        (∀ j < m, linsVal w (r.getD j zeros4) = fin j) → Moves z (postedOf w L) m o ss cv fin) ∧
      SlabSound w (stepsW z L o ss cur) (fun r => ∀ j < m, (r.getD j zeros4).length = 4)
  | [], o, cur, cv, _, _, hinv =>
    ⟨SlabSound.pure w cur fun fin h j hj => (h j hj).symm.trans (hinv j hj).2,
      SlabSound.pure w cur fun j hj => (hinv j hj).1⟩
  | (a, b) :: ss, o, cur, cv, hidx, hsz, hinv => by
    obtain ⟨ha, hb⟩ := hidx (a, b) List.mem_cons_self
    have hrest : ∀ t ∈ ss, t.1 < m ∧ t.2 < m := fun t ht => hidx t (List.mem_cons_of_mem _ ht)
    let x := (u256Of [postedOf w L (o + 1), postedOf w L (o + 2), postedOf w L (o + 3), postedOf w L (o + 4)]).toNat
    have key : ∀ {Q : Array (List SlabLin) → Prop},
        (∀ (cur' : Array (List SlabLin)) (_ : postedOf w L o = BitVec.ofNat 64 (a + b * 2 ^ 32)) (_ : x ≤ cv a)
          (_ : z = true → a ≠ b → (cv b + x) % 2 ^ 256 < 2 ^ 255),
          cur'.size = m → (∀ j < m, (cur'.getD j zeros4).length = 4 ∧
            linsVal w (cur'.getD j zeros4) = moveAt a b x cv j) → SlabSound w (stepsW z L (o + 5) ss cur') Q) →
        SlabSound w (stepsW z L o ((a, b) :: ss) cur) Q := by
      intro Q hk
      unfold stepsW
      apply (emitRow_sound w _).step; intro _ hix
      apply (subExactW_sound w (cur.getD a zeros4) _ (by rw [(hinv a ha).1]; rfl)).step
      intro xs ⟨hxl, hle, hxv⟩
      rw [amt_val, (hinv a ha).2] at hle hxv
      have hix' : postedOf w L o = BitVec.ofNat 64 (a + b * 2 ^ 32) := by
        rw [eqLin_sat_iff, WWord.eval_lin, eval_const] at hix; exact hix
      split
      · next hab =>
        exact hk cur hix' hle (fun _ h => absurd hab h) hsz fun j hj => by
          simp only [moveAt, hab, ite_true]; exact hinv j hj
      · next hab =>
        apply (addW_sound w (cur.getD b zeros4) _ (by rw [(hinv b hb).1]; rfl)).step
        intro ys ⟨hyl, hyv⟩
        rw [amt_val, (hinv b hb).2, (hinv b hb).1] at hyv
        apply (belowW_sound w z ys (hyl.trans (hinv b hb).1)).step; intro _ hy
        refine hk _ hix' hle (fun hz _ => ?_) (by simp [hsz]) fun j hj => ?_
        · have := hy hz; rw [hyv] at this; exact this
        rw [set2_getD cur a b j xs ys (hsz ▸ ha) (hsz ▸ hb)]
        simp only [moveAt, hab, ite_false]
        by_cases h1 : j = b
        · simp only [h1, ite_true]; exact ⟨hyl.trans (hinv b hb).1, hyv⟩
        · by_cases h2 : j = a
          · simp only [h1, h2, ite_true, ite_false]
            have : ¬ a = b := hab
            simp only [this, ite_false]
            exact ⟨hxl.trans (hinv a ha).1, hxv⟩
          · simp only [h1, h2, ite_false]; exact hinv j hj
    constructor
    · exact key fun cur' hix hle hz hsz' hinv' =>
        ((stepsW_sound w z L m ss (o + 5) cur' _ hrest hsz' hinv').1).weaken fun _ h fin hf => ⟨hix, hle, hz, h fin hf⟩
    · exact key fun cur' _ _ _ hsz' hinv' => (stepsW_sound w z L m ss (o + 5) cur' _ hrest hsz' hinv').2

/-- Read the transfer rows at the returned array. The same array supplies
both the numeric balances for execution and the limb widths for finalW. -/
theorem moves_of_rows (w : Nat → BitVec 64) (z : Bool) (L : List Entry) (m : Nat)
    (ss : List (Nat × Nat)) (o : Nat) (cur : Array (List SlabLin)) (cv : Nat → Nat)
    (idx : ∀ t ∈ ss, t.1 < m ∧ t.2 < m) (size : cur.size = m)
    (start : ∀ j < m, (cur.getD j zeros4).length = 4 ∧ linsVal w (cur.getD j zeros4) = cv j)
    (fin : Array (List SlabLin)) (s : SlabSt)
    (returned : ((stepsW z L o ss cur).run s).1 = fin)
    (rows : ((stepsW z L o ss cur).run s).2.RowsSat w) :
    Moves z (postedOf w L) m o ss cv (fun j => linsVal w (fin.getD j zeros4)) ∧
      ∀ j < m, (fin.getD j zeros4).length = 4 := by
  subst fin
  obtain ⟨hm, hl⟩ := stepsW_sound w z L m ss o cur cv idx size start
  exact ⟨hm.hold s rows _ (fun _ _ => rfl), hl.hold s rows⟩

#assert_std_axioms moves_of_rows

#assert_std_axioms fixW_sound partyW_sound othersW_sound belowsW_sound stepsW_sound

/-! ## From balances to the batch -/

/-- Balances that move as the rows say are the token's storage moving as the rule's transfers do; and
where the accounts are as the rule needs them, each transfer that it takes runs. -/
theorem runs_of_moves {R : Rule} (law : R.Law) (f : Nat → BitVec 64) (m : Nat) (tok : Address) (hm : m < 2 ^ 32)
    (hinj : ∀ i j, i < m → j < m → R.slot (holder f i) = R.slot (holder f j) → i = j)
    (hne : ∀ o ∈ R.others, o.addr ≠ tok) (fin : Nat → Nat) :
    ∀ (ss : List (Nat × Nat)) (i : Nat) (cv : Nat → Nat) (st : State),
      (∀ t ∈ ss, t.1 < m ∧ t.2 < m) → R.Ready st tok ((List.range m).map (holder f)) →
      (∀ j < m, (bal st tok (R.slot (holder f j))).toNat = cv j) →
      Moves R.frozen f m (1 + 3 * m + 5 * i) ss cv fin →
      let ts := (List.range' i ss.length).map (xfer f m)
      ((∀ t ∈ ts, R.takes t = true) → Batch R tok st ts (R.afters tok ts st)) ∧
        (∀ j < m, (bal (R.afters tok ts st) tok (R.slot (holder f j))).toNat = fin j) ∧
        ∀ x, (∀ j < m, R.slot (holder f j) ≠ x) → bal (R.afters tok ts st) tok x = bal st tok x
  | [], i, cv, st, _, _, hcv, hmv => ⟨fun _ => .nil _, fun j hj => (hcv j hj).trans (hmv j hj).symm, fun _ _ => rfl⟩
  | (a, b) :: ss, i, cv, st, hidx, hrd, hcv, hmv => by
    obtain ⟨hix, hle, hz, hmv⟩ := hmv
    obtain ⟨ha, hb⟩ := hidx (a, b) List.mem_cons_self
    simp only at ha hb
    have h64 : (f (1 + 3 * m + 5 * i)).toNat = a + b * 2 ^ 32 := by
      rw [hix, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have : b * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsrc : (xfer f m i).src = holder f a := by
      show holder f ((f (1 + 3 * m + 5 * i)).toNat % 2 ^ 32) = _
      rw [h64, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdst : (xfer f m i).dst = holder f b := by
      show holder f ((f (1 + 3 * m + 5 * i)).toNat / 2 ^ 32) = _
      rw [h64, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hsm : (xfer f m i).src ∈ (List.range m).map (holder f) := by
      rw [hsrc]; exact List.mem_map_of_mem (List.mem_range.2 ha)
    have hdm : (xfer f m i).dst ∈ (List.range m).map (holder f) := by
      rw [hdst]; exact List.mem_map_of_mem (List.mem_range.2 hb)
    have hle' : (xfer f m i).amt.toNat ≤ (bal st tok (R.slot (xfer f m i).src)).toNat := by
      rw [hsrc, hcv a ha]; exact hle
    have hcv' : ∀ j < m, (bal (R.after tok st (xfer f m i)) tok (R.slot (holder f j))).toNat =
        moveAt a b (xfer f m i).amt.toNat cv j := by
      intro j hj
      have hja : (R.slot (holder f j) = R.slot (holder f a)) = (j = a) :=
        propext ⟨hinj j a hj ha, fun e => by rw [e]⟩
      have hjb : (R.slot (holder f j) = R.slot (holder f b)) = (j = b) :=
        propext ⟨hinj j b hj hb, fun e => by rw [e]⟩
      have hba : (R.slot (holder f b) = R.slot (holder f a)) = (b = a) :=
        propext ⟨hinj b a hb ha, fun e => by rw [e]⟩
      rw [after_self, hsrc, hdst]
      rw [hsrc] at hle'
      unfold moveAt
      simp only [hja, hjb, hba]
      by_cases hab : a = b
      · subst hab
        by_cases h1 : j = a
        · subst h1; simp only [ite_true]
          rw [U256.toNat_add, U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr hle')]
          have hlt := U256.toNat_lt (bal st tok (R.slot (holder f j)))
          show (_ + (_ - _)) % 2 ^ 256 = _
          rw [Nat.add_sub_cancel' hle', Nat.mod_eq_of_lt hlt]; exact hcv j hj
        · simp only [h1, ite_true, ite_false]; exact hcv j hj
      · have hba' : ¬ b = a := fun e => hab e.symm
        simp only [hab, hba', ite_false]
        by_cases h1 : j = b
        · simp only [h1, ite_true]
          rw [U256.toNat_add, hcv b hb, Nat.add_comm]; rfl
        · by_cases h2 : j = a
          · simp only [h1, h2, ite_true, ite_false, hab]
            rw [U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr hle'), hcv a ha]
          · simp only [h1, h2, ite_false]; exact hcv j hj
    have hbound : R.frozen = true → ∀ p ∈ (List.range m).map (holder f),
        (bal (R.after tok st (xfer f m i)) tok (R.slot p)).toNat < 2 ^ 255 := by
      intro h p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      have hj' := List.mem_range.1 hj
      have hold : ∀ k < m, cv k < 2 ^ 255 := fun k hk => by
        rw [← hcv k hk]; exact hrd.frozen h _ (List.mem_map_of_mem (List.mem_range.2 hk))
      rw [hcv' j hj']
      unfold moveAt
      split
      · exact hold j hj'
      · next hab =>
        split
        · exact hz h hab
        · split
          · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hold a ha)
          · exact hold j hj'
    have hrd' := hrd.next hne hsm hdm hbound
    obtain ⟨h1, h2, h3⟩ := runs_of_moves law f m tok hm hinj hne fin ss (i + 1) _ (R.after tok st (xfer f m i))
      (fun t ht => hidx t (List.mem_cons_of_mem _ ht)) hrd' hcv'
      (by rw [show 1 + 3 * m + 5 * (i + 1) = 1 + 3 * m + 5 * i + 5 by omega]; exact hmv)
    have hts : (List.range' i ((a, b) :: ss).length).map (xfer f m) =
        xfer f m i :: (List.range' (i + 1) ss.length).map (xfer f m) := by
      simp [List.range'_succ]
    simp only [hts]
    refine ⟨fun hall => .cons hle' ?_ (h1 fun t ht => hall t (List.mem_cons_of_mem _ ht)), h2, fun x hx => ?_⟩
    · exact law tok st _ (hrd.sub fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hsm
        · rw [List.mem_singleton.1 hq]; exact hdm) (hall _ List.mem_cons_self) hle' (fun h => hbound h _ hdm)
    · refine (h3 x hx).trans ?_
      rw [after_self, hsrc, hdst, ite_eq_right (Ne.symm (hx b hb)), ite_eq_right (Ne.symm (hx a ha))]

#assert_std_axioms runs_of_moves

end Dreggference.Evm.TokenBlockCircuit
