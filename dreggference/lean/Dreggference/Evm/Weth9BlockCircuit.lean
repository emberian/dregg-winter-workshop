-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tooth
import Dreggference.Evm.Weth9Batch
import Dreggference.Evm.BlockStateKey

/-!
# A batch of WETH9 transfers as one circuit between two state roots

`batchCircuit P` proves a batch of transfers, any number of them, between the state root before and
the state root after. Its public words are seventeen whatever the batch: the two state roots, the
token's address, the digest of the posted batch and the number of transfers.

## What is posted

The batch is a list of 64-bit words `f`: a header (the number of holders `m` in its low half, of
transfers `n` in its high half), three words per holder (its address, little-endian limbs), five per
transfer (the sender's index in the low half and the recipient's in the high half of one word, then
the amount's four little-endian limbs), and zeros up to a multiple of 84 words. `digestOf` is its
digest: Keccak-256 of the Keccak-256 digests of its chunks of 84 words (672 bytes, five
permutations), so a contract that is handed the words recomputes it chunk by chunk.

## Rows

* **State.** `BlockState.stateBody` on the shape `P.B`, whose one touched account is the token: every
  node of the token's opened storage trie and of the state trie is hashed once before the batch and
  once after, however many transfers touch it, by node templates in lanes. A slot absent before or
  after has the word zero, so a recipient new to the token (a leaf inserted) and a sender that sends
  all it holds (a leaf removed) are ordinary slots. The trie after is what the writes make of the
  trie before (`BlockStor.StorS.ok`), and the slots' trie keys are constants of the shape, found
  distinct by its check: no row compares two keys.
* **The token.** Its account's code hash is that of WETH9's deployed bytes, and its nonce, balance and
  code hash are the same after.
* **Holders.** Holder `i`'s address, read from the batch, is below `2 ^ 160`, and Keccak-256 of it and
  WETH9's `balanceOf` slot 3 (one lane of `NodeTmpl.Tmpl.mapkey`) is the slot word of touched slot
  `i`.
* **Transfers.** Each transfer's index word is the plan's, the sender's current balance less the amount
  does not borrow, and the recipient's current balance takes the sum modulo `2 ^ 256`. A holder's
  current balance is its word before the batch until a transfer writes it, then the words that
  transfer wrote: nothing links consecutive transfers, they name the same words. A transfer to
  oneself checks the balance and moves nothing. The balances left are the slots' words after.
  The deployed bytecode is in no row: `Weth9.transfer_ran` proves once, of the bytes, that a transfer
  whose sender holds the amount runs and moves exactly these balances.
* **The batch.** The posted words are the lanes of `.raw 84`; their digests, hashed by one more lane,
  are the public digest.

## Statements

`batch_sound`: a satisfying witness gives posted words `f` under the public digest whose header has
the public count, and openings that are the plan's trees with hole references and leaves, and for
every state held by a trie with the public root before: two of the byte strings the statement hashes
have one Keccak-256 digest (`batchSeen`: the openings' nodes, the trie's, the touched addresses and
slots, the states' addresses and codes, WETH9's bytes), or the token's account holds WETH9's
deployed bytecode, the posted transfers, in order, each run that bytecode to success on the storage
the ones before left (`Weth9.Batch`), and the state with the token's storage so moved (`runs`) is
held by a trie, every one of which has the public root after.
`batchKey_sound`: the same of the key a receiver computes from the bytes it is sent, for the plan it
computed.
-/

namespace Dreggference.Evm.Weth9BlockCircuit
open Jaune Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.Weth9 Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds
open Dreggference.Evm.BlockLeaf Dreggference.Evm.BlockTrie Dreggference.Evm.BlockStor
open Dreggference.Evm.BlockLog Dreggference.Evm.BlockState Dreggference.Evm.NodeTmpl Dreggference.Evm.TxWords
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabKeccak
open PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## The posted batch -/

/-- Words to a chunk: 672 bytes, five Keccak-f permutations with the padding. -/
def chunkLen : Nat := 84

/-- The digest of `q` chunks of the posted words `f`. -/
def digestOf (q : Nat) (f : Nat → BitVec 64) : Raw :=
  kec ((List.range q).flatMap fun i => kec ((List.range chunkLen).flatMap fun j => le8 (f (chunkLen * i + j))))

/-- The words of a batch of `n` transfers among `m` holders, and its chunks. -/
def batchLen (m n : Nat) : Nat := 1 + 3 * m + 5 * n
def chunksOf (m n : Nat) : Nat := (batchLen m n + 83) / chunkLen

def holderWord (f : Nat → BitVec 64) (i : Nat) : U256 := u256Of [f (1 + 3 * i), f (2 + 3 * i), f (3 + 3 * i), 0#64]
/-- Holder `i` of the posted words. -/
def holder (f : Nat → BitVec 64) (i : Nat) : Address := (holderWord f i).toNat.toAddress

/-- Transfer `i` of the posted words of a batch with `m` holders. -/
def xfer (f : Nat → BitVec 64) (m i : Nat) : Xfer :=
  let o := 1 + 3 * m + 5 * i
  { src := holder f ((f o).toNat % 2 ^ 32)
    dst := holder f ((f o).toNat / 2 ^ 32)
    amt := u256Of [f (o + 1), f (o + 2), f (o + 3), f (o + 4)] }

/-- The posted transfers, in order. -/
def xfers (f : Nat → BitVec 64) (m n : Nat) : List Xfer := (List.range' 0 n).map (xfer f m)

/-- Posted words are a batch of `n` transfers among `m` holders: the header says so, every holder is
an address, both indices of each transfer name holders, and chunk padding is zero. -/
structure Posted (f : Nat → BitVec 64) (m n : Nat) : Prop where
  header : f 0 = BitVec.ofNat 64 (m + n * 2 ^ 32)
  small : m < 2 ^ 32 ∧ n < 2 ^ 32
  holders : ∀ i < m, (f (3 + 3 * i)).toNat < 2 ^ 32
  tail : ∀ k, batchLen m n ≤ k → k < chunkLen * chunksOf m n → f k = 0#64
  named : ∀ i < n, (f (1 + 3 * m + 5 * i)).toNat % 2 ^ 32 < m ∧
    (f (1 + 3 * m + 5 * i)).toNat / 2 ^ 32 < m

/-- A header advertising no holders cannot accompany even one transfer. -/
#tooth tooth_no_holder_no_transfer :
    ∀ (f : Nat → BitVec 64) (n : Nat), ¬ Posted f 0 (n + 1) := by
  intro f n h
  exact Nat.not_lt_zero _ (h.named 0 (Nat.zero_lt_succ n)).1

#assert_std_axioms tooth_no_holder_no_transfer

/-! ## The state after -/

/-- The token's storage. -/
def tokenStore (st : State) (tok : Address) : U256 → U256 := fun x => (st.get tok).storage.get x

/-- The state with the token's storage after one transfer. -/
def run1 (tok : Address) (st : State) (t : Xfer) : State :=
  let s1 := (st.get tok).storage.set t.a (tokenStore st tok t.a - t.amt)
  st.set tok { st.get tok with storage := s1.set t.b (s1.get t.b + t.amt) }

/-- The state with the token's storage after the transfers `ts`, everything else as it was. -/
def runs (tok : Address) (ts : List Xfer) (st : State) : State := ts.foldl (run1 tok) st

theorem run1_store (tok : Address) (st : State) (t : Xfer) :
    tokenStore (run1 tok st t) tok = t.move (tokenStore st tok) := by
  funext x
  have h1 : ∀ y, ((st.get tok).storage.set t.a (tokenStore st tok t.a - t.amt)).get y =
      t.debit (tokenStore st tok) y := by
    intro y
    unfold Xfer.debit
    by_cases hy : y = t.a
    · subst hy; rw [Storage.get_set_self]; simp
    · rw [Storage.get_set_ne _ (Ne.symm hy)]; simp [hy, tokenStore]
  unfold tokenStore run1 Xfer.move
  rw [State.get_set_self]
  simp only
  by_cases hx : x = t.b
  · subst hx; rw [Storage.get_set_self, h1, ite_eq_left rfl]; rfl
  · rw [Storage.get_set_ne _ (Ne.symm hx), h1, ite_eq_right hx]; rfl

theorem run1_acct (tok : Address) (st : State) (t : Xfer) (a : Address) :
    acctW ((run1 tok st t).get a) = acctW (st.get a) := by
  unfold run1
  by_cases ha : a = tok
  · subst ha; rw [State.get_set_self]; rfl
  · rw [State.get_set_ne _ (Ne.symm ha)]

theorem run1_other (tok : Address) (st : State) (t : Xfer) {a : Address} (ha : a ≠ tok) :
    (run1 tok st t).get a = st.get a := by
  unfold run1; rw [State.get_set_ne _ (Ne.symm ha)]

theorem runs_acct (tok : Address) (a : Address) : ∀ (ts : List Xfer) (st : State),
    acctW ((runs tok ts st).get a) = acctW (st.get a)
  | [], _ => rfl
  | t :: ts, st => (runs_acct tok a ts (run1 tok st t)).trans (run1_acct tok st t a)

theorem runs_other (tok : Address) {a : Address} (ha : a ≠ tok) : ∀ (ts : List Xfer) (st : State),
    (runs tok ts st).get a = st.get a
  | [], _ => rfl
  | t :: ts, st => (runs_other tok ha ts (run1 tok st t)).trans (run1_other tok st t ha)

/-! ## The plan -/

/-- A batch's shape: the state access (`BlockState.BlockS`: the token's account, its opened path and
storage trie, the touched slots in holder order), and per transfer its sender's and its recipient's
index. -/
structure Plan where
  B : BlockS
  steps : List (Nat × Nat)

/-- The token's account and its storage. -/
def Plan.A (P : Plan) : AcctS := P.B.acct 0
def Plan.T (P : Plan) : StorS := P.A.sto.getD ⟨none, none, []⟩
/-- The touched slots, by holder. -/
def Plan.held (P : Plan) : List Nat := P.T.touched
def Plan.m (P : Plan) : Nat := P.held.length
def Plan.n (P : Plan) : Nat := P.steps.length

/-- What a batch's shape promises beside `BlockS.ok`. -/
def Plan.okRest (P : Plan) : Bool :=
  let m := P.m
  P.B.touched == [0] && P.A.sto.isSome && decide (m < 2 ^ 32) && decide (P.n < 2 ^ 32) &&
    P.steps.all fun t => decide (t.1 < m) && decide (t.2 < m)

def Plan.ok (P : Plan) : Bool := P.B.ok && P.okRest

/-! ## The circuit -/

/-- Posted word `k`: where its chunk's lane holds it. -/
def wordAt (L : List Entry) (k : Nat) : WWord :=
  match lane L (.raw chunkLen) (k / chunkLen) with
  | some (o, _) => ⟨o + k % chunkLen⟩
  | none => ⟨0⟩

/-- Rows tying the digests of the first `q` chunks to the words from `O` on. -/
def chunksW (L : List Entry) (O : Nat) : Nat → SlabM Unit
  | 0 => pure ()
  | i + 1 => do
    chunksW L O i
    match lane L (.raw chunkLen) i with
    | none => noLane
    | some (o, d) => emitRows (linkRows (laneWs O (4 * i) 4) (shV o d).words)

/-- The lane of `.raw (4 q)` that hashes the chunks' digests: after the chunks when a chunk is as
long. -/
def topLane (q : Nat) : Nat := if 4 * q = chunkLen then q else 0

/-- The digest of `q` chunks is the words `D`. -/
def digestW (L : List Entry) (q : Nat) (D : List WWord) : SlabM Unit :=
  match lane L (.raw (4 * q)) (topLane q) with
  | none => noLane
  | some (O, d) => do
    chunksW L O q
    emitRows (linkRows (shV O d).words D)

/-- Holder `i` and those after it: an address whose `balanceOf` slot is touched slot `s`. -/
def holdersW (L : List Entry) (ins : List WWord) (T : StorS) : Nat → List Nat → SlabM Unit
  | _, [] => pure ()
  | i, s :: ss => do
    emitRow (SlabAndRow.eqLin ((wordAt L (3 + 3 * i)).shift (.srl 32)) .zero)
    let d ← mapUse L i 3 (linsOf [wordAt L (1 + 3 * i), wordAt L (2 + 3 * i), wordAt L (3 + 3 * i)] ++ [.zero])
    let m ← Sym.wordMsgW (linsOf (in4 ins (T.slot s).o))
    emitRows (linkRows m d.words)
    holdersW L ins T (i + 1) ss

/-- The transfers from posted word `o` on, over the holders' current balances `cur`; returns the
balances after the last. -/
def stepsW (L : List Entry) : Nat → List (Nat × Nat) → Array (List SlabLin) → SlabM (Array (List SlabLin))
  | _, [], cur => pure cur
  | o, (a, b) :: ss, cur => do
    emitRow (SlabAndRow.eqLin (wordAt L o).lin (.const (BitVec.ofNat 64 (a + b * 2 ^ 32))))
    let amt := linsOf [wordAt L (o + 1), wordAt L (o + 2), wordAt L (o + 3), wordAt L (o + 4)]
    let x ← subExactW (cur.getD a zeros4) amt
    if a = b then stepsW L (o + 5) ss cur
    else do
      let y ← addW (cur.getD b zeros4) amt
      stepsW L (o + 5) ss ((cur.setIfInBounds a x).setIfInBounds b y)

/-- The balances left are the slots' words after. -/
def finalW (ins : List WWord) (T : StorS) (fin : Array (List SlabLin)) : Nat → List Nat → SlabM Unit
  | _, [] => pure ()
  | i, s :: ss => do
    eqW (fin.getD i zeros4) (linsOf (in4 ins ((T.slot s).o + 8)))
    finalW ins T fin (i + 1) ss

/-- The posted words past the last transfer are zero. -/
def tailW (L : List Entry) (a b : Nat) : SlabM Unit :=
  emitRows ((List.range (b - a)).map fun j => SlabAndRow.eqLin (wordAt L (a + j)).lin .zero)

/-- The rows after the state's: `q` holds the token's address, the batch's digest, the count. -/
def batchBody (P : Plan) (L : List Entry) (q : WVec 9) : SlabM Unit := do
  let ins := insOf P.B.nIns
  eqW (linsOf (q.words.take 4)) (linsOf (P.A.a ins))
  eqW (linsOf (P.A.n' ins)) (linsOf (P.A.n ins))
  eqW (linsOf (P.A.b' ins)) (linsOf (P.A.b ins))
  emitRows (linkRows (P.A.c' ins) (P.A.c ins))
  emitRows (eqConstRows (P.A.c ins) (packW (kec code.data.toList)))
  emitRow (SlabAndRow.eqLin (wordAt L 0).lin (.const (BitVec.ofNat 64 (P.m + P.n * 2 ^ 32))))
  tailW L (batchLen P.m P.n) (chunkLen * chunksOf P.m P.n)
  holdersW L ins P.T 0 P.held
  let fin ← stepsW L (1 + 3 * P.m) P.steps (P.held.map fun s => linsOf (in4 ins ((P.T.slot s).o + 4))).toArray
  finalW ins P.T fin 0 P.held
  digestW L (chunksOf P.m P.n) ((q.words.drop 4).take 4)
  emitRow (SlabAndRow.eqLin (q.words.getD 8 ⟨0⟩).lin (.const (BitVec.ofNat 64 P.n)))

def batchM (P : Plan) (L : List Entry) : SlabM (WVec 17) := do
  let pub ← stateM P.B L
  let q ← allocPubVec 9
  batchBody P L q
  pure (pub.append q)

/-- The circuit over the lanes `L`: its own rows, the node templates' uniform blocks, their
Keccak-f[1600] permutations as calls. -/
def batchOf (P : Plan) (L : List Entry) : Dsig.Compiler.SlabCall.Circuit :=
  { base := { SlabM.build (batchM P L) with blocks := L.map Entry.block }
    calls := [⟨Dsig.Compiler.SlabCall.keccakFCo, L.flatMap Entry.fams⟩] }

def batchCircuit (P : Plan) : Dsig.Compiler.SlabCall.Circuit := batchOf P P.B.lanes

/-! ## No public words after the seventeen -/

theorem noLane_noPub : Sym.NoPub noLane := fun _ => rfl
theorem emitRow_noPub (r : SlabAndRow) : Sym.NoPub (emitRow r) := fun _ => rfl
theorem emitRows_noPub (rs : List SlabAndRow) : Sym.NoPub (emitRows rs) := fun _ => rfl

theorem chunksW_noPub (L : List Entry) (O : Nat) : ∀ q, Sym.NoPub (chunksW L O q)
  | 0 => Sym.NoPub.pure _
  | i + 1 => by
    unfold chunksW
    refine Sym.NoPub.bind (chunksW_noPub L O i) fun _ => ?_
    split
    · exact noLane_noPub
    · exact emitRows_noPub _

theorem digestW_noPub (L : List Entry) (q : Nat) (D : List WWord) : Sym.NoPub (digestW L q D) := by
  unfold digestW; split
  · exact noLane_noPub
  · exact Sym.NoPub.bind (chunksW_noPub _ _ _) fun _ => emitRows_noPub _

theorem holdersW_noPub (L : List Entry) (ins : List WWord) (T : StorS) : ∀ (i : Nat) (ss : List Nat),
    Sym.NoPub (holdersW L ins T i ss)
  | _, [] => Sym.NoPub.pure _
  | _, _ :: ss => Sym.NoPub.bind (emitRow_noPub _) fun _ => Sym.NoPub.bind (mapUse_noPub _ _ _ _) fun _ =>
      Sym.NoPub.bind (Sym.wordMsgW_noPub _) fun _ => Sym.NoPub.bind (emitRows_noPub _) fun _ =>
      holdersW_noPub L ins T _ ss

theorem stepsW_noPub (L : List Entry) : ∀ (o : Nat) (ss : List (Nat × Nat)) (cur : Array (List SlabLin)),
    Sym.NoPub (stepsW L o ss cur)
  | _, [], _ => Sym.NoPub.pure _
  | _, (a, b) :: ss, _ => by
    unfold stepsW
    refine Sym.NoPub.bind (emitRow_noPub _) fun _ => Sym.NoPub.bind (subExactW_noPub _ _) fun _ => ?_
    split
    · exact stepsW_noPub L _ ss _
    · exact Sym.NoPub.bind (Sym.NoPub.of (addW_pubIoRev _ _)) fun _ => stepsW_noPub L _ ss _

theorem finalW_noPub (ins : List WWord) (T : StorS) (fin : Array (List SlabLin)) : ∀ (i : Nat) (ss : List Nat),
    Sym.NoPub (finalW ins T fin i ss)
  | _, [] => Sym.NoPub.pure _
  | _, _ :: ss => Sym.NoPub.bind (eqW_noPub _ _) fun _ => finalW_noPub ins T fin _ ss

theorem batchBody_noPub (P : Plan) (L : List Entry) (q : WVec 9) : Sym.NoPub (batchBody P L q) := by
  unfold batchBody
  refine Sym.NoPub.bind (eqW_noPub _ _) fun _ => Sym.NoPub.bind (eqW_noPub _ _) fun _ =>
    Sym.NoPub.bind (eqW_noPub _ _) fun _ => Sym.NoPub.bind (emitRows_noPub _) fun _ =>
    Sym.NoPub.bind (emitRows_noPub _) fun _ => Sym.NoPub.bind (emitRow_noPub _) fun _ =>
    Sym.NoPub.bind (emitRows_noPub _) fun _ =>
    Sym.NoPub.bind (holdersW_noPub _ _ _ _ _) fun _ => Sym.NoPub.bind (stepsW_noPub _ _ _ _) fun _ =>
    Sym.NoPub.bind (finalW_noPub _ _ _ _ _) fun _ => Sym.NoPub.bind (digestW_noPub _ _ _) fun _ =>
    emitRow_noPub _

/-! ## The posted words and their digest -/

/-- The posted words a witness holds. -/
def postedOf (w : Nat → BitVec 64) (L : List Entry) : Nat → BitVec 64 := fun k => w (wordAt L k).idx

theorem flatMap_range4 (g : Nat → List UInt8) : ∀ q, (List.range (4 * q)).flatMap g =
    (List.range q).flatMap fun i => (List.range 4).flatMap fun j => g (4 * i + j)
  | 0 => rfl
  | q + 1 => by
    rw [show 4 * (q + 1) = 4 * q + 4 by omega, List.range_add, List.flatMap_append, flatMap_range4 g q,
      List.range_succ (n := q), List.flatMap_append, List.flatMap_map]
    simp

theorem chunksW_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (O : Nat) : ∀ q,
    SlabSound w (chunksW L O q) (fun _ => ∀ i < q, (List.range 4).flatMap (fun j => le8 (w (O + (4 * i + j)))) =
      kec ((List.range chunkLen).flatMap fun j => le8 (postedOf w L (chunkLen * i + j))))
  | 0 => SlabSound.pure w _ fun _ h => absurd h (Nat.not_lt_zero _)
  | q + 1 => by
    unfold chunksW
    apply (chunksW_sound w L hL O q).step; intro _ ih
    split
    · exact (noLane_sound w).weaken fun _ h => h.elim
    · next o d he =>
      refine (emitRows_sound w _).weaken fun _ hr i hi => ?_
      by_cases h : i < q
      · exact ih i h
      have hiq : i = q := by omega
      subst hiq
      have hv := eqRows_vals w (laneWs O (4 * i) 4) (shV o d).words (by simp [laneWs, (shV o d).len_eq]) hr
      have hd := raw_lane hL he
      rw [wordBytes_vals, WVec.vals, ← hv, laneWs_vals] at hd
      have hl : ((List.range 4).map fun j => lv w O (4 * i + j)).flatMap le8 =
          (List.range 4).flatMap fun j => le8 (w (O + (4 * i + j))) := by
        rw [List.flatMap_map]; rfl
      rw [← hl, hd]
      congr 1
      have : ∀ j ∈ List.range chunkLen, le8 (w (o + j)) = le8 (postedOf w L (chunkLen * i + j)) := by
        intro j hj
        have hj' : j < chunkLen := List.mem_range.1 hj
        have h1 : (chunkLen * i + j) / chunkLen = i := by
          unfold chunkLen at hj' ⊢; omega
        have h2 : (chunkLen * i + j) % chunkLen = j := by
          unfold chunkLen at hj' ⊢; omega
        unfold postedOf wordAt
        rw [h1, he, h2]
      exact flatMap_congr' this

theorem digestW_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (q : Nat) (D : List WWord)
    (hD : D.length = 4) : SlabSound w (digestW L q D) (fun _ => (D.map (·.val w)).flatMap le8 = digestOf q (postedOf w L)) := by
  unfold digestW
  split
  · exact (noLane_sound w).weaken fun _ h => h.elim
  · next O d he =>
    apply (chunksW_sound w L hL O q).step; intro _ hc
    refine (emitRows_sound w _).weaken fun _ hr => ?_
    have hv := eqRows_vals w (shV O d).words D (by rw [(shV O d).len_eq, hD]) hr
    have hd := raw_lane hL he
    rw [wordBytes_vals, WVec.vals, hv, flatMap_range4] at hd
    rw [hd, digestOf]
    congr 1
    exact flatMap_congr' fun i hi => hc i (List.mem_range.1 hi)

#assert_std_axioms digestW_sound

/-! ## The holders -/

theorem toBytes_inj {x y : U256} (h : x.toBytes = y.toBytes) : x = y := by
  apply U256.toNat_inj; rw [← big_toBytes, ← big_toBytes, h]

theorem holderWord_lt {f : Nat → BitVec 64} {i : Nat} (h : (f (3 + 3 * i)).toNat < 2 ^ 32) :
    (holderWord f i).toNat < 2 ^ 160 := by
  have hv := (holds_u256Of f [.word (1 + 3 * i), .word (2 + 3 * i), .word (3 + 3 * i), .zero] rfl).2
  have he : [SlabLin.word (1 + 3 * i), .word (2 + 3 * i), .word (3 + 3 * i), .zero].map (·.eval f) =
      [f (1 + 3 * i), f (2 + 3 * i), f (3 + 3 * i), 0#64] := by
    simp [eval_word, eval_zero]
  rw [he] at hv
  have h0 := (f (1 + 3 * i)).isLt
  have h1 := (f (2 + 3 * i)).isLt
  unfold holderWord
  rw [← hv, Sym.linsVal_eq_natLE, he]
  simp only [Sym.natLE, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero]
  omega

/-- A holder's address word is its word of the batch. -/
theorem holder_toU256 {f : Nat → BitVec 64} {i : Nat} (h : (f (3 + 3 * i)).toNat < 2 ^ 32) :
    (holder f i).toU256 = holderWord f i := by
  apply U256.toNat_inj
  rw [addr_toU256_toNat, holder, Nat.toNat_toAddress, Nat.lowBits_eq_of_lt (holderWord_lt h)]

theorem holdersW_sound (w : Nat → BitVec 64) (L : List Entry) (hL : LanesHold w L) (ins : List WWord) (T : StorS) :
    ∀ (i : Nat) (ss : List Nat), SlabSound w (holdersW L ins T i ss) (fun _ => ∀ k s, ss[k]? = some s →
      (postedOf w L (3 + 3 * (i + k))).toNat < 2 ^ 32 ∧
        slotOf w (in4 ins (T.slot s).o) = balanceSlot (holder (postedOf w L) (i + k)).toU256)
  | _, [] => SlabSound.pure w _ fun _ _ h => by simp at h
  | i, s :: ss => by
    unfold holdersW
    apply (emitRow_sound w _).step; intro _ htop
    apply (mapUse_sound w L hL i 3 _ (by simp [linsOf])).step; intro d hd
    apply (wordMsg_bytes w _ (by simp [linsOf, in4_length])).step; intro m ⟨hml, hm⟩
    apply (emitRows_sound w _).step; intro _ hlink
    refine (holdersW_sound w L hL ins T (i + 1) ss).weaken fun _ ih k s' hk => ?_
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
      show slotOf w _ = balanceSlot (holder (postedOf w L) i).toU256
      rw [holder_toU256 h32]
      exact toBytes_inj h1

#assert_std_axioms holdersW_sound

/-! ## The transfers -/

/-- The holders' balances after one transfer of `x` from holder `a` to holder `b`. -/
def moveAt (a b x : Nat) (cur : Nat → Nat) : Nat → Nat := fun j =>
  if a = b then cur j else if j = b then (cur b + x) % 2 ^ 256 else if j = a then cur a - x else cur j

/-- The transfers from posted word `o` on, on the holders' balances: every index word is the plan's,
every sender holds its amount, and the balances end at `fin`. -/
def Moves (f : Nat → BitVec 64) (m : Nat) : Nat → List (Nat × Nat) → (Nat → Nat) → (Nat → Nat) → Prop
  | _, [], cur, fin => ∀ j < m, fin j = cur j
  | o, (a, b) :: ss, cur, fin => f o = BitVec.ofNat 64 (a + b * 2 ^ 32) ∧
      (u256Of [f (o + 1), f (o + 2), f (o + 3), f (o + 4)]).toNat ≤ cur a ∧
      Moves f m (o + 5) ss (moveAt a b (u256Of [f (o + 1), f (o + 2), f (o + 3), f (o + 4)]).toNat cur) fin

/-- Decode each checked index word at its actual position, advancing five words per transfer. -/
theorem Moves.named {f : Nat → BitVec 64} {m : Nat} (hm : m < 2 ^ 32)
    {o : Nat} {ss : List (Nat × Nat)} {cur fin : Nat → Nat}
    (mv : Moves f m o ss cur fin) (idx : ∀ t ∈ ss, t.1 < m ∧ t.2 < m) :
    ∀ i < ss.length, (f (o + 5 * i)).toNat % 2 ^ 32 < m ∧ (f (o + 5 * i)).toNat / 2 ^ 32 < m := by
  induction ss generalizing o cur with
  | nil => simp
  | cons t ss ih =>
    obtain ⟨a, b⟩ := t
    obtain ⟨ix, _, rest⟩ := mv
    intro i hi
    cases i with
    | zero =>
      obtain ⟨ha, hb⟩ := idx (a, b) List.mem_cons_self
      simp only at ha hb
      have small : a + b * 2 ^ 32 < 2 ^ 64 := by omega
      rw [Nat.mul_zero, Nat.add_zero, ix, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
        Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      exact ⟨ha, hb⟩
    | succ i =>
      rw [show o + 5 * (i + 1) = o + 5 + 5 * i by omega]
      exact ih rest (fun t ht => idx t (List.mem_cons_of_mem _ ht)) i (by simpa using hi)

#assert_std_axioms Moves.named

theorem set2_getD (cur : Array (List SlabLin)) (a b j : Nat) (x y : List SlabLin) (ha : a < cur.size)
    (hb : b < cur.size) :
    ((cur.setIfInBounds a x).setIfInBounds b y).getD j zeros4 =
      if j = b then y else if j = a then x else cur.getD j zeros4 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases h1 : b = j
  · subst h1; simp [hb]
  · by_cases h2 : a = j
    · subst h2; simp [h1, Ne.symm h1, ha]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem amt_val (w : Nat → BitVec 64) (L : List Entry) (o : Nat) :
    linsVal w (linsOf [wordAt L (o + 1), wordAt L (o + 2), wordAt L (o + 3), wordAt L (o + 4)]) =
      (u256Of [postedOf w L (o + 1), postedOf w L (o + 2), postedOf w L (o + 3), postedOf w L (o + 4)]).toNat := by
  have h := (holds_u256Of w (linsOf [wordAt L (o + 1), wordAt L (o + 2), wordAt L (o + 3), wordAt L (o + 4)]) rfl).2
  rw [h]
  simp [linsOf, WWord.eval_lin, postedOf, WWord.val]

theorem stepsW_sound (w : Nat → BitVec 64) (L : List Entry) (m : Nat) :
    ∀ (ss : List (Nat × Nat)) (o : Nat) (cur : Array (List SlabLin)) (cv : Nat → Nat),
      (∀ t ∈ ss, t.1 < m ∧ t.2 < m) → cur.size = m →
      (∀ j < m, (cur.getD j zeros4).length = 4 ∧ linsVal w (cur.getD j zeros4) = cv j) →
      SlabSound w (stepsW L o ss cur) (fun r => ∀ fin : Nat → Nat,
        (∀ j < m, linsVal w (r.getD j zeros4) = fin j) → Moves (postedOf w L) m o ss cv fin) ∧
      SlabSound w (stepsW L o ss cur) (fun r => ∀ j < m, (r.getD j zeros4).length = 4)
  | [], o, cur, cv, _, _, hinv =>
    ⟨SlabSound.pure w cur fun fin h j hj => (h j hj).symm.trans (hinv j hj).2,
      SlabSound.pure w cur fun j hj => (hinv j hj).1⟩
  | (a, b) :: ss, o, cur, cv, hidx, hsz, hinv => by
    obtain ⟨ha, hb⟩ := hidx (a, b) List.mem_cons_self
    have hrest : ∀ t ∈ ss, t.1 < m ∧ t.2 < m := fun t ht => hidx t (List.mem_cons_of_mem _ ht)
    let x := (u256Of [postedOf w L (o + 1), postedOf w L (o + 2), postedOf w L (o + 3), postedOf w L (o + 4)]).toNat
    have key : ∀ {Q : Array (List SlabLin) → Prop},
        (∀ (cur' : Array (List SlabLin)) (_ : postedOf w L o = BitVec.ofNat 64 (a + b * 2 ^ 32)) (_ : x ≤ cv a),
          cur'.size = m → (∀ j < m, (cur'.getD j zeros4).length = 4 ∧
            linsVal w (cur'.getD j zeros4) = moveAt a b x cv j) → SlabSound w (stepsW L (o + 5) ss cur') Q) →
        SlabSound w (stepsW L o ((a, b) :: ss) cur) Q := by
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
        exact hk cur hix' hle hsz fun j hj => by
          simp only [moveAt, hab, ite_true]; exact hinv j hj
      · next hab =>
        apply (addW_sound w (cur.getD b zeros4) _ (by rw [(hinv b hb).1]; rfl)).step
        intro ys ⟨hyl, hyv⟩
        rw [amt_val, (hinv b hb).2, (hinv b hb).1] at hyv
        refine hk _ hix' hle (by simp [hsz]) fun j hj => ?_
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
    · exact key fun cur' hix hle hsz' hinv' =>
        ((stepsW_sound w L m ss (o + 5) cur' _ hrest hsz' hinv').1).weaken fun _ h fin hf => ⟨hix, hle, h fin hf⟩
    · exact key fun cur' _ _ hsz' hinv' => (stepsW_sound w L m ss (o + 5) cur' _ hrest hsz' hinv').2

theorem SlabSound.and' {w : Nat → BitVec 64} {α : Type} {m : SlabM α} {P Q : α → Prop}
    (h : SlabSound w m P) (h' : SlabSound w m Q) : SlabSound w m fun a => P a ∧ Q a :=
  ⟨fun s hs => ⟨h.hold s hs, h'.hold s hs⟩⟩

/-- Keep the builder state at a cut in a batch. The continuation can read the
actual result array and all its rows at once, even when later rows have
already been appended. -/
theorem stepRows {w : Nat → BitVec 64} {α β : Type} (m : SlabM α)
    {k : α → SlabM β} {Q : β → Prop}
    (cont : ∀ a s, (m.run s).1 = a → (m.run s).2.RowsSat w → SlabSound w (k a) Q) :
    SlabSound w (m >>= k) Q := by
  refine ⟨fun s hs => ?_⟩
  simp only [SlabM.run_bind] at hs ⊢
  have rows := sat_mono ((k (m.run s).1).lawful (m.run s).2) hs
  exact (cont _ s rfl rows).hold (m.run s).2 hs

theorem finalW_sound (w : Nat → BitVec 64) (ins : List WWord) (T : StorS) (fin : Array (List SlabLin)) :
    ∀ (i : Nat) (ss : List Nat), (∀ k < ss.length, (fin.getD (i + k) zeros4).length = 4) →
      SlabSound w (finalW ins T fin i ss) (fun _ => ∀ k s, ss[k]? = some s →
        linsVal w (fin.getD (i + k) zeros4) = valOf w (in4 ins ((T.slot s).o + 8)))
  | _, [], _ => SlabSound.pure w _ fun _ _ h => by simp at h
  | i, s :: ss, hl => by
    unfold finalW
    apply (eqW_sound w _ _ (by rw [show i = i + 0 from rfl, hl 0 (by simp)]; rfl)).step; intro _ h0
    refine (finalW_sound w ins T fin (i + 1) ss (fun k hk => by
      have := hl (k + 1) (by simpa using hk)
      rwa [show i + (k + 1) = i + 1 + k by omega] at this)).weaken fun _ ih k s' hk => ?_
    cases k with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; exact h0
    | succ k =>
      have := ih k s' (by simpa using hk)
      rwa [show i + 1 + k = i + (k + 1) by omega] at this

/-- Read the transfer rows at the returned array. The same array supplies
both the numeric balances for execution and the limb widths for finalW. -/
theorem moves_of_rows (w : Nat → BitVec 64) (L : List Entry) (m : Nat)
    (ss : List (Nat × Nat)) (o : Nat) (cur : Array (List SlabLin)) (cv : Nat → Nat)
    (idx : ∀ t ∈ ss, t.1 < m ∧ t.2 < m) (size : cur.size = m)
    (start : ∀ j < m, (cur.getD j zeros4).length = 4 ∧ linsVal w (cur.getD j zeros4) = cv j)
    (fin : Array (List SlabLin)) (s : SlabSt)
    (returned : ((stepsW L o ss cur).run s).1 = fin)
    (rows : ((stepsW L o ss cur).run s).2.RowsSat w) :
    Moves (postedOf w L) m o ss cv (fun j => linsVal w (fin.getD j zeros4)) ∧
      ∀ j < m, (fin.getD j zeros4).length = 4 := by
  subst fin
  obtain ⟨hm, hl⟩ := stepsW_sound w L m ss o cur cv idx size start
  exact ⟨hm.hold s rows _ (fun _ _ => rfl), hl.hold s rows⟩

#assert_std_axioms stepRows moves_of_rows

#assert_std_axioms stepsW_sound finalW_sound

/-! ## From balances to the batch -/

/-- Balances that move as the rows say are the token's storage moving as the transfers do. `sl j` is
holder `j`'s balance slot; `st0` the state before. -/
theorem runs_of_moves (f : Nat → BitVec 64) (m : Nat) (tok : Address) (hm : m < 2 ^ 32)
    (hinj : ∀ i j, i < m → j < m → balanceSlot (holder f i).toU256 = balanceSlot (holder f j).toU256 → i = j)
    (fin : Nat → Nat) : ∀ (ss : List (Nat × Nat)) (i : Nat) (cv : Nat → Nat) (st : State),
      (∀ t ∈ ss, t.1 < m ∧ t.2 < m) →
      (∀ j < m, (tokenStore st tok (balanceSlot (holder f j).toU256)).toNat = cv j) →
      Moves f m (1 + 3 * m + 5 * i) ss cv fin →
      let ts := (List.range' i ss.length).map (xfer f m)
      Batch (tokenStore st tok) ts (tokenStore (runs tok ts st) tok) ∧
        (∀ j < m, (tokenStore (runs tok ts st) tok (balanceSlot (holder f j).toU256)).toNat = fin j) ∧
        ∀ x, (∀ j < m, balanceSlot (holder f j).toU256 ≠ x) → tokenStore (runs tok ts st) tok x = tokenStore st tok x
  | [], i, cv, st, _, hcv, hmv => ⟨.nil _, fun j hj => (hcv j hj).trans (hmv j hj).symm, fun _ _ => rfl⟩
  | (a, b) :: ss, i, cv, st, hidx, hcv, hmv => by
    obtain ⟨hix, hle, hmv⟩ := hmv
    obtain ⟨ha, hb⟩ := hidx (a, b) List.mem_cons_self
    simp only at ha hb
    have h64 : (f (1 + 3 * m + 5 * i)).toNat = a + b * 2 ^ 32 := by
      rw [hix, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
      have : b * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsrc : (xfer f m i).a = balanceSlot (holder f a).toU256 := by
      show balanceSlot (holder f ((f (1 + 3 * m + 5 * i)).toNat % 2 ^ 32)).toU256 = _
      rw [h64, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdst : (xfer f m i).b = balanceSlot (holder f b).toU256 := by
      show balanceSlot (holder f ((f (1 + 3 * m + 5 * i)).toNat / 2 ^ 32)).toU256 = _
      rw [h64, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have hle' : (xfer f m i).amt.toNat ≤ (tokenStore st tok (xfer f m i).a).toNat := by
      rw [hsrc, hcv a ha]; exact hle
    have hmove := run1_store tok st (xfer f m i)
    have hcv' : ∀ j < m, (tokenStore (run1 tok st (xfer f m i)) tok (balanceSlot (holder f j).toU256)).toNat =
        moveAt a b (xfer f m i).amt.toNat cv j := by
      intro j hj
      have hja : (balanceSlot (holder f j).toU256 = balanceSlot (holder f a).toU256) = (j = a) :=
        propext ⟨hinj j a hj ha, fun e => by rw [e]⟩
      have hjb : (balanceSlot (holder f j).toU256 = balanceSlot (holder f b).toU256) = (j = b) :=
        propext ⟨hinj j b hj hb, fun e => by rw [e]⟩
      have hba : (balanceSlot (holder f b).toU256 = balanceSlot (holder f a).toU256) = (b = a) :=
        propext ⟨hinj b a hb ha, fun e => by rw [e]⟩
      rw [hmove]
      unfold Xfer.move Xfer.debit moveAt
      rw [hsrc, hdst, hsrc] at *
      simp only [hja, hjb, hba]
      by_cases hab : a = b
      · subst hab
        by_cases h1 : j = a
        · subst h1; simp only [ite_true, U256.sub_add_cancel]; exact hcv j hj
        · simp only [h1, ite_true, ite_false]; exact hcv j hj
      · have hba' : ¬ b = a := fun e => hab e.symm
        simp only [hab, hba', ite_false]
        by_cases h1 : j = b
        · simp only [h1, ite_true]
          rw [U256.toNat_add, hcv b hb]; rfl
        · by_cases h2 : j = a
          · simp only [h1, h2, ite_true, ite_false, hab]
            rw [U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr hle'), hcv a ha]
          · simp only [h1, h2, ite_false]; exact hcv j hj
    obtain ⟨h1, h2, h3⟩ := runs_of_moves f m tok hm hinj fin ss (i + 1) _ (run1 tok st (xfer f m i))
      (fun t ht => hidx t (List.mem_cons_of_mem _ ht)) hcv'
      (by rw [show 1 + 3 * m + 5 * (i + 1) = 1 + 3 * m + 5 * i + 5 by omega]; exact hmv)
    have hts : (List.range' i ((a, b) :: ss).length).map (xfer f m) =
        xfer f m i :: (List.range' (i + 1) ss.length).map (xfer f m) := by
      simp [List.range'_succ]
    simp only [hts]
    refine ⟨.cons hle' (transfer_ran _ _ hle') ?_, h2, fun x hx => ?_⟩
    · rw [← hmove]; exact h1
    · refine (h3 x hx).trans ?_
      rw [hmove]
      unfold Xfer.move Xfer.debit
      rw [hsrc, hdst, if_neg (Ne.symm (hx b hb)), if_neg (Ne.symm (hx a ha))]

#assert_std_axioms runs_of_moves

/-! ## The circuit's meaning -/

theorem look_nodup : ∀ {ws : List (Key × Val)} {k : Key} {v : Val}, (ws.map (·.1)).Nodup → (k, v) ∈ ws →
    look ws k = some v
  | e :: es, k, v, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [look]
    rcases List.mem_cons.1 h with rfl | h
    · rw [look_none_of fun e' he' h' => hn.1 (List.mem_map.2 ⟨e', he', h'⟩)]; simp
    · rw [look_nodup hn.2 h]; rfl

/-- What a batch's statement hashes: WETH9's deployed bytes (the token's code hash is a constant of
the circuit), and what the block's statements hash (`BlockTrie.blockSeen`). -/
def batchSeen (L : List AcctLog) (P T0 : Node) (st st' : State) : List Raw :=
  code.data.toList :: blockSeen L P T0 st st'

/-- **What an accepted batch of the plan `P` with lanes `L` says** of its witness `w` and public
words: the posted words the witness holds (`postedOf w L`) with the public digest and the plan's
count, the openings the witness spells (`Lg`, `Pb` under the root before, `Pa` with the root after:
`BlockS.openLog`, `BlockS.openB`, `BlockS.openA`, the shape's trees with hole references and leaves,
`BlockS.Spells`), and for every state held by a trie with the root before, the batch run on it; or
two of the byte strings the statement hashes (`batchSeen`: the openings' nodes, the honest trie's,
the touched addresses and slots, the states' addresses and codes, WETH9's bytes) have one
Keccak-256 digest. -/
def BatchOk (P : Plan) (L : List Entry) (w : Nat → BitVec 64) (pubIo : List (BitVec 64)) : Prop :=
  ∃ (f : Nat → BitVec 64) (m n : Nat) (Lg : List AcctLog) (Pb Pa : Node),
    f = postedOf w L ∧ m = P.m ∧ n = P.n ∧ Lg = P.B.openLog w ∧ Pb = P.B.openB w ∧ Pa = P.B.openA w ∧
    Posted f m n ∧ digestOf (chunksOf m n) f = pubBytes pubIo 3 ∧ pubIo.getD 16 0 = BitVec.ofNat 64 n ∧
    Opened (pubBytes pubIo 0) Pb Lg ∧ Closed Pb Pa Lg ∧ rootOf Pa = pubBytes pubIo 1 ∧ P.B.Spells Lg Pb Pa ∧
    let tok := (Sym.pubNat pubIo 2).toAddress
    ∀ (T0 : Node) (st : State), Holds T0 st → rootOf T0 = pubBytes pubIo 0 →
      Clash (batchSeen Lg Pb T0 st (runs tok (xfers f m n) st)) ∨ ((st.get tok).code = code ∧
        Batch (tokenStore st tok) (xfers f m n) (tokenStore (runs tok (xfers f m n) st) tok) ∧
        (∃ T', Holds T' (runs tok (xfers f m n) st)) ∧
        ∀ U, Holds U (runs tok (xfers f m n) st) → rootOf U = pubBytes pubIo 1)

/-- **The state's facts and the batch's rows give the batch.** For every state held by a trie `T0`
with the opened root: the token holds WETH9's code, the posted transfers run it in order, and the
state with the token's storage so moved is held by a trie, every one of which has the root after;
or two of the byte strings the statement hashes (`batchSeen`, from the openings, `T0` and the two
states) have one Keccak-256 digest. -/
theorem batch_of_facts (w : Nat → BitVec 64) (P : Plan) (hP : P.okRest = true) (f : Nat → BitVec 64) {r0 r1 : Raw}
    {Lg : List AcctLog} {Pb Pa : Node} (ho : Opened r0 Pb Lg) (hcl : Closed Pb Pa Lg) (hr1 : rootOf Pa = r1)
    (hbe : before Lg = (P.B.log w).flatMap entBefore) (haf : after Lg = (P.B.log w).flatMap entAfter)
    (hpost : (P.A.nA w (insOf P.B.nIns), P.A.bA w (insOf P.B.nIns), P.A.cA w (insOf P.B.nIns)) =
      (P.A.nB w (insOf P.B.nIns), P.A.bB w (insOf P.B.nIns), P.A.cB w (insOf P.B.nIns)))
    (hcode : P.A.cB w (insOf P.B.nIns) = kec code.data.toList)
    (hhold : ∀ k s, P.held[k]? = some s →
      slotOf w (in4 (insOf P.B.nIns) (P.T.slot s).o) = balanceSlot (holder f k).toU256)
    (cv fin : Nat → Nat) (hcv : ∀ k s, P.held[k]? = some s → cv k = (P.T.slot s).vB w (insOf P.B.nIns))
    (hfin : ∀ k s, P.held[k]? = some s → fin k = (P.T.slot s).vA w (insOf P.B.nIns))
    (hmv : Moves f P.m (1 + 3 * P.m) P.steps cv fin) (T0 : Node) (st : State) (hT0 : Holds T0 st) (hr0 : rootOf T0 = r0) :
    Clash (batchSeen Lg Pb T0 st (runs (addrOf w (P.A.a (insOf P.B.nIns))) (xfers f P.m P.n) st)) ∨
    ((st.get (addrOf w (P.A.a (insOf P.B.nIns)))).code = code ∧
      Batch (tokenStore st (addrOf w (P.A.a (insOf P.B.nIns)))) (xfers f P.m P.n)
        (tokenStore (runs (addrOf w (P.A.a (insOf P.B.nIns))) (xfers f P.m P.n) st) (addrOf w (P.A.a (insOf P.B.nIns)))) ∧
      (∃ T', Holds T' (runs (addrOf w (P.A.a (insOf P.B.nIns))) (xfers f P.m P.n) st)) ∧
      ∀ U, Holds U (runs (addrOf w (P.A.a (insOf P.B.nIns))) (xfers f P.m P.n) st) → rootOf U = r1) := by
  by_cases nb : Clash (batchSeen Lg Pb T0 st (runs (addrOf w (P.A.a (insOf P.B.nIns))) (xfers f P.m P.n) st))
  · exact .inl nb
  right
  have hqs : ∀ x ∈ blockSeen Lg Pb T0 st (runs (addrOf w (P.A.a (insOf P.B.nIns))) (xfers f P.m P.n) st),
      x ∈ batchSeen Lg Pb T0 st (runs (addrOf w (P.A.a (insOf P.B.nIns))) (xfers f P.m P.n) st) :=
    fun x hx => List.mem_cons_of_mem _ hx
  have hq := (covers_blockSeen ..).mono hqs
  have hq' := (coversAfter_blockSeen ..).mono hqs
  simp only [Plan.okRest, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hP
  obtain ⟨⟨⟨⟨htouch, hsto⟩, hm⟩, hn⟩, hidx⟩ := hP
  generalize hins : insOf P.B.nIns = ins at *
  generalize htok : addrOf w (P.A.a ins) = tok at *
  -- the log is the token's entry
  let sl : List (U256 × Nat × Nat) := slotsLog w P.T ins
  have hslots : P.A.slotsOf w ins = sl := by
    have hT : P.A.sto = some P.T := by
      unfold Plan.T
      cases h : P.A.sto with
      | none => rw [h] at hsto; cases hsto
      | some T => rfl
    unfold AcctS.slotsOf
    rw [hT]
  have hlog : P.B.log w = [(tok, ⟨P.A.nB w ins, P.A.bB w ins, P.A.cB w ins⟩, sl,
      ⟨P.A.nA w ins, P.A.bA w ins, P.A.cA w ins⟩)] := by
    unfold BlockS.log
    rw [htouch, hins, ← hslots, ← htok]
    rfl
  rw [hlog] at hbe haf
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hbe haf
  -- the entries by holder
  have hsl : ∀ k s, P.held[k]? = some s → sl[k]? = some (balanceSlot (holder f k).toU256, cv k, fin k) := by
    intro k s hk
    show (P.T.touched.map _)[k]? = _
    rw [List.getElem?_map, show P.T.touched = P.held from rfl, hk, Option.map_some, hhold k s hk, hcv k s hk, hfin k s hk]
  have hgets : ∀ k, k < P.m → ∃ s, P.held[k]? = some s := fun k hk => ⟨_, List.getElem?_eq_getElem hk⟩
  have hsll : sl.length = P.m := by simp [sl, slotsLog, Plan.m, Plan.held]
  have hnd : ((before Lg).map (·.1)).Nodup := before_keys_nodup ho.addrs ho.slots
  have hagree : ∀ k v, (k, v) ∈ before Lg → view st k = v := fun k v h =>
    before_agrees nb ho hT0 (opened_refines_in nb ho hT0 hr0 hq.opened hq.honest) hq k v (look_nodup hnd h)
  have hkeys : (sl.map (·.1)).Nodup := by
    rw [hbe] at hnd
    simp only [entBefore, List.map_cons, List.map_map, List.nodup_cons] at hnd
    have h2 := hnd.2
    rw [show ((fun x : Key × Val => x.1) ∘ fun s : U256 × Nat × Nat => (Key.slot tok s.1, Val.word s.2.1)) =
      (fun x => Key.slot tok x) ∘ (fun s : U256 × Nat × Nat => s.1) from rfl, ← List.map_map] at h2
    exact List.Pairwise.of_map (fun x => Key.slot tok x) (fun a b h e => h (e ▸ rfl)) h2
  have hinj : ∀ i j, i < P.m → j < P.m →
      balanceSlot (holder f i).toU256 = balanceSlot (holder f j).toU256 → i = j := by
    intro i j hi hj he
    obtain ⟨si, hsi⟩ := hgets i hi
    obtain ⟨sj, hsj⟩ := hgets j hj
    have e1 : (sl.map (·.1))[i]? = some (balanceSlot (holder f i).toU256) := by rw [List.getElem?_map, hsl i si hsi]; rfl
    have e2 : (sl.map (·.1))[j]? = some (balanceSlot (holder f j).toU256) := by rw [List.getElem?_map, hsl j sj hsj]; rfl
    exact (List.Nodup.getElem?_inj (by simpa [hsll] using hi) hkeys).1 (by rw [e1, e2, he])
  have hstart : ∀ j < P.m, (tokenStore st tok (balanceSlot (holder f j).toU256)).toNat = cv j := by
    intro j hj
    obtain ⟨s, hs⟩ := hgets j hj
    have hmem := List.mem_of_getElem? (hsl j s hs)
    have := hagree (.slot tok (balanceSlot (holder f j).toU256)) (.word (cv j)) (by
      rw [hbe]; exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hmem, rfl⟩))
    simpa [view, tokenStore] using this
  obtain ⟨hB, hends, hout⟩ := runs_of_moves f P.m tok hm hinj fin P.steps 0 cv st
    (fun t ht => by simpa using hidx t ht) hstart (by simpa using hmv)
  have hts : (List.range' 0 P.steps.length).map (xfer f P.m) = xfers f P.m P.n := rfl
  rw [hts] at hB hends hout
  -- the state after has the log's entries after
  have hndA : ((after Lg).map (·.1)).Nodup := by
    have : (after Lg).map (·.1) = (before Lg).map (·.1) := by
      rw [hbe, haf]; simp [entAfter, entBefore, List.map_map, Function.comp_def]
    rw [this]; exact hnd
  have hv : view (runs tok (xfers f P.m P.n) st) = upd (view st) (after Lg) := by
    funext k
    unfold upd
    cases hk : look (after Lg) k with
    | some v =>
      have hmem := look_mem hk
      rw [haf] at hmem
      simp only [entAfter, List.mem_cons, List.mem_map] at hmem
      rcases hmem with h | ⟨e, he, h⟩
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h0 := hagree (.acct tok) (.acct ⟨P.A.nB w ins, P.A.bB w ins, P.A.cB w ins⟩)
          (by rw [hbe]; exact List.mem_cons_self)
        simp only [Prod.mk.injEq] at hpost
        simp only [Option.getD_some, view, runs_acct, hpost.1, hpost.2.1, hpost.2.2]
        exact h0
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨j, hj, hej⟩ := List.getElem_of_mem he
        have hj' : j < P.m := hsll ▸ hj
        obtain ⟨s, hs⟩ := hgets j hj'
        have := hsl j s hs
        rw [List.getElem?_eq_getElem hj, Option.some.injEq, hej] at this
        subst this
        simp only [Option.getD_some, view]
        exact congrArg Val.word (hends j hj')
    | none =>
      rw [Option.getD_none]
      cases k with
      | acct a => simp only [view, runs_acct]
      | slot a x =>
        by_cases ha : a = tok
        · subst ha
          have hx : ∀ j < P.m, balanceSlot (holder f j).toU256 ≠ x := by
            intro j hj e
            obtain ⟨s, hs⟩ := hgets j hj
            have hmem := List.mem_of_getElem? (hsl j s hs)
            have : look (after Lg) (.slot a x) = some (.word (fin j)) := look_nodup hndA (by
              rw [haf, ← e]; exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hmem, rfl⟩))
            rw [this] at hk; cases hk
          have := hout x hx
          simp only [view]
          exact congrArg (fun z : U256 => Val.word z.toNat) this
        · simp only [view, runs_other tok ha]
  obtain ⟨T', hH, _, hU⟩ := state_after_in nb ho hcl hT0 hr0 hq hq' hv
  have hrun : (st.get tok).code = code := by
    have h0 := hagree (.acct tok) (.acct ⟨P.A.nB w ins, P.A.bB w ins, P.A.cB w ins⟩)
      (by rw [hbe]; exact List.mem_cons_self)
    simp only [view, Val.acct.injEq] at h0
    have h1 : kec (st.get tok).code.data.toList = P.A.cB w ins := congrArg AcctW.code h0
    exact code_eq_in nb (hq.codes _ (mem_codeBytes st tok)) (List.mem_cons_self ..) (h1.trans hcode)
  exact ⟨hrun, hB, ⟨T', hH⟩, fun U hU' => (hU U hU').trans hr1⟩

#assert_std_axioms batch_of_facts

theorem batchBody_sound (w : Nat → BitVec 64) (P : Plan) (hP : P.okRest = true) (L : List Entry) (hL : LanesHold w L)
    (pub : WVec 8) (q : WVec 9) (hst : StateOk P.B w (pub.words.map (·.val w))) :
    SlabSound w (batchBody P L q) (fun _ => BatchOk P L w ((pub.words ++ q.words).map (·.val w))) := by
  have hP' := hP
  simp only [Plan.okRest, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hP'
  obtain ⟨⟨⟨⟨htouch, hsto⟩, hm⟩, hn⟩, hidx⟩ := hP'
  have hql : q.words.length = 9 := q.len_eq
  have hpl : pub.words.length = 8 := pub.len_eq
  have hin4 : ∀ o, (linsOf (in4 (insOf P.B.nIns) o)).length = 4 := fun o => by simp [linsOf, in4_length]
  unfold batchBody
  apply (eqW_sound w _ _ (by rw [AcctS.a, hin4]; simp [linsOf, hql])).step; intro _ htok
  apply (eqW_sound w _ _ (by rw [AcctS.n', AcctS.n, hin4, hin4])).step; intro _ hnn
  apply (eqW_sound w _ _ (by rw [AcctS.b', AcctS.b, hin4, hin4])).step; intro _ hbb
  apply (emitRows_sound w _).step; intro _ hcc
  apply (emitRows_sound w _).step; intro _ hch
  apply (emitRow_sound w _).step; intro _ hhead
  apply (emitRows_sound w _).step; intro _ htail
  apply (holdersW_sound w L hL _ P.T 0 P.held).step; intro _ hhold
  have hcur : ∀ j < P.m, (((P.held.map fun s => linsOf (in4 (insOf P.B.nIns) ((P.T.slot s).o + 4))).toArray.getD j zeros4).length = 4 ∧
      linsVal w ((P.held.map fun s => linsOf (in4 (insOf P.B.nIns) ((P.T.slot s).o + 4))).toArray.getD j zeros4) =
        (P.T.slot (P.held.getD j 0)).vB w (insOf P.B.nIns)) := by
    intro j hj
    have hj' : j < P.held.length := hj
    have e : (P.held.map fun s => linsOf (in4 (insOf P.B.nIns) ((P.T.slot s).o + 4))).toArray.getD j zeros4 =
        linsOf (in4 (insOf P.B.nIns) ((P.T.slot (P.held.getD j 0)).o + 4)) := by
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hj']
    rw [e]
    exact ⟨hin4 _, rfl⟩
  apply stepRows (stepsW L (1 + 3 * P.m) P.steps
    (P.held.map fun s => linsOf (in4 (insOf P.B.nIns) ((P.T.slot s).o + 4))).toArray)
  intro fin st₀ returned rows
  obtain ⟨hmoves, hfl⟩ := moves_of_rows w L P.m P.steps (1 + 3 * P.m)
    (P.held.map fun s => linsOf (in4 (insOf P.B.nIns) ((P.T.slot s).o + 4))).toArray
    (fun j => (P.T.slot (P.held.getD j 0)).vB w (insOf P.B.nIns)) (fun t ht => by simpa using hidx t ht)
    (by simp [Plan.m]) hcur fin st₀ returned rows
  apply (finalW_sound w _ P.T fin 0 P.held (fun k hk => by rw [Nat.zero_add]; exact hfl k hk)).step; intro _ hfin
  apply (digestW_sound w L hL _ _ (by simp [hql])).step; intro _ hdig
  refine (emitRow_sound w _).weaken fun _ hcount => ?_
  obtain ⟨Lg, Pb, Pa, hLg, hPb, hPa, ho, hcl, hr1, hbe, haf, hsp⟩ := hst
  have hget : ∀ k s, P.held[k]? = some s → P.held.getD k 0 = s := fun k s h => by
    rw [List.getD_eq_getElem?_getD, h]; rfl
  have hnotx : ∀ s ∈ P.held, (P.T.slot s).extra = false := fun s hs => by
    have := (List.mem_filter.1 (show s ∈ P.T.touched from hs)).2
    simpa using this
  have htokA : addrOf w (P.A.a (insOf P.B.nIns)) = (Sym.pubNat ((pub.words ++ q.words).map (·.val w)) 2).toAddress := by
    unfold addrOf
    congr 1
    show linsVal w (linsOf _) = _
    rw [← htok, Sym.linsVal_eq_natLE, Sym.pubNat]
    congr 1
    simp only [linsOf, List.map_map, Function.comp_def, WWord.eval_lin, List.map_append]
    rw [List.drop_append_of_le_length (by simp [hpl]), List.drop_of_length_le (by simp [hpl])]
    simp [List.map_take, WWord.val]
  have hpubs : ∀ i < 2, pubBytes ((pub.words ++ q.words).map (·.val w)) i = pubBytes (pub.words.map (·.val w)) i := by
    intro i hi
    unfold pubBytes
    rw [List.map_append, List.drop_append_of_le_length (by simp [hpl]; omega),
      List.take_append_of_le_length (by simp [hpl]; omega)]
  have hdig' : pubBytes ((pub.words ++ q.words).map (·.val w)) 3 = (((q.words.drop 4).take 4).map (·.val w)).flatMap le8 := by
    unfold pubBytes
    rw [List.map_append, List.drop_append, List.drop_of_length_le (by simp [hpl]), List.nil_append]
    simp [hpl, List.map_take, List.map_drop]
  refine ⟨postedOf w L, P.m, P.n, Lg, Pb, Pa, rfl, rfl, rfl, hLg, hPb, hPa, ?_, ?_, ?_,
    by rw [hpubs 0 (by decide)]; exact ho, hcl,
    by rw [hpubs 1 (by decide)]; exact hr1, hsp, ?_⟩
  · refine ⟨?_, ⟨hm, hn⟩, fun i hi => ?_, fun k h1 h2 => ?_, ?_⟩
    · rw [eqLin_sat_iff, WWord.eval_lin, eval_const] at hhead; exact hhead
    · have := (hhold i _ (List.getElem?_eq_getElem (show i < P.held.length from hi))).1
      rwa [Nat.zero_add] at this
    · have := htail _ (List.mem_map.2 ⟨k - batchLen P.m P.n, List.mem_range.2 (by omega), rfl⟩)
      rw [eqLin_sat_iff, WWord.eval_lin, eval_zero, Nat.add_sub_cancel' h1] at this
      exact this
    · exact Moves.named hm hmoves (fun t ht => by simpa using hidx t ht)
  · rw [hdig', hdig]
  · rw [eqLin_sat_iff, WWord.eval_lin, eval_const] at hcount
    rw [← hcount, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_right (by omega), hpl,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 16 - 8 < q.words.length by omega)]
    rfl
  · intro tok T0 st hT0 hr0
    have ht : tok = addrOf w (P.A.a (insOf P.B.nIns)) := htokA.symm
    clear_value tok
    subst ht
    rw [hpubs 0 (by decide)] at hr0
    rw [hpubs 1 (by decide)]
    refine batch_of_facts w P hP (postedOf w L) ho hcl hr1 hbe haf ?_ ?_ (fun k s hs => ?_)
      (fun j => (P.T.slot (P.held.getD j 0)).vB w (insOf P.B.nIns))
      (fun j => linsVal w (fin.getD j zeros4)) (fun k s hs => by simp only [hget k s hs]) (fun k s hs => ?_)
      hmoves T0 st hT0 hr0
    · simp only [Prod.mk.injEq]
      refine ⟨hnn, hbb, ?_⟩
      have := eqRows_vals w (P.A.c' (insOf P.B.nIns)) (P.A.c (insOf P.B.nIns)) (by rw [AcctS.c', AcctS.c, in4_length, in4_length]) hcc
      unfold AcctS.cA AcctS.cB bytesOf
      rw [wordBytes_idx, wordBytes_idx, this]
    · obtain ⟨hb, hl⟩ := packW_bytes (kec code.data.toList)
      rw [kec_length] at hb hl
      have := eqConstRows_vals w (P.A.c (insOf P.B.nIns)) _ (by rw [AcctS.c, in4_length, hl]) hch
      unfold AcctS.cB bytesOf
      rw [wordBytes_idx, this, hb]
      simp
    · have := (hhold k s hs).2
      rwa [Nat.zero_add] at this
    · have := hfin k s hs
      rw [Nat.zero_add] at this
      rw [this]
      unfold SlotS.vA
      rw [hnotx s (List.mem_of_getElem? hs)]
      rfl

theorem batchM_sound (w : Nat → BitVec 64) (P : Plan) (hP : P.ok = true) (hL : LanesHold w P.B.lanes) :
    SlabSoundPub w (batchM P P.B.lanes) (fun pub => pub.vals w) (fun pub => BatchOk P P.B.lanes w (pub.vals w)) := by
  have hP' := hP
  simp only [Plan.ok, Bool.and_eq_true] at hP'
  unfold batchM
  refine SlabSoundPub.step_pub (pub₂ := fun _ r => (r.words.drop 8).map (·.val w)) (stateM_sound w P.B hP'.1 hL)
    (fun a s => ?_) (fun a s => ?_) (fun a ha => ?_)
  · have h1 := (allocPubVec_pubSound w 9).pub_map s
    simp only [SlabM.run_bind, SlabM.run_pure]
    rw [batchBody_noPub, h1]
    simp [WVec.append, WVec.vals, a.len_eq, List.drop_append]
  · simp only [SlabM.run_bind, SlabM.run_pure]
    simp [WVec.append, WVec.vals, a.len_eq, List.drop_append]
  · apply (allocPubVec_sound w 9).step; intro q _
    exact (batchBody_sound w P hP'.2 P.B.lanes hL a q ha).step fun _ h => SlabSound.pure w _ h

/-- **An accepted batch circuit is a batch.** If a witness satisfies `batchCircuit P` with public
words `pubIo` (seventeen: the state roots before and after, the token's address, the batch's digest,
the number of transfers) and the plan checks, there are posted words `f` with that digest, a batch of
that many transfers (`Posted`), and openings that are `P`'s trees with hole references and leaves
(`BlockS.Spells`), such that for every state held by a trie with the root before: two of the byte
strings `batchSeen` lists have one Keccak-256 digest, or the posted transfers run the token's
deployed bytecode one after the other to success, each on the storage the ones before it left
(`Weth9.Batch`), and the state with the token's storage after them and everything else unchanged
(`runs`) is held by a trie, and only by tries with the root after.

The token's account holds WETH9's deployed code (its code hash is a constant of the circuit). What
this leaves to the caller: who signed the transfers, their nonces and their fees; the state after is
the state before with the token's balances moved. Who discharges the hypotheses: `hP` the receiver,
which evaluates it (`batchKey`); `hsat` the proof's verification. -/
theorem batch_sound (P : Plan) (hP : P.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (batchCircuit P).Sat pubIo w) : BatchOk P P.B.lanes w pubIo := by
  obtain ⟨hio, hblk, hand, hmul, hrd⟩ := (sat_iff_blocks _ pubIo w).1 hsat.1
  have hok : ∀ e ∈ P.B.lanes, e.ok = true := by
    have := hP
    simp only [Plan.ok, BlockS.ok, BlockS.okWith, Bool.and_eq_true, List.all_eq_true] at this
    exact this.1.2
  have hL : LanesHold w P.B.lanes :=
    lanesHold_of_blocks w (8 + P.B.nIns) P.B.lib hok (fun e he => hblk e.block (List.mem_map_of_mem he))
      (fun e he => callsHold_of_sat (List.mem_singleton_self _) rfl (fun f hf => List.mem_flatMap.2 ⟨e, he, hf⟩) hsat)
  have hflat : (SlabM.build (batchM P P.B.lanes)).Sat pubIo w :=
    (sat_iff_blocks _ pubIo w).2 ⟨hio, fun b hb => by simp [SlabM.build, SlabSt.toCircuit] at hb, hand, hmul, hrd⟩
  obtain ⟨hpub, h⟩ := SlabM.run_sound (batchM_sound w P hP hL) hflat
  rw [hpub]; exact h

#assert_std_axioms batch_sound

/-! ## The key a receiver computes -/

/-- The batch's own templates and their counts: a mapping slot per holder, the posted words' chunks,
the chunks' digests. -/
def batchLib (m n : Nat) : List (Tmpl × Nat) :=
  let q := chunksOf m n
  (.mapkey 3, m) :: if 4 * q = chunkLen then [(.raw chunkLen, q + 1)] else [(.raw chunkLen, q), (.raw (4 * q), 1)]

/-- What a receiver is sent: each transfer's two indices, then the state's bytes
(`BlockStateKey.encode`). -/
def encodePlan (P : Plan) : ByteArray :=
  (P.steps.foldl (fun b (x, y) => BlockStateKey.putVar (BlockStateKey.putVar b x) y)
    (BlockStateKey.putVar ByteArray.empty P.n)) ++ BlockStateKey.encode P.B

def getSteps : BlockStateKey.Rd (List (Nat × Nat)) := do
  let n ← BlockStateKey.getVar 10
  (List.range n).mapM fun _ => return (← BlockStateKey.getVar 10, ← BlockStateKey.getVar 10)

/-- **Everything the receiver computes from the bytes**: the plan and its template lanes, or why there
is none. -/
def receive (bs : ByteArray) : Except String (Plan × List Entry) := do
  let (steps, c) ← (getSteps.run bs).run {}
  let (B, L) ← BlockStateKey.receiveWith (fun B => batchLib ((B.acct 0).sto.map (·.touched.length)|>.getD 0) steps.length)
    (bs.extract c.pos bs.size)
  let P : Plan := ⟨B, steps⟩
  if P.okRest then pure (P, L) else throw "the batch's shape does not check"

/-- The receiver's circuit. -/
def batchKey (bs : ByteArray) : Except String Dsig.Compiler.SlabCall.Circuit :=
  (fun (P, L) => batchOf P L) <$> receive bs

theorem receive_ok {bs : ByteArray} {P : Plan} {L : List Entry} (h : receive bs = .ok (P, L)) :
    P.ok = true ∧ L = P.B.lanes := by
  unfold receive at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · next hr =>
      split at h
      · next hok =>
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := BlockStateKey.receiveWith_ok hr
        exact ⟨by simp only [Plan.ok, Bool.and_eq_true]; exact ⟨h1, hok⟩, h2⟩
      · cases h

/-- **The key from the bytes proves batches.** Whatever bytes a receiver is sent, a witness of the
circuit it computes from them gives `BatchOk` of the public words, for the plan the receiver
computed: a prover chooses no shape that the receiver does not check. -/
theorem batchKey_sound (bs : ByteArray) {c : Dsig.Compiler.SlabCall.Circuit} (h : batchKey bs = .ok c)
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : c.Sat pubIo w) :
    ∃ P L, receive bs = .ok (P, L) ∧ BatchOk P L w pubIo := by
  unfold batchKey at h
  cases hr : receive bs with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨P, L⟩ := r
    rw [hr] at h
    obtain ⟨hok, rfl⟩ := receive_ok hr
    simp only [Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact ⟨P, _, rfl, batch_sound P hok hsat⟩

#assert_std_axioms batchKey_sound

/-- The receiver's circuit is the circuit of the plan and lanes it computed from the bytes. -/
theorem batchKey_ok {bs : ByteArray} {c : Dsig.Compiler.SlabCall.Circuit} (h : batchKey bs = .ok c) :
    ∃ P L, receive bs = .ok (P, L) ∧ c = batchOf P L := by
  unfold batchKey at h
  cases hr : receive bs with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨P, L⟩ := r
    rw [hr] at h
    simp only [Functor.map, Except.map, Except.ok.injEq] at h
    exact ⟨P, L, rfl, h.symm⟩


/-! ## The batch between the tries Ethereum builds -/

theorem code_ne : code.size ≠ 0 := by decide +kernel

/-- A transfer moves only the token's storage: a state in which no present account is empty keeps
that, when the token holds WETH9's code. -/
theorem noEmpty_run1 {tok : Address} {st : State} (h : StateInv.NoEmpty st) (hc : (st.get tok).code = code)
    (t : Xfer) : StateInv.NoEmpty (run1 tok st t) ∧ ((run1 tok st t).get tok).code = code := by
  unfold run1
  refine ⟨fun a acc ha => ?_, by rw [State.get_set_self]; exact hc⟩
  rw [State.getElem?_set] at ha
  split at ha
  · split at ha
    · cases ha
    · cases ha
      intro he
      exact code_ne (by rw [← hc]; exact he.1)
  · exact h a acc ha

theorem noEmpty_runs (tok : Address) : ∀ (ts : List Xfer) (st : State), StateInv.NoEmpty st →
    (st.get tok).code = code → StateInv.NoEmpty (runs tok ts st)
  | [], _, h, _ => h
  | t :: ts, st, h, hc => noEmpty_runs tok ts _ (noEmpty_run1 h hc t).1 (noEmpty_run1 h hc t).2

/-- **What a receiver that accepts a batch's seventeen public words holds.** Whatever bytes `bs` a
receiver is sent, with the plan `P` and lanes `L` it computes from them (`receive bs`, whose circuit
is the key, `batchKey_ok`), a witness `w` of that circuit with public words `pubIo` gives the posted
words it holds (`postedOf w L`) with the public digest and the plan's count, and the openings its
words spell (`BlockS.openLog`, `BlockS.openB`, `BlockS.openA`), which are the trees of the plan with
hole references and leaves (`BlockS.Spells`), such that for every Ethereum state `st` in which no present account is empty (EIP-161) and
whose trie, the one Ethereum builds (`stateTrie`), has the public root before: the account at the
public address holds WETH9's deployed bytes, the posted transfers run those bytes to success, in
order, each on the storage the ones before left (`Weth9.Batch`), and the trie Ethereum builds of the
state with the token's storage so moved, everything else as it was (`runs`), has the public root
after; or two of the byte strings the statement hashes (both states' addresses, slots and codes,
`stateBytes`; the openings' and the state trie's nodes and the touched keys, `batchSeen`) have one
Keccak-256 digest.

What this leaves to the caller: who signed the transfers, their nonces and fees (the batch is the
token's frames, not whole transactions). -/
theorem batch_state (bs : ByteArray) {P : Plan} {L : List Entry} (hr : receive bs = .ok (P, L))
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64} (hsat : (batchOf P L).Sat pubIo w) :
    ∃ (f : Nat → BitVec 64) (m n : Nat) (Lg : List AcctLog) (Pb Pa : Node),
      f = postedOf w L ∧ m = P.m ∧ n = P.n ∧ Lg = P.B.openLog w ∧ Pb = P.B.openB w ∧ Pa = P.B.openA w ∧
      Posted f m n ∧ digestOf (chunksOf m n) f = pubBytes pubIo 3 ∧ pubIo.getD 16 0 = BitVec.ofNat 64 n ∧
      Opened (pubBytes pubIo 0) Pb Lg ∧ Closed Pb Pa Lg ∧ rootOf Pa = pubBytes pubIo 1 ∧ P.B.Spells Lg Pb Pa ∧
      ∀ st : State, StateInv.NoEmpty st → rootOf (stateTrie st) = pubBytes pubIo 0 →
        Clash (stateBytes st ++ stateBytes (runs (Sym.pubNat pubIo 2).toAddress (xfers f m n) st) ++
          batchSeen Lg Pb (stateTrie st) st (runs (Sym.pubNat pubIo 2).toAddress (xfers f m n) st)) ∨
        ((st.get (Sym.pubNat pubIo 2).toAddress).code = code ∧
          Batch (tokenStore st (Sym.pubNat pubIo 2).toAddress) (xfers f m n)
            (tokenStore (runs (Sym.pubNat pubIo 2).toAddress (xfers f m n) st) (Sym.pubNat pubIo 2).toAddress) ∧
          rootOf (stateTrie (runs (Sym.pubNat pubIo 2).toAddress (xfers f m n) st)) = pubBytes pubIo 1) := by
  obtain ⟨hok, rfl⟩ := receive_ok hr
  obtain ⟨f, m, n, Lg, Pb, Pa, hf, hm, hn', hLg, hPb, hPa, hp, hd, hn, ho, hcl, hr1, hsp, hall⟩ := batch_sound P hok hsat
  refine ⟨f, m, n, Lg, Pb, Pa, hf, hm, hn', hLg, hPb, hPa, hp, hd, hn, ho, hcl, hr1, hsp, fun st hne hr0 => ?_⟩
  by_cases nb : Clash (stateBytes st ++ stateBytes (runs (Sym.pubNat pubIo 2).toAddress (xfers f m n) st) ++
      batchSeen Lg Pb (stateTrie st) st (runs (Sym.pubNat pubIo 2).toAddress (xfers f m n) st))
  · exact .inl nb
  right
  have hH := holds_of st hne fun c => nb (c.mono fun x hx => List.mem_append_left _ (List.mem_append_left _ hx))
  rcases hall (stateTrie st) st hH hr0 with c | ⟨hcode, hB, _, hU⟩
  · exact absurd (c.mono fun x hx => List.mem_append_right _ hx) nb
  have hne' := noEmpty_runs _ (xfers f m n) st hne hcode
  exact ⟨hcode, hB, hU _ (holds_of _ hne' fun c =>
    nb (c.mono fun x hx => List.mem_append_left _ (List.mem_append_right _ hx)))⟩

#assert_std_axioms batch_state

#assert_std_axioms run1_store run1_acct run1_other runs_acct runs_other noLane_noPub emitRow_noPub emitRows_noPub chunksW_noPub
  digestW_noPub holdersW_noPub stepsW_noPub finalW_noPub batchBody_noPub flatMap_range4 chunksW_sound toBytes_inj holderWord_lt
  holder_toU256 set2_getD amt_val SlabSound.and' look_nodup batchBody_sound batchM_sound receive_ok batchKey_ok code_ne
  noEmpty_run1 noEmpty_runs

end Dreggference.Evm.Weth9BlockCircuit
