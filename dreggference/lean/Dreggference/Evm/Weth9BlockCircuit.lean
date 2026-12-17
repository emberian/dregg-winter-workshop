-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9Block
import Dreggference.Evm.TrieCall
import Dsig.Compiler.SlabKey
import Dsig.Compiler.SlabMerge

/-!
# A block of WETH9 transfers as one circuit whose shape is the block's

`Weth9Tx.txCircuit` proves one transfer: the execution path, both storage paths opened twice
(once to read, once to write), the token's account opened once, all between two state roots.
`blockCircuit P` proves a block of transfers between the state root before the block and the
state root after it, with each distinct storage slot opened once and the account once. Its shape
is a `BlockPlan`: the shapes of the distinct slots' storage paths (`TrieKey.UpdateK`, with the
byte lengths of each slot's word before and after the block), which two slots each transfer
reads and writes, and the account's path. Every node computes the plan from the block's calls,
the pre-state's storage paths and the block's execution, so the circuit is a function of public
code (`Dsig.Compiler.SlabKey.Canon`): `blockCanon` is that rewriting.

## Words

Public: the state root before (words 0-3) and after (4-7), then per slot the address of its
holder (four words, in slot order), then per transfer its call value, amount and the gas its call
starts with (twelve words): `8 + 4 * slots + 12 * transfers` words (`pubLen`). A transfer's twenty
call words (value, caller, amount, recipient, gas: `blockCall`) are its value, its sender's slot's
holder address, its amount, its recipient's slot's holder address and its gas, so two transfers
by one holder read the same address words. The state roots between transfers are not public.

Chosen by the prover, all allocated before any row, in this order:

1. per slot its storage slot (4 words) and its word before the block (4);
2. per transfer the two words it writes (sender's, then recipient's) and its returned word (12);
3. the storage roots before the first slot's write, between the writes, after the last
   (`4 * (slots + 1)`);
4. per slot the sixteen child digests of each level of its storage path (`64 * depth`);
5. the account's stub digests (`64 * levels`).

Every later word is defined by a row.

## Rows

1. Per transfer, the transfer path's rows (`Weth9Tx.pathBody transferSpec`) on 52 words that are
   all shared: the transfer's value, its sender's holder address, its amount, its recipient's
   holder address, the two slots' slot words, the *current* words of the two slots, the slot
   words again as the written keys, the two written words, the returned word. The current word
   of a slot is its word before the block until a transfer writes it, then that transfer's
   written word. No row links consecutive transfers: they read the same witness words. So each
   slot has one read (its word before the block, at the opened path) and one write (its last
   word). Each transfer also has the rows `Weth9.transfer_of_gas` needs on its own words: each
   written word differs from the word read and is not zero (`differW`), and its gas is at least
   `Weth9Tx.transferGas` (`atLeastW`). A word read is not zero because it is either a slot's word
   before the block, which its storage write says, or an earlier transfer's written word.
2. Per slot, its trie key (`Weth9Tx.slotKeyW`, Keccak-256 of the slot words), and one storage
   write (`TrieKey.updateBodyK`) from its word before the block to its last word, between
   consecutive storage roots. For every pair of slots the two trie keys differ
   (`Weth9Tx.keysDifferW`). That is quadratic in the number of distinct slots, which is fine for a
   block of a few holders; slots sorted by trie key with one comparison per neighbour would make
   it linear.
3. One account update (`TrieCircuit.acctBodyW`) between the two state roots, the account's
   storage root moving from the first storage root to the last.

What a block holds: each transfer is its own transaction, so it runs on storage as at its start
with both its slots cold. A transfer that empties a balance, pays an empty balance, moves zero or
pays itself has no witness.

## Statements

`block_facts`: a satisfying witness gives exactly the hypotheses of
`Weth9Block.chain_of_block` at the published state roots. `block_chain`: so it gives
`Weth9Block.Chain` of the block's call words between them, the statement a cycle receipt of the
same transfers proved one per step gives. `blockCanon`: the plan-to-key function as a
`SlabKey.Canon`, sound for every plan through `KeccakCall.liftKeccak_carries`.
-/

namespace Dreggference.Evm.Weth9BlockCircuit
open Jaune Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.Sym Dreggference.Evm.Weth9 Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
open Dreggference.Evm.Weth9Tx Dreggference.Evm.TrieKey
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false

/-! ## Words as values -/

/-- The value of little-endian words. -/
def nv (w : Nat → BitVec 64) (ws : List WWord) : Nat := natLE (ws.map (·.val w))

/-- The 32 bytes of four words. -/
def wb (w : Nat → BitVec 64) (ws : List WWord) : Raw := wordBytes w (ws.map (·.idx))

theorem nv_lt (w : Nat → BitVec 64) (ws : List WWord) (h : ws.length = 4) : nv w ws < 2 ^ 256 := by
  have := natLE_lt (ws.map (·.val w))
  simpa [nv, h] using this

theorem linsVal_nv (w : Nat → BitVec 64) (ws : List WWord) : linsVal w (ws.map (·.lin)) = nv w ws := by
  rw [linsVal_eq_natLE, nv, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact WWord.eval_lin x w

theorem pubNat_seg (w : Nat → BitVec 64) (ws : List WWord) (k : Nat) :
    pubNat (ws.map (·.val w)) k = nv w (seg ws (4 * k) 4) := by
  simp [pubNat, nv, seg, List.map_take, List.map_drop]

/-- `n` words: `ws` when it has `n` words. -/
def mkVec (n : Nat) (ws : List WWord) : WVec n :=
  ⟨(ws ++ List.replicate n default).take n, by simp⟩

theorem mkVec_words {n : Nat} {ws : List WWord} (h : ws.length = n) : (mkVec n ws).words = ws := by
  subst h
  simp [mkVec]

/-- Group `k` of a list made of groups of four. -/
theorem seg_flatten : ∀ (gs : List (List WWord)), (∀ g ∈ gs, g.length = 4) →
    ∀ k, seg gs.flatten (4 * k) 4 = gs.getD k []
  | [], _, k => by simp [seg]
  | g :: gs, h, 0 => by
    have hg : g.length = 4 := h g List.mem_cons_self
    simp [seg, List.take_append_of_le_length (show 4 ≤ g.length by omega), List.take_of_length_le (show g.length ≤ 4 by omega)]
  | g :: gs, h, k + 1 => by
    have hg : g.length = 4 := h g List.mem_cons_self
    have ih := seg_flatten gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')) k
    simp only [seg, List.flatten_cons, List.getD_cons_succ] at ih ⊢
    rw [show 4 * (k + 1) = g.length + 4 * k by omega, List.drop_length_add_append]
    exact ih

theorem flatten_length4 : ∀ (gs : List (List WWord)), (∀ g ∈ gs, g.length = 4) →
    gs.flatten.length = 4 * gs.length
  | [], _ => rfl
  | g :: gs, h => by
    have hg : g.length = 4 := h g List.mem_cons_self
    simp only [List.flatten_cons, List.length_append, List.length_cons, hg,
      flatten_length4 gs (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    omega

/-- Groups of `k` words, `n` of them. -/
def groupsOf (k : Nat) : Nat → List WWord → List (List WWord)
  | 0, _ => []
  | n + 1, ws => ws.take k :: groupsOf k n (ws.drop k)

theorem groupsOf_length (k : Nat) : ∀ (n : Nat) (ws : List WWord), (groupsOf k n ws).length = n
  | 0, _ => rfl
  | n + 1, ws => by simp [groupsOf, groupsOf_length k n]

theorem groupsOf_mem (k : Nat) : ∀ (n : Nat) (ws : List WWord), ws.length = k * n →
    ∀ g ∈ groupsOf k n ws, g.length = k
  | 0, _, _, g, hg => by simp [groupsOf] at hg
  | n + 1, ws, hl, g, hg => by
    simp only [groupsOf, List.mem_cons] at hg
    rcases hg with rfl | hg
    · simp [hl, Nat.mul_succ]
    · exact groupsOf_mem k n (ws.drop k) (by simp [hl, Nat.mul_succ]) g hg

/-! ## The plan -/

/-- A block's shape: one storage-path shape per distinct slot it touches (with the byte lengths
of the slot's word before the block and after it), per transfer the indices of its sender's and
its recipient's slot, and the token's account path. -/
structure BlockPlan where
  slots : List TrieKey.UpdateK
  steps : List (Nat × Nat)
  acct : AcctUpdate
  deriving Repr

def BlockPlan.ok (P : BlockPlan) : Bool :=
  P.slots.all (·.ok) && P.acct.ok && P.acct.key.length == 64 && P.acct.key.all (· < 16) &&
    !P.steps.isEmpty &&
    P.steps.all fun t => decide (t.1 < P.slots.length) && decide (t.2 < P.slots.length) && t.1 != t.2

structure BlockPlan.Ok (P : BlockPlan) : Prop where
  slots : ∀ U ∈ P.slots, U.ok = true
  acct : P.acct.ok = true
  keyLen : P.acct.key.length = 64
  keyNibs : Nibs P.acct.key
  steps : P.steps ≠ []
  idx : ∀ t ∈ P.steps, t.1 < P.slots.length ∧ t.2 < P.slots.length ∧ t.1 ≠ t.2

theorem BlockPlan.ok_iff (P : BlockPlan) (h : P.ok = true) : P.Ok := by
  simp only [BlockPlan.ok, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hs, ha⟩, hk⟩, hn⟩, hne⟩, hidx⟩ := h
  exact ⟨hs, ha, hk, hn, hne, fun t ht => ⟨(hidx t ht).1.1, (hidx t ht).1.2, (hidx t ht).2⟩⟩

/-- The words of the slots' storage paths' child digests. -/
def stubLen (us : List TrieKey.UpdateK) : Nat := (us.map fun U => 64 * U.shape.length).sum

/-! ## The circuit -/

/-- The twenty call words of a transfer from the holder with address words `fa` to the holder
with `fb`: its value (`vo`'s first four words), `fa`, its amount (`vo`'s next four), `fb`, the gas
its call starts with (`vo`'s last four). -/
def callGroups (vo fa fb : List WWord) : List (List WWord) := [vo.take 4, fa, seg vo 4 4, fb, seg vo 8 4]

/-- The 52 words of one transfer's execution, in `transferSpec`'s thirteen groups: the call words
(value, caller, amount, recipient), the sender's and the recipient's slot, the two words read,
the two written keys and words, the returned word. -/
def exGroups (vo fa fb sa sb ca cb oa ob rt : List WWord) : List (List WWord) :=
  [vo.take 4, fa, seg vo 4 4, fb, sa, sb, ca, cb, sa, oa, sb, ob, rt]

/-- The transfers' rows. `addr` holds each slot's holder address words and `slotA` its slot
words; `vo` and `out` are the remaining value, amount and gas words and written words; `cur`
holds each slot's current word. Per transfer: the path's rows, each written word differs from
the word read and is not zero, and the gas is at least `Weth9Tx.transferGas`. Returns the slots'
words after the last transfer. -/
def stepsW (addr slotA : Array (List WWord)) :
    List WWord → List WWord → List (Nat × Nat) → Array (List WWord) → SlabM (Array (List WWord))
  | _, _, [], cur => pure cur
  | vo, out, (a, b) :: ss, cur => do
    let _ ← pathBody transferSpec (mkVec _ (exGroups vo (addr.getD a []) (addr.getD b [])
      (slotA.getD a []) (slotA.getD b []) (cur.getD a []) (cur.getD b []) (out.take 4) (seg out 4 4)
      (seg out 8 4)).flatten)
    differW ((out.take 4).map (·.lin)) ((cur.getD a []).map (·.lin))
    differW ((seg out 4 4).map (·.lin)) ((cur.getD b []).map (·.lin))
    differW ((out.take 4).map (·.lin)) (constLins 0)
    differW ((seg out 4 4).map (·.lin)) (constLins 0)
    atLeastW ((seg vo 8 4).map (·.lin)) transferGas
    stepsW addr slotA (vo.drop 12) (out.drop 12) ss
      ((cur.setIfInBounds a (out.take 4)).setIfInBounds b (seg out 4 4))

/-- The slots' rows: each slot's trie key and its one storage write, between consecutive storage
roots `sr`; `st` are the remaining child digests. Returns the trie keys. -/
def slotsW (slotA cur0 fin : Array (List WWord)) :
    List WWord → List WWord → List TrieKey.UpdateK → Nat → SlabM (List (WVec 4))
  | _, _, [], _ => pure []
  | sr, st, U :: us, j => do
    let kw ← slotKeyW (slotA.getD j [])
    updateBodyK U (mkVec 16 [sr.take 4, seg sr 4 4, cur0.getD j [], fin.getD j []].flatten) kw
      (mkVec _ (st.take (64 * U.shape.length)))
    let ks ← slotsW slotA cur0 fin (sr.drop 4) (st.drop (64 * U.shape.length)) us (j + 1)
    pure (kw :: ks)

/-- Rows saying `k`'s trie key differs from each of `ks`'. -/
def differOne (k : WVec 4) : List (WVec 4) → SlabM Unit
  | [] => pure ()
  | k' :: ks => do keysDifferW k k'; differOne k ks

/-- Rows saying the trie keys are pairwise different. -/
def differAll : List (WVec 4) → SlabM Unit
  | [] => pure ()
  | k :: ks => do differOne k ks; differAll ks

/-- The public words: the two state roots, each slot's holder address, each transfer's value,
amount and gas. -/
def pubLen (P : BlockPlan) : Nat := 8 + 4 * P.slots.length + 12 * P.steps.length

/-- The rows after the public words. -/
def blockBody (P : BlockPlan) (pub : WVec (pubLen P)) : SlabM Unit := do
  let sw ← allocPrivVec (8 * P.slots.length)
  let ow ← allocPrivVec (12 * P.steps.length)
  let sr ← allocPrivVec (4 * (P.slots.length + 1))
  let stS ← allocPrivVec (stubLen P.slots)
  let stT ← allocPrivVec (64 * P.acct.levels.length)
  let fin ← stepsW (groupsOf 4 P.slots.length (pub.words.drop 8)).toArray
    ((groupsOf 8 P.slots.length sw.words).map (·.take 4)).toArray
    (pub.words.drop (8 + 4 * P.slots.length)) ow.words P.steps ((groupsOf 8 P.slots.length sw.words).map (·.drop 4)).toArray
  let ks ← slotsW ((groupsOf 8 P.slots.length sw.words).map (·.take 4)).toArray
    ((groupsOf 8 P.slots.length sw.words).map (·.drop 4)).toArray fin sr.words stS.words P.slots 0
  differAll ks
  acctBodyW P.acct (mkVec 16 [pub.words.take 4, seg pub.words 4 4, sr.words.take 4,
    seg sr.words (4 * P.slots.length) 4].flatten) stT

def blockM (P : BlockPlan) : SlabM (WVec (pubLen P)) := do
  let pub ← allocPubVec (pubLen P)
  blockBody P pub
  return pub

def blockCircuit (P : BlockPlan) : SlabCircuit := SlabM.build (blockM P)

/-! ## No public words after the first -/

theorem stepsW_noPub (addr slotA : Array (List WWord)) : ∀ (vo out : List WWord) (ss : List (Nat × Nat))
    (cur : Array (List WWord)), NoPub (stepsW addr slotA vo out ss cur)
  | _, _, [], _ => NoPub.pure _
  | _, _, (_, _) :: ss, _ =>
    NoPub.bind (pathBody_noPub _ _) fun _ => NoPub.bind (differW_noPub _ _) fun _ =>
      NoPub.bind (differW_noPub _ _) fun _ => NoPub.bind (differW_noPub _ _) fun _ =>
      NoPub.bind (differW_noPub _ _) fun _ => NoPub.bind (atLeastW_noPub _ _) fun _ =>
      stepsW_noPub addr slotA _ _ ss _

theorem slotsW_noPub (slotA cur0 fin : Array (List WWord)) : ∀ (sr st : List WWord)
    (us : List TrieKey.UpdateK) (j : Nat), NoPub (slotsW slotA cur0 fin sr st us j)
  | _, _, [], _ => NoPub.pure _
  | _, _, _ :: us, _ =>
    NoPub.bind (slotKeyW_noPub _) fun _ => NoPub.bind (updateBodyK_noPub _ _ _ _) fun _ =>
      NoPub.bind (slotsW_noPub slotA cur0 fin _ _ us _) fun _ => NoPub.pure _

theorem differOne_noPub (k : WVec 4) : ∀ ks : List (WVec 4), NoPub (differOne k ks)
  | [] => NoPub.pure _
  | _ :: ks => NoPub.bind (keysDifferW_noPub _ _) fun _ => differOne_noPub k ks

theorem differAll_noPub : ∀ ks : List (WVec 4), NoPub (differAll ks)
  | [] => NoPub.pure _
  | k :: ks => NoPub.bind (differOne_noPub k ks) fun _ => differAll_noPub ks

theorem blockBody_noPub (P : BlockPlan) (pub : WVec (pubLen P)) : NoPub (blockBody P pub) := by
  unfold blockBody
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (NoPub.of (allocPrivVec_pubIoRev _)) fun _ => ?_
  refine NoPub.bind (stepsW_noPub _ _ _ _ _ _) fun _ => ?_
  refine NoPub.bind (slotsW_noPub _ _ _ _ _ _ _) fun _ => ?_
  refine NoPub.bind (differAll_noPub _) fun _ => ?_
  exact acctBodyW_noPub _ _ _

/-! ## The transfers -/

/-- The block's transfers as `Weth9Block.Step`s: slot indices, call words, written words. -/
def semSteps (w : Nat → BitVec 64) (addr : Array (List WWord)) :
    List WWord → List WWord → List (Nat × Nat) → List Weth9Block.Step
  | _, _, [] => []
  | vo, out, (a, b) :: ss =>
    ⟨a, b, ((callGroups vo (addr.getD a []) (addr.getD b [])).flatten).map (·.val w), nv w (out.take 4),
      nv w (seg out 4 4)⟩ :: semSteps w addr (vo.drop 12) (out.drop 12) ss

theorem semSteps_length (w : Nat → BitVec 64) (addr : Array (List WWord)) :
    ∀ (vo out : List WWord) (ss : List (Nat × Nat)), (semSteps w addr vo out ss).length = ss.length
  | _, _, [] => rfl
  | _, _, (_, _) :: ss => by simp [semSteps, semSteps_length w addr _ _ ss]

theorem semSteps_calls (w : Nat → BitVec 64) (addr : Array (List WWord)) :
    ∀ (vo out : List WWord) (ss : List (Nat × Nat)),
    (semSteps w addr vo out ss).map (·.call) = (List.range ss.length).map fun i =>
      ((callGroups (vo.drop (12 * i)) (addr.getD (ss.getD i (0, 0)).1 [])
        (addr.getD (ss.getD i (0, 0)).2 [])).flatten).map (·.val w)
  | _, _, [] => rfl
  | vo, out, (a, b) :: ss => by
    simp only [semSteps, List.map_cons, List.length_cons, List.range_succ_eq_map, List.map_map,
      semSteps_calls w addr (vo.drop 12) (out.drop 12) ss, Nat.mul_zero, List.drop_zero]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.drop_drop, List.getD_cons_succ]
    congr 4
    omega

theorem upd_getD (cur : Array (List WWord)) (a b j : Nat) (oa ob : List WWord) (ha : a < cur.size)
    (hb : b < cur.size) :
    ((cur.setIfInBounds a oa).setIfInBounds b ob).getD j [] =
      if j = b then ob else if j = a then oa else cur.getD j [] := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Array.size_setIfInBounds]
  by_cases h1 : b = j
  · subst h1; simp [hb]
  · by_cases h2 : a = j
    · subst h2; simp [h1, Ne.symm h1, ha]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem callGroups_len (vo fa fb : List WWord) (hv : 12 ≤ vo.length) (ha : fa.length = 4)
    (hb : fb.length = 4) : ∀ g ∈ callGroups vo fa fb, g.length = 4 := by
  intro g hg
  simp only [callGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h <;> subst h <;>
    first | assumption | exact seg_length _ _ _ (by omega) | (simp; omega)

theorem exGroups_len (vo fa fb sa sb ca cb oa ob rt : List WWord) (hv : 8 ≤ vo.length)
    (h0 : fa.length = 4) (h0' : fb.length = 4)
    (h1 : sa.length = 4) (h2 : sb.length = 4) (h3 : ca.length = 4) (h4 : cb.length = 4)
    (h5 : oa.length = 4) (h6 : ob.length = 4) (h7 : rt.length = 4) :
    ∀ g ∈ exGroups vo fa fb sa sb ca cb oa ob rt, g.length = 4 := by
  intro g hg
  simp only [exGroups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    first | assumption | exact seg_length _ _ _ (by omega) | (simp; omega)

theorem nv_ne (w : Nat → BitVec 64) (xs ys : List WWord) (hl : xs.length = ys.length)
    (hd : (xs.map (·.lin)).map (·.eval w) ≠ (ys.map (·.lin)).map (·.eval w)) : nv w xs ≠ nv w ys := by
  intro he
  apply hd
  simp only [List.map_map, Function.comp_def, WWord.eval_lin]
  exact natLE_inj (by simp [hl]) he

theorem nv_ne_zero (w : Nat → BitVec 64) (xs : List WWord) (hl : xs.length = 4)
    (hd : (xs.map (·.lin)).map (·.eval w) ≠ (constLins 0).map (·.eval w)) : nv w xs ≠ 0 := by
  intro h0
  apply hd
  rw [← linsVal_nv] at h0
  have hz := (linsVal_eq_zero w _).1 h0
  obtain ⟨a, b, c, d, rfl⟩ := four hl
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hz
  simp [constLins, eval_const, eval_zero, hz]

/-- **The transfers' rows run each transfer on the words the transfers before it left.** For
every list `slots` whose slot words are the slot words the rows read, whose slots' words are
distinct, and whose words before the block (`cv`) are not zero, each transfer's execution
relation (`Weth9Block.Runs`, the conclusion of `Weth9.transfer_of_gas`) holds on the slots'
current words, which start at `cv` and move as `Weth9Block.Step.apply` says; and the words
returned are the slots' words after the last transfer. -/
theorem stepsW_sound (w : Nat → BitVec 64) (addr slotA : Array (List WWord)) (m : Nat)
    (had : ∀ j < m, (addr.getD j []).length = 4) (hsl : ∀ j < m, (slotA.getD j []).length = 4) :
    ∀ (ss : List (Nat × Nat)) (call out : List WWord) (cur : Array (List WWord)) (cv : Nat → Nat),
      (∀ t ∈ ss, t.1 < m ∧ t.2 < m ∧ t.1 ≠ t.2) → 12 * ss.length ≤ call.length →
      12 * ss.length ≤ out.length → cur.size = m →
      (∀ j < m, (cur.getD j []).length = 4 ∧ nv w (cur.getD j []) = cv j) →
      SlabSound w (stepsW addr slotA call out ss cur) (fun fin =>
        (∀ slots : List Weth9Block.Slot, slots.length = m →
          (∀ j < m, Weth9Block.slotAt slots j = nv w (slotA.getD j [])) →
          (∀ i j, i < m → j < m → i ≠ j → nv w (slotA.getD i []) ≠ nv w (slotA.getD j [])) →
          (∀ j < m, cv j ≠ 0) →
          Weth9Block.StepsRun slots cv (semSteps w addr call out ss)) ∧
        fin.size = m ∧ ∀ j < m, (fin.getD j []).length = 4 ∧
          nv w (fin.getD j []) = Weth9Block.after cv (semSteps w addr call out ss) j)
  | [], _, _, cur, _, _, _, _, hsz, hinv =>
    SlabSound.pure w cur ⟨fun _ _ _ _ _ => trivial, hsz, fun j hj => hinv j hj⟩
  | (a, b) :: ss, call, out, cur, cv, hidx, hcl, hol, hsz, hinv => by
    obtain ⟨ha, hb, hab⟩ := hidx (a, b) List.mem_cons_self
    simp only [List.length_cons] at hcl hol
    have hoa : (out.take 4).length = 4 := by simp; omega
    have hob : (seg out 4 4).length = 4 := seg_length _ _ _ (by omega)
    have hg4 := exGroups_len call (addr.getD a []) (addr.getD b []) (slotA.getD a []) (slotA.getD b [])
      (cur.getD a []) (cur.getD b []) (out.take 4) (seg out 4 4) (seg out 8 4) (by omega) (had a ha)
      (had b hb) (hsl a ha) (hsl b hb) (hinv a ha).1 (hinv b hb).1 hoa hob (seg_length _ _ _ (by omega))
    have hcg := callGroups_len call (addr.getD a []) (addr.getD b []) (by omega) (had a ha) (had b hb)
    generalize hgs : exGroups call (addr.getD a []) (addr.getD b []) (slotA.getD a []) (slotA.getD b [])
      (cur.getD a []) (cur.getD b []) (out.take 4) (seg out 4 4) (seg out 8 4) = gs at hg4
    have hexl : gs.flatten.length = transferSpec.size := by
      rw [flatten_length4 gs hg4, transferSpec_size, ← hgs]; rfl
    have hp : ∀ k, pubNat (gs.flatten.map (·.val w)) k = nv w (gs.getD k []) := fun k => by
      rw [pubNat_seg, seg_flatten gs hg4]
    have hcall : ∀ k, pubNat (((callGroups call (addr.getD a []) (addr.getD b [])).flatten).map (·.val w)) k =
        nv w ((callGroups call (addr.getD a []) (addr.getD b [])).getD k []) :=
      fun k => by rw [pubNat_seg, seg_flatten _ hcg]
    have hgl : ((seg call 8 4).map (·.lin)).length = 4 := by simp [seg_length _ _ _ (show 8 + 4 ≤ call.length by omega)]
    unfold stepsW
    rw [hgs]
    apply (SlabSound.forall_imp fun env hyp =>
      lowerPath_body_sound w transferSpec transferSpec_ok (mkVec _ gs.flatten) env hyp).step
    intro _ hpath
    apply (differW_sound w _ _).step; intro _ hdA
    apply (differW_sound w _ _).step; intro _ hdB
    apply (differW_sound w _ _).step; intro _ hzA
    apply (differW_sound w _ _).step; intro _ hzB
    apply (atLeastW_sound w _ hgl transferGas (by decide)).step; intro _ hgasC
    rw [mkVec_words hexl] at hpath
    subst hgs
    have hnzA : nv w (out.take 4) ≠ 0 := nv_ne_zero w _ hoa hzA
    have hnzB : nv w (seg out 4 4) ≠ 0 := nv_ne_zero w _ hob hzB
    have hcur : ∀ j < m, ((((cur.setIfInBounds a (out.take 4)).setIfInBounds b (seg out 4 4)).getD j []).length = 4 ∧
        nv w (((cur.setIfInBounds a (out.take 4)).setIfInBounds b (seg out 4 4)).getD j []) =
          Weth9Block.Step.apply ⟨a, b, ((callGroups call (addr.getD a []) (addr.getD b [])).flatten).map (·.val w),
            nv w (out.take 4), nv w (seg out 4 4)⟩ cv j) := by
      intro j hj
      rw [upd_getD cur a b j _ _ (hsz ▸ ha) (hsz ▸ hb)]
      simp only [Weth9Block.Step.apply]
      by_cases h1 : j = b
      · simp [h1, hob]
      · by_cases h2 : j = a
        · subst h2; simp [h1, hoa]
        · simpa [h1, h2] using hinv j hj
    refine (stepsW_sound w addr slotA m had hsl ss (call.drop 12) (out.drop 12) _ _
      (fun t ht => hidx t (List.mem_cons_of_mem _ ht)) (by simp; omega) (by simp; omega)
      (by simp [hsz]) hcur).weaken fun fin ⟨hrun, hfs, hfin⟩ =>
        ⟨fun slots hlen hat hdis hnz => ?_, hfs, hfin⟩
    have hnz' : ∀ j < m, Weth9Block.Step.apply ⟨a, b, ((callGroups call (addr.getD a [])
        (addr.getD b [])).flatten).map (·.val w), nv w (out.take 4), nv w (seg out 4 4)⟩ cv j ≠ 0 := by
      intro j hj
      simp only [Weth9Block.Step.apply]
      split
      · exact hnzB
      · split
        · exact hnzA
        · exact hnz j hj
    refine ⟨hlen ▸ ha, hlen ▸ hb, hab, nv_lt w _ hoa, nv_lt w _ hob, ?_, hrun slots hlen hat hdis hnz'⟩
    intro ctx hcode args hargs hcd hpr hnet hsen hstat s hs hm hvalue hcaller hwad hto hG hreadA hreadB
      hoA hoB hwA hwB
    have e4 : pubNat _ 4 = Weth9Block.slotAt slots a := (hp 4).trans (hat a ha).symm
    have e5 : pubNat _ 5 = Weth9Block.slotAt slots b := (hp 5).trans (hat b hb).symm
    have e6 : pubNat _ 6 = cv a := (hp 6).trans (hinv a ha).2
    have e7 : pubNat _ 7 = cv b := (hp 7).trans (hinv b hb).2
    have e8 : pubNat _ 8 = Weth9Block.slotAt slots a := (hp 8).trans (hat a ha).symm
    have e10 : pubNat _ 10 = Weth9Block.slotAt slots b := (hp 10).trans (hat b hb).symm
    have la : Weth9Block.slotAt slots a < 2 ^ 256 := (hat a ha) ▸ nv_lt w _ (hsl a ha)
    have lb : Weth9Block.slotAt slots b < 2 ^ 256 := (hat b hb) ▸ nv_lt w _ (hsl b hb)
    have hkeys : Nat.toU256 (pubNat (List.map (·.val w) (exGroups call (addr.getD a []) (addr.getD b []) (slotA.getD a []) (slotA.getD b [])
        (cur.getD a []) (cur.getD b []) (out.take 4) (seg out 4 4) (seg out 8 4)).flatten) 5) ≠
        Nat.toU256 (pubNat (List.map (·.val w) (exGroups call (addr.getD a []) (addr.getD b []) (slotA.getD a []) (slotA.getD b [])
        (cur.getD a []) (cur.getD b []) (out.take 4) (seg out 4 4) (seg out 8 4)).flatten) 4) := by
      rw [e5, e4]
      intro h
      apply hdis b a hb ha (Ne.symm hab)
      rw [← hat b hb, ← hat a ha, ← U256.toNat_toU256_of_lt lb, ← U256.toNat_toU256_of_lt la, h]
    have hgas : 8662 + 2100 + 2100 ≤ s.machine.gasLeft := by
      rw [hG, hcall 4]
      rw [linsVal_nv] at hgasC
      exact hgasC
    obtain ⟨e', hrun', hst, hgl', href⟩ := transfer_of_gas
      (exGroups call (addr.getD a []) (addr.getD b []) (slotA.getD a []) (slotA.getD b [])
        (cur.getD a []) (cur.getD b []) (out.take 4) (seg out 4 4) (seg out 8 4)).flatten hexl _ rfl hpath ctx hcode args hargs hcd s hs hm
      ((hp 0).trans ((hcall 0).symm.trans hvalue))
      ((hp 1).trans ((hcall 1).symm.trans hcaller))
      ((hp 2).trans ((hcall 2).symm.trans hwad))
      ((hp 3).trans ((hcall 3).symm.trans hto))
      (by rw [e4, e6]; exact hreadA) (by rw [e5, e7]; exact hreadB) hpr hnet hsen hstat hkeys
      ((hp 8).trans (hp 4).symm) ((hp 10).trans (hp 5).symm)
      (by rw [e4]; exact hoA) (by rw [e5]; exact hoB)
      (by rw [e6]; exact hnz a ha) (by rw [e7]; exact hnz b hb)
      (by rw [hp 9, hp 6]; exact nv_ne w _ _ (hoa.trans (hinv a ha).1.symm) hdA)
      (by rw [hp 11, hp 7]; exact nv_ne w _ _ (hob.trans (hinv b hb).1.symm) hdB)
      (by rw [hp 9]; exact hnzA) (by rw [hp 11]; exact hnzB) 2100 2100
      (by rw [e4, hwA]; rfl) (by rw [e5, hwB]; rfl) hgas
    refine ⟨e', hrun', ?_, ?_, href⟩
    · rw [hst, e8, e10, hp 9, hp 11]
      rfl
    · rw [hgl', hG]
      rfl

/-! ## The slots -/

/-- Slot `j` as `Weth9Block.Slot`: its slot words, its word before the block, its word after. -/
def slotOf (w : Nat → BitVec 64) (slotA cur0 fin : Array (List WWord)) (j : Nat) : Weth9Block.Slot :=
  ⟨nv w (slotA.getD j []), nv w (cur0.getD j []), nv w (fin.getD j [])⟩

/-- `f j, f (j + 1), ..., f (j + k - 1)`. -/
def slotsFrom (f : Nat → Weth9Block.Slot) : Nat → Nat → List Weth9Block.Slot
  | _, 0 => []
  | j, k + 1 => f j :: slotsFrom f (j + 1) k

theorem slotsFrom_length (f : Nat → Weth9Block.Slot) : ∀ j k, (slotsFrom f j k).length = k
  | _, 0 => rfl
  | j, k + 1 => by simp [slotsFrom, slotsFrom_length f (j + 1) k]

theorem slotsFrom_getElem (f : Nat → Weth9Block.Slot) : ∀ (j k i : Nat) (hi : i < (slotsFrom f j k).length),
    (slotsFrom f j k)[i] = f (j + i)
  | _, 0, _, hi => by simp [slotsFrom] at hi
  | j, k + 1, 0, _ => by simp [slotsFrom]
  | j, k + 1, i + 1, hi => by
    simp only [slotsFrom, List.getElem_cons_succ]
    rw [slotsFrom_getElem f (j + 1) k i (by simp [slotsFrom] at hi; simpa [slotsFrom_length] using hi)]
    congr 1; omega

theorem slotsFrom_getD (f : Nat → Weth9Block.Slot) (j k i : Nat) (hi : i < k) :
    (slotsFrom f j k).getD i default = f (j + i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [slotsFrom_length]; exact hi),
    Option.getD_some, slotsFrom_getElem]

theorem slotsFrom_mem (f : Nat → Weth9Block.Slot) (j k : Nat) (s : Weth9Block.Slot)
    (hs : s ∈ slotsFrom f j k) : ∃ i, i < k ∧ s = f (j + i) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  exact ⟨i, by rwa [slotsFrom_length] at hi, slotsFrom_getElem f j k i hi⟩

theorem flat4 (a b c d : List WWord) (ha : a.length = 4) (hb : b.length = 4) (hc : c.length = 4)
    (hd : d.length = 4) :
    [a, b, c, d].flatten.length = 16 ∧ [a, b, c, d].flatten.take 4 = a ∧
      ([a, b, c, d].flatten.drop 4).take 4 = b ∧ ([a, b, c, d].flatten.drop 8).take 4 = c ∧
      ([a, b, c, d].flatten.drop 12).take 4 = d := by
  have hg : ∀ g ∈ [a, b, c, d], g.length = 4 := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> assumption
  have h := seg_flatten _ hg
  exact ⟨by rw [flatten_length4 _ hg]; rfl, by simpa [seg] using h 0, by simpa [seg] using h 1,
    by simpa [seg] using h 2, by simpa [seg] using h 3⟩

/-- The trie key the rows compute from four slot words is the slot's key. -/
theorem key_of (w : Nat → BitVec 64) (ws : List WWord) (hl : ws.length = 4) (kw : WVec 4)
    (h : wordBytes w kw.indices = kec (u256Of ((ws.map (·.lin)).map (·.eval w))).toBytes) :
    keyNibs (wordBytes w kw.indices) = slotKey (nv w ws) := by
  have hx : (u256Of ((ws.map (·.lin)).map (·.eval w))).toNat = nv w ws :=
    ((holds_u256Of w _ (by simp [hl])).2).symm.trans (linsVal_nv w ws)
  rw [h, ← TrieKey.slotKey_eq, hx]

/-- **The slots' rows write each slot once, in order, between consecutive storage roots.** -/
theorem slotsW_sound (w : Nat → BitVec 64) (slotA cur0 fin : Array (List WWord)) :
    ∀ (us : List TrieKey.UpdateK) (sr st : List WWord) (j : Nat), (∀ U ∈ us, U.ok = true) →
      4 * (us.length + 1) ≤ sr.length →
      (∀ i < us.length, (slotA.getD (j + i) []).length = 4 ∧ (cur0.getD (j + i) []).length = 4 ∧
        (fin.getD (j + i) []).length = 4) →
      SlabSound w (slotsW slotA cur0 fin sr st us j) (fun ks =>
        Weth9Block.Writes (wb w (sr.take 4)) (slotsFrom (slotOf w slotA cur0 fin) j us.length)
          (wb w ((sr.drop (4 * us.length)).take 4)) ∧
        ks.length = us.length ∧
        (∀ i (hi : i < ks.length), keyNibs (wordBytes w ks[i].indices) = slotKey (nv w (slotA.getD (j + i) []))) ∧
        ∀ i < us.length, nv w (cur0.getD (j + i) []) ≠ 0)
  | [], sr, _, _, _, _, _ => SlabSound.pure w _ ⟨rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | U :: us, sr, st, j, hU, hsr, hl => by
    simp only [List.length_cons] at hsr
    obtain ⟨hl1, hl2, hl3⟩ := hl 0 (by simp)
    simp only [Nat.add_zero] at hl1 hl2 hl3
    unfold slotsW
    apply (slotKeyW_sound w _ hl1).step; intro kw hkw
    have hK := key_of w _ hl1 kw hkw
    apply (updateBodyK_sound w U (hU U List.mem_cons_self) _ kw _).step; intro _ hupd
    apply (slotsW_sound w slotA cur0 fin us (sr.drop 4) (st.drop (64 * U.shape.length)) (j + 1)
      (fun U' hU' => hU U' (List.mem_cons_of_mem _ hU')) (by simp; omega)
      (fun i hi => by
        have := hl (i + 1) (by simp; omega)
        rwa [show j + (i + 1) = j + 1 + i by omega] at this)).step
    intro ks ⟨hW, hlen, hks, hnz⟩
    have h4 : (sr.take 4).length = 4 := by simp; omega
    have h4' : (seg sr 4 4).length = 4 := seg_length _ _ _ (by omega)
    obtain ⟨hL, t0, t1, t2, t3⟩ := flat4 _ _ _ _ h4 h4' hl2 hl3
    obtain ⟨P, P', hwf, hst, hr, hg, hs, hr', hz0, -⟩ := hupd
    rw [mkVec_words hL] at hr hg hs hr' hz0
    simp only [chunk, show 4 * 2 = 8 from rfl, show 4 * 3 = 12 from rfl] at hg hs hz0
    rw [t0] at hr; rw [t1] at hr'; rw [t2, linsVal_nv] at hg hz0; rw [t3, linsVal_nv] at hs
    rw [hK] at hg hs
    refine SlabSound.pure w _ ⟨?_, by simp [hlen], fun i hi => ?_, fun i hi => ?_⟩
    · refine ⟨wb w (seg sr 4 4), fun ST hST hSv hSr => ?_, ?_⟩
      · obtain ⟨hk64, hkn⟩ := Weth9Block.slotKey_shape (nv w (slotA.getD j []))
        rcases write_root hwf hst hST hSv (hr.trans hSr.symm) hk64 hkn hg hs with hc | ⟨hget, hroot⟩
        · exact .inl hc
        · exact .inr ⟨hget, fun V hV hVg => (hroot V hV hVg).trans hr'⟩
      · have e : (sr.drop 4).drop (4 * us.length) = sr.drop (4 * (us.length + 1)) := by
          rw [List.drop_drop]; congr 1; omega
        simp only [List.length_cons]
        rw [← e]
        exact hW
    · cases i with
      | zero => exact hK
      | succ i =>
        have := hks i (by simpa using hi)
        rw [show j + 1 + i = j + (i + 1) by omega] at this
        exact this
    · cases i with
      | zero => exact hz0
      | succ i =>
        have := hnz i (by simp at hi; omega)
        rw [show j + 1 + i = j + (i + 1) by omega] at this
        exact this

/-- The rows of `differOne k ks` say `k`'s key bytes differ from each of `ks`'. -/
theorem differOne_sound (w : Nat → BitVec 64) (k : WVec 4) : ∀ ks : List (WVec 4),
    SlabSound w (differOne k ks) (fun _ => ∀ k' ∈ ks, wordBytes w k.indices ≠ wordBytes w k'.indices)
  | [] => SlabSound.pure w () fun _ h => absurd h List.not_mem_nil
  | k' :: ks => by
    unfold differOne
    apply (keysDifferW_sound w k k').step; intro _ h1
    refine (differOne_sound w k ks).weaken fun _ h2 k'' hk => ?_
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h1
    · exact h2 k'' hk

theorem differAll_sound (w : Nat → BitVec 64) : ∀ ks : List (WVec 4),
    SlabSound w (differAll ks) (fun _ => ks.Pairwise fun a b => wordBytes w a.indices ≠ wordBytes w b.indices)
  | [] => SlabSound.pure w () List.Pairwise.nil
  | k :: ks => by
    unfold differAll
    apply (differOne_sound w k ks).step; intro _ h1
    exact (differAll_sound w ks).weaken fun _ h2 => List.pairwise_cons.2 ⟨h1, h2⟩

/-! ## The block -/

/-- The call words of transfer `i` of the block `P` in the public words `pubIo`: its value, the
address of its sender's slot's holder, its amount, the address of its recipient's slot's
holder. -/
def blockCall (P : BlockPlan) (pubIo : List (BitVec 64)) (i : Nat) : List (BitVec 64) :=
  (pubIo.drop (8 + 4 * P.slots.length + 12 * i)).take 4 ++
    (pubIo.drop (8 + 4 * (P.steps.getD i (0, 0)).1)).take 4 ++
    (pubIo.drop (8 + 4 * P.slots.length + 12 * i + 4)).take 4 ++
    (pubIo.drop (8 + 4 * (P.steps.getD i (0, 0)).2)).take 4 ++
    (pubIo.drop (8 + 4 * P.slots.length + 12 * i + 8)).take 4

/-- The call words of the block's transfers, in order. -/
def blockCalls (P : BlockPlan) (pubIo : List (BitVec 64)) : List (List (BitVec 64)) :=
  (List.range P.steps.length).map (blockCall P pubIo)

/-- What an accepted block circuit establishes: exactly the hypotheses of
`Weth9Block.chain_of_block` at the published state roots, for the block's call words. -/
def BlockFacts (P : BlockPlan) (pubIo : List (BitVec 64)) : Prop :=
  ∃ (slots : List Weth9Block.Slot) (steps : List Weth9Block.Step) (S S' : Raw),
    steps.map (·.call) = blockCalls P pubIo ∧
    (∀ s ∈ slots, s.slot < 2 ^ 256 ∧ s.first < 2 ^ 256 ∧ s.last < 2 ^ 256) ∧
    slots.Pairwise (fun s t => slotKey s.slot ≠ slotKey t.slot) ∧ steps ≠ [] ∧
    Weth9Block.StepsRun slots (fun j => (slots.getD j default).first) steps ∧
    (∀ j, j < slots.length →
      Weth9Block.after (fun j => (slots.getD j default).first) steps j = (slots.getD j default).last) ∧
    Weth9Block.Writes S slots S' ∧
    Weth9Block.AcctAt P.acct (pubBytes pubIo 0) (pubBytes pubIo 1) S S'

theorem groupsOf_getD (k : Nat) : ∀ (n : Nat) (ws : List WWord) (j : Nat), j < n →
    (groupsOf k n ws).getD j [] = (ws.drop (k * j)).take k
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, ws, 0, _ => by simp [groupsOf]
  | n + 1, ws, j + 1, h => by
    simp only [groupsOf, List.getD_cons_succ]
    rw [groupsOf_getD k n (ws.drop k) j (by omega), List.drop_drop]
    congr 2
    rw [Nat.mul_succ, Nat.add_comm]

theorem arr_getD (l : List (List WWord)) (j : Nat) : l.toArray.getD j [] = l.getD j [] := by
  simp [List.getD_eq_getElem?_getD]

theorem blockBody_sound (w : Nat → BitVec 64) (P : BlockPlan) (hP : P.Ok) (pub : WVec (pubLen P)) :
    SlabSound w (blockBody P pub) (fun _ => BlockFacts P (pub.words.map (·.val w))) := by
  have hpl : pub.words.length = 8 + 4 * P.slots.length + 12 * P.steps.length := pub.len_eq
  unfold blockBody
  apply (allocPrivVec_sound w _).step; intro sw _
  apply (allocPrivVec_sound w _).step; intro ow _
  apply (allocPrivVec_sound w _).step; intro sr _
  apply (allocPrivVec_sound w _).step; intro stS _
  apply (allocPrivVec_sound w _).step; intro stT _
  have hswl : sw.words.length = 8 * P.slots.length := sw.len_eq
  have hsrl : sr.words.length = 4 * (P.slots.length + 1) := sr.len_eq
  have hg8 := groupsOf_mem 8 P.slots.length sw.words (by rw [hswl, Nat.mul_comm])
  have hgl := groupsOf_length 8 P.slots.length sw.words
  generalize hgs : groupsOf 8 P.slots.length sw.words = gs at hg8 hgl
  have haddr : ∀ j < P.slots.length, ((groupsOf 4 P.slots.length (pub.words.drop 8)).toArray.getD j []) =
      ((pub.words.drop (8 + 4 * j)).take 4) := by
    intro j hj
    rw [arr_getD, groupsOf_getD 4 P.slots.length _ j hj, List.drop_drop]
  have had : ∀ j < P.slots.length, ((groupsOf 4 P.slots.length (pub.words.drop 8)).toArray.getD j []).length = 4 := by
    intro j hj; rw [haddr j hj]; simp; omega
  have hsl : ∀ j < P.slots.length, ((gs.map (·.take 4)).toArray.getD j []).length = 4 := by
    intro j hj
    have hj' : j < gs.length := by omega
    rw [arr_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj']
    have := hg8 _ (List.getElem_mem hj')
    simp [this]
  have hcl : ∀ j < P.slots.length, ((gs.map (·.drop 4)).toArray.getD j []).length = 4 := by
    intro j hj
    have hj' : j < gs.length := by omega
    rw [arr_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj']
    have := hg8 _ (List.getElem_mem hj')
    simp [this]
  generalize hA : (groupsOf 4 P.slots.length (pub.words.drop 8)).toArray = addr at haddr had
  generalize hsA : (gs.map (·.take 4)).toArray = slotA at hsl
  generalize hc0 : (gs.map (·.drop 4)).toArray = cur0 at hcl
  have hc0s : cur0.size = P.slots.length := by rw [← hc0]; simp [hgl]
  let cv : Nat → Nat := fun j => if j < P.slots.length then nv w (cur0.getD j []) else 0
  apply (stepsW_sound w addr slotA P.slots.length had hsl P.steps _ ow.words cur0 cv hP.idx
    (by simp; omega) (by rw [ow.len_eq]) hc0s (fun j hj => ⟨hcl j hj, by simp [cv, hj]⟩)).step
  intro fin ⟨hrun, hfs, hfin⟩
  apply (slotsW_sound w slotA cur0 fin P.slots sr.words stS.words 0 hP.slots (by omega)
    (fun i hi => by rw [Nat.zero_add]; exact ⟨hsl i hi, hcl i hi, (hfin i hi).1⟩)).step
  intro ks ⟨hW, hkl, hks, hnz⟩
  apply (differAll_sound w ks).step; intro _ hdiff
  refine (acctBodyW_sound w P.acct hP.acct _ stT).weaken fun _ hT => ?_
  -- the slots and the steps
  generalize hsl' : slotsFrom (slotOf w slotA cur0 fin) 0 P.slots.length = slots
  have hsll : slots.length = P.slots.length := by rw [← hsl', slotsFrom_length]
  have hgetD : ∀ j < P.slots.length, slots.getD j default = slotOf w slotA cur0 fin j := by
    intro j hj; rw [← hsl', slotsFrom_getD _ _ _ _ hj, Nat.zero_add]
  have hfirst : (fun j => (slots.getD j default).first) = cv := by
    funext j
    by_cases hj : j < P.slots.length
    · rw [hgetD j hj]; simp [cv, hj, slotOf]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp [cv, hj]; rfl
  refine ⟨slots, semSteps w addr (pub.words.drop (8 + 4 * P.slots.length)) ow.words P.steps,
    wb w (sr.words.take 4), wb w ((sr.words.drop (4 * P.slots.length)).take 4), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the call words
    rw [semSteps_calls, blockCalls]
    apply List.map_congr_left
    intro i hi
    have hi' : i < P.steps.length := List.mem_range.1 hi
    have hmem : P.steps.getD i (0, 0) ∈ P.steps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; exact List.getElem_mem hi'
    obtain ⟨ha, hb, _⟩ := hP.idx _ hmem
    simp only [callGroups, blockCall, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.map_append, haddr _ ha, haddr _ hb, seg, List.map_take, List.map_drop, List.drop_drop,
      List.append_assoc]
  · intro s hs
    rw [← hsl'] at hs
    obtain ⟨i, hi, rfl⟩ := slotsFrom_mem _ _ _ s hs
    rw [Nat.zero_add]
    exact ⟨nv_lt w _ (hsl i hi), nv_lt w _ (hcl i hi), nv_lt w _ (hfin i hi).1⟩
  · rw [List.pairwise_iff_getElem]
    intro i k hi hk hik
    rw [hsll] at hi hk
    have e1 : slots[i] = slotOf w slotA cur0 fin i := by
      have := slotsFrom_getElem (slotOf w slotA cur0 fin) 0 P.slots.length i (by rw [slotsFrom_length]; exact hi)
      simp only [hsl', Nat.zero_add] at this; exact this
    have e2 : slots[k] = slotOf w slotA cur0 fin k := by
      have := slotsFrom_getElem (slotOf w slotA cur0 fin) 0 P.slots.length k (by rw [slotsFrom_length]; exact hk)
      simp only [hsl', Nat.zero_add] at this; exact this
    rw [e1, e2]
    simp only [slotOf]
    have k1 := hks i (by omega)
    have k2 := hks k (by omega)
    rw [Nat.zero_add] at k1 k2
    rw [← k1, ← k2]
    intro he
    exact (List.pairwise_iff_getElem.1 hdiff i k (by omega) (by omega) hik) (TrieKey.keyNibs_inj he)
  · intro he
    have := congrArg List.length he
    rw [semSteps_length] at this
    exact hP.steps (List.eq_nil_of_length_eq_zero this)
  · rw [hfirst]
    refine hrun slots hsll (fun j hj => by rw [Weth9Block.slotAt, hgetD j hj]; rfl) (fun i k hi hk hik he => ?_)
      (fun j hj => by simpa [cv, hj] using hnz j hj)
    have k1 := hks i (by omega)
    have k2 := hks k (by omega)
    rw [Nat.zero_add] at k1 k2
    have := congrArg slotKey he
    rw [← k1, ← k2] at this
    rcases Nat.lt_or_gt_of_ne hik with hlt | hlt
    · exact (List.pairwise_iff_getElem.1 hdiff i k (by omega) (by omega) hlt) (TrieKey.keyNibs_inj this)
    · exact (List.pairwise_iff_getElem.1 hdiff k i (by omega) (by omega) hlt) (TrieKey.keyNibs_inj this).symm
  · intro j hj
    rw [hsll] at hj
    rw [hfirst, hgetD j hj, ← (hfin j hj).2]
    rfl
  · rw [← hsl']; exact hW
  · -- the account
    have h0 : (pub.words.take 4).length = 4 := by simp; omega
    have h1 : (seg pub.words 4 4).length = 4 := seg_length _ _ _ (by omega)
    have h2 : (sr.words.take 4).length = 4 := by simp; omega
    have h3 : (seg sr.words (4 * P.slots.length) 4).length = 4 := seg_length _ _ _ (by omega)
    obtain ⟨hL, t0, t1, t2, t3⟩ := flat4 _ _ _ _ h0 h1 h2 h3
    obtain ⟨Pa, Pa', hwf, hst, hst', hr, hg, hp, hr'⟩ := hT
    rw [mkVec_words hL] at hr hg hp hr'
    rw [t0] at hr; rw [t1] at hr'; rw [t2] at hg; rw [t3] at hp
    have hR0 : wordBytes w ((pub.words.take 4).map (·.idx)) = pubBytes (pub.words.map (·.val w)) 0 := by
      simpa [seg] using wordBytes_seg w pub.words 0
    have hR1 : wordBytes w ((seg pub.words 4 4).map (·.idx)) = pubBytes (pub.words.map (·.val w)) 1 :=
      wordBytes_seg w pub.words 1
    intro T hT hTv hTr
    rcases put_root hwf hst hst' hT hTv ((hr.trans hR0).trans hTr.symm) hP.keyLen hP.keyNibs hg hp with
      hc | ⟨hget, hroot⟩
    · exact .inl hc
    · exact .inr ⟨hget, fun V hV hVg => (hroot V hV hVg).trans (hr'.trans hR1)⟩

theorem blockM_sound (w : Nat → BitVec 64) (P : BlockPlan) (hP : P.Ok) :
    SlabSoundPub w (blockM P) (fun pub => pub.vals w) (fun pub => BlockFacts P (pub.vals w)) := by
  unfold blockM
  refine SlabSoundPub.then_priv (allocPubVec_pubSound w _) ?_ (fun _ _ => ?_) ?_
  · intro pub s
    exact (NoPub.bind (blockBody_noPub P pub) fun _ => NoPub.pure _) s
  · simp only [SlabM.run_bind, SlabM.run_pure]
  · intro pub _
    exact (blockBody_sound w P hP pub).step fun _ h =>
      SlabSound.pure w pub (P := fun r : WVec (pubLen P) => BlockFacts P (r.vals w)) h

/-- **An accepted block circuit gives the hypotheses of `Weth9Block.chain_of_block`.** If a
witness satisfies `blockCircuit P` with public words `pubIo` and the plan checks, there are slots
(each distinct storage slot the block touches, with its word before and after the block) and
steps (each transfer's slots, its call words `blockCalls P pubIo` and the two words it writes)
such that: every word is below `2 ^ 256`; the slots' trie keys are pairwise different; each
transfer's execution relation holds on the words the transfers before it left; each slot's
word after the block is its last written word; one storage write per slot moves the account's
storage root from `S` to `S'`; and one account update moves the state root from public digest 0
to public digest 1 with the account's storage root moving from `S` to `S'`.
Who discharges the hypotheses: `hsat` is the proof's verification; `hP` is `decide` on the
plan. -/
theorem block_facts (P : BlockPlan) (hP : P.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (blockCircuit P).Sat pubIo w) : BlockFacts P pubIo := by
  obtain ⟨hpub, h⟩ := SlabM.run_sound (blockM_sound w P (BlockPlan.ok_iff P hP)) hsat
  rw [hpub]
  exact h

#assert_std_axioms block_facts

/-- **An accepted block circuit is a chain of transfers.** If a witness satisfies
`blockCircuit P` with public words `pubIo` and the plan checks, then state roots exist from
public digest 0 to public digest 1, one per transfer of the block, each link `Weth9Block.TxAt` for
that transfer's twenty call words `blockCall P pubIo i` (value, caller, amount, recipient, gas):
`Weth9Tx.TxRoot` of that transfer (`Weth9Block.txRoot_iff`). This is what a receipt of the
recursive cycle states of the same transfers proved one per step. Who discharges the hypotheses:
`hsat` is the proof's verification; `hP` is `decide` on the plan. -/
theorem block_chain (P : BlockPlan) (hP : P.ok = true) {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (hsat : (blockCircuit P).Sat pubIo w) :
    Weth9Block.Chain P.acct (pubBytes pubIo 0) (blockCalls P pubIo) (pubBytes pubIo 1) := by
  obtain ⟨slots, steps, S, S', hcalls, hslot, hdist, hne, hrun, hlast, hw, ha⟩ := block_facts P hP hsat
  have hOk := BlockPlan.ok_iff P hP
  rw [← hcalls]
  exact Weth9Block.chain_of_block P.acct hOk.keyLen hOk.keyNibs slots steps _ _ S S' hslot hdist hne hrun
    hlast hw ha

#assert_std_axioms block_chain

/-! ## The rewriting every node recomputes -/

open Dsig.Compiler Dsig.Compiler.SlabCall PanZk.Keccak.KeccakCall in
/-- The block statement of a plan: a chain of transfers between the published state roots for
the block's call words. -/
def blockSpec (P : BlockPlan) : SlabKey.Statement :=
  fun pubIo => Weth9Block.Chain P.acct (pubBytes pubIo 0) (blockCalls P pubIo) (pubBytes pubIo 1)

open Dsig.Compiler Dsig.Compiler.SlabCall PanZk.Keccak.KeccakCall in
/-- The key of a plan: the block circuit with its Keccak permutations as coprocessor calls; none
when the plan does not check or the lift refuses. -/
def blockKey (P : BlockPlan) : Option SlabKey.Key :=
  if P.ok then (liftKeccak (blockCircuit P)).map SlabKey.Circuit.key else none

open Dsig.Compiler Dsig.Compiler.SlabCall PanZk.Keccak.KeccakCall in
/-- **The block circuit as a recomputed key** (`SlabKey.Canon`): for every plan, a proof under
`blockKey P` establishes `blockSpec P`. Who discharges `hR`: the node, whose prover for the name
`keccak-f1600` enforces the Keccak-f permutation (`KeccakCall.keccakFCo.Rel`). -/
def blockCanon (R : SlabKey.Rels)
    (hR : ∀ i o, R keccakFCo.tag keccakFCo.params i o ↔ keccakFCo.Rel i o) : SlabKey.Canon R BlockPlan where
  spec := blockSpec
  key := blockKey
  sound := by
    intro P k hk
    unfold blockKey at hk
    split at hk
    · next hP =>
      cases hc : liftKeccak (blockCircuit P) with
      | none => simp [hc] at hk
      | some c =>
        simp only [hc, Option.map_some, Option.some.injEq] at hk
        subst hk
        exact SlabKey.refines_of_circuit R c
          (fun b hb i o => by rw [liftKeccak_co _ c hc b hb]; exact hR i o) _
          (fun pubIo w hs => liftKeccak_carries _ c hc pubIo _ (fun _ h => block_chain P hP h) w hs)
    · cases hk

#assert_std_axioms blockCanon

/-! ## Emission

`twoHolderBlock` computes a plan and the input words of a block of transfers from one holder to
another (the call's caller to the recipient its call data names), each of the given amount, on a
storage trie holding their balances, in the order the module doc gives. `emitBlock` writes the
block circuit with its Keccak permutations as calls (`TrieCall.emitCalls`) and the words, and
prints the circuit's cost beside the per-transaction circuit's. These run compiled, from
`emit-evm-weth9`. -/

/-- The plan, the public words, the private input words and the storage trie after a block of
`amounts.length` transfers from the caller of `ctx` to the recipient `input` names, each call
starting with `Weth9Tx.transferGas` (as `Weth9Emit.txInputs` has it), on the storage
trie `t0` holding the two balances `balA` and `balB`, with the account update `AU` and both
storage paths of shape `shape`. -/
def twoHolderBlock (ctx : CallContext) (input : List UInt8) (AU : AcctUpdate)
    (shape : List (List Bool)) (amounts : List Nat) (t0 : StateTrie.Node) (balA balB : Nat) :
    Except String (BlockPlan × List UInt64 × List UInt64 × StateTrie.Node) := do
  let S := transferSpec
  let envOf (amount a b sA sB : Nat) : Env :=
    { ctx := { ctx with calldata := input.take 36 ++ (Nat.toU256 amount).toBytes },
      store := fun k => Nat.toU256 (if k.toNat = sA then a else if k.toNat = sB then b else 0) }
  let ev (env : Env) (e : Sym.Expr) : Nat := (e.eval env).toNat
  let some sA := (S.plan.loads.map (ev (envOf 0 0 0 0 0)))[0]? | throw "the path reads no slot"
  let some sB := (S.plan.loads.map (ev (envOf 0 0 0 0 0)))[1]? | throw "the path reads one slot"
  if sA = sB then throw "the sender's slot is the recipient's"
  let base0 := S.plan.base.map (ev (envOf 0 0 0 0 0))
  let fromW := base0.getD 1 0
  let toW := base0.getD 3 0
  let mut a := balA
  let mut b := balB
  let mut vo : Array UInt64 := #[]
  let mut outs : Array UInt64 := #[]
  for amt in amounts do
    let env := envOf amt a b sA sB
    unless S.plan.loads.map (ev env) = [sA, sB] do throw "a transfer reads other slots"
    let base := S.plan.base.map (ev env)
    unless base.getD 1 0 = fromW ∧ base.getD 3 0 = toW do throw "a transfer has other holders"
    match transferPath.2.writes.map (fun (k, v) => (ev env k, ev env v)) with
    | [(k1, v1), (k2, v2)] =>
      unless k1 = sA ∧ k2 = sB do throw "the path writes other slots"
      vo := vo ++ (Weth9Trie.limbs (base.getD 0 0) ++ Weth9Trie.limbs (base.getD 2 0) ++
        Weth9Trie.limbs transferGas).toArray
      outs := outs ++ (Weth9Trie.limbs v1 ++ Weth9Trie.limbs v2 ++ Weth9Trie.limbs 1).toArray
      a := v1
      b := v2
    | _ => throw "the path does not write two slots"
  let some t1 := t0.store (StateTrie.slotKey sA) a | throw "the sender's write does not apply"
  let some t2 := t1.store (StateTrie.slotKey sB) b | throw "the recipient's write does not apply"
  let P : BlockPlan :=
    { slots := [⟨shape, (StateTrie.beBytes balA).length, (StateTrie.beBytes a).length⟩,
        ⟨shape, (StateTrie.beBytes balB).length, (StateTrie.beBytes b).length⟩]
      steps := amounts.map fun _ => (0, 1)
      acct := AU }
  unless P.ok do throw "the block's plan does not check"
  let (tp, ts) := Weth9Trie.acctWitness AU (StateTrie.rootOf t0) (StateTrie.rootOf t2)
  let pub := tp.take 8 ++ Weth9Trie.limbs fromW ++ Weth9Trie.limbs toW ++ vo.toList
  let sec := Weth9Trie.limbs sA ++ Weth9Trie.limbs balA ++ Weth9Trie.limbs sB ++ Weth9Trie.limbs balB ++
    outs.toList ++ Weth9Trie.leWords (StateTrie.rootOf t0) ++ Weth9Trie.leWords (StateTrie.rootOf t1) ++
    Weth9Trie.leWords (StateTrie.rootOf t2) ++ Weth9Trie.kidWords t0 (StateTrie.slotKey sA) shape ++
    Weth9Trie.kidWords t1 (StateTrie.slotKey sB) shape ++ ts
  unless pub.length = pubLen P do throw "public word count does not match the block circuit"
  return (P, pub, sec, t2)

/-- `c` with its Keccak permutations as calls: words, rows, call instances, encoded bytes. -/
def liftedCost (c : SlabCircuit) : Except String (Nat × Nat × Nat × Nat) :=
  match PanZk.Keccak.KeccakCall.liftKeccak c with
  | none => .error "the Keccak lift refused a circuit"
  | some c' =>
    let a := c'.cost
    .ok (a.words, a.andRows, (a.calls.map (·.2)).sum, (Dsig.Compiler.SlabCall.encode c').size)

/-- The cost line of a block of `n` transfers beside `n` single transfers. -/
def costLine (name : String) (n : Nat) (blk one : Nat × Nat × Nat × Nat) : String :=
  s!"{name}: block of {n} transfers words {blk.1}, rows {blk.2.1}, Keccak calls {blk.2.2.1}, {blk.2.2.2} bytes; " ++
    s!"{n} single transfers words {n * one.1}, rows {n * one.2.1}, Keccak calls {n * one.2.2.1}, {n * one.2.2.2} bytes " ++
    s!"(one: words {one.1}, rows {one.2.1}, calls {one.2.2.1})"

/-- The certified tier on one instance: `SlabMerge.mergeCircuit` on the lifted form of `c`, with
Keccak-f outputs merged as a function of their inputs, its two certificates checked against the
lifted key (`SlabMerge.Merged.checks`: by `SlabMerge.merge_equivalent` the merged key proves
exactly the recomputed one's statements), then the unread words dropped
(`SlabCall.Circuit.compact`). Writes
`<outDir>/<name>.slcl` and `.run`: the run's inputs are the merged words that hold an input word
of the lifted circuit (that is, below `inputWords` in `c`), each with that word's index in `c` as
its source. Returns the costs of the lifted, the merged and the compacted circuit. -/
def emitMerged (outDir name : String) (c : SlabCircuit) (inputWords : Nat) :
    ExceptT String IO (Dsig.Compiler.SlabCall.Cost × Dsig.Compiler.SlabCall.Cost × Dsig.Compiler.SlabCall.Cost) := do
  let some (c1, keep) := PanZk.Keccak.KeccakCall.liftKeccakWith c
    | throw s!"{name}: the Keccak lift refused the circuit"
  let fn : String → List UInt8 → Bool := fun tag _ => tag == PanZk.Keccak.KeccakCall.keccakFCo.tag
  let merged := Dsig.Compiler.SlabMerge.mergeCircuit fn c1
  let cm := merged.circuit
  let sim := merged.sim
  unless merged.checks fn c1 do
    throw s!"{name}: the merge certificates do not check"
  let some c2 := cm.compact | throw s!"{name}: compact refuses the merged circuit"
  let keep2 := cm.keep
  let mut src : Array (Option Nat) := Array.replicate cm.base.numWords none
  for i in [0:keep.size] do
    let s := keep.getD i 0
    if s < inputWords then
      let j := sim.word.getD i 0
      if j < src.size && (src.getD j none).isNone then src := src.set! j (some s)
  let inputs : List (Nat × Nat) := (List.range keep2.size).filterMap fun k =>
    (src.getD (keep2.getD k 0) none).map fun s => (k, s)
  let ds := c2.schedule (inputs.map (·.1))
  unless c2.runOk PanZk.Keccak.KeccakCall.fns (inputs.map (·.1)) ds do
    throw s!"{name}: runOk refuses the merged circuit's definitions from its {inputs.length} inputs ({ds.length} definitions)"
  IO.FS.writeBinFile s!"{outDir}/{name}.slcl" (Dsig.Compiler.SlabCall.encode c2)
  IO.FS.writeBinFile s!"{outDir}/{name}.run" (Dsig.Compiler.SlabCall.encodeRun c2 inputs ds)
  return (c1.cost, cm.cost, c2.cost)

def costShort (a : Dsig.Compiler.SlabCall.Cost) : String :=
  s!"words {a.words}, rows {a.andRows}, Keccak calls {(a.calls.map (·.2)).sum}"

/-- Write `<outDir>/weth9_block.{slcl,run,pub,sec}` for the block of transfers of `amounts` from the
fixture's caller to its recipient, on the fixture's storage trie `t0` with balances `balA`,
`balB`, the account under two full branches (`Weth9Tx.acctShallow`), as `Weth9Tx.fixTx` has it;
print the cost of the block circuit beside that many `fixTx`, and the same at mainnet depth
(`Weth9Tx.deepShape`, `Weth9Trie.acctDeep`, beside `Weth9Tx.deepTx`). Returns the public words. -/
def emitBlock (outDir : String) (ctx : CallContext) (input : List UInt8) (amounts : List Nat)
    (t0 : StateTrie.Node) (balA balB : Nat) : ExceptT String IO (List UInt64) := do
  let (P, pub, sec, _) ← liftExcept
    (twoHolderBlock ctx input Weth9Tx.acctShallow Weth9Tx.fixShape.shape amounts t0 balA balB)
  let c := blockCircuit P
  let bytesOf (ws : List UInt64) : ByteArray := ws.foldl (fun b (x : UInt64) =>
    (List.range 8).foldl (fun b i => b.push (UInt8.ofNat (x.toNat / 256 ^ i))) b) ByteArray.empty
  IO.FS.writeBinFile s!"{outDir}/weth9_block.pub" (bytesOf pub)
  IO.FS.writeBinFile s!"{outDir}/weth9_block.sec" (bytesOf sec)
  IO.println s!"block of {amounts.length} transfers as one circuit: public words {pub.length}, private inputs {sec.length}, circuit words {c.numWords}, rows {c.andRows.length}"
  TrieCall.emitCalls outDir "weth9_block" c (pub.length + sec.length)
  let n := amounts.length
  let blk ← liftExcept (liftedCost c)
  let one ← liftExcept (liftedCost Weth9Tx.fixTx)
  IO.println (costLine "fixture depth" n blk one)
  let (cl, cm, cc) ← emitMerged outDir "weth9_block_merged" c (pub.length + sec.length)
  IO.println s!"certified tier (weth9_block_merged): lifted {costShort cl}; merged {costShort cm}; compacted {costShort cc}; beside {n} single transfers' {n * one.2.2.1} Keccak calls"
  let deepSlots := P.slots.map fun U => ({ U with shape := Weth9Tx.deepShape.shape } : TrieKey.UpdateK)
  let deepP : BlockPlan := ⟨deepSlots, P.steps, Weth9Trie.acctDeep⟩
  unless deepP.ok do throw "the mainnet-depth plan does not check"
  let blkD ← liftExcept (liftedCost (blockCircuit deepP))
  let oneD ← liftExcept (liftedCost Weth9Tx.deepTx)
  IO.println (costLine "mainnet depth" n blkD oneD)
  return pub

end Dreggference.Evm.Weth9BlockCircuit
