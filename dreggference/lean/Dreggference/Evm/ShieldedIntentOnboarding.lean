-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.EscrowPayment
import PanZk.Zkvm.SolanaSquaredBook.OrderFill
import PanZk.Pool.NoteLedger

/-!
# From ether to a private note, by an order

A maker has ether and nothing on Solana. Its wallet opens an account of a SolanaSquared ledger, which costs nothing, and draws a note of its own.
The order it sends to `OrderEscrow` asks for a deposit to that account and says in its terms which note the deposit is for: the commitment is the
first 32 bytes of the terms' `bus` field, and the nonce is the hash of the commitment, the digest of the note's sealed record, the account and the
origin's nullifier. A solver fills the order. Then the wallet, which holds the account's key, pays the lamports into the note.

By a deposit these are two steps of the ledger and not one. The solver's part ends with the deposit: its record says that the vault has the lamports for the
account of the maker's invoice, and says nothing of a note. The second is the maker's own to take: its key alone signs for that account, and the fee is
paid out of the lamports that arrived. While it has not taken it, the lamports are in its public account. The vault's program is on Solana and the tree of
notes is an account of the ledger, so no transaction of either does both.

**By a box** the maker takes no second step. The account of its invoice is then one that nobody has a key of, and whose lamports go into the note of the terms
and nowhere else (`Box`, `Lands`; `solana_squared::note_box`). The vault, the escrow and the gate are as before. Whoever has the note's opening lands the note.

**In one step** the solver makes the note itself (`NoteDesk`, `Fills`): one instruction of the ledger takes the solver's lamports into the note that the terms
name and writes the order's record. The maker does nothing after it paid the escrow. This needs an account of the ledger that keeps the records, by the rule
of `Fills`, and an escrow whose gate is of that ledger's records (`Means`). The vault's program is no such account, and an order for the one is not read by the
other: the terms name one of them by its scope.

What is proved here joins three things: the escrow's bytes, the gate's bytes with the calls it was sent, and the vault program's records.

* `record_shown`: when the gate knows the record that a call shows, the vault keeps that very record of the order with that call's terms.
* `zero_sol_shielded_onboarding_atomic_conservation`: a completed `settle` closes before paying the order amount, either to the payee of a
  fill, and then the deposit of the maker's own invoice is in the vault's queue; or to the maker, and then no such deposit was or will be made.
* `never_double_settled`: the escrow pays at most once per order across a history, including callbacks.
* `conflicting_gate_reads`: no order is shown filled to one call and expired to another. `settled_once`: a settled order settles no more.
* `one_note_an_order`, `one_plan_an_order`: one order names one note, one sealed record and one account.
* `note_lands`: the payment into the note puts it in the account's tree, unspent, and the private balance grows by its amount.
* `box_only_into_note`: over any instructions, what a box had and got is what it has and what its notes took, and each time it paid there is a note of its own.
* `keyless_box_onboarding`: a call of `settle` that pays the payee of a fill leaves the deposit for the box in the vault's queue, and in whatever ledger the box has
  got it, the note of the terms can be landed, unspent, with no word from the maker. That the ledger pays a deposit to the account it names is the ledger's own.
* `one_step_direct_note_onboarding_atomic`: over a ledger that keeps the records, a call of `settle` that finishes paid either the payee of a fill, and then the
  note of the terms is in the tree, of the lamports of the terms; or the maker, and then this order was and will be filled with no note.
* `direct_fill_lands`: such a fill can be made of every fresh order in time, by its note's opening, and leaves the note unspent.

Each may end instead in a clash (`Broke`): two byte strings, one of a list that the calls show and one of a list that the vault's records make, with
one Keccak-256 digest, or the shown record hashing to zero. Both lists are written out (`callHashed`, `bankHashed`), the siblings of a path
among them as the call had them, so whoever holds the calls and the records can look.

`Means` assumes that a root named by these calls and accepted under a registered anchor
belongs to a tree of the kept records. An opening verifier alone does not establish this.
-/

namespace Dreggference.Evm.ShieldedIntentOnboarding

open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate
open Dreggference.Evm.OrderEscrow (at_ orderId leaf recordOf kind payee maker amount)
open Dreggference.Evm.WhirOrderGate (node climbs depth sibsOf isRoot isLeaf Accepted Deployed slot_congr at_lt half_pow known_marked)
open Dreggference.Evm.P3WideTimes (word word_length toNat_word)
open Dreggference.Evm.P3OrdinaryRun (toNat_append)
open PanZk.Zkvm.SolanaSquared (Book.Dg Book.Comp Book.Asked Book.Native Book.Asks Book.Invoice Book.Desk' Book.Then Book.Opened Book.Names Book.ChainIn Book.Broken
  Book.Outcome Book.program Book.records_agree Book.filled_as_invoiced Book.expired_is_not_delivered)
set_option autoImplicit false
-- No proof here looks inside the hash.
attribute [local irreducible] Jaune.Bytes.keccak

/-! ## Two strings with one hash -/

/-- A string of each list, not the same, with one digest. -/
def Clash (a b : List Bytes) : Prop := ∃ x ∈ a, ∃ y ∈ b, x ≠ y ∧ keccakNat x = keccakNat y

theorem Clash.of_pair {a b : List Bytes} {x y : Bytes} (hx : x ∈ a) (hy : y ∈ b)
    (different : x ≠ y) (same : keccakNat x = keccakNat y) : Clash a b :=
  ⟨x, hx, y, hy, different, same⟩

theorem same_or {a b : List Bytes} {x y : Bytes} (hx : x ∈ a) (hy : y ∈ b) (e : keccakNat x = keccakNat y) : x = y ∨ Clash a b := by
  by_cases h : x = y
  · exact .inl h
  · exact .inr (Clash.of_pair hx hy h e)

theorem Clash.mono {a a' b b' : List Bytes} (h : Clash a b) (ha : ∀ x ∈ a, x ∈ a') (hb : ∀ x ∈ b, x ∈ b') : Clash a' b' := by
  obtain ⟨x, hx, y, hy, r⟩ := h
  exact ⟨x, ha x hx, y, hb y hy, r⟩

/-! ## A path and a tree -/

/-- The hash at height `k` and place `i` over the leaves. -/
def above (leaves : Nat → Nat) : Nat → Nat → Nat
  | 0, i => leaves i
  | k + 1, i => node (above leaves k (2 * i)) (above leaves k (2 * i + 1))

/-- What one level of a path hashes. -/
def block (h i s : Nat) : Bytes := if i % 2 = 1 then abi [s, h] else abi [h, s]

/-- What a path hashes, from the leaf `h` at `i`. -/
def pathBlocks : Nat → Nat → List Nat → List Bytes
  | _, _, [] => []
  | h, i, s :: l => block h i s :: pathBlocks (keccakNat (block h i s)) (i / 2) l

/-- What the tree hashes over the place `i` at height `k`, for `n` levels. -/
def treeBlocks (leaves : Nat → Nat) : Nat → Nat → Nat → List Bytes
  | _, 0, _ => []
  | k, n + 1, i => abi [above leaves k (2 * (i / 2)), above leaves k (2 * (i / 2) + 1)] :: treeBlocks leaves (k + 1) n (i / 2)

theorem word_inj {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : word a = word b) : a = b := by
  rw [← toNat_word ha, h, toNat_word hb]

theorem pair_words {a b x y : Nat} (h : abi [a, b] = abi [x, y]) : word a = word x ∧ word b = word y := by
  simp only [abi, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  exact List.append_inj h (by rw [word_length, word_length])

/-- **A path that ends at a tree's root begins at the tree's leaf**, or a block of the path and one of the tree clash. -/
theorem climbs_tree (leaves : Nat → Nat) : ∀ (sibs : List Nat) (k h i : Nat), h < 2 ^ 256 → (∀ j, above leaves k j < 2 ^ 256) →
    climbs h i sibs = above leaves (k + sibs.length) (i / 2 ^ sibs.length) →
    h = above leaves k i ∨ Clash (pathBlocks h i sibs) (treeBlocks leaves k sibs.length i)
  | [], k, h, i, _, _, e => .inl (by simpa [climbs] using e)
  | s :: l, k, h, i, lt, small, e => by
    have en : (if i % 2 = 1 then node s h else node h s) = keccakNat (block h i s) := by unfold block; split <;> rfl
    have e : climbs (keccakNat (block h i s)) (i / 2) l = above leaves (k + 1 + l.length) (i / 2 / 2 ^ l.length) := by
      rw [← en, half_pow, show k + 1 + l.length = k + (s :: l).length by simp only [List.length_cons]; omega]
      exact e
    rcases climbs_tree leaves l (k + 1) _ _ (U256.toNat_lt _) (fun _ => U256.toNat_lt _) e with t | c
    · rcases same_or (a := pathBlocks h i (s :: l)) (b := treeBlocks leaves k (s :: l).length i) List.mem_cons_self List.mem_cons_self t with b | c
      · left
        unfold block at b
        split at b
        · rename_i odd
          have := word_inj lt (small _) (pair_words b).2
          rwa [show 2 * (i / 2) + 1 = i by omega] at this
        · rename_i even
          have := word_inj lt (small _) (pair_words b).1
          rwa [show 2 * (i / 2) = i by omega] at this
      · exact .inr c
    · exact .inr (c.mono (fun _ => List.mem_cons_of_mem _) fun _ => List.mem_cons_of_mem _)

/-! ## The bytes of a record -/

/-- `n` in `len` bytes, the highest first. -/
def be (len n : Nat) : Bytes := (List.range len).reverse.map fun i => UInt8.ofNat (n / 256 ^ i)
/-- A word of Solana's, the lowest byte first. -/
def le (w : BitVec 64) : Bytes := (List.range 8).map fun i => UInt8.ofNat (w.toNat / 256 ^ i)
/-- The 32 bytes of a digest or an address. -/
def raw (k : Book.Dg) : Bytes := le k.a ++ (le k.b ++ (le k.c ++ le k.d))

theorem be_length (len n : Nat) : (be len n).length = len := by simp [be]
theorem le_length (w : BitVec 64) : (le w).length = 8 := by simp [le]
theorem raw_length (k : Book.Dg) : (raw k).length = 32 := by simp [raw, le_length]

theorem le_inj {a b : BitVec 64} (h : le a = le b) : a = b := by
  have m : ∀ i, i < 8 → a.toNat / 256 ^ i % 256 = b.toNat / 256 ^ i % 256 := fun i hi => by
    have := congrArg UInt8.toNat (List.map_inj_left.1 h i (List.mem_range.2 hi))
    simpa using this
  have m0 := m 0 (by decide); have m1 := m 1 (by decide); have m2 := m 2 (by decide); have m3 := m 3 (by decide)
  have m4 := m 4 (by decide); have m5 := m 5 (by decide); have m6 := m 6 (by decide); have m7 := m 7 (by decide)
  simp only [Nat.reducePow, Nat.div_one] at m0 m1 m2 m3 m4 m5 m6 m7
  have la := a.isLt; have lb := b.isLt
  exact BitVec.eq_of_toNat_eq (by omega)

theorem raw_inj {k k' : Book.Dg} (h : raw k = raw k') : k = k' := by
  obtain ⟨a, h⟩ := List.append_inj h (by rw [le_length, le_length])
  obtain ⟨b, h⟩ := List.append_inj h (by rw [le_length, le_length])
  obtain ⟨c, d⟩ := List.append_inj h (by rw [le_length, le_length])
  cases k; cases k'
  simp only at a b c d
  rw [le_inj a, le_inj b, le_inj c, le_inj d]

theorem num_inj : ∀ {a b : Bytes}, a.length = b.length → Bytes.toNat a = Bytes.toNat b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | x :: xs, y :: ys, hl, h => by
    have hl : xs.length = ys.length := by simpa using hl
    have one : ∀ z : UInt8, Bytes.toNat [z] = z.toNat := fun z => by simp [Bytes.toNat, Bytes.toNat.go]
    have h : x.toNat * 256 ^ ys.length + Bytes.toNat xs = y.toNat * 256 ^ ys.length + Bytes.toNat ys := by
      have ex := toNat_append [x] xs
      have ey := toNat_append [y] ys
      rw [one, hl] at ex; rw [one] at ey
      exact ex.symm.trans (h.trans ey)
    have h1 := Bytes.toNat_lt xs
    have h2 := Bytes.toNat_lt ys
    rw [hl] at h1
    have hp : 0 < 256 ^ ys.length := Nat.pow_pos (by decide)
    have top : ∀ n r, r < 256 ^ ys.length → (n * 256 ^ ys.length + r) / 256 ^ ys.length = n := fun n r hr => by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr, Nat.zero_add]
    have e : x.toNat = y.toNat := by rw [← top x.toNat _ h1, h, top _ _ h2]
    rw [UInt8.toNat_inj.1 e, num_inj hl (by rw [e] at h; omega)]

def kindOf : Book.Outcome → UInt8
  | .filled .. => 1
  | .expired _ => 2
def timeOf : Book.Outcome → Nat
  | .filled _ t _ => t
  | .expired t => t
/-- Whom the other chain pays: 20 bytes, and zeros where nobody filled. -/
def payeeOf : Book.Outcome → Bytes
  | .filled p _ _ => (raw p).take 20
  | .expired _ => List.replicate 20 0

theorem payeeOf_length (o : Book.Outcome) : (payeeOf o).length = 20 := by
  cases o <;> simp [payeeOf, raw_length]

/-- An order's record as the bank has it: its address, who wrote it, the order, and what became of it. -/
structure Entry where
  address : Nat
  payer : Bytes
  id : Book.Dg
  outcome : Book.Outcome

/-- What the escrow and the gate hash of it (`JSP2REV1/ACCOUNT/v1`, and the 101 bytes of `vault_order::Outcome`). -/
def entryBytes (pe : OrderEscrow.Params) (e : Entry) : Bytes :=
  be 19 OrderEscrow.accountTag ++ (word pe.program ++ (word pe.genesis ++ (word e.address ++ (be 8 OrderEscrow.recordTag ++ (raw e.id ++
    ([kindOf e.outcome] ++ (be 8 (timeOf e.outcome) ++ (e.payer ++ payeeOf e.outcome))))))))

def leafOf (pe : OrderEscrow.Params) : Option Entry → Nat
  | none => 0
  | some e => keccakNat (entryBytes pe e)

theorem leafOf_lt (pe : OrderEscrow.Params) (e : Option Entry) : leafOf pe e < 2 ^ 256 := by
  cases e with
  | none => exact Nat.pow_pos (by decide)
  | some e => exact U256.toNat_lt _

/-- `root` is of the tree over `tree`, and each entry of that is one of the records `kept`. This is what a proof of finality has to say of a root for the
gate to be worth asking. -/
structure Bank (pe : OrderEscrow.Params) (kept : List (Book.Dg × Book.Outcome)) (tree : Nat → Option Entry) (root : Nat) : Prop where
  root : above (fun i => leafOf pe (tree i)) depth 0 = root
  entries : ∀ i e, tree i = some e → e.payer.length = 32 ∧ (e.id, e.outcome) ∈ kept

/-! ## The terms, as the vault program reads them -/

def dgOf (b : Bytes) : Book.Dg :=
  let w (i : Nat) : BitVec 64 := BitVec.ofNat 64 (Bytes.toNat ((b.drop i).take 8).reverse)
  ⟨w 0, w 8, w 16, w 24⟩

/-- `vault_order::Order::parse`. -/
def asks (t : Bytes) : Book.Asks where
  scope := dgOf ((t.drop 32).take 32)
  amount := BitVec.ofNat 64 (Bytes.toNat ((t.drop 184).take 8))
  pin := dgOf ((t.drop 192).take 32)
  commitment := dgOf ((t.drop 256).take 32)
  expiry := Bytes.toNat ((t.drop 288).take 8)

/-- What the program hashed for the id of each record: the tag and 376 bytes of terms. -/
structure Terms (said : Book.Dg → Bytes) (kept : List (Book.Dg × Book.Outcome)) : Prop where
  long : ∀ x ∈ kept, (said x.1).length = 376
  id : ∀ x ∈ kept, Bytes.toNat (raw x.1) = keccakNat (be 14 OrderEscrow.termsTag ++ said x.1)

/-! ## The gate, with the calls it was sent -/

/-- The worlds after `w`, with the calls of the gate that finished on the way, the last one first (`WhirOrderGate.Reached`). -/
inductive Calls (p : WhirOrderGate.Params) (c : CallContext) (w : World) : List CallContext → World → Prop where
  | start : Calls p c w [] w
  | call {l : List CallContext} {w1 w2 : World} {o : List Nat} (ctx : CallContext) (h : Calls p c w l w1) (here : ctx.recipient = c.recipient)
      (out : WhirOrderGate.Outcome p ctx w1 o w2) : Calls p c w (ctx :: l) w2
  | other {l : List CallContext} {w1 w2 : World} (h : Calls p c w l w1) (same : ∀ k, slot c w2 k = slot c w1 k) : Calls p c w l w2

/-- **Every marked leaf was shown by one of the calls**, whose call data has the path that leads from it to a root in `A`; and every marked root is in
`A`, when `A` holds of every root accepted under a registered anchor. -/
theorem calls_shown {p : WhirOrderGate.Params} {c : CallContext} {w w' : World} {l : List CallContext} {A : Nat → Prop} (new : ∀ k, slot c w k = 0)
    (h : Calls p c w l w') (means : ∀ (ctx : CallContext) (w : World) (seq root anchor : Nat),
      WhirOrderGate.isAnchor ctx w anchor → Accepted p ctx w seq root anchor → A root) :
    (∀ k, k < 2 ^ 256 → isRoot c w' k → A k) ∧
      ∀ k, k < 2 ^ 256 → isLeaf c w' k → ∃ x ∈ l, at_ x 36 = k ∧ at_ x 68 < 2 ^ depth ∧ climbs k (at_ x 68) (sibsOf x depth) = at_ x 4 ∧ A (at_ x 4) := by
  induction h with
  | start =>
    exact ⟨fun k _ r => by unfold isRoot at r; rw [new k] at r; exact absurd r (by decide),
      fun k _ r => by unfold isLeaf at r; rw [new k] at r; exact absurd r (by decide)⟩
  | other _ same ih =>
    exact ⟨fun k hk r => ih.1 k hk (by unfold isRoot at r ⊢; rwa [same k] at r), fun k hk r => ih.2 k hk (by unfold isLeaf at r ⊢; rwa [same k] at r)⟩
  | @call l _ _ _ ctx _ here out ih =>
    have R : ∀ w k, isRoot ctx w k ↔ isRoot c w k := fun w k => by unfold isRoot; rw [slot_congr here]
    have F : ∀ w k, isLeaf ctx w k ↔ isLeaf c w k := fun w k => by unfold isLeaf; rw [slot_congr here]
    have more : ∀ {k}, (∃ x ∈ l, at_ x 36 = k ∧ at_ x 68 < 2 ^ depth ∧ climbs k (at_ x 68) (sibsOf x depth) = at_ x 4 ∧ A (at_ x 4)) →
        ∃ x ∈ ctx :: l, at_ x 36 = k ∧ at_ x 68 < 2 ^ depth ∧ climbs k (at_ x 68) (sibsOf x depth) = at_ x 4 ∧ A (at_ x 4) :=
      fun ⟨x, m, r⟩ => ⟨x, List.mem_cons_of_mem _ m, r⟩
    cases out with
    | admitted _ _ _ anc proof _ _ leaves roots _ _ =>
      refine ⟨fun k hk r => ?_, fun k hk r => more (ih.2 k hk ((F _ _).1 ((leaves k hk).1 ((F _ _).2 r))))⟩
      by_cases e : k = at_ ctx 4
      · rw [e]; exact means _ _ _ _ _ anc proof
      · exact ih.1 k hk ((R _ _).1 ((roots k hk e).1 ((R _ _).2 r)))
    | opened _ sibs _ was _ shown path canon _ leaves roots _ _ =>
      refine ⟨fun k hk r => ih.1 k hk ((R _ _).1 ((roots k hk).1 ((R _ _).2 r))), fun k hk r => ?_⟩
      by_cases e : k = at_ ctx 36
      · exact ⟨ctx, List.mem_cons_self, e.symm, canon, by rw [e, ← shown]; exact path, ih.1 _ (at_lt 4) ((R _ _).1 was)⟩
      · exact more (ih.2 k hk ((F _ _).1 ((leaves k hk e).1 ((F _ _).2 r))))
    | anchorSet _ _ _ _ _ _ leaves roots _ =>
      exact ⟨fun k hk r => ih.1 k hk ((R _ _).1 ((roots k hk).1 ((R _ _).2 r))),
        fun k hk r => more (ih.2 k hk ((F _ _).1 ((leaves k hk).1 ((F _ _).2 r))))⟩
    | said _ => exact ⟨ih.1, fun k hk r => more (ih.2 k hk r)⟩
    | saidRoot _ => exact ⟨ih.1, fun k hk r => more (ih.2 k hk r)⟩
    | saidAnchor _ => exact ⟨ih.1, fun k hk r => more (ih.2 k hk r)⟩
    | saidSeq _ => exact ⟨ih.1, fun k hk r => more (ih.2 k hk r)⟩

/-! ## The record that a call shows -/

/-- What the call of the escrow and the calls of the gate hash: the terms, the record and the paths. -/
def callHashed (log : List CallContext) (ctx : CallContext) : List Bytes :=
  cdRange ctx 4 390 :: cdRange ctx 394 216 :: log.flatMap fun x => pathBlocks (at_ x 36) (at_ x 68) (sibsOf x depth)

/-- A root in these calls accepted under a registered anchor is of a tree of the records `kept`. -/
def Means (pg : WhirOrderGate.Params) (pe : OrderEscrow.Params) (kept : List (Book.Dg × Book.Outcome)) (bank : Nat → Nat → Option Entry) (log : List CallContext) : Prop :=
  ∀ x ∈ log, (∃ (ctx : CallContext) (w : World) (seq anchor : Nat),
    WhirOrderGate.isAnchor ctx w anchor ∧ Accepted pg ctx w seq (at_ x 4) anchor) →
    Bank pe kept (bank (at_ x 4)) (at_ x 4)

def entryHashed (pe : OrderEscrow.Params) (said : Book.Dg → Bytes) : Option Entry → List Bytes
  | none => []
  | some e => [entryBytes pe e, be 14 OrderEscrow.termsTag ++ said e.id]

/-- What the banks hash at the places those calls name: the tree over the place, the record there and its terms. -/
def bankHashed (pe : OrderEscrow.Params) (bank : Nat → Nat → Option Entry) (said : Book.Dg → Bytes) (log : List CallContext) : List Bytes :=
  log.flatMap fun x => treeBlocks (fun i => leafOf pe (bank (at_ x 4) i)) 0 depth (at_ x 68) ++ entryHashed pe said (bank (at_ x 4) (at_ x 68))

/-- A string that a call hashed and one that a bank hashed have one digest; or the record that the call shows has the digest of an empty place. -/
def Broke (pe : OrderEscrow.Params) (bank : Nat → Nat → Option Entry) (said : Book.Dg → Bytes) (log : List CallContext) (ctx : CallContext) : Prop :=
  Clash (callHashed log ctx) (bankHashed pe bank said log) ∨ keccakNat (cdRange ctx 394 216) = 0

section
variable {ctx : CallContext}

/-- The first `n` bytes of a word of call data. -/
theorem at_top {o n m : Nat} (h : n + m = 32) : at_ ctx o / 256 ^ m = Bytes.toNat (cdRange ctx o n) := by
  have lt := Bytes.toNat_lt (cdRange ctx (o + n) m)
  rw [cdRange_length] at lt
  unfold OrderEscrow.at_
  rw [← h, cdRange_split, toNat_append, cdRange_length, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt lt, Nat.zero_add]

/-- A range of call data is its first `m` bytes and what comes after them. -/
theorem cut {o m n k p : Nat} {t : Bytes} (hk : m + n = k) (hp : o + m = p) (h : cdRange ctx p n = t) : cdRange ctx o k = cdRange ctx o m ++ t := by
  subst hk hp h
  exact cdRange_split o m n

/-- The record in the call data of `settle`, part by part. -/
theorem shown_parts : cdRange ctx 394 216 = cdRange ctx 394 19 ++ (cdRange ctx 413 32 ++ (cdRange ctx 445 32 ++ (cdRange ctx 477 32 ++ (cdRange ctx 509 8 ++
    (cdRange ctx 517 32 ++ (cdRange ctx 549 1 ++ (cdRange ctx 550 8 ++ (cdRange ctx 558 32 ++ cdRange ctx 590 20)))))))) :=
  cut rfl rfl <| cut rfl rfl <| cut rfl rfl <| cut rfl rfl <| cut rfl rfl <| cut rfl rfl <| cut rfl rfl <| cut rfl rfl <| cut rfl rfl rfl

/-- What a call says of a record is what the record says. -/
theorem shown_entry {pe : OrderEscrow.Params} {e : Entry} (long : e.payer.length = 32) (h : cdRange ctx 394 216 = entryBytes pe e) :
    recordOf ctx = Bytes.toNat (raw e.id) ∧ UInt8.ofNat (kind ctx) = kindOf e.outcome ∧ payee ctx = Bytes.toNat (payeeOf e.outcome) := by
  rw [shown_parts, entryBytes] at h
  have l := fun o n => cdRange_length (ctx := ctx) o n
  obtain ⟨-, h⟩ := List.append_inj h (by rw [l, be_length])
  obtain ⟨-, h⟩ := List.append_inj h (by rw [l, word_length])
  obtain ⟨-, h⟩ := List.append_inj h (by rw [l, word_length])
  obtain ⟨-, h⟩ := List.append_inj h (by rw [l, word_length])
  obtain ⟨-, h⟩ := List.append_inj h (by rw [l, be_length])
  obtain ⟨id, h⟩ := List.append_inj h (by rw [l, raw_length])
  obtain ⟨kd, h⟩ := List.append_inj h (by rw [l]; rfl)
  obtain ⟨-, h⟩ := List.append_inj h (by rw [l, be_length])
  obtain ⟨-, py⟩ := List.append_inj h (by rw [l, long])
  refine ⟨congrArg Bytes.toNat id, ?_, ?_⟩
  · rw [cdRange_one] at kd
    exact (List.cons.inj kd).1
  · rw [← py]
    have h := at_top (ctx := ctx) (o := 590) (n := 20) (m := 12) rfl
    rwa [show (256 : Nat) ^ 12 = 2 ^ 96 by decide] at h
end

section
variable {pg : WhirOrderGate.Params} {pe : OrderEscrow.Params} {ctx c : CallContext} {w₀ w w0 : World} {log : List CallContext} {d : Book.Desk'}
  {kept : List (Book.Dg × Book.Outcome)} {bank : Nat → Nat → Option Entry} {said : Book.Dg → Bytes}

/-- **A record that the gate knows is the kept record of this order.** The gate began empty and was sent the calls `log`; it answered yes to the
record that the call `ctx` of the escrow shows. Then a record is kept under the order's id, with this call's terms, of the kind and for the
payee that the call says. -/
theorem record_shown (dep : Deployed pg ctx w pe.gate) (hG : c.recipient = (Nat.toU256 pe.gate).toAddress) (new : ∀ k, slot c w₀ k = 0)
    (hist : Calls pg c w₀ log w) (means : Means pg pe kept bank log)
    (tm : Terms said kept) (known : Ran ctx true w w0 pe.gate 0 (callInput OrderEscrow.Sel.known [leaf ctx] []) [1]) (own : recordOf ctx = orderId ctx) :
    Broke pe bank said log ctx ∨ ∃ (k : Book.Dg) (o : Book.Outcome), (k, o) ∈ kept ∧ Bytes.toNat (raw k) = orderId ctx ∧
      said k = cdRange ctx 18 376 ∧ UInt8.ofNat (kind ctx) = kindOf o ∧ payee ctx = Bytes.toNat (payeeOf o) := by
  have lt : leaf ctx < 2 ^ 256 := U256.toNat_lt _
  obtain ⟨x, hx, ek, canon, path, a⟩ :=
    (calls_shown (A := fun r => ∃ ctx w seq anchor,
      WhirOrderGate.isAnchor ctx w anchor ∧ Accepted pg ctx w seq r anchor)
      new hist fun ctx w seq _ anchor ha h => ⟨ctx, w, seq, anchor, ha, h⟩).2 _ lt (known_marked lt dep hG known)
  have b := means x hx a
  have len : (sibsOf x depth).length = depth := by rw [sibsOf, List.length_map, List.length_range]
  have inBank : ∀ y, y ∈ treeBlocks (fun i => leafOf pe (bank (at_ x 4) i)) 0 depth (at_ x 68) ++ entryHashed pe said (bank (at_ x 4) (at_ x 68)) →
      y ∈ bankHashed pe bank said log := fun y hy => List.mem_flatMap.2 ⟨x, hx, hy⟩
  have path : climbs (leaf ctx) (at_ x 68) (sibsOf x depth) =
      above (fun i => leafOf pe (bank (at_ x 4) i)) (0 + (sibsOf x depth).length) (at_ x 68 / 2 ^ (sibsOf x depth).length) := by
    rw [path, len, Nat.zero_add, Nat.div_eq_of_lt canon, b.root]
  rcases climbs_tree _ _ 0 _ _ lt (fun _ => leafOf_lt _ _) path with e | cl
  rotate_left
  · refine .inl (.inl (cl.mono (fun y hy => ?_) fun y hy => inBank y (List.mem_append_left _ (by rw [len] at hy; exact hy))))
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, hx, by rw [ek]; exact hy⟩))
  have e : keccakNat (cdRange ctx 394 216) = leafOf pe (bank (at_ x 4) (at_ x 68)) := e
  cases hb : bank (at_ x 4) (at_ x 68) with
  | none => rw [hb] at e; exact .inl (.inr e)
  | some en =>
    rw [hb] at e
    obtain ⟨long, mem⟩ := b.entries _ _ hb
    have here : ∀ y ∈ entryHashed pe said (some en), y ∈ bankHashed pe bank said log := fun y hy =>
      inBank y (List.mem_append_right _ (by rw [hb]; exact hy))
    have e : keccakNat (cdRange ctx 394 216) = keccakNat (entryBytes pe en) := e
    have m₁ : cdRange ctx 394 216 ∈ callHashed log ctx := List.mem_cons_of_mem _ List.mem_cons_self
    have m₂ : entryBytes pe en ∈ bankHashed pe bank said log := here _ List.mem_cons_self
    rcases same_or m₁ m₂ e with s | cl
    rotate_left
    · exact .inl (.inl cl)
    obtain ⟨id, kd, py⟩ := shown_entry long s
    have id : Bytes.toNat (raw en.id) = orderId ctx := id.symm.trans own
    have u : Bytes.toNat (raw en.id) = keccakNat (be 14 OrderEscrow.termsTag ++ said en.id) := tm.id (en.id, en.outcome) mem
    have t : orderId ctx = keccakNat (be 14 OrderEscrow.termsTag ++ said en.id) := id.symm.trans u
    have m₁ : cdRange ctx 4 390 ∈ callHashed log ctx := List.mem_cons_self
    have m₂ : be 14 OrderEscrow.termsTag ++ said en.id ∈ bankHashed pe bank said log := here _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rcases same_or m₁ m₂ (show keccakNat (cdRange ctx 4 390) = _ from t) with s | cl
    rotate_left
    · exact .inl (.inl cl)
    rw [show (390 : Nat) = 14 + 376 from rfl, cdRange_split] at s
    exact .inr ⟨en.id, en.outcome, mem, id, (List.append_inj s (by rw [cdRange_length, be_length])).2.symm, kd, py⟩

/-! ## Onboarding -/

variable {H : Book.Comp} {Q : Book.Asked} {M : Type} {N : Book.Native M} {vault here : Book.Dg} {a : Book.Desk'}

/-- Committed activity at one escrow address. Each settlement contributes its
order id once, before any calls made by the recipient. A frame segment is
execution outside the escrow, with no committed writes to its storage. -/
inductive EscrowHistory (pe : OrderEscrow.Params) (c : CallContext) : World → List Nat → World → Prop where
  | frame {u v : World} (same : ∀ k, slot c v k = slot c u k) : EscrowHistory pe c u [] v
  | fund {u v : World} {x : CallContext} (here : x.recipient = c.recipient)
      (out : OrderEscrow.Outcome pe x u v) (fresh : slot x u (orderId x) = 0) :
      EscrowHistory pe c u [] v
  | pay {u gate mid v : World} {x : CallContext} {to : Nat} {inner : List Nat}
      (here : x.recipient = c.recipient)
      (known : Ran x true u gate pe.gate 0 (callInput OrderEscrow.Sel.known [leaf x] []) [1])
      (own : at_ x 413 = pe.program ∧ at_ x 445 = pe.genesis ∧ recordOf x = orderId x)
      (who : OrderEscrow.Selected x to) (written : mid = write x gate (orderId x) 2)
      (open_ : slot x u (orderId x) = 1) (closed : slot x mid (orderId x) = 2)
      (rest : ∀ k, k < 2 ^ 256 → k ≠ orderId x → slot x mid k = slot x u k)
      (paid : Ran x false mid v to (amount x) [] []) (callbacks : EscrowHistory pe c mid inner v) :
      EscrowHistory pe c u (orderId x :: inner) v
  | seq {u v z : World} {xs ys : List Nat} (a : EscrowHistory pe c u xs v)
      (b : EscrowHistory pe c v ys z) : EscrowHistory pe c u (xs ++ ys) z

/-- The number of committed payouts for a key is exactly the change in its
closed bit, including payouts during reentrant calls. -/
theorem EscrowHistory.count {u v : World} {xs : List Nat} (run : EscrowHistory pe c u xs v)
    {k : Nat} (lt : k < 2 ^ 256) :
    xs.count k + (if slot c u k = 2 then 1 else 0) = (if slot c v k = 2 then 1 else 0) := by
  induction run with
  | frame same => simp [same]
  | @fund u v x here out fresh =>
    cases out with
    | settled _ _ _ _ was => omega
    | funded _ _ _ _ _ _ _ _ _ _ now rest =>
      rw [← slot_congr here, ← slot_congr here v]
      by_cases eq : k = orderId x
      · simp [eq, fresh, now]
      · simp [rest k lt eq]
  | @pay u gate mid v x to inner here _ _ _ _ was closed rest _ _ ih =>
    rw [← ih, ← slot_congr here u, ← slot_congr here mid]
    by_cases eq : k = orderId x
    · simp [eq, was, closed]
    · simp [Ne.symm eq, rest k lt eq]
  | seq _ _ left right => rw [List.count_append]; omega

/-- Any history contains at most one payment of an order. After that payment
every continuation keeps the slot closed and contains zero more payments. -/
theorem never_double_settled {u v : World} {xs : List Nat} (run : EscrowHistory pe c u xs v)
    {k : Nat} (lt : k < 2 ^ 256) :
    xs.count k ≤ 1 ∧ ((slot c u k = 2 ∨ k ∈ xs) → slot c v k = 2 ∧
      ∀ {ys z}, EscrowHistory pe c v ys z → slot c z k = 2 ∧ ys.count k = 0) := by
  have count := run.count lt
  refine ⟨?_, fun h => ?_⟩
  · exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq count)) (by split <;> decide)
  have closed : slot c v k = 2 := by
    apply Classical.byContradiction
    intro open_
    rw [ite_eq_right open_] at count
    rcases h with h | h
    · rw [ite_eq_left h] at count; omega
    · have := List.count_pos_iff.mpr h; omega
  refine ⟨closed, fun {ys z} more => ?_⟩
  have later := more.count lt
  rw [ite_eq_left closed] at later
  split at later <;> omega

/-- The payment recipient's committed escrow activity must be accounted for.
In particular a child that leaves escrow storage alone has an empty trace.
`Ran` alone describes an unrestricted non-static call. -/
def Callbacks (pe : OrderEscrow.Params) (ctx : CallContext) (w w' : World) : Prop :=
  ∀ gate to, Ran ctx true w gate pe.gate 0 (callInput OrderEscrow.Sel.known [leaf ctx] []) [1] →
    OrderEscrow.Selected ctx to →
    let mid := write ctx gate (orderId ctx) 2
    Ran ctx false mid w' to (amount ctx) [] [] → ∃ inner, EscrowHistory pe ctx mid inner w'

/-- The first payment, any callbacks, and every continuation together contain
exactly one payment of this order at this escrow. -/
structure PaidOnce (pe : OrderEscrow.Params) (ctx : CallContext) (w w' : World) : Prop where
  closed : slot ctx w' (orderId ctx) = 2
  history : ∃ inner, EscrowHistory pe ctx w (orderId ctx :: inner) w' ∧
    ∀ {ys z}, EscrowHistory pe ctx w' ys z → slot ctx z (orderId ctx) = 2 ∧
      ((orderId ctx :: inner) ++ ys).count (orderId ctx) = 1

theorem paid_once {w' : World} (o : OrderEscrow.Outcome pe ctx w w') (was : slot ctx w (orderId ctx) = 1)
    (tracked : Callbacks pe ctx w w') : PaidOnce pe ctx w w' := by
  cases o with
  | funded _ fresh => omega
  | settled gate mid _ to _ known own who closed rest paid written =>
    subst mid
    obtain ⟨inner, h⟩ := tracked gate to known who paid
    have run : EscrowHistory pe ctx w (orderId ctx :: inner) w' := .pay rfl known own who rfl was closed rest paid h
    obtain ⟨_, done⟩ := never_double_settled run OrderEscrow.id_lt
    obtain ⟨last, stays⟩ := done (.inr List.mem_cons_self)
    refine ⟨last, inner, run, fun {ys z} more => ⟨(stays more).1, ?_⟩⟩
    have count := (EscrowHistory.seq run more).count (OrderEscrow.id_lt (ctx := ctx))
    simpa [was, (stays more).1] using count

/-- No callback assumption is needed for code-free payout recipients.
This also covers precompiles whose accounts have empty bytecode. -/
theorem Callbacks.of_plain {w' : World} (d : Deployed pg ctx w pe.gate)
    (held : w.state.Protected ctx.recipient)
    (empty : ∀ to, OrderEscrow.Selected ctx to → (w.state.get (Nat.toU256 to).toAddress).code.size = 0) :
    Callbacks pe ctx w w' := by
  intro gate to read selected
  dsimp only
  intro paid
  exact ⟨[], .frame (EscrowPayment.payout_slots d held (empty to selected) read paid)⟩

/-- Closing an escrow and paying the selected code-free account keeps the
order closed across any number of later calls, including reentrant calls. -/
theorem paid_once_of_plain {w' : World} (o : OrderEscrow.Outcome pe ctx w w')
    (was : slot ctx w (orderId ctx) = 1) (d : Deployed pg ctx w pe.gate)
    (held : w.state.Protected ctx.recipient)
    (empty : ∀ to, OrderEscrow.Selected ctx to → (w.state.get (Nat.toU256 to).toAddress).code.size = 0) :
    PaidOnce pe ctx w w' :=
  paid_once o was (Callbacks.of_plain d held empty)

/-- A recipient contract may store a receipt and issue static callbacks.
Check the code that the chain actually selects, including EIP-7702. -/
theorem Callbacks.of_wallet {w' : World} (d : Deployed pg ctx w pe.gate)
    (held : w.state.Protected ctx.recipient)
    (wallet : ∀ to, OrderEscrow.Selected ctx to →
      (Nat.toU256 to).toAddress ≠ ctx.recipient ∧
      EscrowPayment.WalletCode (EscrowPayment.effective ctx.block.rules w (Nat.toU256 to).toAddress)) :
    Callbacks pe ctx w w' := by
  intro gate to read selected
  dsimp only
  intro paid
  obtain ⟨apart, safe⟩ := wallet to selected
  exact ⟨[], .frame (EscrowPayment.wallet_slots d held apart safe read paid)⟩

theorem paid_once_of_wallet {w' : World} (o : OrderEscrow.Outcome pe ctx w w')
    (was : slot ctx w (orderId ctx) = 1) (d : Deployed pg ctx w pe.gate)
    (held : w.state.Protected ctx.recipient)
    (wallet : ∀ to, OrderEscrow.Selected ctx to →
      (Nat.toU256 to).toAddress ≠ ctx.recipient ∧
      EscrowPayment.WalletCode (EscrowPayment.effective ctx.block.rules w (Nat.toU256 to).toAddress)) :
    PaidOnce pe ctx w w' :=
  paid_once o was (Callbacks.of_wallet d held wallet)

#assert_std_axioms Callbacks.of_wallet paid_once_of_wallet
#assert_std_axioms Callbacks.of_plain paid_once_of_plain

/-- **The escrow closes the order before paying, either for the maker's own deposit or back to the maker.** A call of `settle` finished for a funded order. The gate it
asked began empty and was sent `log`; the vault `d` came from an opened one by its program's instructions; `i` is the invoice that the maker hashed into the
terms. Then the order is closed in the world from which the escrow pays, the payment is for the order amount, and

* to the payee of a fill: the vault keeps the record of it, and the deposit is `i`'s: its lamports, for its account, and should the vault freeze first,
  back to `i`'s holder. The payee had the ether for nothing less;
* or to the maker, after an expiry: the vault keeps that record, and no instruction from here on makes a fill of this order.

The payment and record conclusions hold for arbitrary recipients. Accounting for callbacks additionally gives final closure and exactly one payment over every continuation.
Otherwise two strings in the two lists of `Broke` clash, or two blocks that the vault's program hashed do. -/
theorem zero_sol_shielded_onboarding_atomic_conservation {w' : World} (o : OrderEscrow.Outcome pe ctx w w') (was : slot ctx w (orderId ctx) = 1)
    (dep : Deployed pg ctx w pe.gate) (hG : c.recipient = (Nat.toU256 pe.gate).toAddress) (new : ∀ k, slot c w₀ k = 0) (hist : Calls pg c w₀ log w)
    (means : Means pg pe d.records bank log) (tm : Terms said d.records)
    (op : Book.Opened a) (desk : Book.Then H Q N vault here (fun k => asks (said k)) (Book.program H) a d) {i : Book.Invoice}
    (names : Book.Names H (asks (cdRange ctx 18 376)) i) (hashed : Book.ChainIn H Q Book.Dg.zero i.blocks) :
    Broke pe bank said log ctx ∨ Book.Broken H Q ∨ ∃ (w1 : World) (k : Book.Dg), slot ctx w1 (orderId ctx) = 2 ∧ (Callbacks pe ctx w w' → PaidOnce pe ctx w w') ∧ Bytes.toNat (raw k) = orderId ctx ∧
      ((∃ p t j, Ran ctx false w1 w' (payee ctx) (amount ctx) [] [] ∧ payee ctx = Bytes.toNat ((raw p).take 20) ∧ (k, .filled p t j) ∈ d.records ∧
          (j, i) ∈ d.made ∧ d.v.deposits[j]? = some (i.back, i.amount.toNat)) ∨
        ∃ t, Ran ctx false w1 w' (maker ctx) (amount ctx) [] [] ∧ (k, .expired t) ∈ d.records ∧
          ∀ d', Book.Then H Q N vault here (fun k => asks (said k)) (Book.program H) d d' → ∀ p t' j, (k, .filled p t' j) ∉ d'.records) := by
  have once := paid_once o was
  cases o with
  | funded _ fresh => rw [fresh] at was; exact absurd was (by decide)
  | settled w0 w1 _ to _ known own who closed _ paid =>
    rcases record_shown dep hG new hist means tm known own.2.2 with br | ⟨k, o, mem, id, terms, kd, py⟩
    · exact .inl br
    refine .inr ?_
    rcases who with ⟨k1, _, rfl, _⟩ | ⟨k2, _, rfl⟩
    · rw [k1] at kd
      cases o with
      | expired t => exact absurd (show (1 : UInt8) = 2 from kd) (by decide)
      | filled p t j =>
        refine (Book.filled_as_invoiced op desk mem (by rw [terms]; exact names) hashed).imp_right fun ⟨made, dp⟩ => ?_
        exact ⟨w1, k, closed, once, id, .inl ⟨p, t, j, paid, py, mem, made, dp⟩⟩
    · rw [k2] at kd
      cases o with
      | filled p t j => exact absurd (show (2 : UInt8) = 1 from kd) (by decide)
      | expired t =>
        exact .inr ⟨w1, k, closed, once, id, .inr ⟨t, paid, mem, fun d' more => (Book.expired_is_not_delivered op desk more mem).2⟩⟩

/-- **A settled order settles no more**: from a world where its word is 2 no call of the escrow for it finishes. -/
theorem settled_once {w' : World} (was : slot ctx w (orderId ctx) = 2) : ¬ OrderEscrow.Outcome pe ctx w w' := by
  intro o
  cases o with
  | funded _ fresh => rw [fresh] at was; exact absurd was (by decide)
  | settled _ _ _ _ one => rw [one] at was; exact absurd was (by decide)

/-- **No order is filled to one and expired to another.** Two calls show the gate's answers for records of one order, in whichever worlds, after whichever
calls of the gate: not one of a fill and the other of an expiry. So the solver and the maker are not both paid, here or by another escrow with the
same gate, vault and origin. -/
theorem conflicting_gate_reads {ctx' : CallContext} {w' w0' : World} {log' : List CallContext} (dep : Deployed pg ctx w pe.gate)
    (dep' : Deployed pg ctx' w' pe.gate) (hG : c.recipient = (Nat.toU256 pe.gate).toAddress) (new : ∀ k, slot c w₀ k = 0) (hist : Calls pg c w₀ log w)
    (hist' : Calls pg c w₀ log' w')
    (means : Means pg pe d.records bank log) (means' : Means pg pe d.records bank log') (tm : Terms said d.records)
    (op : Book.Opened a) (desk : Book.Then H Q N vault here (fun k => asks (said k)) (Book.program H) a d)
    (known : Ran ctx true w w0 pe.gate 0 (callInput OrderEscrow.Sel.known [leaf ctx] []) [1])
    (known' : Ran ctx' true w' w0' pe.gate 0 (callInput OrderEscrow.Sel.known [leaf ctx'] []) [1]) (own : recordOf ctx = orderId ctx)
    (own' : recordOf ctx' = orderId ctx') (one : orderId ctx = orderId ctx') (filled : kind ctx = 1) (expired : kind ctx' = 2) :
    Broke pe bank said log ctx ∨ Broke pe bank said log' ctx' := by
  rcases record_shown dep hG new hist means tm known own with br | ⟨k, o, mem, id, _, kd, _⟩
  · exact .inl br
  rcases record_shown dep' hG new hist' means' tm known' own' with br | ⟨k', o', mem', id', _, kd', _⟩
  · exact .inr br
  obtain rfl : k = k' := raw_inj (num_inj (by rw [raw_length, raw_length]) (id.trans (one.trans id'.symm)))
  obtain rfl := Book.records_agree op desk (.same d) mem mem'
  rw [filled] at kd; rw [expired] at kd'
  exact absurd (kd.trans kd'.symm) (by decide)
end

/-! ## The note that an order is for -/

section
variable (ctx : CallContext)

/-- The commitment of the note: the first 32 bytes of the terms' `bus`. -/
def noteOf : Bytes := cdRange ctx 314 32
def nullifierOf : Bytes := cdRange ctx 82 32
def nonceOf : Nat := at_ ctx 362

/-- `DRGXC/ONBOARD/v1`. -/
def planTag : Nat := 0x44524758432f4f4e424f4152442f7631

/-- What the nonce is the hash of: the note, the digest of its sealed record, the account of the ledger that is paid, and the origin's nullifier. -/
def planBytes (note memo account nullifier : Bytes) : Bytes := be 16 planTag ++ (note ++ (memo ++ (account ++ nullifier)))
end

/-- **One order names one note**, or the two calls' terms clash. -/
theorem one_note_an_order {ctx ctx' : CallContext} (one : orderId ctx = orderId ctx') :
    (noteOf ctx = noteOf ctx' ∧ nullifierOf ctx = nullifierOf ctx' ∧ nonceOf ctx = nonceOf ctx') ∨ Clash [cdRange ctx 4 390] [cdRange ctx' 4 390] := by
  refine (same_or List.mem_cons_self List.mem_cons_self one).imp_left fun h => ?_
  have parts : ∀ c : CallContext, cdRange c 4 390 = cdRange c 4 78 ++ (cdRange c 82 32 ++ (cdRange c 114 200 ++ (cdRange c 314 32 ++ (cdRange c 346 16 ++ cdRange c 362 32)))) :=
    fun c => cut rfl rfl <| cut rfl rfl <| cut rfl rfl <| cut rfl rfl <| cut rfl rfl rfl
  rw [parts ctx, parts ctx'] at h
  obtain ⟨-, h⟩ := List.append_inj h (by rw [cdRange_length, cdRange_length])
  obtain ⟨nf, h⟩ := List.append_inj h (by rw [cdRange_length, cdRange_length])
  obtain ⟨-, h⟩ := List.append_inj h (by rw [cdRange_length, cdRange_length])
  obtain ⟨nt, h⟩ := List.append_inj h (by rw [cdRange_length, cdRange_length])
  obtain ⟨-, nc⟩ := List.append_inj h (by rw [cdRange_length, cdRange_length])
  exact ⟨nt, nf, congrArg Bytes.toNat nc⟩

/-- **One order has one plan**: two plans that open its nonce are of one note, one sealed record and one account, or their bytes clash. So whoever is shown
a record or an account for the order can tell whether it is the maker's. -/
theorem one_plan_an_order {ctx : CallContext} {note memo account nf note' memo' account' nf' : Bytes} (l1 : note.length = note'.length)
    (l2 : memo.length = memo'.length) (l3 : account.length = account'.length) (h : nonceOf ctx = keccakNat (planBytes note memo account nf))
    (h' : nonceOf ctx = keccakNat (planBytes note' memo' account' nf')) :
    (note = note' ∧ memo = memo' ∧ account = account' ∧ nf = nf') ∨ Clash [planBytes note memo account nf] [planBytes note' memo' account' nf'] := by
  refine (same_or List.mem_cons_self List.mem_cons_self (h.symm.trans h')).imp_left fun h => ?_
  obtain ⟨-, h⟩ := List.append_inj h rfl
  obtain ⟨e1, h⟩ := List.append_inj h l1
  obtain ⟨e2, h⟩ := List.append_inj h l2
  obtain ⟨e3, e4⟩ := List.append_inj h l3
  exact ⟨e1, e2, e3, e4⟩

section
open PanZk.Pool.NoteLedger hiding Word Good
open PanZk.Pool.Pool5Spend (note5Tag)

/-- What a payment into one note is to the account of notes (`shielded_amm::Op::Shield`): it spends none, makes that one, and takes its amount in. -/
def shieldOf (d : Nat) (scope : List PanZk.Pool.NoteLedger.Word) (n : Note) : Act d scope := ⟨[], [n], fun a => ((total a [n] : Nat) : Int), fun _ => 0⟩

open PanZk.Pool.PoolSpend (QuadStep StepWF climb treeNode treeNode_length poolLeaf poolLeaf_length pathRoot pathIdx)
open PanZk.Pool.Pool5Spend (QuadMemberAt pool5Root)

/-- Follow the base-four digits of the index down from its ancestor at height
`d`. Each sibling is the actual node of the same tree at the next height. -/
theorem path_to_index (lf : Nat → List PanZk.Pool.NoteLedger.Word) (width : ∀ i, (lf i).length = 4)
    (i : Nat) (d : Nat) : ∃ ps : List QuadStep, ps.length = d ∧ (∀ s ∈ ps, StepWF s) ∧
      pathRoot ps (lf i) = treeNode lf d (i / 4 ^ d) ∧ pathIdx ps (i / 4 ^ d) = i := by
  induction d with
  | zero => exact ⟨[], rfl, by simp, by simp [pathRoot, treeNode], by simp [pathIdx]⟩
  | succ d ih =>
    obtain ⟨ps, len, wf, root, idx⟩ := ih
    let j := i / 4 ^ (d+1)
    have parent : i / 4 ^ d / 4 = j := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    let child := treeNode lf d
    have w : ∀ k, (child k).length = 4 := treeNode_length lf width d
    have step : ∃ s : QuadStep, StepWF s ∧ 4 * j + s.1 = i / 4 ^ d ∧
        climb s (child (i / 4 ^ d)) = treeNode lf (d+1) j := by
      have cases4 : i / 4 ^ d = 4*j ∨ i / 4 ^ d = 4*j+1 ∨ i / 4 ^ d = 4*j+2 ∨ i / 4 ^ d = 4*j+3 := by omega
      rcases cases4 with e | e | e | e <;> rw [e]
      · exact ⟨(0, child (4*j+1), child (4*j+2), child (4*j+3)), ⟨by simp, w _, w _, w _⟩, rfl, rfl⟩
      · exact ⟨(1, child (4*j), child (4*j+2), child (4*j+3)), ⟨by simp, w _, w _, w _⟩, rfl, rfl⟩
      · exact ⟨(2, child (4*j), child (4*j+1), child (4*j+3)), ⟨by simp, w _, w _, w _⟩, rfl, rfl⟩
      · exact ⟨(3, child (4*j), child (4*j+1), child (4*j+2)), ⟨by simp, w _, w _, w _⟩, rfl, rfl⟩
    obtain ⟨s, good, pos, up⟩ := step
    refine ⟨s :: ps, by simp [len], List.forall_mem_cons.2 ⟨good, wf⟩, ?_, ?_⟩
    · rw [pathRoot, root]; exact up
    · change pathIdx ps (4*j + s.1) = i
      rwa [pos]

/-- The complete made list fits under a retained root. -/
structure Retained (d : Nat) (L : Notes) : Prop where
  capacity : L.made.length ≤ 4 ^ d
  rooted : pool5Root d (leavesOf L.made) ∈ L.anchors

theorem Retained.member {d : Nat} {L : Notes} (r : Retained d L) {j : Nat} {n : Note}
    (atIndex : L.made[j]? = some n) : QuadMemberAt d (pool5Root d (leavesOf L.made)) n.cm j := by
  have lt := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp atIndex).1 r.capacity
  obtain ⟨ps, len, wf, root, idx⟩ :=
    path_to_index _ (poolLeaf_length (leavesOf L.made) (leaves_length _)) j d
  have leafAt : poolLeaf (leavesOf L.made) j = n.cm := by simp [poolLeaf, leavesOf, atIndex]
  rw [Nat.div_eq_of_lt lt, leafAt] at root
  rw [Nat.div_eq_of_lt lt] at idx
  exact ⟨ps, len, wf, root, idx⟩

/-- Receiver admission checks the entire output batch before applying the
accounting transition, including when the leg is unrelated to an order. -/
structure Admits {d : Nat} {scope : List PanZk.Pool.NoteLedger.Word} (L : Notes) (t : Act d scope) (M : Notes) : Prop where
  room : L.made.length + t.outs.length ≤ 4 ^ d
  applied : L.act t = some M

/-- In particular a full tree refuses every nonempty output batch, even
when the accounting transition alone would still append it. -/
theorem full_tree_refuses_outputs {d : Nat} {scope : List PanZk.Pool.NoteLedger.Word}
    {L M : Notes} {t : Act d scope} (full : 4 ^ d ≤ L.made.length) (more : t.outs ≠ []) :
    ¬ Admits L t M := by
  intro step
  have := step.room
  exact more (List.eq_nil_of_length_eq_zero (by omega))

theorem spendAll_made {d : Nat} {scope : List PanZk.Pool.NoteLedger.Word} : ∀ (l : List (Input d scope)) {L M : Notes}, L.spendAll l = some M → M.made = L.made
  | [], _, _, h => by obtain rfl := Option.some.inj h; rfl
  | x :: l, L, M, h => by
    simp only [Notes.spendAll] at h
    split at h
    · exact (spendAll_made l (L := L.spend x) h).trans rfl
    · cases h

/-- A leg adds its notes at the end of the tree, and keeps the root after it. -/
theorem act_made {d : Nat} {scope : List PanZk.Pool.NoteLedger.Word} {L M : Notes} {t : Act d scope} (h : Admits L t M) :
    M.made = L.made ++ t.outs ∧ Retained d M := by
  obtain ⟨room, h⟩ := h
  simp only [Notes.act, Option.map_eq_some_iff] at h
  obtain ⟨S, hS, rfl⟩ := h
  have e := spendAll_made _ hS
  exact ⟨congrArg (· ++ t.outs) e, ⟨by simpa only [List.length_append, e] using room, List.mem_cons_self⟩⟩

/-- **The note lands.** The account of notes takes the payment; what it takes in is what the note is worth; the note is the last of its tree, under a root
that is kept, and unspent; and the private balance grows by its amount and by nothing else. -/
theorem note_lands {Q : Asked} {d : Nat} {scope : List PanZk.Pool.NoteLedger.Word} {L : Notes} {n : Note} (g : PanZk.Pool.NoteLedger.Good Q d scope L) (shaped : n.Shaped) (hashed : Q note5Tag n.block)
    (room : L.made.length < 4 ^ d) :
    (shieldOf d scope n).Even ∧ ∃ L', Admits L (shieldOf d scope n) L' ∧ PanZk.Pool.NoteLedger.Good Q d scope L' ∧ L'.made[L.made.length]? = some n ∧
      L.made.length ∉ L'.used ∧ Retained d L' ∧ QuadMemberAt d (pool5Root d (leavesOf L'.made)) n.cm L.made.length ∧
      ∀ a, L'.live a = L.live a + total a [n] := by
  have q : (shieldOf d scope n).Hashed Q := ⟨fun _ h => (List.not_mem_nil h).elim, fun m h => (List.mem_singleton.1 h) ▸ ⟨shaped, hashed⟩⟩
  have did : Admits L (shieldOf d scope n) _ := ⟨room, rfl⟩
  have kept := (act_made did).2
  refine ⟨fun a => by simp [shieldOf, taken], _, did, ?_⟩
  rcases act_ok g q did.applied with ⟨g', v⟩ | ⟨_, h, _⟩
  · refine ⟨g', List.getElem?_concat_length, fun h => ?_, kept, kept.member List.getElem?_concat_length, fun a => ?_⟩
    · have := g.used_lt _ h; omega
    · have := v a
      simpa [shieldOf, taken] using this
  · cases h

/-! ## In one step: the solver makes the note -/

/-- What an account of notes keeps that takes orders: its notes, and the record of each order that was filled or expired. A fill's has the place of its note. -/
structure NoteDesk where
  notes : Notes
  records : List (Book.Dg × Book.Outcome)

/-- The 32 bytes of a note's commitment. -/
def cmBytes (n : Note) : Bytes := n.cm.flatMap le

/-- The note is the one that the terms `t` ask for at the account with the name `here`: lamports, as many as they say, with no tag, under their commitment. It is
the opening that is looked at: a commitment by itself does not say what it is worth. -/
structure Fits (here : Book.Dg) (t : Bytes) (n : Note) : Prop where
  scope : (asks t).scope = here
  native : n.asset = List.replicate 4 0#64
  plain : n.tag = List.replicate 4 0#64
  lamports : n.amount = (asks t).amount
  some_ : n.amount ≠ 0#64
  named : cmBytes n = (t.drop 296).take 32

/-- One instruction at `now`. **A fill makes the note and the record together**: whoever sends it pays the note's lamports, as in any payment into a note. -/
inductive Fills (Q : Asked) (d : Nat) (scope : List PanZk.Pool.NoteLedger.Word) (here : Book.Dg) (terms : Book.Dg → Bytes) (now : Nat) : NoteDesk → NoteDesk → Prop where
  | fill (D : NoteDesk) (k payee : Book.Dg) (n : Note) (L : Notes) (fits : Fits here (terms k) n) (shaped : n.Shaped) (hashed : Q note5Tag n.block)
      (paid : payee ≠ Book.Dg.zero) (time : now ≤ (asks (terms k)).expiry) (fresh : k ∉ D.records.map (·.1)) (made : Admits D.notes (shieldOf d scope n) L) :
      Fills Q d scope here terms now D ⟨L, (k, .filled payee now D.notes.made.length) :: D.records⟩
  | expire (D : NoteDesk) (k : Book.Dg) (order : (asks (terms k)).scope = here) (time : (asks (terms k)).expiry < now) (fresh : k ∉ D.records.map (·.1)) :
      Fills Q d scope here terms now D ⟨D.notes, (k, .expired now) :: D.records⟩
  /-- Everything else that is done with notes. -/
  | rest (D : NoteDesk) (t : Act d scope) (L : Notes) (did : Admits D.notes t L) : Fills Q d scope here terms now D ⟨L, D.records⟩

/-- From one desk to another by some instructions. -/
inductive NoteRuns (Q : Asked) (d : Nat) (scope : List PanZk.Pool.NoteLedger.Word) (here : Book.Dg) (terms : Book.Dg → Bytes) : NoteDesk → NoteDesk → Prop where
  | same (D : NoteDesk) : NoteRuns Q d scope here terms D D
  | step {A B C : NoteDesk} (now : Nat) (h : NoteRuns Q d scope here terms A B) (m : Fills Q d scope here terms now B C) : NoteRuns Q d scope here terms A C

/-- What every instruction keeps. -/
structure NotesKept (d : Nat) (here : Book.Dg) (terms : Book.Dg → Bytes) (D : NoteDesk) : Prop where
  once : (D.records.map (·.1)).Nodup
  retained : Retained d D.notes
  filled : ∀ k p t j, (k, Book.Outcome.filled p t j) ∈ D.records →
    p ≠ Book.Dg.zero ∧ t ≤ (asks (terms k)).expiry ∧ ∃ n, D.notes.made[j]? = some n ∧ Fits here (terms k) n
  expired : ∀ k t, (k, Book.Outcome.expired t) ∈ D.records → (asks (terms k)).expiry < t

section
variable {Q : Asked} {d : Nat} {scope : List PanZk.Pool.NoteLedger.Word} {here : Book.Dg} {terms : Book.Dg → Bytes} {A B D : NoteDesk}

theorem runs_kept (start : A.records = []) (rooted : Retained d A.notes)
    (h : NoteRuns Q d scope here terms A D) : NotesKept d here terms D := by
  induction h with
  | same => exact ⟨by simp [start], rooted, by simp [start], by simp [start]⟩
  | @step B C now _ m ih =>
    have stays : ∀ {L : Notes} {l : List Note}, L.made = B.notes.made ++ l → ∀ {j : Nat} {n : Note}, B.notes.made[j]? = some n → L.made[j]? = some n := by
      intro L l e j n h
      rw [e]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h
    cases m with
    | fill k payee n L fits _ _ paid time fresh made =>
      obtain ⟨e, root⟩ := act_made made
      have e : L.made = B.notes.made ++ [n] := e
      refine ⟨List.nodup_cons.2 ⟨fresh, ih.once⟩, root, fun k' p t j m => ?_, fun k' t m => ?_⟩
      · rcases List.mem_cons.1 m with q | m
        · simp only [Prod.mk.injEq, Book.Outcome.filled.injEq] at q
          obtain ⟨rfl, rfl, rfl, rfl⟩ := q
          exact ⟨paid, time, n, by show L.made[_]? = _; rw [e]; exact List.getElem?_concat_length, fits⟩
        · obtain ⟨z, x, n', h, f⟩ := ih.filled k' p t j m
          exact ⟨z, x, n', stays e h, f⟩
      · rcases List.mem_cons.1 m with q | m
        · simp at q
        · exact ih.expired k' t m
    | expire k order time fresh =>
      refine ⟨List.nodup_cons.2 ⟨fresh, ih.once⟩, ih.retained, fun k' p t j m => ?_, fun k' t m => ?_⟩
      · rcases List.mem_cons.1 m with q | m
        · simp at q
        · exact ih.filled k' p t j m
      · rcases List.mem_cons.1 m with q | m
        · simp only [Prod.mk.injEq, Book.Outcome.expired.injEq] at q
          obtain ⟨rfl, rfl⟩ := q; exact time
        · exact ih.expired k' t m
    | rest t L did =>
      obtain ⟨e, root⟩ := act_made did
      exact ⟨ih.once, root, fun k p t j m => let ⟨z, x, n, h, f⟩ := ih.filled k p t j m; ⟨z, x, n, stays e h, f⟩, ih.expired⟩

theorem runs_trans (h : NoteRuns Q d scope here terms A B) (h' : NoteRuns Q d scope here terms B D) : NoteRuns Q d scope here terms A D := by
  induction h' with
  | same => exact h
  | step now _ m ih => exact .step now ih m

theorem note_record_stays (h : NoteRuns Q d scope here terms A D) {x : Book.Dg × Book.Outcome} (m : x ∈ A.records) : x ∈ D.records := by
  induction h with
  | same => exact m
  | step _ _ s ih =>
    cases s with
    | fill | expire => exact List.mem_cons_of_mem _ ih
    | rest => exact ih

theorem one_record : ∀ {l : List (Book.Dg × Book.Outcome)}, (l.map (·.1)).Nodup → ∀ {k : Book.Dg} {x y : Book.Outcome}, (k, x) ∈ l → (k, y) ∈ l → x = y
  | [], _, _, _, _, h, _ => (List.not_mem_nil h).elim
  | e :: l, n, k, x, y, hx, hy => by
    obtain ⟨f, n⟩ := List.nodup_cons.1 n
    have off : ∀ {z}, (k, z) ∈ l → e.1 ≠ k := fun h q => f (List.mem_map.2 ⟨_, h, q.symm⟩)
    rcases List.mem_cons.1 hx with ex | hx <;> rcases List.mem_cons.1 hy with ey | hy
    · exact (Prod.mk.inj (ex.trans ey.symm)).2
    · exact absurd (ex ▸ rfl) (off hy)
    · exact absurd (ey ▸ rfl) (off hx)
    · exact one_record n hx hy

/-- **A fresh order in time can be filled by whoever has its note's opening**, and the note is then in the tree, unspent, under a root that is kept. -/
theorem direct_fill_lands (g : PanZk.Pool.NoteLedger.Good Q d scope D.notes) {k payee : Book.Dg} {n : Note} {now : Nat} (fits : Fits here (terms k) n)
    (shaped : n.Shaped) (hashed : Q note5Tag n.block) (paid : payee ≠ Book.Dg.zero) (time : now ≤ (asks (terms k)).expiry) (fresh : k ∉ D.records.map (·.1))
    (room : D.notes.made.length < 4 ^ d) :
    ∃ L, Fills Q d scope here terms now D ⟨L, (k, .filled payee now D.notes.made.length) :: D.records⟩ ∧ PanZk.Pool.NoteLedger.Good Q d scope L ∧
      L.made[D.notes.made.length]? = some n ∧ D.notes.made.length ∉ L.used ∧ Retained d L ∧
      QuadMemberAt d (pool5Root d (leavesOf L.made)) n.cm D.notes.made.length ∧ ∀ a, L.live a = D.notes.live a + total a [n] :=
  let ⟨_, L, did, good, there, unspent, root, path, more⟩ := note_lands g shaped hashed room
  ⟨L, .fill D k payee n L fits shaped hashed paid time fresh did, good, there, unspent, root, path, more⟩
end

/-- The lamports that the terms ask for. -/
def lamportsOf (ctx : CallContext) : Nat := Bytes.toNat (cdRange ctx 202 8)

/-- Bytes of the terms are bytes of the call. -/
theorem terms_part {ctx : CallContext} {a b c : Nat} (h : a + (b + c) = 376) : ((cdRange ctx 18 376).drop a).take b = cdRange ctx (18 + a) b := by
  rw [cut (o := 18) h rfl (cdRange_split (18 + a) b c), List.drop_left' (cdRange_length _ _), List.take_left' (cdRange_length _ _)]

/-- **The escrow closes the order before paying, either for the maker's note, which is made, or back to the maker.** A call of `settle` finished for a funded order. The gate it asked
began empty and was sent `log`; the ledger's desk `D` came by its instructions from one with no records. Then the order is closed in the world from which the
escrow pays, the payment is for the order amount, and

* to the payee of a fill: the note whose commitment is in the terms is in the tree of notes, at the place that the record has, for the lamports of the terms, under
  a root that the account keeps. Nobody has anything left to do for it;
* or to the maker, after an expiry: that record is kept, and no instruction from here on makes a fill of this order.

The note position and refund exclusion hold independently of callbacks. Accounting for callbacks also gives closure after resumption. Otherwise two strings in the two lists of `Broke` clash. -/
theorem one_step_direct_note_onboarding_atomic {pg : WhirOrderGate.Params} {pe : OrderEscrow.Params} {ctx c : CallContext} {w₀ w w' : World} {log : List CallContext}
    {bank : Nat → Nat → Option Entry} {said : Book.Dg → Bytes} {Q : Asked} {d : Nat} {scope : List PanZk.Pool.NoteLedger.Word} {here : Book.Dg} {A D : NoteDesk}
    (o : OrderEscrow.Outcome pe ctx w w') (was : slot ctx w (orderId ctx) = 1) (dep : Deployed pg ctx w pe.gate)
    (hG : c.recipient = (Nat.toU256 pe.gate).toAddress) (new : ∀ k, slot c w₀ k = 0) (hist : Calls pg c w₀ log w) (means : Means pg pe D.records bank log)
    (tm : Terms said D.records) (start : A.records = []) (rooted : Retained d A.notes)
    (desk : NoteRuns Q d scope here said A D) :
    Broke pe bank said log ctx ∨ ∃ (w1 : World) (k : Book.Dg), slot ctx w1 (orderId ctx) = 2 ∧ (Callbacks pe ctx w w' → PaidOnce pe ctx w w') ∧ Bytes.toNat (raw k) = orderId ctx ∧
      ((∃ p t j n, Ran ctx false w1 w' (payee ctx) (amount ctx) [] [] ∧ payee ctx = Bytes.toNat ((raw p).take 20) ∧ (k, .filled p t j) ∈ D.records ∧
          D.notes.made[j]? = some n ∧ cmBytes n = noteOf ctx ∧ n.asset = List.replicate 4 0#64 ∧ n.amount.toNat = lamportsOf ctx ∧
          leavesOf D.notes.made j = some n.cm ∧ Retained d D.notes ∧
          QuadMemberAt d (pool5Root d (leavesOf D.notes.made)) n.cm j) ∨
        ∃ t, Ran ctx false w1 w' (maker ctx) (amount ctx) [] [] ∧ (k, .expired t) ∈ D.records ∧
          ∀ D', NoteRuns Q d scope here said D D' → ∀ p t' j, (k, .filled p t' j) ∉ D'.records) := by
  have once := paid_once o was
  cases o with
  | funded _ fresh => rw [fresh] at was; exact absurd was (by decide)
  | settled w0 w1 _ to _ known own who closed _ paid =>
    rcases record_shown dep hG new hist means tm known own.2.2 with br | ⟨k, o, mem, id, terms, kd, py⟩
    · exact .inl br
    have kept := runs_kept start rooted desk
    refine .inr ⟨w1, k, closed, once, id, ?_⟩
    rcases who with ⟨k1, _, rfl, _⟩ | ⟨k2, _, rfl⟩
    · rw [k1] at kd
      cases o with
      | expired t => exact absurd (show (1 : UInt8) = 2 from kd) (by decide)
      | filled p t j =>
        obtain ⟨_, _, n, there, f⟩ := kept.filled k p t j mem
        rw [terms] at f
        have name : cmBytes n = noteOf ctx := f.named.trans (terms_part (a := 296) (b := 32) (c := 48) rfl)
        have worth : n.amount.toNat = lamportsOf ctx := by
          have lt := Bytes.toNat_lt (cdRange ctx 202 8)
          rw [cdRange_length] at lt
          rw [f.lamports]
          show (BitVec.ofNat 64 (Bytes.toNat (((cdRange ctx 18 376).drop 184).take 8))).toNat = _
          rw [terms_part (a := 184) (b := 8) (c := 184) rfl, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by rw [show (2 : Nat) ^ 64 = 256 ^ 8 by decide]; exact lt)
        exact .inl ⟨p, t, j, n, paid, py, mem, there, name, f.native, worth, by simp only [leavesOf, there, Option.map_some], kept.retained, kept.retained.member there⟩
    · rw [k2] at kd
      cases o with
      | filled p t j => exact absurd (show (2 : UInt8) = 1 from kd) (by decide)
      | expired t =>
        refine .inr ⟨t, paid, mem, fun D' more p t' j m => ?_⟩
        cases one_record (runs_kept start rooted (runs_trans desk more)).once (note_record_stays more mem) m

/-! ## By a box: anybody lands the note -/

/-- Fields consumed by discovery. The node assigns the leaf index itself. -/
structure DiscoveryRecord where
  cm : Vector UInt8 32
  kem : Vector UInt8 1584
  body : Vector UInt8 40
  sealed : Option Bytes

/-- The exact preimage of evm_onboarding::memo_digest for a diversified payment. -/
def DiscoveryRecord.preimage (r : DiscoveryRecord) : Bytes :=
  "DRGXC/MEMO/v1".toUTF8.data.toList ++ (be 4 1584 ++ (r.kem.toList ++ r.body.toList))

/-- An account without a key: the commitment of its note, the note's lamports, and the fee of landing it (`NoteBox`). -/
structure Box where
  address : Book.Dg
  note : Bytes
  lamports : Nat
  fee : Nat
  memoDigest : Vector UInt8 32

/-- Zero keeps the old optional memo convention. A bound memo requires the
regular discovery frame, including its commitment and exact digest. -/
def Box.accepts (b : Box) (sent : Option DiscoveryRecord) : Prop :=
  (b.memoDigest = Vector.replicate 32 0 ∧ ∀ a, sent = some a → a.cm.toList = b.note) ∨
    ∃ r, sent = some r ∧ r.cm.toList = b.note ∧ r.sealed = none ∧
      keccakNat r.preimage = Bytes.toNat b.memoDigest.toList

/-- What the box has, and the notes of the ledger. -/
structure Boxed where
  has : Nat
  notes : Notes
  published : List (Nat × DiscoveryRecord)
  credited : List (Book.Dg × Nat)

/-- Deposits are numbered within the issuing vault. Keep the receipt on
the box even after its balance has been spent. -/
def Boxed.credit (S : Boxed) (i : Book.Invoice) (j : Nat) : Boxed :=
  { S with has := S.has + i.amount.toNat, credited := (i.scope, j) :: S.credited }

/-- Redeem the particular queued invoice to its own address, once. -/
structure Credits (v : Book.Desk') (i : Book.Invoice) (j : Nat) (b : Box) (S T : Boxed) : Prop where
  destination : i.to = b.address
  made : (j, i) ∈ v.made
  queued : v.v.deposits[j]? = some (i.back, i.amount.toNat)
  taken : j < v.v.inbox
  unclaimed : j ∉ v.v.reclaimed
  fresh : (i.scope, j) ∉ S.credited
  result : T = S.credit i j

/-- A queued deposit can be collected as soon as the vault's inbox cursor
passes its index, even if that happens after the source escrow has paid. -/
theorem credit_after_settlement
    {H : Book.Comp} {q : Book.Asked} {M : Type} {N : Book.Native M}
    {vault here : Book.Dg} {a v z : Book.Desk'} {terms : Book.Dg → Book.Asks}
    {b : Box} {i : Book.Invoice} {j : Nat} {S : Boxed}
    (op : Book.Opened a)
    (desk : Book.Then H q N vault here terms (Book.program H) a v)
    (made : (j, i) ∈ v.made) (dp : v.v.deposits[j]? = some (i.back, i.amount.toNat))
    (destination : i.to = b.address)
    (more : Book.Then H q N vault here terms (Book.program H) v z)
    (taken : j < z.v.inbox) (fresh : (i.scope, j) ∉ S.credited) :
    Credits z i j b S (S.credit i j) := by
  have stays : Book.Then H q N vault here terms (Book.program H) a z ∧
      (j, i) ∈ z.made ∧ z.v.deposits[j]? = some (i.back, i.amount.toNat) := by
    clear taken
    induction more with
    | same => exact ⟨desk, made, dp⟩
    | step now _ move ih =>
      refine ⟨.step now ih.1 move, ?_⟩
      cases move with
      | fill => exact ⟨List.mem_cons_of_mem _ ih.2.1,
          (List.getElem?_append_left (List.getElem?_eq_some_iff.1 ih.2.2).1).trans ih.2.2⟩
      | expire => exact ih.2
      | rest _ _ m => exact ⟨ih.2.1, PanZk.Zkvm.SolanaSquared.Book.deposits_stay m ih.2.2⟩
  refine ⟨destination, stays.2.1, stays.2.2, taken, ?_, fresh, rfl⟩
  intro reclaimed
  exact Nat.not_le_of_gt taken
    ((PanZk.Zkvm.SolanaSquared.Book.windout_no_double_claim
      (PanZk.Zkvm.SolanaSquared.Book.order_vault op stays.1)).2.2 j reclaimed)

#assert_std_axioms credit_after_settlement

/-- Assign the new leaf's index at the same step that makes the note. -/
def Boxed.publish (S : Boxed) (sent : Option DiscoveryRecord) : List (Nat × DiscoveryRecord) :=
  S.published ++ sent.toList.map (fun r => (S.notes.made.length, r))

/-- One instruction, with the lamports that come into the box by it and whether it lands a note. The box pays for its own note or not at all, and nobody is asked. -/
inductive Lands (Q : Asked) (d : Nat) (scope : List PanZk.Pool.NoteLedger.Word) (b : Box) : Nat → Nat → Boxed → Boxed → Prop where
  | comes (S : Boxed) (n : Nat) : Lands Q d scope b n 0 S { S with has := S.has + n }
  | credit {v : Book.Desk'} {i : Book.Invoice} {j : Nat} {S T : Boxed} (c : Credits v i j b S T) :
      Lands Q d scope b i.amount.toNat 0 S T
  | land (S : Boxed) (n : Note) (L : Notes) (shaped : n.Shaped) (hashed : Q note5Tag n.block) (native : n.asset = List.replicate 4 0#64)
      (named : cmBytes n = b.note) (worth : n.amount.toNat = b.lamports) (enough : b.lamports + b.fee ≤ S.has) (made : Admits S.notes (shieldOf d scope n) L)
      (sent : Option DiscoveryRecord) (publication : b.accepts sent) :
      Lands Q d scope b 0 1 S { S with has := S.has - (b.lamports + b.fee), notes := L, published := S.publish sent }
  /-- Everything else that is done with notes. -/
  | rest (S : Boxed) (t : Act d scope) (L : Notes) (did : Admits S.notes t L) : Lands Q d scope b 0 0 S { S with notes := L }

/-- Instructions, with all that came and how often a note was landed. -/
inductive Landed (Q : Asked) (d : Nat) (scope : List PanZk.Pool.NoteLedger.Word) (b : Box) : Nat → Nat → Boxed → Boxed → Prop where
  | same (S : Boxed) : Landed Q d scope b 0 0 S S
  | step {n k n' k' : Nat} {A B C : Boxed} (h : Landed Q d scope b n k A B) (m : Lands Q d scope b n' k' B C) : Landed Q d scope b (n + n') (k + k') A C

section
variable {Q : Asked} {d : Nat} {scope : List PanZk.Pool.NoteLedger.Word} {b : Box}

/-- A credit and the subsequent debit form one history with exactly one landing. -/
theorem Credits.then_land {v : Book.Desk'} {i : Book.Invoice} {j : Nat} {A S T : Boxed}
    (credit : Credits v i j b A S) (land : Lands Q d scope b 0 1 S T) :
    Landed Q d scope b i.amount.toNat 1 A T := by
  have received : Landed Q d scope b i.amount.toNat 0 A S := by
    simpa only [Nat.zero_add] using
      (Landed.step (Q := Q) (d := d) (scope := scope) (.same A) (.credit credit))
  exact .step received land

theorem credit_stays {n k : Nat} {A S : Boxed} (h : Landed Q d scope b n k A S)
    {key : Book.Dg × Nat} (old : key ∈ A.credited) : key ∈ S.credited := by
  induction h with
  | same => exact old
  | step _ m ih =>
    cases m with
    | credit c => rw [c.result]; exact List.mem_cons_of_mem _ (ih old)
    | comes | rest | land => exact ih old

/-- A later credit of this deposit is impossible, even after landing. -/
theorem credit_once {v v' : Book.Desk'} {i : Book.Invoice} {j n k : Nat} {A B S T : Boxed}
    (first : Credits v i j b A B) (later : Landed Q d scope b n k B S) :
    ∀ {i' : Book.Invoice}, i'.scope = i.scope → ¬ Credits v' i' j b S T := by
  intro i' same again
  exact again.fresh (credit_stays later (by rw [first.result, same]; exact List.mem_cons_self))

/-- **A box pays for its note and nothing else.** All that it had and got is what it has and, each time it paid, the lamports of its note and the fee; and there are as
many notes of its own, at different places of the tree, as times that it paid. -/
theorem box_only_into_note {n k : Nat} {A S : Boxed} (h : Landed Q d scope b n k A S)
    (start : Retained d A.notes) :
    Retained d S.notes ∧
    S.has + k * (b.lamports + b.fee) = A.has + n ∧ ∃ places : List Nat, places.length = k ∧ places.Nodup ∧
      ∀ j ∈ places, ∃ m, S.notes.made[j]? = some m ∧ cmBytes m = b.note ∧ m.amount.toNat = b.lamports ∧ m.asset = List.replicate 4 0#64 ∧
        QuadMemberAt d (pool5Root d (leavesOf S.notes.made)) m.cm j := by
  induction h with
  | same => exact ⟨start, by simp, [], rfl, List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
  | @step n k n' k' A B C _ m ih =>
    obtain ⟨prior, sum, places, len, apart, there⟩ := ih start
    have stays : ∀ {L : Notes} {l : List Note}, L.made = B.notes.made ++ l → Retained d L → ∀ j ∈ places,
        ∃ m, L.made[j]? = some m ∧ cmBytes m = b.note ∧ m.amount.toNat = b.lamports ∧ m.asset = List.replicate 4 0#64 ∧
          QuadMemberAt d (pool5Root d (leavesOf L.made)) m.cm j := by
      intro L l e kept j hj
      obtain ⟨m, h, name, worth, native, _⟩ := there j hj
      have atIndex : L.made[j]? = some m := by
        rw [e]; exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1).trans h
      exact ⟨m, atIndex, name, worth, native, kept.member atIndex⟩
    cases m with
    | credit c =>
      rw [c.result]
      exact ⟨prior, by simp only [Boxed.credit, Nat.add_zero]; omega, places, len, apart, there⟩
    | comes _ x => exact ⟨prior, by simp only [Nat.add_zero]; omega, places, len, apart, there⟩
    | rest _ t L did =>
      obtain ⟨e, kept⟩ := act_made did
      exact ⟨kept, by simpa using sum, places, len, apart, stays e kept⟩
    | land _ m L _ _ native named worth enough made _ _ =>
      have e : L.made = B.notes.made ++ [m] := (act_made made).1
      have kept := (act_made made).2
      refine ⟨kept, by simp only [Nat.add_mul, Nat.one_mul, Nat.add_zero]; omega, B.notes.made.length :: places, by simp [len],
        List.nodup_cons.2 ⟨fun hj => ?_, apart⟩, fun j hj => ?_⟩
      · obtain ⟨_, h, _⟩ := there _ hj
        exact absurd (List.getElem?_eq_some_iff.1 h).1 (Nat.lt_irrefl _)
      · rcases List.mem_cons.1 hj with rfl | hj
        · have atIndex : L.made[B.notes.made.length]? = some m := by rw [e]; exact List.getElem?_concat_length
          exact ⟨m, atIndex, named, worth, native, kept.member atIndex⟩
        · exact stays e kept j hj

/-- **Whoever has the opening lands the note** once the box has what it takes: it is in the tree, unspent, under a root that is kept. -/
theorem box_lands {S : Boxed} (g : PanZk.Pool.NoteLedger.Good Q d scope S.notes) {n : Note} (shaped : n.Shaped) (hashed : Q note5Tag n.block)
    (native : n.asset = List.replicate 4 0#64) (named : cmBytes n = b.note) (worth : n.amount.toNat = b.lamports) (enough : b.lamports + b.fee ≤ S.has)
    (room : S.notes.made.length < 4 ^ d) {sent : Option DiscoveryRecord} (publication : b.accepts sent) :
    ∃ L, Lands Q d scope b 0 1 S { S with has := S.has - (b.lamports + b.fee), notes := L, published := S.publish sent } ∧ PanZk.Pool.NoteLedger.Good Q d scope L ∧ L.made[S.notes.made.length]? = some n ∧
      S.notes.made.length ∉ L.used ∧ Retained d L ∧
        QuadMemberAt d (pool5Root d (leavesOf L.made)) n.cm S.notes.made.length :=
  let ⟨_, L, did, good, there, unspent, root, path, _⟩ := note_lands g shaped hashed room
  ⟨L, .land S n L shaped hashed native named worth enough did sent publication, good, there, unspent, root, path⟩
end

/-- **The escrow closes the order before paying, either for a deposit that can only become the maker's note, or back to the maker.** As
`zero_sol_shielded_onboarding_atomic_conservation`, when the maker's invoice `i` is of the lamports that the box of its note takes, and `n` is that note's opening. Where
the escrow paid the payee of a fill, the deposit is in the vault's queue as the invoice says, to its account; and in every ledger whose box has got it the note of
the terms can be landed. Neither needs the maker. -/
theorem keyless_box_onboarding {pg : WhirOrderGate.Params} {pe : OrderEscrow.Params} {ctx c : CallContext} {w₀ w w' : World} {log : List CallContext} {v : Book.Desk'}
    {bank : Nat → Nat → Option Entry} {said : Book.Dg → Bytes} {H : Book.Comp} {q : Book.Asked} {M : Type} {N : Book.Native M} {vault here : Book.Dg} {a : Book.Desk'}
    (o : OrderEscrow.Outcome pe ctx w w') (was : slot ctx w (orderId ctx) = 1)
    (dep : Deployed pg ctx w pe.gate) (hG : c.recipient = (Nat.toU256 pe.gate).toAddress) (new : ∀ k, slot c w₀ k = 0) (hist : Calls pg c w₀ log w)
    (means : Means pg pe v.records bank log) (tm : Terms said v.records)
    (op : Book.Opened a) (desk : Book.Then H q N vault here (fun k => asks (said k)) (Book.program H) a v) {i : Book.Invoice}
    (names : Book.Names H (asks (cdRange ctx 18 376)) i) (hashed : Book.ChainIn H q Book.Dg.zero i.blocks)
    {Q : Asked} {d : Nat} {scope : List PanZk.Pool.NoteLedger.Word} {b : Box} (mine : b.note = noteOf ctx)
    (destination : i.to = b.address) (takes : i.amount.toNat = b.lamports + b.fee)
    {n : Note} (shaped : n.Shaped) (asked : Q note5Tag n.block) (native : n.asset = List.replicate 4 0#64) (named : cmBytes n = b.note)
    (worth : n.amount.toNat = b.lamports) {sent : Option DiscoveryRecord} (publication : b.accepts sent) :
    Broke pe bank said log ctx ∨ Book.Broken H q ∨ ∃ (w1 : World) (k : Book.Dg), slot ctx w1 (orderId ctx) = 2 ∧ (Callbacks pe ctx w w' → PaidOnce pe ctx w w') ∧ Bytes.toNat (raw k) = orderId ctx ∧
      ((∃ p t j, Ran ctx false w1 w' (payee ctx) (amount ctx) [] [] ∧ payee ctx = Bytes.toNat ((raw p).take 20) ∧ (k, .filled p t j) ∈ v.records ∧
          (j, i) ∈ v.made ∧ v.v.deposits[j]? = some (i.back, i.amount.toNat) ∧
          i.to = b.address ∧
          (∀ z, Book.Then H q N vault here (fun k => asks (said k)) (Book.program H) v z →
            j < z.v.inbox → ∀ S : Boxed, PanZk.Pool.NoteLedger.Good Q d scope S.notes → S.notes.made.length < 4 ^ d →
            (i.scope, j) ∉ S.credited → Credits z i j b S (S.credit i j) ∧
            ∃ L, Lands Q d scope b 0 1 (S.credit i j)
                { S.credit i j with has := S.has, notes := L, published := S.publish sent } ∧
              Landed Q d scope b i.amount.toNat 1 S
                { S.credit i j with has := S.has, notes := L, published := S.publish sent } ∧
              L.made[S.notes.made.length]? = some n ∧ cmBytes n = noteOf ctx ∧
              S.notes.made.length ∉ L.used ∧ Retained d L ∧
              QuadMemberAt d (pool5Root d (leavesOf L.made)) n.cm S.notes.made.length)) ∨
        ∃ t, Ran ctx false w1 w' (maker ctx) (amount ctx) [] [] ∧ (k, .expired t) ∈ v.records ∧
          ∀ v', Book.Then H q N vault here (fun k => asks (said k)) (Book.program H) v v' → ∀ p t' j, (k, .filled p t' j) ∉ v'.records) := by
  refine (zero_sol_shielded_onboarding_atomic_conservation o was dep hG new hist means tm op desk names hashed).imp_right (Or.imp_right ?_)
  rintro ⟨w1, k, closed, once, id, ⟨p, t, j, paid, py, mem, made, dp⟩ | back⟩
  · refine ⟨w1, k, closed, once, id, .inl ⟨p, t, j, paid, py, mem, made, dp, destination,
      fun z more taken S g room fresh => ?_⟩⟩
    have credit := credit_after_settlement op desk made dp destination more taken fresh
    have enough : b.lamports + b.fee ≤ (S.credit i j).has := by
      change b.lamports + b.fee ≤ S.has + i.amount.toNat
      omega
    obtain ⟨L, did, _, there, unspent, root, path⟩ :=
      box_lands (S := S.credit i j) g shaped asked native named worth enough room publication
    have balance : (S.credit i j).has - (b.lamports + b.fee) = S.has := by
      change S.has + i.amount.toNat - _ = _
      omega
    rw [balance] at did
    exact ⟨credit, L, did, credit.then_land did, there, named.trans mine, unspent, root, path⟩
  · exact ⟨w1, k, closed, once, id, .inr back⟩
end

#assert_std_axioms EscrowHistory.count never_double_settled paid_once conflicting_gate_reads
#assert_std_axioms Credits.then_land credit_stays credit_once
#assert_std_axioms path_to_index Retained.member full_tree_refuses_outputs
#assert_std_axioms climbs_tree raw_inj num_inj calls_shown shown_entry record_shown zero_sol_shielded_onboarding_atomic_conservation settled_once
  one_note_an_order one_plan_an_order note_lands same_or Clash.of_pair Clash.mono word_inj pair_words be_length le_length raw_length le_inj payeeOf_length
  leafOf_lt at_top cut shown_parts spendAll_made act_made runs_kept runs_trans note_record_stays one_record direct_fill_lands terms_part
  one_step_direct_note_onboarding_atomic box_only_into_note box_lands keyless_box_onboarding

end Dreggference.Evm.ShieldedIntentOnboarding
