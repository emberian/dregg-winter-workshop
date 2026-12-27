-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.OrderbookTake
import PanZk.Zkvm.ProofFission.OrderbookMake
import PanZk.Zkvm.ProofFission.OrderbookEnds
import PanZk.Zkvm.ProofFission.Sound

/-!
# What a proof of a batch of operations on an order book says

* `lobFissionBook_sound`: an accepted run is a `Batch`: a book under the root before, operations of makers and takers that take it to a
  book under the root after, and outputs that are their number, what the book's account gained, and the digest of the operations with
  their answers.
* `lob_batch_fills`: a receiver that knows the book and has the operations, each with what its owner's leg moved, learns that the book
  after is the one they leave one after another, and that each was answered as the book answers it: `orderbook_fission_sound`.
* `lob_orders_settle_as_transactions`: the kernel's one transaction with that leg leaves what a transaction an operation would.

The last two hold unless the blocks that were hashed are `Broken`. `Example` has the negative cases.
-/

namespace PanZk.Zkvm.ProofFission.Lob

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book
open PanZk.Zkvm.SolanaSquared (Backend L2State Leg Key Config Asset native solvent applyAll put)

set_option autoImplicit false

variable {H : Comp} {Q : Asked}

/-! ## An accepted run -/

theorem lobFissionBook_anchors_ok : checkBookAnchors lobFissionBook 0 = true := by
  apply PanZk.Zkvm.SemBookLookFree.checkBookAnchors_of_noLook <;> decide +kernel

set_option maxRecDepth 8000 in
theorem lobFissionBook_regions {sponge : SpongeRel} (hs : IsComp H Q sponge) :
    ∀ src ∈ lobFissionBook.srcs, RegionSatisfiesContract lobFissionBook sponge (lobContracts H Q) src := by
  intro src m
  simp only [lobFissionBook, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact lob_entry_region hs
  · exact lob_end_region hs
  · exact lob_make_region hs
  · exact lob_take_region hs

/-- **An accepted run of the book's semantics** from region `0` with status `0` is a batch. -/
theorem lobFissionBook_semantics {sponge : SpongeRel} (hs : IsComp H Q sponge) (mem : Heap) (rec : SRec)
    (sem : BookSem lobFissionBook mem sponge rec) (entry : rec.region = 0#64) (ok : rec.status = 0#64) :
    Batch H Q mem (dgAt rec.carry 0) (dgAt rec.carry 4) rec.ret :=
  prove_sembook_sound lobFissionBook 0 lobFissionBook_anchors_ok sponge (lobContracts H Q) (lobFissionBook_regions hs) mem rec sem entry ok

/-- What a statement of the book says: the terms `t`, the order book's commitment before and after, and the outputs. -/
def Accepted (H : Comp) (Q : Asked) (pre t post : Dg) (outs : List Word) : Prop :=
  ∃ (res : Dg) (next : Word) (slots : List SlotW) (ks : List Slip) (res' : Dg) (next' : Word) (slots' : List SlotW),
    ChainIn H Q Dg.zero (blocksOf res next slots) ∧ chain H (blocksOf res next slots) = pre ∧ (bookOf res next slots).Ok ∧ (termsOf t).Ok ∧
    (∀ ht : (termsOf t).Ok, (lob (termsOf t) ht).Took opOf answerOf (bookOf res next slots) ks (bookOf res' next' slots')) ∧
    ChainIn H Q Dg.zero (flat ks) ∧ ChainIn H Q Dg.zero (blocksOf res' next' slots') ∧ chain H (blocksOf res' next' slots') = post ∧
    outs = w64 ks.length :: (res'.a + res'.c - (res.a + res.c)) :: (res'.b + res'.d - (res.b + res.d)) :: (chain H (flat ks)).words

/-- **What an accepted proof of the book says.** Lanes satisfying their circuits, the state entry satisfied on region `0` with status
`0`, and the link facts (as in `solanaSquaredStepBook_sound`). -/
theorem lobFissionBook_sound {sponge : SpongeRel} (hs : IsComp H Q sponge) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ lobFissionBook.srcs ∧ (compile l.1).circuit.Sat l.2 ∧ (compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit lobAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord lobAbi obl).map we = (compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts lobAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    Accepted H Q (dgAt (entryPreRoots.map we) 0) (dgAt ((stateEntryArgs lobAbi obl).map we) 0) (dgAt (entrySettledRoots.map we) 0)
      ((stateEntryOuts lobAbi obl).map we) := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract lobFissionBook lobAbi 0 obl lobFissionBook_anchors_ok sponge
    (lobContracts H Q) (lobFissionBook_regions hs) mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot
    hEntryArena hEntryReg).1 hOk
  obtain ⟨res, next, slots, ks, res', next', slots', hb, e, okb, okt, took, hin, hq, root, outs⟩ := hC
  refine ⟨res, next, slots, ks, res', next', slots', hb, e, okb, okt, took, hin, hq, ?_, ?_⟩
  · have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
    rw [e]; exact root.symm
  · rw [← outs]
    simp only [stateEntryOuts, lobAbi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)

/-! ## What its receiver learns -/

def wordsOf (s : Slot) : SlotW := ⟨w64 s.maker, w64 s.price, w64 s.qty, w64 (2 * s.seq + if s.ask then 1 else 0), w64 s.owed⟩

/-- The blocks of an order book's commitment. -/
def ownBlocks (b : Orderbook) : List Dg := blocksOf (dgOf b.reserves) (w64 b.next) (b.slots.map wordsOf)

/-- An order book's commitment, as the kernel's account has it. -/
def commitOf (H : Comp) (b : Orderbook) : SolanaSquared.Digest := wide (chain H (ownBlocks b))

theorem w64_self (x : Word) : w64 x.toNat = x := by simp [w64]

theorem slot_words {s : Slot} (h : Slot.Ok s) (m : s.maker < 2 ^ 64) : (wordsOf s).slot = s := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  unfold lim at *
  obtain ⟨mk, p, q, sq, ow, ak⟩ := s
  dsimp only at *
  have k : (w64 (2 * sq + if ak then 1 else 0)).toNat = 2 * sq + if ak then 1 else 0 := w64_toNat (by split <;> omega)
  show (⟨(w64 mk).toNat, (w64 p).toNat, (w64 q).toNat, (w64 (2 * sq + if ak then 1 else 0)).toNat / 2, (w64 ow).toNat,
    (w64 (2 * sq + if ak then 1 else 0)).getLsbD 0⟩ : Slot) = _
  rw [bit_mod, k, w64_toNat m, w64_toNat (by omega), w64_toNat (by omega), w64_toNat (by omega)]
  cases ak
  · simp only [Bool.false_eq_true, ite_false]
    rw [show (2 * sq + 0) / 2 = sq by omega, decide_eq_false (by omega)]
  · simp only [ite_true]
    rw [show (2 * sq + 1) / 2 = sq by omega, decide_eq_true (by omega)]

theorem words_slot (w : SlotW) : wordsOf w.slot = w := by
  have k : 2 * (w.key.toNat / 2) + (if w.key.getLsbD 0 then 1 else 0) = w.key.toNat := by
    rw [bit_mod]
    by_cases h : w.key.toNat % 2 = 1
    · rw [decide_eq_true h, ite_eq_left rfl]; omega
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]; omega
  show (⟨w64 w.maker.toNat, w64 w.price.toNat, w64 w.qty.toNat, w64 (2 * (w.key.toNat / 2) + if w.key.getLsbD 0 then 1 else 0), w64 w.owed.toNat⟩ :
    SlotW) = w
  rw [k]; simp only [w64_self]

/-- Makers' numbers are words. -/
def Named (b : Orderbook) : Prop := ∀ s ∈ b.slots, s.maker < 2 ^ 64

/-- Decoding the committed slots reads the maker from a full word. -/
theorem bookOf_named (res : Dg) (next : Word) (slots : List SlotW) :
    Named (bookOf res next slots) := by
  intro s hs
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp (show s ∈ slots.map SlotW.slot from hs)
  exact w.maker.isLt

theorem book_words {b : Orderbook} (h : b.Ok) (m : Named b) : bookOf (dgOf b.reserves) (w64 b.next) (b.slots.map wordsOf) = b := by
  have n := h.next
  unfold lim at n
  have sl : slotsOf (b.slots.map wordsOf) = b.slots := by
    unfold slotsOf
    rw [List.map_map]
    exact (List.map_congr_left fun s hs => slot_words (h.slots s hs) (m s hs)).trans (List.map_id _)
  unfold bookOf
  rw [poolOf_dgOf h.reserves, w64_toNat (by omega), sl]

theorem words_book (res : Dg) (next : Word) (slots : List SlotW) : ownBlocks (bookOf res next slots) = blocksOf res next slots := by
  have sl : (slotsOf slots).map wordsOf = slots := by
    unfold slotsOf
    rw [List.map_map]
    exact (List.map_congr_left fun s _ => words_slot s).trans (List.map_id _)
  show blocksOf (dgOf (poolOf res)) (w64 next.toNat) ((slotsOf slots).map wordsOf) = _
  rw [dgOf_poolOf, w64_self, sl]

theorem blocks_inj {r r' : Dg} {n n' : Word} : ∀ {l l' : List SlotW}, blocksOf r n l = blocksOf r' n' l' → r = r' ∧ n = n' ∧ l = l' := by
  have go : ∀ {l l' : List SlotW}, (l.flatMap fun s => [(⟨s.maker, s.price, s.qty, s.key⟩ : Dg), ⟨s.owed, 0#64, 0#64, 0#64⟩]) =
      (l'.flatMap fun s => [(⟨s.maker, s.price, s.qty, s.key⟩ : Dg), ⟨s.owed, 0#64, 0#64, 0#64⟩]) → l = l' := by
    intro l
    induction l with
    | nil => intro l' h; cases l' with
      | nil => rfl
      | cons s l' => simp at h
    | cons s l ih =>
      intro l' h
      cases l' with
      | nil => simp at h
      | cons s' l' =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq] at h
        obtain ⟨⟨a, b, c, d⟩, ⟨e, _⟩, t⟩ := h
        rw [ih t, SlotW.ext a b c d e]
  intro l l' h
  unfold blocksOf at h
  simp only [List.cons.injEq, Dg.mk.injEq] at h
  exact ⟨h.1, h.2.1.1, go h.2.2⟩

theorem words_eq {x y : Dg} (h : x.words = y.words) : x = y := by
  simp only [Dg.words, List.cons.injEq, and_true] at h
  exact Dg.ext h.1 h.2.1 h.2.2.1 h.2.2.2

/-- **The operations a receiver has are the ones that were proved.** It knows the book `b` its account is committed to; `ks` are the
operations of the legs it saw, each with what the leg says of its answer, and their number and digest are the outputs'. Then the account's
commitment after is of the book that the operations leave one after another, each was answered as the book answers it, and the leg moves
the difference. -/
theorem lob_batch_fills (nb : ¬ Broken H Q) {t post : Dg} {n d0 d1 : Word} {b : Orderbook} (okb : b.Ok) (named : Named b)
    (asked : ChainIn H Q Dg.zero (ownBlocks b)) {ks : List Slip} (canon : ∀ k ∈ ks, k.Canon) (hin : ChainIn H Q Dg.zero (flat ks))
    (h : Accepted H Q (chain H (ownBlocks b)) t post (n :: d0 :: d1 :: (chain H (flat ks)).words)) :
    ∃ (q : Orderbook) (ht : (termsOf t).Ok), q.Ok ∧ wide post = commitOf H q ∧ n = w64 ks.length ∧
      (lob (termsOf t) ht).runs b (ks.map opOf) = (q, ks.map fun k => (opOf k, answerOf k)) ∧
      ∀ asset, legMoves asset d0 d1 = movesTo asset b.reserves q.reserves := by
  obtain ⟨res, next, slots, ks', res', next', slots', hb, e, _, okt, took, hin', _, hy, outs⟩ := h
  obtain ⟨rfl, rfl, rfl⟩ := blocks_inj (chain_eq nb hb asked e)
  simp only [List.cons.injEq] at outs
  obtain ⟨hn, h₀, h₁, hd⟩ := outs
  have took := took okt
  obtain rfl : ks = ks' := flat_inj canon took.canon (chain_eq nb hin hin' (words_eq hd))
  rw [book_words okb named] at took
  have f := took.runs
  have okq : (bookOf res' next' slots').Ok := by
    have := (lob (termsOf t) okt).runs_ok (ks.map opOf) okb
    rwa [f] at this
  refine ⟨_, okt, okq, ?_, hn, f, fun asset => ?_⟩
  · unfold commitOf; rw [words_book, hy]
  · have w := poolOf_dgOf okb.reserves
    have okx : (poolOf (dgOf b.reserves)).Ok := by rw [w]; exact okb.reserves
    have okq := okq.reserves
    have s₀ := gained_word okq.sol okx.sol
    have s₁ := gained_word okq.token okx.token
    have p₀ : (((dgOf b.reserves).a.toNat + (dgOf b.reserves).c.toNat : Nat) : Int) = b.reserves.sol.held := congrArg (fun z : Pool => (z.sol.held : Int)) w
    have p₁ : (((dgOf b.reserves).b.toNat + (dgOf b.reserves).d.toNat : Nat) : Int) = b.reserves.token.held :=
      congrArg (fun z : Pool => (z.token.held : Int)) w
    rw [h₀, h₁]
    rw [s₀, s₁, p₀, p₁]
    rfl

/-- **An order book's proof is of its operations**: `lob_batch_fills`, by the name of what it shows. -/
theorem orderbook_fission_sound (nb : ¬ Broken H Q) {t post : Dg} {n d0 d1 : Word} {b : Orderbook} (okb : b.Ok) (named : Named b)
    (asked : ChainIn H Q Dg.zero (ownBlocks b)) {ks : List Slip} (canon : ∀ k ∈ ks, k.Canon) (hin : ChainIn H Q Dg.zero (flat ks))
    (h : Accepted H Q (chain H (ownBlocks b)) t post (n :: d0 :: d1 :: (chain H (flat ks)).words)) :
    ∃ ht : (termsOf t).Ok, wide post = commitOf H ((lob (termsOf t) ht).runs b (ks.map opOf)).1 ∧
      ∀ k ∈ ks, (opOf k, answerOf k) ∈ ((lob (termsOf t) ht).runs b (ks.map opOf)).2 := by
  obtain ⟨q, ht, _, post_, _, f, _⟩ := lob_batch_fills nb okb named asked canon hin h
  exact ⟨ht, by rw [f]; exact post_, fun k hk => by rw [f]; exact List.mem_map_of_mem (f := fun k => (opOf k, answerOf k)) hk⟩

/-- At the wire boundary, use the preimage of the book commitment directly. -/
theorem decoded_orderbook_fission_sound (nb : ¬ Broken H Q) {t post res : Dg} {next n d0 d1 : Word}
    {slots : List SlotW} (okb : (bookOf res next slots).Ok)
    (asked : ChainIn H Q Dg.zero (blocksOf res next slots)) {ks : List Slip}
    (canon : ∀ k ∈ ks, k.Canon) (hin : ChainIn H Q Dg.zero (flat ks))
    (h : Accepted H Q (chain H (blocksOf res next slots)) t post (n :: d0 :: d1 :: (chain H (flat ks)).words)) :
    ∃ ht : (termsOf t).Ok, wide post = commitOf H ((lob (termsOf t) ht).runs (bookOf res next slots) (ks.map opOf)).1 ∧
      ∀ k ∈ ks, (opOf k, answerOf k) ∈ ((lob (termsOf t) ht).runs (bookOf res next slots) (ks.map opOf)).2 := by
  rw [← words_book] at asked h
  exact orderbook_fission_sound nb okb (bookOf_named _ _ _) asked canon hin h

/-- **A batch settles as its operations' transactions do**: the kernel opens the ledger at the book once. The kernel took one transaction
with the book's leg and the makers' and takers', and is at `u`. Transactions with one operation each, `sides` being the owners' parts of
them, that the kernel's other conditions allow (`Contends`) are accepted one after another, and leave the same accounts, but for the count
of the book's legs, the same fees and the same vault. -/
theorem lob_orders_settle_as_transactions {P : Type} (nb : ¬ Broken H Q) {t post : Dg} {n d0 d1 : Word} {b : Orderbook} (okb : b.Ok)
    (named : Named b) (asked : ChainIn H Q Dg.zero (ownBlocks b)) {ks : List Slip} (canon : ∀ k ∈ ks, k.Canon)
    (hin : ChainIn H Q Dg.zero (flat ks)) (proved : Accepted H Q (chain H (ownBlocks b)) t post (n :: d0 :: d1 :: (chain H (flat ks)).words))
    {cfg : Config} {be : Backend P} {hot : Key} {vk : SolanaSquared.Digest} {floor : Option SolanaSquared.Digest} {asset : Asset}
    (other : asset ≠ native) (ht : (termsOf t).Ok) {s u : L2State} {nonce : Nat} {sides : List (Side P)} {l : SolanaSquared.Ledger}
    {tx : SolanaSquared.Digest} {legs : List (Leg P)} {proof : P} (len : sides.length = ks.length)
    (at_ : SolanaSquared.get hot s.accounts = some (hotAccount (lobSpec (commitOf H) asset other (termsOf t) ht) vk floor b nonce))
    (cold : coldAll be s.slot s.accounts sides = some l)
    (c : Contends (lobSpec (commitOf H) asset other (termsOf t) ht) cfg be hot vk s nonce (((lob (termsOf t) ht).rows b (ks.map opOf)).zip sides))
    (backed : solvent s.vault = true) (same : legs.map effect = (sides.flatMap (·.cold)).map effect)
    (accepted : SolanaSquared.apply cfg be s (.exec ⟨tx, [], .builtin proof, legs ++ [⟨hot, wide post, legMoves asset d0 d1, proof, 0⟩], [],
      (sides.map (·.fee)).sum⟩) = some u) :
    ∃ q : Orderbook, (lob (termsOf t) ht).runs b (ks.map opOf) = (q, ks.map fun k => (opOf k, answerOf k)) ∧
      u.accounts = put hot (hotAccount (lobSpec (commitOf H) asset other (termsOf t) ht) vk floor q (nonce + 1)) l ∧
      applyAll cfg be s ((((lob (termsOf t) ht).rows b (ks.map opOf)).zip sides).map fun x =>
          .exec (rowExec (lobSpec (commitOf H) asset other (termsOf t) ht) hot x)) =
        some { u with
          accounts := put hot (hotAccount (lobSpec (commitOf H) asset other (termsOf t) ht) vk floor q (nonce + ks.length)) l
          done := (sides.map (·.tx)).reverse ++ s.done } := by
  obtain ⟨q, _, _, post_, _, f, moves⟩ := lob_batch_fills nb okb named asked canon hin proved
  have fq : ((lob (termsOf t) ht).runs b (ks.map opOf)).1 = q := congrArg Prod.fst f
  have r := (lob (termsOf t) ht).settles_as_transactions (commit := commitOf H) (asset := asset) (other := other) (os := ks.map opOf)
    (tx := tx) (legs := legs) (proof := proof) (floor := floor) okb (by rw [len, List.length_map]) at_ cold c backed same
    (by rw [fq, ← post_]; rw [moves asset] at accepted; exact accepted)
  rw [fq, List.length_map] at r
  exact ⟨q, f, r⟩

/-- The digest that names the state book in a statement. -/
def lobBookDigest : List UInt8 :=
  Dsig.Emit.turboShake256List lobStateBook.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes

/-! ## Examples, and what is refused -/

namespace Example

def usd : Asset := 7#64
theorem other : usd ≠ native := by decide
/-- 30 parts in 10,000 of a taker's lamports for the book; one in a hundred for the token, up to 5,000. -/
def terms : Terms := ⟨⟨30, lim⟩, ⟨100, 5000⟩⟩
theorem terms_ok : terms.Ok := ⟨by decide, by decide⟩
def commit (b : Orderbook) : SolanaSquared.Digest := BitVec.ofNat 400 (b.next + 2 ^ 64 * quoteAll b.slots + 2 ^ 128 * baseAll b.slots)
def F : FissionedChainSpec Orderbook LobOp := lobSpec commit usd other terms terms_ok

/-- Four makers' quotes: asks at 3.01 and, in slots 1 and 2, at 3.00, of which slot 2's came first; and a bid at 2.99. -/
def quotes : List LobOp := [.quote 1 0 true 3010000 50000, .quote 2 2 true 3000000 20000, .quote 3 1 true 3000000 30000, .quote 1 3 false 2990000 40001]
def empty : Orderbook := ⟨⟨0, 0, 0, 0⟩, 0, List.replicate 8 .free⟩
def book : Orderbook := (quotes.foldl (fun b o => (step terms b o).1) empty)

theorem book_eq : book = ⟨⟨119603, 100000, 0, 0⟩, 4, [⟨1, 3010000, 50000, 0, 0, true⟩, ⟨3, 3000000, 30000, 2, 0, true⟩, ⟨2, 3000000, 20000, 1, 0, true⟩,
    ⟨1, 2990000, 40001, 3, 0, false⟩, .free, .free, .free, .free]⟩ := by kernel_decide

/-- 45,000 lamports, which is within slot 2's quote; 100,000, which goes on into slot 1's. -/
def small : LobOp := .take false 45000 1 none
def large : LobOp := .take false 100000 1 none

theorem small_eq : (step terms book small).1.slots.map (·.qty) = [50000, 30000, 5045, 40001, 0, 0, 0, 0] ∧
    (step terms book large).1.slots.map (·.qty) = [50000, 16767, 0, 40001, 0, 0, 0, 0] := by kernel_decide

/-- **A quote passed over for a worse price.** A lane that fills `small` from slot 0, at 3.01, while quotes at 3.00 rest is not the
book's step. -/
#tooth tooth_lob_price_priority_bypassed :
    ¬ Row.Ok F ⟨book, small, { (step terms book small).1 with
      slots := book.slots.set 0 ((book.slots.getD 0 .free).hit false 44865) }⟩ ∧
    (book.slots.getD 2 .free).before false (book.slots.getD 0 .free) = true :=
  ⟨fun h => absurd (congrArg (·.slots) h.2) (by show _ ≠ (answer terms book small).1.slots; kernel_decide), by kernel_decide⟩

/-- **A later quote before an earlier one at the same price.** Slot 1 comes first among the slots and second in time. -/
#tooth tooth_lob_fifo_time_priority_bypassed :
    ¬ Row.Ok F ⟨book, small, { (step terms book small).1 with
      slots := book.slots.set 1 ((book.slots.getD 1 .free).hit false 44865) }⟩ ∧
    (book.slots.getD 1 .free).price = (book.slots.getD 2 .free).price ∧
    (book.slots.getD 2 .free).before false (book.slots.getD 1 .free) = true ∧ (book.slots.getD 1 .free).before false (book.slots.getD 2 .free) = false :=
  ⟨fun h => absurd (congrArg (·.slots) h.2) (by show _ ≠ (answer terms book small).1.slots; kernel_decide), by kernel_decide, by kernel_decide,
    by kernel_decide⟩

/-- **A quote that would trade as it is posted.** A bid at the best ask leaves the book as it was, and so does an ask at the best bid; a
lamport in a million apart from them, both are posted. -/
#tooth tooth_lob_crossed_post_only_rejected :
    step terms book (.quote 2 4 false 3000000 10) = (book, .moved 0 0) ∧ step terms book (.quote 2 4 true 2990000 10) = (book, .moved 0 0) ∧
    (step terms book (.quote 2 4 false 2999999 10)).2 = .moved (-30) 0 ∧ (step terms book (.quote 2 4 true 2990001 10)).2 = .moved 0 (-10) ∧
    ¬ Row.Ok F ⟨book, .quote 2 4 false 3000000 10, { book with slots := book.slots.set 4 ⟨2, 3000000, 10, 4, 0, false⟩, next := 5 }⟩ :=
  ⟨by kernel_decide, by kernel_decide, by kernel_decide, by kernel_decide,
    fun h => absurd (congrArg (·.next) h.2) (by show _ ≠ (answer terms book (.quote 2 4 false 3000000 10)).1.next; kernel_decide)⟩

/-- **Rounding against the escrow.** A bid for 40,001 at 2.99 costs 119,602.99 lamports. Were it to put in 119,602, a taker of one unit and
the maker's leave would take 2 and 119,600, all there is; were each unit sold paid up to 3 lamports, 40,001 sales of one would take
120,003. The book takes 119,603, pays 2 for a unit, and gives back 119,600 for the 40,000 left. -/
#tooth tooth_lob_escrow_rounding_theft :
    cost 2990000 40001 = 119603 ∧ worth 2990000 40001 = 119602 ∧ worth 2990000 1 = 2 ∧ cost 2990000 1 = 3 ∧
    40001 * worth 2990000 1 ≤ cost 2990000 40001 ∧ cost 2990000 40001 < 40001 * cost 2990000 1 ∧
    (step terms empty (.quote 1 3 false 2990000 40001)).2 = .moved (-119603) 0 ∧
    ¬ Row.Ok F ⟨empty, .quote 1 3 false 2990000 40001, { (step terms empty (.quote 1 3 false 2990000 40001)).1 with
      reserves := ⟨119602, 0, 0, 0⟩ }⟩ :=
  ⟨by kernel_decide, by kernel_decide, by kernel_decide, by kernel_decide, by kernel_decide, by kernel_decide, by kernel_decide,
    fun h => absurd (congrArg (·.reserves) h.2) (by show _ ≠ (answer terms empty (.quote 1 3 false 2990000 40001)).1.reserves; kernel_decide)⟩

end Example

#assert_std_axioms lobFissionBook_regions lobFissionBook_semantics lobFissionBook_sound lob_batch_fills orderbook_fission_sound lob_orders_settle_as_transactions
  Example.book_eq Example.small_eq Example.tooth_lob_price_priority_bypassed Example.tooth_lob_fifo_time_priority_bypassed
  Example.tooth_lob_crossed_post_only_rejected Example.tooth_lob_escrow_rounding_theft

end PanZk.Zkvm.ProofFission.Lob
