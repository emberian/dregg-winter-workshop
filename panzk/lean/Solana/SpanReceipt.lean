-- SPDX-License-Identifier: AGPL-3.0-or-later
import Solana.SpanReceive
import Solana.SlotReceipt
import Solana.BankKey

/-!
# A span of slots under one certificate: what its receiver's acceptance gives

A span receipt (`Solana.SpanReceive`) is `N` consecutive blocks: `N - 1` links, each its claimed
bank hash and its entries, then a tip that is a slot's receipt with the span's one certificate.
Its proofs are ONE epoch key table proof and ONE certificate proof (the tip's), the Ed25519
batches over every block's signatures, and one bank step per block
(`PanZk.Solana.BankOpen.stepCircuit`).

* `receive_span_sound`: when `receive` returns a statement, the certificate's proofs are received
  on the tip's public inputs (`cert`) and every bank step is satisfied on its public words
  (`banks`), then Votor's receiver with `runChecks` and `blsVerify` accepts the certificate for the
  tip's target, and the `N` bank steps are ONE `Root.Chain` of `N` blocks from a state that opens
  the held parent bank hash to the bank hash the certificate's target names, each block with the
  last blockhash and signature count its own entries give from the last blockhash before it
  (`Poh.Gives`); or a SHA-256 collision is exhibited. A link's claimed bank hash is the output
  word of its bank step and the parent word of the next, and the two states meet because a bank
  hash binds its lattice vector (`BankKey.root_chain`'s argument, `Chain.open_binds`).
* `receive_span_signatures`: with the signature batches' statements on the span's signatures in
  block order, every signature of every transaction of every entry of every block satisfies
  `verify_strict` with its signer and signed message.

`SolanaLift.Consensus.SpanFinality.span_is_execution` feeds `receive_span_sound` into
`Finality.received_roots_are_execution`: the span's bank steps state Svm's execution of `N` blocks.

What is not here: the links have no BlockId and no slot number. Nothing says a link's entries are
the entries of the block consensus saw at some slot, beyond this: their signature count and the
hash they end at are in the inner hash of a bank hash that the certified bank hash commits to.
-/

namespace Solana.SpanReceipt

open PanZk.Solana.Poh (Entry)
open Solana.SlotReceipt (Bytes EntryRec Signed Held SlotReceipt Statement pubWords words word)
open Solana.Votor (ranks)
open BankKey (RootBank RootBankAt StepWit Seams parentHash childHash lastHash lastHashOf)
open Chain (State)
open FoldChain (Opened OpenedAt)
open PanZk.Passkey (sha256)

set_option autoImplicit false

/-- `R` holds of two lists entry by entry. -/
inductive Paired {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Paired R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → Paired R as bs → Paired R (a :: as) (b :: bs)

theorem Paired.length {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : Paired R as bs) :
    as.length = bs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Paired.comp {α β γ : Type} {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (hT : ∀ a b c, R a b → S b c → T a c) {as : List α} {bs : List β} (h : Paired R as bs) :
    ∀ {cs : List γ}, Paired S bs cs → Paired T as cs := by
  induction h with
  | nil => intro cs h'; cases h'; exact .nil
  | cons r _ ih => intro cs h'; cases h' with | cons s t => exact .cons (hT _ _ _ r s) (ih t)

/-! ## The bank step's public words -/

theorem pw_inner (inner bank : Bytes) {j : Nat} (hj : j < 18) :
    BankKey.pw (pubWords inner bank) j = word inner j := by
  simp [BankKey.pw, pubWords, words, List.getD_eq_getElem?_getD, List.getElem?_append_left, hj]

theorem pw_bank (inner bank : Bytes) {j : Nat} (hj : j < 8) :
    BankKey.pw (pubWords inner bank) (18 + j) = word bank j := by
  simp [BankKey.pw, pubWords, words, List.getD_eq_getElem?_getD, List.getElem?_append_right, hj]

/-- The inner message of the receiver's public words is the 72 bytes it was given. -/
theorem inner_pubWords (inner bank : Bytes) (hl : inner.length = 72) :
    BankKey.inner (pubWords inner bank) = inner :=
  Solana.SlotReceipt.stream_words inner 18 hl _ fun j hj => by rw [pw_inner inner bank hj]

/-- The child bank hash of the receiver's public words is the 32 bytes it was given. -/
theorem childHash_pubWords (inner bank : Bytes) (hl : bank.length = 32) :
    childHash (pubWords inner bank) = bank := by
  unfold BankKey.childHash
  rw [PanZk.Passkey.Sha256Words.digestBytes_stream]
  refine Solana.SlotReceipt.stream_words bank 8 hl _ fun j hj => ?_
  simp only [PanZk.Passkey.Sha256Words.vget, hj, ↓reduceDIte, Vector.getElem_ofFn]
  rw [pw_bank inner bank hj]

section Inner

variable (parent last bank : Bytes) (n : Nat) (hp : parent.length = 32) (hl : last.length = 32)
include hp hl

theorem inner_length :
    (parent ++ PanZk.Solana.BankSlab.le64 (UInt64.ofNat n) ++ last).length = 72 := by
  have l8 : (PanZk.Solana.BankSlab.le64 (UInt64.ofNat n)).length = 8 := PanZk.Solana.leBytes_length 8 _
  simp [hp, hl, l8]

theorem parentHash_pubWords :
    parentHash (pubWords (parent ++ PanZk.Solana.BankSlab.le64 (UInt64.ofNat n) ++ last) bank) = parent := by
  unfold BankKey.parentHash
  rw [inner_pubWords _ _ (inner_length parent last n hp hl), List.append_assoc, List.take_left' hp]

theorem lastHash_pubWords :
    lastHash (pubWords (parent ++ PanZk.Solana.BankSlab.le64 (UInt64.ofNat n) ++ last) bank) = last := by
  have l8 : (PanZk.Solana.BankSlab.le64 (UInt64.ofNat n)).length = 8 := PanZk.Solana.leBytes_length 8 _
  unfold BankKey.lastHash
  rw [inner_pubWords _ _ (inner_length parent last n hp hl), List.drop_left' (by simp [hp, l8])]

theorem signatures_pubWords (hn : n < 2 ^ 64) :
    BankKey.signatures (pubWords (parent ++ PanZk.Solana.BankSlab.le64 (UInt64.ofNat n) ++ last) bank) =
      UInt64.ofNat n := by
  unfold BankKey.signatures
  rw [inner_pubWords _ _ (inner_length parent last n hp hl), List.append_assoc, List.drop_left' hp,
    Solana.SlotReceipt.lamports_le64 n hn]

end Inner

/-! ## What the receiver checked -/

/-- What `receiveLink` checked when it returns a statement. -/
structure LinkOk (parent parentLast : Bytes) (l : Link) (s : LinkStatement) : Prop where
  pub : s.pubIo = pubWords (parent ++ PanZk.Solana.BankSlab.le64 (UInt64.ofNat s.signatures) ++ s.last) s.bank
  plen : parent.length = 32
  llen : s.last.length = 32
  blen : s.bank.length = 32
  lt : s.signatures < 2 ^ 64
  slotOk : PanZk.Solana.Poh.SlotOk .alpenglow parentLast s.poh = true
  last : s.last = PanZk.Solana.Poh.final parentLast s.poh
  count : s.signatures = PanZk.Solana.Poh.signatureCount s.poh
  read : ∃ read : List (Entry × List Signed), l.entries.mapM EntryRec.read = some read ∧
    s.poh = read.map (·.1) ∧ s.items = (read.flatMap (·.2)).flatMap Signed.items
  lens : s.items.all (fun i => i.2.1.length == 32 && i.2.2.length == 64) = true

theorem receiveLink_some {parent parentLast : Bytes} {l : Link} {s : LinkStatement}
    (ok : receiveLink parent parentLast l = some s) : LinkOk parent parentLast l s := by
  rw [receiveLink] at ok
  simp only [bind, Option.bind_eq_some_iff] at ok
  obtain ⟨read, hr, hif⟩ := ok
  split at hif
  · rename_i cond
    cases hif
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := cond
    exact ⟨rfl, c3, c4, c5, c2, c1, rfl, rfl, ⟨read, hr, rfl, rfl⟩, c6⟩
  · cases hif

/-- A link's entries give its bank step's last blockhash and signature count. -/
theorem LinkOk.gives {parent parentLast : Bytes} {l : Link} {s : LinkStatement}
    (h : LinkOk parent parentLast l s) :
    PanZk.Solana.Poh.Gives .alpenglow parentLast s.poh (lastHash s.pubIo) (BankKey.signatures s.pubIo) := by
  refine ⟨h.slotOk, ?_, ?_⟩
  · rw [h.pub, lastHash_pubWords _ _ _ _ h.plen h.llen]
    exact h.last
  · rw [h.pub, signatures_pubWords _ _ _ _ h.plen h.llen h.lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.lt]
    exact h.count

/-- What the tip's receiver gives of its bank step's public words: they start at the bank hash it
held, end at the target's bank hash, and its entries give their last blockhash and signature
count. -/
theorem tip_words {h : Held} {r : SlotReceipt} {st : Statement} (ok : Solana.SlotReceipt.receive h r = some st) :
    parentHash st.pubIo = h.parent ∧ childHash st.pubIo = PanZk.Passkey.beBytes 32 st.target.bank ∧
      PanZk.Solana.Poh.Gives .alpenglow h.parentLast st.poh (lastHash st.pubIo) (BankKey.signatures st.pubIo) := by
  obtain ⟨_, _, _, _, _, _, _, slotOk, fin, count, lt, plen, _, pub⟩ := Solana.SlotReceipt.receive_some ok
  have l32 : (PanZk.Passkey.beBytes 32 st.target.last).length = 32 := PanZk.Passkey.Sha256Words.beBytes_length 32 _
  refine ⟨?_, ?_, slotOk, ?_, ?_⟩
  · rw [pub, parentHash_pubWords _ _ _ _ plen l32]
  · rw [pub, childHash_pubWords _ _ (PanZk.Passkey.Sha256Words.beBytes_length 32 _)]
  · rw [pub, lastHash_pubWords _ _ _ _ plen l32, fin]
  · rw [pub, signatures_pubWords _ _ _ _ plen l32 lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt, count]

/-! ## The links' public words meet -/

theorem pubIosFrom_ne (ss : List LinkStatement) (tip : List (BitVec 64)) :
    ∃ p rest, pubIosFrom ss tip = p :: rest := by
  cases ss with
  | nil => exact ⟨tip, [], rfl⟩
  | cons s ss => exact ⟨s.pubIo, pubIosFrom ss tip, rfl⟩

theorem tip_mem (ss : List LinkStatement) (tip : List (BitVec 64)) : tip ∈ pubIosFrom ss tip := by
  induction ss with
  | nil => exact List.mem_cons_self
  | cons s ss ih => exact List.mem_cons_of_mem _ ih

/-- The last claim of the span's public words is the tip's. -/
theorem lastHashOf_pubIos : ∀ (ss : List LinkStatement) (tip : List (BitVec 64)) (p : List (BitVec 64))
    (rest : List (List (BitVec 64))), pubIosFrom ss tip = p :: rest → lastHashOf p rest = childHash tip
  | [], tip, p, rest, e => by
    simp only [pubIosFrom, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl
  | s :: ss, tip, p, rest, e => by
    simp only [pubIosFrom, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨p', rest', e'⟩ := pubIosFrom_ne ss tip
    rw [e']
    exact lastHashOf_pubIos ss tip p' rest' e'

/-- **The span's bank steps meet.** When the links are received from `parent` and `parentLast`
and the tip's public words start at the bank hash the links end at, with the tip's entries giving
its last blockhash and signature count from the last blockhash the links end at: the public words
in block order have equal hashes at every seam, the first starts at `parent`, there is one per
block, and each block's entries give its words' last blockhash and signature count from the last
blockhash before it. -/
theorem links_meet : ∀ (links : List Link) (parent parentLast : Bytes) (ss : List LinkStatement) (p q : Bytes),
    receiveLinks parent parentLast links = some (ss, p, q) →
    ∀ (tip : List (BitVec 64)) (tipPoh : List Entry), parentHash tip = p →
      PanZk.Solana.Poh.Gives .alpenglow q tipPoh (lastHash tip) (BankKey.signatures tip) →
      Seams (pubIosFrom ss tip) ∧ (∀ x rest, pubIosFrom ss tip = x :: rest → parentHash x = parent) ∧
        (pubIosFrom ss tip).length = links.length + 1 ∧
        Paired (fun (pub : List (BitVec 64)) (x : Bytes × List Entry) =>
          PanZk.Solana.Poh.Gives .alpenglow x.1 x.2 (lastHash pub) (BankKey.signatures pub))
          (pubIosFrom ss tip) (slotsFrom parentLast ss tipPoh)
  | [], parent, parentLast, ss, p, q, ok, tip, tipPoh, hp, hg => by
    simp only [receiveLinks, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl, rfl⟩ := ok
    refine ⟨trivial, fun x rest e => ?_, rfl, .cons hg .nil⟩
    simp only [pubIosFrom, List.cons.injEq] at e
    rw [← e.1]
    exact hp
  | l :: ls, parent, parentLast, ss, p, q, ok, tip, tipPoh, hp, hg => by
    simp only [receiveLinks, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨s, hs, ⟨ss', p', q'⟩, hrest, e⟩ := ok
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have lk := receiveLink_some hs
    obtain ⟨seams, starts, len, paired⟩ := links_meet ls s.bank s.last ss' p' q' hrest tip tipPoh hp hg
    obtain ⟨x, rest, ex⟩ := pubIosFrom_ne ss' tip
    refine ⟨?_, fun y rest' e => ?_, by simp [pubIosFrom, len], .cons lk.gives paired⟩
    · show Seams (s.pubIo :: pubIosFrom ss' tip)
      rw [ex]
      refine ⟨?_, ex ▸ seams⟩
      rw [starts x rest ex, lk.pub, childHash_pubWords _ _ lk.blen]
    · simp only [pubIosFrom, List.cons.injEq] at e
      rw [← e.1, lk.pub, parentHash_pubWords _ _ _ _ lk.plen lk.llen]

/-! ## The chain, with each block's last blockhash and signature count -/

/-- `BankKey.root_chain` with the proved chain's blocks named: claims with `RootBankAt` whose
hashes meet are a chain over root records from a state that opens from the first parent hash to
the last child hash, block `k` holding claim `k`'s signature count and last blockhash; or two seam
outer preimages collide under SHA-256. -/
theorem root_chain_blocks : ∀ (first : List (BitVec 64) × StepWit)
    (rest : List (List (BitVec 64) × StepWit)),
    (∀ x ∈ first :: rest, ∃ d, RootBankAt x.1 x.2 d) → Seams (first.1 :: rest.map (·.1)) →
    (∃ (t : State) (bs : List Root.Block),
      OpenedAt (parentHash first.1) first.2.openInner first.2.pr ∧
      Root.Chain ⟨parentHash first.1, first.2.pr⟩ bs t ∧
      t.hash = lastHashOf first.1 (rest.map (·.1)) ∧
      Paired (fun (b : Root.Block) (q : List (BitVec 64)) =>
        b.signatures = BankKey.signatures q ∧ b.last = lastHash q) bs
        (first.1 :: rest.map (·.1))) ∨
      Dsig.CollisionIn sha256 ((first :: rest).flatMap fun x => x.2.seamInputs x.1)
  | (p, w), [], hb, _ => by
    obtain ⟨d, st, op⟩ := hb (p, w) List.mem_cons_self
    exact .inl ⟨⟨childHash p, w.cr⟩, [⟨BankKey.signatures p, lastHash p, d⟩], op,
      Root.Chain.snoc (Root.Chain.nil _) st, rfl, .cons ⟨rfl, rfl⟩ .nil⟩
  | (p, w), (q, wq) :: rest, hb, hs => by
    obtain ⟨d, st, op⟩ := hb (p, w) List.mem_cons_self
    rcases root_chain_blocks (q, wq) rest (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hs.2 with
      ⟨t, bs, ⟨xl, hx⟩, ch, ht, pd⟩ | col
    · have seam : childHash p = parentHash q := hs.1
      have hc : childHash p = sha256 (sha256 (parentHash p ++
          PanZk.Solana.BankSlab.le64 (BankKey.signatures p) ++ lastHash p) ++
          PanZk.Solana.BankSlab.serialize w.cr) := st.hash
      have eq : sha256 (sha256 (parentHash p ++
          PanZk.Solana.BankSlab.le64 (BankKey.signatures p) ++ lastHash p) ++
          PanZk.Solana.BankSlab.serialize w.cr) =
          sha256 (wq.openInner ++ PanZk.Solana.BankSlab.serialize wq.pr) := by
        rw [← hc, ← hx]; exact seam
      rcases Chain.open_binds (by rw [Chain.sha256_length, xl]) eq with ⟨_, raw⟩ | col
      · have meet : (⟨childHash p, w.cr⟩ : State) = ⟨parentHash q, wq.pr⟩ := by
          rw [seam, raw]
        have chain : Root.Chain ⟨parentHash p, w.pr⟩ (⟨BankKey.signatures p, lastHash p, d⟩ :: bs) t := by
          have c := BankKey.root_chain_append (Root.Chain.snoc (Root.Chain.nil _) st) (meet ▸ ch)
          simpa using c
        have first : (fun (b : Root.Block) (q : List (BitVec 64)) =>
            b.signatures = BankKey.signatures q ∧ b.last = lastHash q)
            ⟨BankKey.signatures p, lastHash p, d⟩ p := ⟨rfl, rfl⟩
        exact .inl ⟨t, ⟨BankKey.signatures p, lastHash p, d⟩ :: bs, op, chain, ht,
          Paired.cons first pd⟩
      · refine .inr (col.mono fun z hz => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact List.mem_flatMap.2 ⟨(p, w), List.mem_cons_self, by simp [StepWit.seamInputs, StepWit.closeInput]⟩
        · exact List.mem_flatMap.2 ⟨(q, wq), List.mem_cons_of_mem _ List.mem_cons_self,
            by simp [StepWit.seamInputs, StepWit.openInput]⟩
    · refine .inr (col.mono fun z hz => ?_)
      obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.1 hz
      exact List.mem_flatMap.2 ⟨x, List.mem_cons_of_mem _ hx, hzx⟩

/-! ## What acceptance gives -/

/-- What `receive` did when it returns a statement: the links received from what the receiver
holds, then the tip's receipt received holding what the links end at. -/
theorem receive_some {h : Held} {r : SpanReceipt} {st : SpanStatement} (ok : receive h r = some st) :
    ∃ p q : Bytes, receiveLinks h.parent h.parentLast r.links = some (st.links, p, q) ∧
      Solana.SlotReceipt.receive ⟨h.schedule, p, q⟩ r.tip = some st.tip := by
  rw [receive] at ok
  simp only [bind, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨links, p, q⟩, hl, tip, ht, e⟩ := ok
  cases e
  exact ⟨p, q, hl, ht⟩

/-- **What a received span receipt gives, with its proofs' statements.** When `receive` returns
`st` and

* `cert`: the epoch proof and the certificate's two proofs are received on the tip's keys, bits,
  signature and the receiver's own `H` of the tip's payload (`Dsig.Sidecar.Bls.Received`), ONCE
  for the span: discharged as in `Solana.SlotReceipt.receive_sound`;
* `banks`, `pubs`: for each block's public words (`st.pubIos`, one per block), a trace satisfies the
  bank step of a shape that checks: discharged by the verifier of that block's key on those words
  (`panzk-zkvm` `solana_slot::span`), up to its soundness error, the shape's check by
  `BankOpen.openKeyBytes` (`BankKey.openKeyBytes_sound`);
* `seam`: every record a block's step reads instead of opening is the one its shape names among those
  an earlier block's step of the span added: discharged by the span's seam proof (`panzk-zkvm`
  `solana_slot::seam`), whose claims are opened with each bank proof's own, up to its soundness error;
* `hE`: `G1` membership by the endomorphism test,

then Votor's receiver with `runChecks` accepts the certificate for the tip's target, and either a
SHA-256 collision is exhibited or the bank steps are one chain over root records of as many blocks
as the span has (its links and its tip), from a state that opens the held parent bank hash to the
bank hash the certified target names, block `k` holding the last blockhash and the signature count
that block `k`'s entries give from the last blockhash before it (`Poh.Gives` under Alpenglow's
single closing tick; the first block from the held parent's last blockhash). -/
theorem receive_span_sound (hE : Dsig.Bls12381.EndoG1) {h : Held} {r : SpanReceipt} {st : SpanStatement}
    (ok : receive h r = some st)
    (cert : Dsig.Sidecar.Bls.Received st.tip.payload
      (Consensus.keyTable (ranks h.schedule) r.tip.cert.notar.bits) st.tip.signature)
    {steps : List BankKey.Reading} (banks : ∀ x ∈ steps, x.Ok) (seam : BankKey.Seamed steps)
    (pubs : steps.map (·.pubIo) = st.pubIos) :
    Votor.receive (AlpenglowBlock.runChecks r.tip.opening) h.schedule [] r.tip.cert ⟨st.tip.target, 0⟩ =
        some st.tip.target ∧
      (Dsig.CollisionIn sha256 (steps.flatMap BankKey.Reading.seamInputs) ∨
        ∃ (inner : Bytes) (s0 s : State) (bs : List Root.Block), bs.length = r.links.length + 1 ∧
        Chain.OpensWith ⟨h.parent, st.tip.target.slot⟩ inner s0 ∧ Root.Chain s0 bs s ∧
        s.hash = PanZk.Passkey.beBytes 32 st.tip.target.bank ∧
        Paired (fun (b : Root.Block) (x : Bytes × List Entry) =>
          PanZk.Solana.Poh.Gives .alpenglow x.1 x.2 b.last b.signatures) bs (st.slots h.parentLast)) := by
  obtain ⟨p, q, hlinks, htip⟩ := receive_some ok
  obtain ⟨tp, tc, tg⟩ := tip_words htip
  obtain ⟨seams, starts, len, paired⟩ := links_meet r.links h.parent h.parentLast st.links p q hlinks
    st.tip.pubIo st.tip.poh tp tg
  refine ⟨?_, ?_⟩
  · exact Solana.SlotReceipt.receive_votor (h := ⟨h.schedule, p, q⟩) hE htip cert
  · cases hsteps : steps with
    | nil =>
      obtain ⟨x, rest, ex⟩ := pubIosFrom_ne st.links st.tip.pubIo
      rw [hsteps, List.map_nil, SpanStatement.pubIos, ex] at pubs
      cases pubs
    | cons first rest =>
      subst hsteps
      have hpubs : first.pubIo :: rest.map (·.pubIo) = pubIosFrom st.links st.tip.pubIo := by
        simpa [SpanStatement.pubIos] using pubs
      have all := BankKey.readings_pub_at banks seam
      let mk : BankKey.Reading → List (BitVec 64) × StepWit := fun y => (y.pubIo, y.wit)
      have roots : ∀ z ∈ mk first :: rest.map mk, ∃ d, RootBankAt z.1 z.2 d := by
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨_, all first List.mem_cons_self⟩
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
          exact ⟨_, all y (List.mem_cons_of_mem _ hy)⟩
      have hmap : (rest.map mk).map (·.1) = rest.map (·.pubIo) := by
        simp [mk, List.map_map, Function.comp_def]
      rcases root_chain_blocks (mk first) (rest.map mk) roots (hmap.symm ▸ hpubs.symm ▸ seams) with
        ⟨t, bs, ⟨yl, hy⟩, ch, ht, pd⟩ | col
      · have hx : parentHash first.pubIo = h.parent := starts first.pubIo (rest.map (·.pubIo)) hpubs.symm
        rw [hmap] at ht pd
        have pd' := pd.comp (T := fun (b : Root.Block) (z : Bytes × List Entry) =>
            PanZk.Solana.Poh.Gives .alpenglow z.1 z.2 b.last b.signatures)
          (fun b pub z hb hz => by rw [hb.1, hb.2]; exact hz) (hpubs ▸ paired)
        refine .inr ⟨first.wit.openInner, ⟨parentHash first.pubIo, first.wit.pr⟩, t, bs, ?_,
          ⟨hx, yl, hx ▸ hy⟩, ch, ?_, pd'⟩
        · rw [pd.length, hpubs]; exact len
        · rw [ht, lastHashOf_pubIos st.links st.tip.pubIo first.pubIo (rest.map (·.pubIo)) hpubs.symm, tc]
      · refine .inl ?_
        simp only [mk, List.flatMap_cons, List.flatMap_map] at col
        rw [List.flatMap_cons]
        exact col

/-! ## The signatures -/

/-- Every signature of every transaction of the entries read is among the signatures the receiver
returns for them, with its transaction's signed message and its signer. -/
theorem read_items {entries : List EntryRec} {read : List (Entry × List Signed)}
    (hread : entries.mapM EntryRec.read = some read) :
    ∀ e ∈ read.map (·.1), ∀ tx ∈ e.transactions, ∀ g ∈ tx,
      ∃ m k, (m, k, g) ∈ (read.flatMap (·.2)).flatMap Signed.items := by
  intro e he tx htx g hg
  obtain ⟨⟨e', ss⟩, hpair, rfl⟩ := List.mem_map.1 he
  obtain ⟨er, _, hr⟩ := Solana.SlotReceipt.mapM_mem hread _ hpair
  simp only [EntryRec.read, Option.map_eq_some_iff, Prod.mk.injEq] at hr
  obtain ⟨ss', hss', rfl, rfl⟩ := hr
  obtain ⟨sg, hsg, rfl⟩ := List.mem_map.1 htx
  obtain ⟨t, _, hparse⟩ := Solana.SlotReceipt.mapM_mem hss' sg hsg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have kl := Solana.SlotReceipt.parse_lengths hparse
  refine ⟨sg.msg, sg.keys[j]'(by omega), ?_⟩
  refine List.mem_flatMap.2 ⟨sg, List.mem_flatMap.2 ⟨(⟨er.numHashes, er.hash, ss'.map (·.sigs)⟩, ss'), hpair, hsg⟩, ?_⟩
  simp only [Signed.items, List.mem_map]
  exact ⟨(sg.keys[j]'(by omega), sg.sigs[j]), List.mem_iff_getElem.2 ⟨j, by simp [kl, hj], by simp⟩, rfl⟩

/-- Every block of the received links: its entries are a link's, whose signatures the receiver
returned with lengths 32 and 64. -/
theorem links_slots : ∀ (links : List Link) (parent parentLast : Bytes) (ss : List LinkStatement) (p q : Bytes),
    receiveLinks parent parentLast links = some (ss, p, q) → ∀ tipPoh : List Entry,
    (∀ x ∈ slotsFrom parentLast ss tipPoh, x.2 = tipPoh ∨ ∃ s ∈ ss, x.2 = s.poh) ∧
      ∀ s ∈ ss, (s.items.all (fun i => i.2.1.length == 32 && i.2.2.length == 64) = true) ∧
        ∀ e ∈ s.poh, ∀ tx ∈ e.transactions, ∀ g ∈ tx, ∃ m k, (m, k, g) ∈ s.items
  | [], parent, parentLast, ss, p, q, ok, tipPoh => by
    simp only [receiveLinks, Option.some.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl, rfl⟩ := ok
    refine ⟨fun x hx => ?_, fun s hs => by cases hs⟩
    simp only [slotsFrom, List.mem_singleton] at hx
    exact .inl (hx ▸ rfl)
  | l :: ls, parent, parentLast, ss, p, q, ok, tipPoh => by
    simp only [receiveLinks, bind, Option.bind_eq_some_iff] at ok
    obtain ⟨s, hs, ⟨ss', p', q'⟩, hrest, e⟩ := ok
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have lk := receiveLink_some hs
    obtain ⟨ih1, ih2⟩ := links_slots ls s.bank s.last ss' p' q' hrest tipPoh
    refine ⟨fun x hx => ?_, fun s' hs' => ?_⟩
    · simp only [slotsFrom, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact .inr ⟨s, List.mem_cons_self, rfl⟩
      · rcases ih1 x hx with t | ⟨s', hs', e⟩
        · exact .inl t
        · exact .inr ⟨s', List.mem_cons_of_mem _ hs', e⟩
    · rcases List.mem_cons.1 hs' with rfl | hs'
      · obtain ⟨read, hread, hpoh, hitems⟩ := lk.read
        refine ⟨lk.lens, fun e he => ?_⟩
        rw [hpoh] at he
        rw [hitems]
        exact read_items hread e he
      · exact ih2 s' hs'

/-- **Every signature the span's proofs of history mix in verifies.** When `receive` returns `st`
and the batches that make up the span's signatures in block order (`st.items`) are each received
(`Solana.SlotReceipt.BatchReceived`), every one of those signatures satisfies `verify_strict`, and
every signature of every transaction of every entry of every block of the span (`st.slots`) is one
of them, with its transaction's signer and signed message. -/
theorem receive_span_signatures {h : Held} {r : SpanReceipt} {st : SpanStatement} (ok : receive h r = some st)
    (parts : List (List (Bytes × Bytes × Bytes))) (cover : parts.flatten = st.items)
    (batches : ∀ b ∈ parts, Solana.SlotReceipt.BatchReceived b) :
    (∀ x ∈ st.items, Dsig.Curves.Spec.VerifyStrict x.1 x.2.1 x.2.2) ∧
      ∀ slot ∈ st.slots h.parentLast, ∀ e ∈ slot.2, ∀ tx ∈ e.transactions, ∀ g ∈ tx,
        ∃ m k, (m, k, g) ∈ st.items ∧ Dsig.Curves.Spec.VerifyStrict m k g := by
  obtain ⟨p, q, hlinks, htip⟩ := receive_some ok
  obtain ⟨slots, linkItems⟩ := links_slots r.links h.parent h.parentLast st.links p q hlinks st.tip.poh
  obtain ⟨read, _, _, _, hread, hpoh, hitems, _, _, _, _, _, tipLens, _⟩ := Solana.SlotReceipt.receive_some htip
  have lens : ∀ y ∈ st.items, y.2.1.length = 32 ∧ y.2.2.length = 64 := by
    intro y hy
    simp only [SpanStatement.items, List.mem_append, List.mem_flatMap] at hy
    have : (y.2.1.length == 32 && y.2.2.length == 64) = true := by
      rcases hy with ⟨s, hs, hy⟩ | hy
      · exact List.all_eq_true.1 (linkItems s hs).1 y hy
      · exact List.all_eq_true.1 tipLens y hy
    simpa [Bool.and_eq_true, beq_iff_eq] using this
  have all : ∀ x ∈ st.items, Dsig.Curves.Spec.VerifyStrict x.1 x.2.1 x.2.2 := by
    intro x hx
    rw [← cover] at hx
    obtain ⟨b, hb, hxb⟩ := List.mem_flatten.1 hx
    obtain ⟨input, hn, hside, hones, hpin⟩ := batches b hb
    have hlen : ∀ y ∈ b, y.2.1.length = 32 ∧ y.2.2.length = 64 := fun y hy =>
      lens y (cover ▸ List.mem_flatten.2 ⟨b, hb, hy⟩)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxb
    exact Dsig.Sidecar.Link.public_verifyStrict hlen hn hside hones hpin i hi
  refine ⟨all, fun slot hslot e he tx htx g hg => ?_⟩
  have mem : ∃ m k, (m, k, g) ∈ st.items := by
    rcases slots slot hslot with t | ⟨s, hs, es⟩
    · rw [t, hpoh] at he
      obtain ⟨m, k, hm⟩ := read_items hread e he tx htx g hg
      exact ⟨m, k, by
        simp only [SpanStatement.items, List.mem_append]
        exact .inr (hitems ▸ hm)⟩
    · rw [es] at he
      obtain ⟨m, k, hm⟩ := (linkItems s hs).2 e he tx htx g hg
      exact ⟨m, k, by
        simp only [SpanStatement.items, List.mem_append, List.mem_flatMap]
        exact .inl ⟨s, hs, hm⟩⟩
  obtain ⟨m, k, hm⟩ := mem
  exact ⟨m, k, hm, all _ hm⟩

#assert_std_axioms receive_span_sound receive_span_signatures root_chain_blocks links_meet

end Solana.SpanReceipt
