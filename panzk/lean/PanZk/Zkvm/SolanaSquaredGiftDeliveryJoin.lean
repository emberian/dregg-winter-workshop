-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredGiftDeliveryPayment
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaKept

/-! A narrow receipt for an opt-in closing with one transaction. The caller
checks the actual two output records, all three ordered claims and the
one left claim. The notes verifier still owes its own check of the shield.
A matching transaction digest alone would not compare the gains. -/
namespace PanZk.Zkvm.SolanaSquared.GiftDelivery

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open Book Fold
open GiftLeg (placeAt termsAt targetAt noteAt shieldSalt)
open DirectoryFrame (headerBlock)
open Closing (Checked outOf Gains Where Paired ShownLeg PairedWith ByOne Stretch Walk
  boundHead boundKey provenBlocks closingBook closingBook_run)

set_option autoImplicit false

/-- Application inputs, fixed independently of the records being opened. -/
structure Route where
  directory : Dg
  notes : Dg
  inst : Dg
  config : Dg
  pin : Dg
  names : List Dg
  graduate : Dg
  refund : Dg

def Route.shape (r : Route) : Payment → Dg
  | .graduate => r.graduate
  | .refund => r.refund

/-- The four variable fields carried by a paired companion in the closing heap. -/
structure Companion where
  post : Dg
  pre : Dg
  key : Dg
  nonce : Word

structure Record where
  cm : Dg
  kem : List UInt8
  body : List UInt8

/-- The fixed-length encoding of reverse_terms::memo_digest. The length
of the ML-KEM ciphertext is a big-endian u32 (1584 = 0x630). -/
def Record.memo (n : Record) : Dg :=
  Keep.keccakDg ("DRGXC/MEMO/v1".toUTF8.data.toList ++ [0, 0, 6, 48] ++ n.kem ++ n.body)

def authentic (k : Payment) (d : Heap) (n : Record) : Bool :=
  decide (n.kem.length = 1584 ∧ n.body.length = 40 ∧
    n.cm = targetAt d k.kind ∧ n.memo = k.memo d)

def outputs (m : Heap) (r : SRec) (count : Nat) : List Word :=
  (List.range count).map (spineWord m (m r.ret).2)

def post (m : Heap) (r : SRec) := recAt m (m r.ret).1

/-- Compare the verifier's actual public words, including the entire
output spine. No out-of-range words are used for either shape. -/
def matchesRun (s : Nat → Word) (m : Heap) (r : SRec) (n : Nat) : Bool :=
  decide (dgS s (nameWords + preAt) = dgAt r.carry 0 ∧
    dgS s (nameWords + settledAt) = post m r ∧ dgS s (nameWords + instAt) = dgAt r.carry 4 ∧
    (List.range n).map (fun i => s (nameWords + (outsAt + i))) = outputs m r n)

def agrees (H : Comp) (u : Route) (d h : Heap) (dr hr : SRec) : Bool :=
  decide ((placeAt d).key = u.directory ∧ (termsAt d).notes = u.notes ∧
    (placeAt d).inst = u.inst ∧ dgAt dr.carry 4 = u.config ∧
    dgAt hr.carry 0 = u.notes ∧ dgAt hr.carry 4 = u.directory ∧
    headerBlock h 0#64 0 = homeAt H u.pin d ∧ headerBlock h 0#64 1 = u.inst ∧
    (h 4#64).2 = (placeAt d).slot ∧ (h 5#64).1 = (placeAt d).nonce ∧
    (outputs d dr 17).getD 1 0#64 = 0#64 - (outputs h hr 22).getD 21 0#64 ∧
    headerBlock h 0#64 3 = headerBlock d 0#64 54 ∧ h 8#64 = d 110#64 ∧ (h 9#64).1 = (d 111#64).1 ∧
    u.pin ≠ Dg.zero ∧ u.notes ≠ Dg.zero ∧ u.directory ≠ u.notes ∧
    homeAt H u.pin d ≠ u.directory ∧ homeAt H u.pin d ≠ u.notes)

def debit (H : Comp) (u : Route) (d : Heap) (dr : SRec) : List Dg :=
  legOf (placeAt d).tx u.directory (post d dr) (0#64 - (termsAt d).value) 0#64 0#64
    (dgAt dr.carry 0) (boundKey H (chain H u.names) u.config 0#64) u.inst (placeAt d).nonce (placeAt d).slot

def middle (H : Comp) (u : Route) (d h : Heap) : List Dg :=
  legOf (placeAt d).tx (homeAt H u.pin d) u.notes 0#64 0#64 0#64
    u.notes (vk H u.pin u.directory) u.inst (h 4#64).1 (placeAt d).slot

def credit (u : Route) (d : Heap) (p : Companion) : List Dg :=
  legOf (placeAt d).tx u.notes p.post (termsAt d).value 0#64 0#64 p.pre p.key u.inst p.nonce (placeAt d).slot

def claims (H : Comp) (u : Route) (d h : Heap) (dr : SRec) (p : Companion) :=
  [chain H (debit H u d dr), chain H (middle H u d h), chain H (credit u d p)]

/-- Compare the closing's child and its actual thirteen outputs. Only the
notes claim remains. Both crossing accumulators start and end empty. -/
def receipt (H : Comp) (u : Route) (d h c : Heap) (dr cr : SRec) (p : Companion) : Bool :=
  decide (dgAt cr.carry 4 = u.inst ∧
    (kidAt c 0).claims = chain H (claims H u d h dr p) ∧
    outputs c cr 13 = (⟨chain H [chain H (credit u d p)], Dg.zero, Dg.zero, 1#64⟩ : Ac).words)

variable {H : Comp} {Q : Asked} {P : Permutation} {sp : SpongeRel}
  {d h c : Heap} {dr hr cr : SRec} {u : Route} {k : Payment} {n : Record} {p : Companion}

/-- Exact agreement with the opened board, before using any closing claim. -/
structure Same (H : Comp) (P : Permutation) (u : Route) (k : Payment)
    (d h : Heap) (dr hr : SRec) (n : Record) : Prop where
  directory : (placeAt d).key = u.directory
  notes : (termsAt d).notes = u.notes
  inst : (placeAt d).inst = u.inst
  config : dgAt dr.carry 4 = u.config
  pre : dgAt hr.carry 0 = u.notes
  terms : dgAt hr.carry 4 = u.directory
  receiver : headerBlock h 0#64 0 = homeAt H u.pin d
  network : headerBlock h 0#64 1 = u.inst
  slot : (h 4#64).2 = (placeAt d).slot
  nonce : (h 5#64).1 = (placeAt d).nonce
  amount : (h 5#64).2 = (termsAt d).value
  note : n.cm = targetAt d k.kind
  opened : n.cm = noteAt P d
  companion : n.cm = helperNote P h
  memo : n.memo = k.memo d
  salt : helperSalt P h = shieldSalt P n.cm (placeAt d).nonce
  tx : helperTx H P h (dgAt hr.carry 4) (dgAt hr.carry 0) = (placeAt d).tx

theorem same_payment {root : Dg} {held : Word}
    (pay : PaymentRun H Q P d u.pin k (dgAt dr.carry 0) (dgAt dr.carry 4) dr.ret root held)
    (deliver : Delivery H Q P h (dgAt hr.carry 0) (dgAt hr.carry 4) hr.ret)
    (a : agrees H u d h dr hr = true) (b : authentic k d n = true) :
    Same H P u k d h dr hr n := by
  unfold agrees at a
  unfold authentic at b
  obtain ⟨dir, notes, inst, cfg, pre, terms, receiver, network, slot, nonce, amount, owner, s, t, _⟩ := of_decide_eq_true a
  obtain ⟨_, _, cm, memo⟩ := of_decide_eq_true b
  unfold outputs at amount
  rw [pay.outs, deliver.outs] at amount
  change 0#64 - (termsAt d).value = 0#64 - (h 5#64).2 at amount
  have value : (h 5#64).2 = (termsAt d).value := by
    simpa only [BitVec.zero_sub, BitVec.neg_neg] using congrArg (fun w : Word => 0#64 - w) amount.symm
  have same : n.cm = helperNote P h := by
    unfold helperNote
    rw [value, owner, s, t]
    exact cm.trans pay.opening
  have salt : helperSalt P h = shieldSalt P n.cm (placeAt d).nonce := by
    unfold helperSalt
    rw [← same, nonce]
  refine ⟨dir, notes, inst, cfg, pre, terms, receiver, network, slot, nonce, value,
    cm, cm.trans pay.opening, same, memo, salt, ?_⟩
  unfold helperTx
  rw [salt, cm, receiver, pre, terms, pay.transaction, dir, notes]
  rfl

/-- The ledger's native balance equation for exactly these three legs
has only one possible fee. -/
theorem fee_zero {value fee : Word} (balanced : (0#64 - value + 0#64 + value) + fee = 0#64) :
    fee = 0#64 := by
  rwa [BitVec.add_zero, BitVec.sub_add_cancel, BitVec.zero_add] at balanced

/-- The actual descriptor-named child proofs in the closing heap. -/
structure Children (H : Comp) (Q : Asked) (u : Route) (k : Payment)
    (d h c : Heap) (dr hr : SRec) (sp : SpongeRel) (a b : Word) : Prop where
  bound : Checked (BookSem closingBook c sp) c a (u.shape k)
  paired : Checked (BookSem closingBook c sp) c b u.pin
  named : u.shape k ∈ u.names
  names : ChainIn H Q Dg.zero u.names
  key : ChainIn H Q (boundHead 0#64) (provenBlocks (chain H u.names) u.config)
  payment : matchesRun (outOf c a) d dr 17 = true
  helper : matchesRun (outOf c b) h hr 22 = true

variable {a b : Word} {root : Dg} {held : Word}

theorem shown_debit
    (pay : PaymentRun H Q P d u.pin k (dgAt dr.carry 0) (dgAt dr.carry 4) dr.ret root held)
    (same : Same H P u k d h dr hr n) (checked : Children H Q u k d h c dr hr sp a b)
    (q : ChainIn H Q Dg.zero (debit H u d dr)) :
    ShownLeg H Q (BookSem closingBook c sp) c 23#64 u.inst (chain H (debit H u d dr))
      (placeAt d).tx u.directory 0#64 (placeAt d).nonce (placeAt d).slot (outOf c a) ∧
    Where (outOf c a) (placeAt d).tx u.directory u.inst (placeAt d).nonce (placeAt d).slot := by
  have m := checked.payment
  unfold matchesRun at m
  obtain ⟨pre, after, terms, outs⟩ := of_decide_eq_true m
  unfold outputs at outs
  rw [pay.outs, same.directory, same.inst] at outs
  refine ⟨⟨post d dr, 0#64 - (termsAt d).value, 0#64, dgAt dr.carry 0, u.names, u.config,
    a, u.shape k, rfl, q, checked.key, checked.names, checked.named, checked.bound, rfl,
    pre, after, terms.trans same.config, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun l => l.getD 1 0#64) outs
  · exact congrArg (fun l => l.getD 2 0#64) outs
  · exact congrArg (fun l => dgAt l 3) outs
  · exact congrArg (fun l => l.getD 7 0#64) outs
  · exact congrArg (fun l => l.getD 8 0#64) outs
  · exact congrArg (fun l => dgAt l 9) outs
  · exact congrArg (fun l => dgAt l 13) outs

/-- In particular the companion gain comes from word 21 of the checked
helper proof. Its peer comes from words 17 through 20 of that proof. -/
theorem shown_pair
    (pay : PaymentRun H Q P d u.pin k (dgAt dr.carry 0) (dgAt dr.carry 4) dr.ret root held)
    (deliver : Delivery H Q P h (dgAt hr.carry 0) (dgAt hr.carry 4) hr.ret)
    (same : Same H P u k d h dr hr n) (checked : Children H Q u k d h c dr hr sp a b)
    (q : ChainIn H Q Dg.zero (middle H u d h)) (q' : ChainIn H Q Dg.zero (credit u d p)) :
    PairedWith H Q (BookSem closingBook c sp) c u.inst
      (chain H (middle H u d h)) (chain H (credit u d p)) := by
  have m := checked.helper
  unfold matchesRun at m
  obtain ⟨pre, after, terms, outs⟩ := of_decide_eq_true m
  unfold outputs at outs
  rw [deliver.outs, same.tx, same.pre, same.receiver, same.network, same.amount, same.slot] at outs
  have key := pay.receiver.key
  rw [same.directory] at key
  refine ⟨(placeAt d).tx, homeAt H u.pin d, u.notes, p.post, p.pre, p.key, 0#64,
    (h 4#64).1, (placeAt d).slot, (termsAt d).value, p.nonce, outOf c b,
    ⟨u.notes, 0#64, 0#64, u.notes, [u.pin], u.directory, b, u.pin, rfl, q, key,
      pay.receiver.names, List.mem_singleton.mpr rfl, checked.paired, rfl,
      pre.trans same.pre, after.trans (deliver.unchanged.trans same.pre), terms.trans same.terms, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, rfl, q'⟩
  · exact congrArg (fun l => l.getD 1 0#64) outs
  · exact congrArg (fun l => l.getD 2 0#64) outs
  · exact congrArg (fun l => dgAt l 3) outs
  · exact congrArg (fun l => l.getD 7 0#64) outs
  · exact congrArg (fun l => l.getD 8 0#64) outs
  · exact congrArg (fun l => dgAt l 9) outs
  · exact congrArg (fun l => dgAt l 13) outs
  · exact congrArg (fun l => dgAt l 17) outs
  · exact congrArg (fun l => l.getD 21 0#64) outs

/-- Retain precisely the recomputed calls used to open the two digests.
As usual Q may be the union of the inspected traces. -/
structure Calls (H : Comp) (Q : Asked) (u : Route) (d h : Heap) (dr : SRec) (p : Companion) : Prop where
  first : ChainIn H Q Dg.zero (debit H u d dr)
  second : ChainIn H Q Dg.zero (middle H u d h)
  third : ChainIn H Q Dg.zero (credit u d p)
  all : ChainIn H Q Dg.zero (claims H u d h dr p)
  left : ChainIn H Q Dg.zero [chain H (credit u d p)]

structure Joined (H : Comp) (Q : Asked) (P : Permutation) (u : Route) (k : Payment)
    (d h c : Heap) (dr hr cr : SRec) (n : Record) (p : Companion) (sp : SpongeRel) : Prop where
  opened : ∃ root held, PaymentRun H Q P d u.pin k (dgAt dr.carry 0) (dgAt dr.carry 4) dr.ret root held
  same : Same H P u k d h dr hr n
  positive : 0 < (termsAt d).value.toNat
  small : (termsAt d).value.toNat < lim
  network : dgAt cr.carry 4 = u.inst
  closing : Closing.ClosingRun H Q (BookSem closingBook c sp) c (dgAt cr.carry 0)
    u.inst (dgAt cr.carry 8) cr.ret (chain H [chain H (credit u d p)])
  original : (kidAt c 0).claims = chain H (claims H u d h dr p)
  single : (kidAt c 0).acts = 1#64
  empty : (kidAt c 0).deposits = Dg.zero ∧ (kidAt c 0).exits = Dg.zero
  pair : PairedWith H Q (BookSem closingBook c sp) c u.inst
    (chain H (middle H u d h)) (chain H (credit u d p))
  walk : Walk H Q (ByOne H Q (BookSem closingBook c sp) c u.inst (dgAt cr.carry 8))
    (PairedWith H Q (BookSem closingBook c sp) c u.inst)
    (Stretch H Q (BookSem closingBook c sp) c u.inst (dgAt cr.carry 8))
    (kidAt c 0).claims Dg.zero Dg.zero (chain H [chain H (credit u d p)])
  calls : Calls H Q u d h dr p

/-- The three actual entries, with the two verifier calls in the closing
heap. Nothing here assumes all proofs with a given name say some property.
The transaction opening, balances, account keys and record are computed.
In particular the descriptor list of the directory need not contain the
helper, which has its own singleton key. -/
theorem join_runs (hs : IsComp H Q sp) (hp : Book.IsPerm P sp)
    (len : ∀ l, l.length = 25 → (P l).length = 25)
    (dir : BookSem (paymentBook u.pin k) d sp dr) (dok : dr.status = 0#64)
    (help : BookSem helperBook h sp hr) (hok : hr.status = 0#64)
    (close : BookSem closingBook c sp cr) (entry : cr.region = BitVec.ofNat 64 Closing.entryId)
    (cok : cr.status = 0#64)
    (kids : Children H Q u k d h c dr hr sp a b)
    (agree : agrees H u d h dr hr = true) (record : authentic k d n = true)
    (received : receipt H u d h c dr cr p = true) (q : Calls H Q u d h dr p) :
    Joined H Q P u k d h c dr hr cr n p sp := by
  obtain ⟨root, held, pay⟩ := payment_run hs hp len dir dok
  have deliver := helper_run hs hp len help hok
  have same := same_payment pay deliver agree record
  obtain ⟨shown, located⟩ := shown_debit pay same kids q.first
  have pair := shown_pair pay deliver same kids q.second q.third
  obtain ⟨left, run⟩ := closingBook_run hs c cr close entry cok
  unfold receipt at received
  obtain ⟨net, original, outs⟩ := of_decide_eq_true received
  rw [net] at run
  have e := run.outs.symm.trans outs
  have l : left = chain H [chain H (credit u d p)] := congrArg (fun ws => dgAt ws 1) e
  have acts : (kidAt c 0).acts = 1#64 := congrArg (fun ws => ws.getD 0 0#64) e
  have dep : (kidAt c 0).deposits = Dg.zero := congrArg (fun ws => dgAt ws 5) e
  have ex : (kidAt c 0).exits = Dg.zero := congrArg (fun ws => dgAt ws 9) e
  rw [l] at run
  refine ⟨⟨root, held, pay⟩, same, pay.pos, pay.small, net, run, original, acts, ⟨dep, ex⟩, pair, ?_, q⟩
  rw [original]
  exact .show q.all.1 (.inl (.inr ⟨_, _, _, _, _, _, shown, located⟩))
    (.pair q.all.2.1 q.all.2.2.1 q.left.1 pair (.done _))

/-- Any opening of the transaction, including a step's own opening. -/
theorem Joined.transaction (j : Joined H Q P u k d h c dr hr cr n p sp) (nb : ¬ Book.Broken H Q)
    {salt : Dg} {xs : List Crossing} {ks : List Dg}
    (eq : (placeAt d).tx = chain H (H salt (owed H xs) :: ks))
    (qs : Q salt (owed H xs)) (qo : OwedIn H Q xs)
    (qk : ChainIn H Q Dg.zero (H salt (owed H xs) :: ks)) :
    salt = shieldSalt P n.cm (placeAt d).nonce ∧ xs = [] ∧
    ks = [u.directory, home H u.pin u.directory u.notes, u.notes] := by
  obtain ⟨_, _, pay⟩ := j.opened
  have result := pay.queries.opens nb (pay.transaction.symm.trans eq) qs qo qk
  unfold saltAt homeAt at result
  rw [← j.same.note, j.same.directory, j.same.notes] at result
  exact result

/-- Open the child claims and the returned remainder independently. -/
theorem Joined.ordered (j : Joined H Q P u k d h c dr hr cr n p sp) (nb : ¬ Book.Broken H Q)
    {cs ls : List Dg} (qc : ChainIn H Q Dg.zero cs) (ql : ChainIn H Q Dg.zero ls)
    (before : chain H cs = (kidAt c 0).claims)
    (kept : chain H ls = dgAt (outputs c cr 13) 1) :
    cs = [chain H (debit H u d dr), chain H (middle H u d h), chain H (credit u d p)] ∧
    ls = [chain H (credit u d p)] := by
  have e := congrArg (fun ws => dgAt ws 1) j.closing.outs
  exact ⟨chain_eq nb qc j.calls.all (before.trans j.original), chain_eq nb ql j.calls.left (kept.trans e)⟩

/-- Open an independently supplied remaining leg. All its fields are
fixed, including the amount, asset, transaction, instance and slot. -/
theorem Joined.credit (j : Joined H Q P u k d h c dr hr cr n p sp) (nb : ¬ Book.Broken H Q)
    {tid peer com before key inst : Dg} {paid asset other nonce slot : Word}
    (leg : ChainIn H Q Dg.zero (legOf tid peer com paid asset other before key inst nonce slot))
    (left : ChainIn H Q Dg.zero [chain H (legOf tid peer com paid asset other before key inst nonce slot)])
    (eq : chain H [chain H (legOf tid peer com paid asset other before key inst nonce slot)] =
      dgAt (outputs c cr 13) 1) :
    tid = (placeAt d).tx ∧ peer = u.notes ∧ com = p.post ∧
    paid = (termsAt d).value ∧ 0 < paid.toNat ∧ asset = 0#64 ∧ other = 0#64 ∧
    before = p.pre ∧ key = p.key ∧ inst = u.inst ∧ nonce = p.nonce ∧ slot = (placeAt d).slot ∧
    ∀ fee : Word, (0#64 - (termsAt d).value + 0#64 + paid) + fee = 0#64 → fee = 0#64 := by
  have e := (j.ordered nb j.calls.all left j.original.symm eq).2
  have raw := chain_eq nb leg j.calls.third (List.cons.inj e).1
  simp only [credit, legOf, callOf, List.cons_append, List.nil_append,
    List.cons.injEq, Dg.mk.injEq, and_true, true_and] at raw
  obtain ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := raw
  exact ⟨rfl, rfl, rfl, rfl, j.positive, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => fee_zero⟩

/-- With a claimed step leg, the verified native accumulator change
is the one in its independently opened claim. -/
private theorem leg_gain (nb : ¬ Book.Broken H Q) {x y : Cx} {l : Left}
    {tid key com before auth inst : Dg} {gain asset other nonce slot : Word}
    (step : Book.Step H Q 8 x l y)
    (leg : ChainIn H Q Dg.zero (legOf tid key com gain asset other before auth inst nonce slot))
    (claim : l.claims = [chain H (legOf tid key com gain asset other before auth inst nonce slot)]) :
    y.fn = x.fn + gain ∧ y.fees = x.fees ∧ x.tx = tid ∧ x.inst = inst ∧ x.slot = slot := by
  cases step with
  | leg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ signed _ _ _ _ _ _ lamports _ _ _ _ _ good hl _ _ _ =>
    cases signed
    · obtain rfl := good.claimed rfl
      simp only [Bool.false_eq_true, ite_false, List.cons.injEq, and_true] at claim
      have eq := chain_eq nb hl leg claim
      simp only [legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq, Dg.mk.injEq,
        and_true, true_and] at eq
      exact ⟨lamports.1.trans (congrArg (x.fn + ·) eq.2.2.2.1.1), rfl, eq.1,
        eq.2.2.2.2.2.2.1, eq.2.2.2.2.2.2.2.2⟩
    · simp at claim

/-- Apply the receipt to a real begin/leg/leg/leg/finish segment of
the step book. The three claim digests are arbitrary until opened
against the checked child. No separate fee hypothesis is needed. -/
theorem Joined.no_fee (j : Joined H Q P u k d h c dr hr cr n p sp) (nb : ¬ Book.Broken H Q)
    {s₀ s₁ s₂ s₃ s₄ s₅ : Cx} {w x y z t : Left} {i₁ i₂ i₃ : Dg}
    (start : Book.Step H Q 6 s₀ w s₁) (first : Book.Step H Q 8 s₁ x s₂)
    (second : Book.Step H Q 8 s₂ y s₃) (third : Book.Step H Q 8 s₃ z s₄)
    (finish : Book.Step H Q 10 s₄ t s₅)
    (ix : x.claims = [i₁]) (iy : y.claims = [i₂]) (iz : z.claims = [i₃])
    (qc : ChainIn H Q Dg.zero [i₁, i₂, i₃]) (eq : chain H [i₁, i₂, i₃] = (kidAt c 0).claims) :
    s₅.fees = s₀.fees ∧
    s₁.tx = (placeAt d).tx ∧ s₂.tx = (placeAt d).tx ∧ s₃.tx = (placeAt d).tx ∧
    s₁.inst = u.inst ∧ s₂.inst = u.inst ∧ s₃.inst = u.inst ∧
    s₁.slot = (placeAt d).slot ∧ s₂.slot = (placeAt d).slot ∧ s₃.slot = (placeAt d).slot := by
  have opened := chain_eq nb qc j.calls.all (eq.trans j.original)
  simp only [claims, List.cons.injEq, and_true] at opened
  obtain ⟨rfl, rfl, rfl⟩ := opened
  obtain ⟨g₁, f₁, tx₁, i₁, u₁⟩ := leg_gain nb first j.calls.first ix
  obtain ⟨g₂, f₂, tx₂, i₂, u₂⟩ := leg_gain nb second j.calls.second iy
  obtain ⟨g₃, f₃, tx₃, i₃, u₃⟩ := leg_gain nb third j.calls.third iz
  refine ⟨?_, tx₁, tx₂, tx₃, i₁, i₂, i₃, u₁, u₂, u₃⟩
  have init : s₁.fn = 0#64 ∧ s₁.fees = s₀.fees := by cases start; exact ⟨rfl, rfl⟩
  cases finish with
  | finish _ fee _ _ _ _ _ native =>
    rw [g₃, g₂, g₁, init.1, BitVec.zero_add] at native
    change s₄.fees + fee = _
    rw [fee_zero native, BitVec.add_zero, f₃, f₂, f₁, init.2]

theorem reject_wrong_note (wrong : n.cm ≠ targetAt d k.kind ∨ n.memo ≠ k.memo d) :
    authentic k d n ≠ true := by
  intro a
  unfold authentic at a
  obtain ⟨_, _, note, memo⟩ := of_decide_eq_true a
  exact wrong.elim (· note) (· memo)

theorem reject_short_payment (j : Joined H Q P u k d h c dr hr cr n p sp)
    (nb : ¬ Book.Broken H Q)
    {tid peer com before key inst : Dg} {paid asset other nonce slot : Word}
    (leg : ChainIn H Q Dg.zero (legOf tid peer com paid asset other before key inst nonce slot))
    (left : ChainIn H Q Dg.zero [chain H (legOf tid peer com paid asset other before key inst nonce slot)])
    (short : paid.toNat < (termsAt d).value.toNat) :
    chain H [chain H (legOf tid peer com paid asset other before key inst nonce slot)] ≠
      dgAt (outputs c cr 13) 1 := by
  intro eq
  rw [(j.credit nb leg left eq).2.2.2.1] at short
  exact Nat.lt_irrefl _ short

#assert_std_axioms same_payment fee_zero shown_debit shown_pair join_runs Joined.transaction
  Joined.ordered Joined.credit Joined.no_fee reject_wrong_note reject_short_payment

end PanZk.Zkvm.SolanaSquared.GiftDelivery
