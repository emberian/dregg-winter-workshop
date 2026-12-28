-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.BoundStateTrace
import PanZk.Zkvm.SolanaSquaredClosingBound
import PanZk.Zkvm.BankedSpendBooks

/-!
# From a checked bound wrapper to a D12 MASP receipt

The two state proofs are separate from the banked Pool5 spend inside
the MASP entry. Each replay takes its own extracted trace. Each missing
trace or collision names the streams or inputs that failed.
-/

namespace PanZk.Zkvm.SolanaSquared.MaspLeg.Wrapped

open PanZk.Zkvm.SemBookWP (Heap)
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmLinks (Trace heapOf)
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentMachine (Child nameOf readBy IsProof)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open RvCfgWrap (boundWrapBook childStatement Forwarded wrapTerms registered_child)
open BoundStateTrace
open PanZk.Pool.NoteLedger (total)
open PanZk.Pool.PoolBanked (pool5SpendBanked)

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 700000
set_option Elab.async false

variable {S : Streams}

open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmField192 (rowless)

/-- Every extra region in these three books is a typed word program.
Use the DSL theorem once, without reducing the programs in the kernel. -/
private def WordRegion (s : SemSrc) : Prop := s.ops.all rowless = true ∧ s.cost = 1

private theorem typed {α : SemTy} {id n : Nat} {name : String} {p : SemM (W α)} :
    WordRegion (SemM.regionC id name 1 n p) := by
  obtain ⟨eq, ops, _, _⟩ := semRegionC_no_slots id name 1 n p
  rw [eq]
  refine ⟨List.all_eq_true.mpr fun op h => ?_, rfl⟩
  have no := ops op h
  cases op <;> first | rfl | simp [SOp.noField] at no

private theorem extra {b : SemBook} (xs : List SemSrc)
    (eq : b.srcs = TransparentMachine.machineBook.srcs ++ xs)
    (good : ∀ s ∈ xs, WordRegion s) : Compatible b := by
  refine compatible_of xs eq ?_ ?_
  · exact List.all_eq_true.mpr fun s hs => (good s hs).1
  · refine List.all_eq_true.mpr fun s hs => ?_
    rw [(good s hs).2]
    decide

private theorem outer_compatible : Compatible boundWrapBook := by
  refine extra (b := boundWrapBook) [SemM.regionC RvCfgWrap.entryId (RvCfgWrap.Kind.regionName .bound) 1 8
    (RvCfgWrap.entryFor .bound)] rfl ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact typed

private theorem inner_compatible : Compatible book := by
  refine extra (b := book) [SemM.regionC entryId "masp_entry" 1 8 MaspLeg.entryProg,
    SemM.regionC pathId "masp_path" 1 22 pathProg,
    SemM.regionC txChainId "masp_tx_chain" 1 12 txChainProg] rfl ?_
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨typed, typed, typed⟩

structure Claim where
  pre : Dg
  post : Dg
  tx : Dg
  key : Dg
  inst : Dg
  nonce : Word
  slot : Word

def Claim.words (x : Claim) : List Word :=
  [0#64, 0#64, 0#64] ++ x.tx.words ++ [x.nonce, x.slot] ++ x.key.words ++ x.inst.words

def args (vk : Dg) (D : List Word) := (registeredTerms vk D).commit compression

def terms (inner : Registered book 9) (vk : Dg) (D : List Word) :=
  wrapTerms compression inner.name (args vk D)

def returned (mem : Heap) (r : SRec) :=
  (List.range 17).map (spineWord mem (mem r.ret).2)

structure AtClaim (x : Claim) (a : Dg) (mem : Heap) (r : SRec) : Prop where
  pre : dgAt r.carry 0 = x.pre
  post : recAt mem (mem r.ret).1 = x.post
  pin : dgAt r.carry 4 = a
  outputs : returned mem r = x.words

/-- The very same published receipt cannot be reused at another
placement, including an otherwise identical claim for another instance. -/
#tooth cannot_relabel : ∀ {x y : Claim} {a a' : Dg} {mem : Heap} {r : SRec},
    AtClaim x a mem r → AtClaim y a' mem r → x = y ∧ a = a' := by
  intro x y a a' mem r hx hy
  have pre := hx.pre.symm.trans hy.pre
  have post := hx.post.symm.trans hy.post
  have words := hx.outputs.symm.trans hy.outputs
  have tx : x.tx = y.tx := congrArg (fun xs => dgAt xs 3) words
  have nonce : x.nonce = y.nonce := congrArg (fun xs : List Word => xs.getD 7 0#64) words
  have slot : x.slot = y.slot := congrArg (fun xs : List Word => xs.getD 8 0#64) words
  have key : x.key = y.key := congrArg (fun xs => dgAt xs 9) words
  have inst : x.inst = y.inst := congrArg (fun xs => dgAt xs 13) words
  refine ⟨?_, hx.pin.symm.trans hy.pin⟩
  cases x
  cases y
  simp only [Claim.mk.injEq]
  exact ⟨pre, post, tx, key, inst, nonce, slot⟩

variable {x : Claim} {vk : Dg} {D : List Word} {c : TransparentHiding.Circuit} {spend : Child}
  {outer : Registered boundWrapBook 9} {inner : Registered book 9}
  {wm mem : Heap} {wr r : SRec}

theorem inner_at_claim (parent : AtClaim x (terms inner vk D) wm wr)
    (fw : Forwarded .bound (childStatement inner.child S) (args vk D)
      (dgAt wr.carry 0) (recAt wm (wm wr.ret).1) (spineWord wm (wm wr.ret).2))
    (child : Realized book 9 (childStatement inner.child S) mem r) :
    AtClaim x (args vk D) mem r := by
  refine ⟨child.pre.trans (fw.before.trans parent.pre), child.post.trans (fw.after.trans parent.post),
    child.args.trans fw.terms, Eq.trans ?_ parent.outputs⟩
  exact List.map_congr_left fun i hi =>
    (child.outs i (List.mem_range.mp hi)).trans (fw.outputs i (List.mem_range.mp hi))

/-- The same inner run gives the D12 accounting alternatives and the
fixed-table bounds for any input selected from the first commitment. -/
def Receipt (x : Claim) (vk : Dg) (D : List Word) (c : TransparentHiding.Circuit) (spend : Child)
    (mem : Heap) (r : SRec) : Prop :=
  AtClaim x (args vk D) mem r ∧ Published mem 0 0 [] r.ret ∧
  recAt mem 32#64 = x.post ∧ expected mem = x.words ∧
  (mem 7#64).1 = 0#64 ∧ (mem 8#64).1 = 0#64 ∧ (mem 8#64).2 = 0#64 ∧
  recAt mem 0#64 = x.tx ∧ (mem 6#64).1 = x.nonce ∧ (mem 6#64).2 = x.slot ∧
  recAt mem 2#64 = x.key ∧ recAt mem 4#64 = x.inst ∧
  chain compression [compression (recAt mem 12#64) Dg.zero, x.key] = x.tx ∧
  ((∃ w o leg, (pool5SpendBanked 12).Sat (publicWords mem) w ∧
      Accounted (d := 12) (keccakPerm 12) mem o leg ∧
      (∀ a, total a [o.out₀, o.out₁, o.out₂] = PanZk.Pool.NoteLedger.taken a [o.in₀, o.in₁]) ∧
      (mem 16#64).1.toNat + 3 < 4 ^ initialDepth) ∨ ReceiverException mem vk D c spend) ∧
  ∀ input : Dsig.Spine.BinPcsVerify.Bytes → BankedSpendReceiver.TableWords,
    FixedAccounting mem vk D c spend input

private theorem receipt_of_run {st : Nat → Word}
    (child : Realized book 9 st mem r) (place : AtClaim x (args vk D) mem r)
    (checked : BankedSpendReceiver.register D c = some spend) :
    Receipt x vk D c spend mem r := by
  obtain ⟨pub, result⟩ := registered_accounting child.run child.region child.ok place.pin checked
  have eq : expected mem = x.words := pub.2.symm.trans place.outputs
  have op : (mem 7#64).1 = 0#64 := congrArg (fun xs : List Word => xs.getD 0 0#64) eq
  have v := (machine_entry_sound machine_compression child.run child.region child.ok).2
  have guards := v.renewGuards op
  have tx : recAt mem 0#64 = x.tx := congrArg (fun xs => dgAt xs 3) eq
  have key : recAt mem 2#64 = x.key := congrArg (fun xs => dgAt xs 9) eq
  have bound := (v.txBinding (.inl op)).trans tx
  rw [op, key] at bound
  refine ⟨place, pub, pub.1.symm.trans place.post, eq, op, guards.1, guards.2,
    tx, congrArg (fun xs : List Word => xs.getD 7 0#64) eq,
    congrArg (fun xs : List Word => xs.getD 8 0#64) eq, key,
    congrArg (fun xs => dgAt xs 13) eq, bound, ?_,
    fun input => (fixed_accounting child.run child.region child.ok place.pin checked input).2.2⟩
  rcases result with ⟨w, o, leg, sat, accounted, balance, room⟩ | bad
  · refine .inl ⟨w, o, leg, sat, accounted, fun a => ?_, room⟩
    have e := balance a
    simp [changeOf, amount, op] at e
    omega
  · exact .inr bad

/-- The inner record is constructed by replay, including its carried
terms. The operation is read from the first forwarded output. -/
theorem renew_receipt (proof : IsProof inner.child S) {t : Trace}
    (check : replay inner S t = true)
    (parent : AtClaim x (terms inner vk D) wm wr)
    (fw : Forwarded .bound (childStatement inner.child S) (args vk D)
      (dgAt wr.carry 0) (recAt wm (wm wr.ret).1) (spineWord wm (wm wr.ret).2))
    (checked : BankedSpendReceiver.register D c = some spend) :
    Realized book 9 (childStatement inner.child S) (heapOf t.arena) (BoundStateTrace.record t) ∧
    Receipt x vk D c spend (heapOf t.arena) (BoundStateTrace.record t) := by
  have child := realize inner_compatible proof check
  have place := inner_at_claim parent fw child
  exact ⟨child, receipt_of_run child place checked⟩

/-- Two concrete inputs to either hash. The terms collision includes the
actual child argument words and the actual descriptor name in the wrapper. -/
def Conflict (inner : Registered book 9) (vk : Dg) (D : List Word) (wm : Heap) : Prop :=
  let base := (wm 0#64).1
  let shape := dgS (RvCfgWrap.stated wm base) 0
  let actual := dgS (RvCfgWrap.stated wm base) (nameWords + instAt)
  ((shape, actual) ≠ (inner.name, args vk D) ∧
    wrapTerms compression shape actual = terms inner vk D) ∨
  (readBy wm base.toNat ≠ inner.D ∧ nameOf 12 (readBy wm base.toNat) = nameOf 12 inner.D)

def Delivered (inner : Registered book 9) (vk : Dg) (D : List Word)
    (x : Claim) (c : TransparentHiding.Circuit) (spend : Child) (wm : Heap) (wr : SRec) : Prop :=
  AtClaim x (terms inner vk D) wm wr ∧
  (Conflict inner vk D wm ∨
   ∃ S, Forwarded .bound (childStatement inner.child S) (args vk D)
      (dgAt wr.carry 0) (recAt wm (wm wr.ret).1) (spineWord wm (wm wr.ret).2) ∧
    Follow inner S (Receipt x vk D c spend))

theorem wrapped_renew (parent : Realized boundWrapBook 9 (childStatement outer.child S) wm wr)
    (place : AtClaim x (terms inner vk D) wm wr)
    (checked : BankedSpendReceiver.register D c = some spend) :
    Delivered inner vk D x c spend wm wr := by
  refine ⟨place, ?_⟩
  rcases registered_child .bound parent.run parent.region parent.ok inner.D inner.child
      inner.desc inner.size (args vk D) place.pin with clash | clash | ⟨s, proof, fw⟩
  · exact .inl (.inl clash)
  · exact .inl (.inr clash)
  · exact .inr ⟨s, fw, follow inner_compatible proof fun _ check _ =>
      (renew_receipt proof check place fw checked).2⟩

/-! ## The closing lane -/

def Selected {b : SemBook} (d : Registered b 9) (S : Streams) (o : Nat → Word) : Prop :=
  ∀ i < 36, childStatement d.child S i = o (nameWords + i)

private theorem of_values {b : SemBook} (d : Registered b 9) {o : Nat → Word}
    (values : ∀ j w, d.child.stated[j]? = some w → o (nameWords + j) = S 0 w) :
    Selected d S o := by
  intro i hi
  have lt : i < d.child.stated.length := by rw [d.size]; exact hi
  have pos := List.getElem?_eq_getElem lt
  unfold childStatement
  rw [List.getD_eq_getElem?_getD, pos]
  exact (values _ _ pos).symm

private theorem selected_four {b : SemBook} {d : Registered b 9} {o : Nat → Word} (sel : Selected d S o)
    (i : Nat) (hi : i + 3 < 36) :
    dgS (childStatement d.child S) i = dgS o (nameWords + i) := by
  simp only [dgS, Nat.add_assoc]
  exact Dg.ext (sel i (by omega)) (sel (i+1) (by omega)) (sel (i+2) (by omega)) (sel (i+3) hi)

theorem outer_at_claim {o : Nat → Word} {a : Dg}
    (child : Realized boundWrapBook 9 (childStatement outer.child S) wm wr)
    (sel : Selected outer S o) (gain : Closing.Gains o x.pre x.post a 0#64 0#64)
    (loc : Closing.Where o x.tx x.key x.inst x.nonce x.slot)
    (op : o (nameWords + outsAt) = 0#64) :
    AtClaim x a wm wr := by
  refine ⟨child.pre.trans ((selected_four sel preAt (by decide)).trans gain.before),
    child.post.trans ((selected_four sel settledAt (by decide)).trans gain.after),
    child.args.trans ((selected_four sel instAt (by decide)).trans gain.terms), ?_⟩
  have eq : returned wm wr = (List.range 17).map (fun j => o (nameWords + (outsAt + j))) :=
    List.map_congr_left fun i hi => (child.outs i (List.mem_range.mp hi)).trans
      (sel (outsAt + i) (by have := List.mem_range.mp hi; unfold outsAt; omega))
  have frame : (List.range 17).map (fun j => o (nameWords + (outsAt + j))) =
      [o (nameWords + outsAt), o (nameWords + (outsAt + 1)), o (nameWords + (outsAt + 2))] ++
      (dgS o (nameWords + (outsAt + 3))).words ++
      [o (nameWords + (outsAt + 7)), o (nameWords + (outsAt + 8))] ++
      (dgS o (nameWords + (outsAt + 9))).words ++ (dgS o (nameWords + (outsAt + 13))).words := rfl
  rw [eq, frame, op, gain.lamports, gain.amount, loc.tx, loc.nonce, loc.slot, loc.key, loc.inst]
  rfl

def ClosedRenew (outer : Registered boundWrapBook 9) (inner : Registered book 9)
    (vk : Dg) (D : List Word) (x : Claim) (c : TransparentHiding.Circuit) (spend : Child)
    (mem : Heap) (base : Word) : Prop :=
  (readBy mem base.toNat ≠ outer.D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 outer.D) ∨
  ∃ S, Selected outer S (Closing.outOf mem base) ∧
    Follow outer S (Delivered inner vk D x c spend)

/-- Start with the actual child check and comparisons of the bound lane.
Closing checks the gains and location. Renew additionally selects output 0.
RightPay also has zero public gains, so the operation cannot be inferred
from the two amounts alone. -/
theorem checked_renew {base : Word}
    (call : Closing.Checked (BookSem Closing.closingBook mem (realSponge 12 0x1f)) mem base outer.name)
    (gain : Closing.Gains (Closing.outOf mem base) x.pre x.post (terms inner vk D) 0#64 0#64)
    (loc : Closing.Where (Closing.outOf mem base) x.tx x.key x.inst x.nonce x.slot)
    (op : Closing.outOf mem base (nameWords + outsAt) = 0#64)
    (checked : BankedSpendReceiver.register D c = some spend) :
    ClosedRenew outer inner vk D x c spend mem base := by
  rcases Closing.checked_proof call outer.D outer.child outer.desc rfl with clash | ⟨S, proof, selected⟩
  · exact .inl clash
  have sel : Selected outer S (Closing.outOf mem base) := of_values outer selected
  exact .inr ⟨S, sel, follow outer_compatible proof fun _ rows _ =>
    let parent := realize outer_compatible proof rows
    wrapped_renew parent (outer_at_claim (x := x) parent sel gain loc op) checked⟩

/-! ## Producing the checked call from rows -/

open PanZk.Zkvm.SemVmField192 (checked_links_sound192 checkProducts192)

private theorem closing_compatible : Compatible Closing.closingBook := by
  -- Check every region after the verifier, including new closing lanes.
  refine extra (b := Closing.closingBook)
    (Closing.closingBook.srcs.drop TransparentMachine.machineBook.srcs.length) ?_ ?_
  · simp only [Closing.closingBook, Closing.closingBookOf, List.drop_left]
  · simp only [Closing.closingBook, Closing.closingBookOf, List.drop_left, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' first | exact typed | apply And.intro

private def received (mem : Heap) (base : Word) (r : SRec) : Prop :=
  r = ⟨0#64, 0#64, base, r.fuelIn, (mem (base + 4#64)).2, r.fuelOut, 0#64, []⟩

private instance (mem : Heap) (base : Word) (r : SRec) : Decidable (received mem base r) := by
  unfold received
  infer_instance

/-- Search for an enabled verifier call in a supplied closing trace and
compare its complete out record with the requested Renew. This check
concerns that call. Membership of a leg in a closed batch is separate. -/
def checkCall (t : Trace) (base : Word) (outer : Registered boundWrapBook 9)
    (a : Dg) (x : Claim) : Bool :=
  let mem := heapOf t.arena
  let o := Closing.outOf mem base
  decide (base.getLsbD 0 = false ∧ base.toNat < 2 ^ 32 ∧ dgS o 0 = outer.name ∧
    dgS o (nameWords + preAt) = x.pre ∧ dgS o (nameWords + settledAt) = x.post ∧
    dgS o (nameWords + instAt) = a ∧ o (nameWords + outsAt) = 0#64 ∧
    o (nameWords + (outsAt + 1)) = 0#64 ∧ o (nameWords + (outsAt + 2)) = 0#64 ∧
    dgS o (nameWords + (outsAt + 3)) = x.tx ∧ o (nameWords + (outsAt + 7)) = x.nonce ∧
    o (nameWords + (outsAt + 8)) = x.slot ∧ dgS o (nameWords + (outsAt + 9)) = x.key ∧
    dgS o (nameWords + (outsAt + 13)) = x.inst) &&
  ((tableLanes t.tabs).any fun l => decide (l.2 wEn = BitVec.allOnes 64 ∧
    received mem base (recOfVals ((SemReg.compile l.1).record.map l.2)))) &&
  ((tableLanes t.tabs).all fun l => decide (l.1 ∈ Closing.closingBook.srcs) &&
    decide ((SemReg.compile l.1).circuit.Sat l.2) && checkProducts192 (SemReg.compile l.1) l.2) &&
  links Closing.closingBook t && hashes t

theorem checkCall_sound {t : Trace} {base : Word} {a : Dg}
    (ok : checkCall t base outer a x = true) :
    let mem := heapOf t.arena
    let o := Closing.outOf mem base
    Closing.Checked (BookSem Closing.closingBook mem (realSponge 12 0x1f)) mem base outer.name ∧
    Closing.Gains o x.pre x.post a 0#64 0#64 ∧
    Closing.Where o x.tx x.key x.inst x.nonce x.slot ∧ o (nameWords + outsAt) = 0#64 := by
  simp only [checkCall, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨even, low, name, pre, post, arg, op, d0, d1, tx, nonce, slot, key, inst⟩,
    ⟨l, hl, en, call⟩⟩, rows⟩, ports⟩, hash⟩ := ok
  have run := (checked_links_sound192 _ closing_compatible.field closing_compatible.costs t
    (fun m hm => ⟨(rows m hm).1.1, (rows m hm).1.2, (rows m hm).2⟩) (links_ok ports)).1 l hl en
  unfold received at call
  rw [call] at run
  exact ⟨⟨even, low, ⟨_, _, SemVmLinks.bookSem_mono _ _ (hashes_ok hash) _ run⟩, name⟩,
    ⟨pre, post, arg, d0, d1⟩, ⟨tx, nonce, slot, key, inst⟩, op⟩

theorem trace_renew {t : Trace} {base : Word}
    (ok : checkCall t base outer (terms inner vk D) x = true)
    (checked : BankedSpendReceiver.register D c = some spend) :
    ClosedRenew outer inner vk D x c spend (heapOf t.arena) base := by
  obtain ⟨call, gain, loc, op⟩ := checkCall_sound ok
  exact checked_renew call gain loc op checked

/-- Check the size from the first word before reading a variable number
of blocks. The full comparison can discharge the name collision branch
when the descriptor itself is available. -/
def reads (mem : Heap) (base : Word) (D : List Word) : Bool :=
  decide (16 * ((TransparentMachine.word mem (2 * base.toNat)).toNat % 4294967296) = D.length) &&
    decide (readBy mem base.toNat = D)

/-- Register both state descriptors and the hiding spend, then check the
actual closing call on these terms. -/
def checkRenew (wrap leg D : List Word) (w l : Source) (vk : Dg) (c : TransparentHiding.Circuit)
    (x : Claim) (t : Trace) (base : Word) :
    Option (Registered boundWrapBook 9 × Registered book 9 × Child) := do
  let o ← BoundStateTrace.register boundWrapBook 9 wrap w
  let i ← BoundStateTrace.register book 9 leg l
  let s ← BankedSpendReceiver.register D c
  guard (reads (heapOf t.arena) base wrap && checkCall t base o (terms i vk D) x)
  pure (o, i, s)

theorem checkRenew_sound {wrap leg : List Word} {w l : Source} {t : Trace} {base : Word}
    (ok : checkRenew wrap leg D w l vk c x t base = some (outer, inner, spend)) :
    outer.D = wrap ∧ outer.src = w ∧ inner.D = leg ∧ inner.src = l ∧
    BankedSpendReceiver.register D c = some spend ∧
    checkCall t base outer (terms inner vk D) x = true ∧
    ∃ S, Selected outer S (Closing.outOf (heapOf t.arena) base) ∧
      Follow outer S (Delivered inner vk D x c spend) := by
  unfold checkRenew at ok
  obtain ⟨o, ho, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨i, hi, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s, hs, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, pass, out⟩ := Option.bind_eq_some_iff.mp ok
  have guardOk : (reads (heapOf t.arena) base wrap && checkCall t base o (terms i vk D) x) = true := by
    unfold guard at pass
    split at pass
    · assumption
    · cases pass
  obtain ⟨rfl, e⟩ := Prod.mk.inj (Option.some.inj out)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨hD, hw, _⟩ := register_sound ho
  obtain ⟨hL, hl, _⟩ := register_sound hi
  obtain ⟨read, call⟩ := Bool.and_eq_true_iff.mp guardOk
  have exactD := of_decide_eq_true (Bool.and_eq_true_iff.mp read).2
  refine ⟨hD, hw, hL, hl, hs, call, ?_⟩
  exact (trace_renew call hs).resolve_left (fun h => h.1 (exactD.trans hD.symm))

/-! ## Both supplied state traces -/

def selectedWords (out : Nat → Word) : Nat → Word := fun i => out (nameWords + i)

def childOut (mem : Heap) := RvCfgWrap.stated mem (mem 0#64).1

/-- When the wrapper heap is available, compare the descriptor itself,
the child name and the inner instance, in addition to the carried digest. -/
def readsChild (mem : Heap) (inner : Registered book 9) (a : Dg) : Bool :=
  reads mem (mem 0#64).1 inner.D &&
  decide (dgS (childOut mem) 0 = inner.name ∧ dgS (childOut mem) (nameWords + instAt) = a)

/-- `registered_child` forwards everything except the return address and
fuel. Use its verifier call directly to keep both local words as well.
The byte comparison rules out the descriptor collision. -/
private theorem selected_child {a : Dg}
    (parent : Realized boundWrapBook 9 (childStatement outer.child S) wm wr)
    (read : readsChild wm inner a = true) :
    ∃ U, IsProof inner.child U ∧ Selected inner U (childOut wm) ∧
      Forwarded .bound (childStatement inner.child U) a (dgAt wr.carry 0)
        (recAt wm (wm wr.ret).1) (spineWord wm (wm wr.ret).2) := by
  simp only [readsChild, reads, Bool.and_eq_true, decide_eq_true_eq] at read
  obtain ⟨⟨_, sameD⟩, name, arg⟩ := read
  obtain ⟨checked, _, _, _, ent, a0, a1, fuel, status, pre, post, outs⟩ :=
    RvCfgWrap.bookFor_sound .bound machine_compression wr parent.run parent.region parent.ok
  rcases checked.proofFor .bound (D := inner.D) name inner.child inner.desc with
    collision | ⟨U, proof, values⟩
  · exact False.elim (collision.1 sameD)
  have word : Selected inner U (childOut wm) := of_values inner values
  refine ⟨U, proof, word, (word 0 (by decide)).trans ent, (word 1 (by decide)).trans a0,
    (word 2 (by decide)).trans a1, (word 3 (by decide)).trans fuel, (word 10 (by decide)).trans status,
    (selected_four word instAt (by decide)).trans arg, (selected_four word preAt (by decide)).trans pre,
    (selected_four word settledAt (by decide)).trans post, fun j hj => ?_⟩
  rw [word _ (by unfold outsAt; omega), ← Nat.add_assoc]
  exact (outs j hj).symm

/-- Register the observed data, check the two supplied state traces at
the caller's selectors, and produce both runs and the actual D12 receipt.
The inner hiding receiver retains its own failure alternatives. -/
theorem paired_renew {wrap leg : List Word} {w l : Source} {t parent child : Trace} {base : Word}
    (ok : checkRenew wrap leg D w l vk c x t base = some (outer, inner, spend))
    (wrapRows : checkSelected boundWrapBook 9
      (selectedWords (Closing.outOf (heapOf t.arena) base)) parent = true)
    (read : readsChild (heapOf parent.arena) inner (args vk D) = true)
    (legRows : checkSelected book 9 (selectedWords (childOut (heapOf parent.arena))) child = true) :
    (∃ S, IsProof outer.child S ∧ Selected outer S (Closing.outOf (heapOf t.arena) base) ∧
      replay outer S parent = true ∧ Realized boundWrapBook 9 (childStatement outer.child S)
        (heapOf parent.arena) (BoundStateTrace.record parent)) ∧
    (∃ U, IsProof inner.child U ∧ Selected inner U (childOut (heapOf parent.arena)) ∧
      replay inner U child = true ∧ Realized book 9 (childStatement inner.child U)
        (heapOf child.arena) (BoundStateTrace.record child)) ∧
    Receipt x vk D c spend (heapOf child.arena) (BoundStateTrace.record child) := by
  obtain ⟨_, _, _, _, checked, call, S, sel, proof, _⟩ := checkRenew_sound ok
  have replayed := replay_of_selected (d := outer) proof sel wrapRows
  have run := realize outer_compatible proof replayed
  obtain ⟨U, hU, words, fw⟩ := selected_child run read
  have matched := replay_of_selected (d := inner) hU words legRows
  obtain ⟨_, gain, loc, op⟩ := checkCall_sound call
  have place := outer_at_claim (x := x) run sel gain loc op
  have real := realize inner_compatible hU matched
  have atEntry := inner_at_claim place fw real
  exact ⟨⟨S, proof, sel, replayed, run⟩, ⟨U, hU, words, matched, real⟩,
    receipt_of_run real atEntry checked⟩

/-- Two closing checks on the same enabled call and supplied wrapper
trace must agree on the whole claim and its carried terms. -/
theorem unique_renew {wrap leg : List Word} {w l : Source} {t parent : Trace} {base : Word}
    {y : Claim} {a : Dg}
    (ok : checkRenew wrap leg D w l vk c x t base = some (outer, inner, spend))
    (wrapRows : checkSelected boundWrapBook 9
      (selectedWords (Closing.outOf (heapOf t.arena) base)) parent = true)
    (other : checkCall t base outer a y = true) :
    x = y ∧ terms inner vk D = a := by
  obtain ⟨_, _, _, _, _, call, S, sel, proof, _⟩ := checkRenew_sound ok
  have run := realize outer_compatible proof (replay_of_selected (d := outer) proof sel wrapRows)
  have first := checkCall_sound call
  have second := checkCall_sound other
  exact cannot_relabel
    (outer_at_claim (x := x) run sel first.2.1 first.2.2.1 first.2.2.2)
    (outer_at_claim (x := y) run sel second.2.1 second.2.2.1 second.2.2.2)

/-! ## Opening the registered account key -/

open Closing (boundKey boundHead provenBlocks)

/-- The registration used by `WrappedRegistration::vk`. The marker
is part of the list even when Renew has no signed rights leg. -/
def accountKey (outer : Registered boundWrapBook 9) (inner : Registered book 9) (vk : Dg) (D : List Word) :=
  boundKey compression (chain compression [outer.name, rightsMark]) (terms inner vk D) 0#64

def Claim.blocks (x : Claim) (account : Dg) :=
  legOf x.tx x.key x.post 0#64 0#64 0#64 x.pre account x.inst x.nonce x.slot

def inputs (x : Claim) (outer : Registered boundWrapBook 9) (inner : Registered book 9)
    (vk : Dg) (D : List Word) : Queries :=
  let names := [outer.name, rightsMark]
  chainInputs compression Dg.zero names ++
  (chainInputs compression (boundHead 0#64) (provenBlocks (chain compression names) (terms inner vk D)) ++
    chainInputs compression Dg.zero (x.blocks (accountKey outer inner vk D)))

private theorem widen {Q Q' : Asked} (f : ∀ a b, Q a b → Q' a b) {seed : Dg} {l : List Dg}
    (h : ChainIn compression Q seed l) : ChainIn compression Q' seed l := by
  induction l generalizing seed with
  | nil => trivial
  | cons a l ih => exact ⟨f _ _ h.1, ih h.2⟩

/-- Open the digest of an actual bound-lane claim. A collision is
restricted to the closing trace and the blocks of the requested claim
and registration. The second name in the account key is a rights marker.
Selection of that name is retained as a separate checked call. -/
theorem shown_renew {t : Trace} {tx key : Dg} {a nonce slot : Word} {o : Nat → Word}
    (shown : Closing.ShownLeg compression (requests t.spongeRel)
      (BookSem Closing.closingBook (heapOf t.arena) t.spongeRel) (heapOf t.arena) 23#64 x.inst
      (chain compression (x.blocks (accountKey outer inner vk D))) tx key a nonce slot o)
    (loc : Closing.Where o tx key x.inst nonce slot)
    (op : o (nameWords + outsAt) = 0#64)
    (hash : hashes t = true)
    (checked : BankedSpendReceiver.register D c = some spend) :
    Book.Broken compression (fun a b => requests t.spongeRel a b ∨ (a,b) ∈ inputs x outer inner vk D) ∨
    ∃ base, o = Closing.outOf (heapOf t.arena) base ∧
      (Closing.Checked (BookSem Closing.closingBook (heapOf t.arena) (realSponge 12 0x1f))
         (heapOf t.arena) base rightsMark ∨
       ClosedRenew outer inner vk D x c spend (heapOf t.arena) base) := by
  let Q : Asked := fun a b => requests t.spongeRel a b ∨ (a,b) ∈ inputs x outer inner vk D
  by_cases bad : Book.Broken compression Q
  · exact .inl bad
  have cov : Covers Q (inputs x outer inner vk D) := fun _ _ h => .inr h
  have extend : ∀ a b, requests t.spongeRel a b → Q a b := fun _ _ h => .inl h
  obtain ⟨post, d0, d1, pre, names, term, base, name, eq, leg, head, ns, member, call, out, gain⟩ := shown
  have same := chain_eq bad (widen extend leg) cov.split.2.split.2.chain eq.symm
  simp only [Claim.blocks, legOf, callOf, List.cons_append, List.nil_append, List.cons.injEq,
    Dg.mk.injEq, eq_self, and_true, true_and] at same
  obtain ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl, keyEq, rfl, rfl⟩ := same
  obtain ⟨rfl, rfl, _⟩ := Closing.boundKey_inj bad (widen extend ns) cov.split.1.chain
    (widen extend head) cov.split.2.split.1.chain keyEq
  have real := call.mono (fun r => SemVmLinks.bookSem_mono _ _ (hashes_ok hash) r)
  refine .inr ⟨base, out, ?_⟩
  subst o
  rcases List.mem_cons.mp member with e | e
  · subst name
    exact .inr (checked_renew real gain loc op checked)
  · exact .inl (List.mem_singleton.mp e ▸ real)

#tooth right_pay_cannot_be_renew : ∀ (x : Claim) (vk : Dg) (D : List Word)
    (c : TransparentHiding.Circuit) (spend : Child) (mem : Heap) (r : SRec),
    (mem 7#64).1 = 3#64 → ¬ Receipt x vk D c spend mem r := by
  intro _ _ _ _ _ _ _ pay h
  exact absurd (pay.symm.trans h.2.2.2.2.1) (by decide)

#assert_std_axioms typed extra cannot_relabel outer_compatible inner_compatible inner_at_claim receipt_of_run renew_receipt wrapped_renew
  outer_at_claim checked_renew closing_compatible checkCall_sound trace_renew checkRenew_sound
  of_values selected_four selected_child paired_renew unique_renew shown_renew right_pay_cannot_be_renew

end PanZk.Zkvm.SolanaSquared.MaspLeg.Wrapped
