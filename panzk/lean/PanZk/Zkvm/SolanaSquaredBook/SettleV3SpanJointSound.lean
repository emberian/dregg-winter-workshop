-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointEntry
import PanZk.Zkvm.SolanaSquaredBook.OnSolanaRecords

/-!
# What the candidate entry proves

The induction for region 9 retains the child's derivation in this book.
All old helper obligations are discharged by the old proofs. The records
use the original climb, and both sponges use region 23. Neither a new
child proof nor a second approval rule is postulated at the wrapper.
-/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Closing (meets_of_bwp records_meet regionC_id)
open PanZk.Zkvm.TransparentMachine (has_of IsMachine describes nameOf readBy Child IsProof)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sp : SpongeRel} {mem : Heap} {fixed pre vault : Dg}
    {ret : Word} {bk : SemBook}

private theorem added_ids :
    (Keep.sources ++ [src, padSrc]).map (·.regionId) = [19, 20, 21, 22, 23, 24, 25] := by
  simp only [Keep.sources, treeSrcAt, nestSrcAt, loneSrcAt, Keep.runSrc, Keep.absorbSrc,
    MlDsaBook.spongeSrcAt, src, padSrc, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, regionC_id]
  rfl

theorem ids (fixed : Dg) : (book fixed).srcs.map (·.regionId) = List.range 26 := by
  change ((custodySpanBook fixed).srcs ++ Keep.sources ++ [src, padSrc]).map _ = _
  rw [List.append_assoc, List.map_append, custodySpanBook_ids, added_ids]
  rfl

theorem machine (fixed : Dg) : IsMachine (book fixed) := by
  have key := has_of (book fixed) 26 (by decide) (ids fixed)
  exact ⟨key 0 _ rfl, key 1 _ rfl, key 2 _ rfl, key 3 _ rfl, key 4 _ rfl,
    key 5 _ rfl, key 6 _ rfl, key 7 _ rfl, key 8 _ rfl⟩

private theorem carry_width {α : SemTy} (id : Nat) (name : String) (cost width : Nat) (prog : SemM (W α)) :
    (SemM.regionC id name cost width prog).ncarry = width := by
  obtain ⟨eq, _, _, _⟩ := semRegionC_no_slots id name cost width prog
  rw [eq]

theorem widths : (Keep.sources ++ [src, padSrc]).map (·.ncarry) = [12, 12, 9, 11, 28, 8, 2] := by
  simp only [Keep.sources, treeSrcAt, nestSrcAt, loneSrcAt, Keep.runSrc, Keep.absorbSrc,
    MlDsaBook.spongeSrcAt, src, padSrc, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil, carry_width]

#tooth different_width : abi.nargs = custodySpanAbi.nargs ∧ abi.nouts = 24 ∧
    abi.nouts ≠ custodySpanAbi.nouts := by decide

def contracts (fixed : Dg) (H : Comp) (Q : Asked) (P : Permutation) (sp : SpongeRel) :
    BookContracts (book fixed) := fun k =>
  if k < 19 then
    if k = 9 then spanC H Q P (book fixed) sp fixed else spanContracts fixed H Q k
  else if k = 19 then stepContracts H Q rTree
  else if k = 20 then stepContracts H Q rNest
  else if k = 21 then stepContracts H Q rLone
  else if k = 22 then Keep.runC H Q
  else if k = 23 then MlDsaBook.spongeC
  else if k = 24 then entryC H Q P (book fixed) sp fixed
  else padC

private theorem old_call (c : SRec) (h : ContractCallOk (contracts fixed H Q P sp) mem c) :
    ContractCallOk (spanContracts fixed H Q) mem c := by
  intro status
  by_cases low : c.region.toNat < 19
  · by_cases main : c.region.toNat = 9
    · rw [main]; exact True.intro
    · have old := h status
      rw [contracts, ite_eq_left low, ite_eq_right main] at old
      exact old
  · have ne (k : Nat) (lt : k < 19) : c.region.toNat ≠ k := by omega
    simp only [spanContracts, ite_eq_right (ne rSpanChain (by decide)), ite_eq_right (ne rSpanRecord (by decide)),
      ite_eq_right (ne rSpanOut (by decide)), ite_eq_right (ne rSpanNode (by decide)), ite_eq_right (ne rSpanLeaf (by decide)),
      ite_eq_right (ne rSpanMember (by decide)), ite_eq_right (ne rSpanClimb (by decide)), ite_eq_right (ne rSpanSig (by decide)),
      ite_eq_right (ne rSpanReturned (by decide))]

attribute [local irreducible] entry in
private theorem entry_region (hs : IsComp H Q sp) :
    RegionSatisfiesContract (book fixed) sp (contracts fixed H Q P sp) src := by
  refine regionSatisfiesContract_of_bwp (book fixed) sp (contracts fixed H Q P sp)
    24 "ssq_span_joint" 1 8 entry ?_
  intro mem a0 a1 cs _ V es _ _ hvc
  have p : DW.v V (dwAt 2) = dgAt cs 0 :=
    Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have v : DW.v V (dwAt 6) = dgAt cs 4 :=
    Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  refine (entry_bwp (K := contracts fixed H Q P sp) (bk := book fixed)
    (fixed := fixed) (P := P) hs rfl rfl rfl rfl).weaken ?_
  intro _ _ _ _ h
  rw [p, v] at h
  exact h

/-- At 9 the original entry BWP applies to calls with both their
derivation and their helper contract. Only the former is needed in
the conclusion of the original span theorem. -/
private theorem original (hs : IsComp H Q sp) (hp : IsPerm P sp)
    (a0 a1 fuel : Word) (cs : List Word) (rs : List Reply)
    (len : cs.length = (spanSettleSrc fixed).ncarry)
    (status : (evalSrc (spanSettleSrc fixed) a0 a1 fuel cs rs).status = 0#64)
    (log : ∀ qr ∈ (evalSrc (spanSettleSrc fixed) a0 a1 fuel cs rs).log,
      EnvLogOk mem sp (fun c => BookSem (book fixed) mem sp c ∧
        ContractCallOk (contracts fixed H Q P sp) mem c) qr) :
    spanC H Q P (book fixed) sp fixed mem a0 a1 cs (evalSrc (spanSettleSrc fixed) a0 a1 fuel cs rs).ret := by
  refine meets_of_bwp (P := spanC H Q P (book fixed) sp fixed mem) rSpanSettle "ssq_span_settle"
    1 8 (spanSettleProg fixed) ?_ a0 a1 fuel cs rs len status log
  intro _ _ carry _ V es _ _ hvc
  have p : DW.v V (dwAt 2) = dgAt carry 0 :=
    Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have v : DW.v V (dwAt 6) = dgAt carry 4 :=
    Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  refine (spanSettleProg_bwp (fixed := fixed) hs hp (fun c h => old_call c h.2)).weaken ?_
  intro _ _ _ _ ⟨run⟩
  have result := run.mono (C' := BookSem (book fixed) mem sp) (fun _ h => h.1)
  rw [p, v] at result
  exact ⟨result⟩

attribute [local irreducible] entry spanSettleProg in
theorem book_run (hs : IsComp H Q sp) (hp : IsPerm P sp) (hk : MlDsaBook.IsPerm sp)
    {r : SRec} (der : BookSem (book fixed) mem sp r) (at24 : r.region = 24#64)
    (ok : r.status = 0#64) :
    Nonempty (Run H Q P (book fixed) sp mem fixed (dgAt r.carry 0) (dgAt r.carry 4) r.ret) := by
  let K := contracts fixed H Q P sp
  have bound : ∀ s ∈ (book fixed).srcs, s.regionId < 2^64 := by
    intro s hm
    have h := List.mem_map_of_mem (f := (·.regionId)) hm
    rw [ids, List.mem_range] at h
    exact Nat.lt_trans h (by decide)
  have atIds : PlaceContracts H Q Keep.placeIds K := ⟨rfl, rfl, rfl, rfl⟩
  have kept := Keep.regions (book := book fixed) (K := K) hs hk atIds rfl rfl
  have key := has_of (custodySpanBook fixed) 19 (by decide) (custodySpanBook_ids fixed)
  suffices ContractCallOk K mem r by
    have h := this ok
    rw [at24] at h
    exact h
  refine records_meet (book fixed) bound K mem ?_ r der
  intro s hm a0 a1 fuel cs rs len status log
  have baseLog : ∀ qr ∈ (evalSrc s a0 a1 fuel cs rs).log, EnvLogOk mem sp (ContractCallOk K mem) qr :=
    fun qr found => ⟨(log qr found).1, fun c hc => ((log qr found).2 c hc).2⟩
  change s ∈ (custodySpanBook fixed).srcs ++ Keep.sources ++ [src, padSrc] at hm
  rcases List.mem_append.mp hm with earlier | last
  · rcases List.mem_append.mp earlier with orig | extra
    · have low := List.mem_map_of_mem (f := (·.regionId)) orig
      rw [custodySpanBook_ids, List.mem_range] at low
      by_cases is9 : s.regionId = 9
      · have eq : s = spanSettleSrc fixed := key rSpanSettle _ rfl s orig (by rw [is9]; rfl)
        rw [is9]
        subst s
        exact original hs hp a0 a1 fuel cs rs len status log
      · change contracts fixed H Q P sp s.regionId _ _ _ _ _
        rw [contracts, ite_eq_left low, ite_eq_right is9]
        exact custodySpanBook_helper_regions fixed hs hk s orig mem a0 a1 fuel cs rs len status
          (fun qr found => ⟨(baseLog qr found).1, fun c hc => old_call c ((baseLog qr found).2 c hc)⟩)
    · exact kept s extra mem a0 a1 fuel cs rs len status baseLog
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at last
    rcases last with rfl | rfl
    · exact entry_region hs mem a0 a1 fuel cs rs len status baseLog
    · exact pad_region (K := K) (bk := book fixed) rfl mem a0 a1 fuel cs rs len status baseLog

/-- The original descriptor check still applies to a child called under
region 9 in this extended machine. -/
theorem Run.child_proof {dom : UInt8}
    (run : Run H Q P (book fixed) (realSponge 12 dom) mem fixed pre vault ret)
    (D : List Word) (c : Child) (desc : describes D c = true)
    (name : recAt mem (run.span.first + (run.span.key + run.span.key)) =
      Fold.dgS (fun j => (nameOf 12 D).getD j 0#64) 0) :
    (readBy mem run.span.base.toNat ≠ D ∧ nameOf 12 (readBy mem run.span.base.toNat) = nameOf 12 D) ∨
      ∃ S : Streams, IsProof c S ∧ ∀ j w, c.stated[j]? = some w →
        SpanChildChecked.stream mem run.span.base (Fold.nameWords + j) = S 0 w :=
  Fold.called_proof (machine fixed) run.span.child.even run.span.child.low run.span.child.call
    (run.span.child.name.trans name) c desc

/-- Supply the child premise of `custodySpan_settles` on the original
span run. The closing proofs, application semantics and registry
obligations are exactly the ones required by `custodySpanBook_settles`. -/
theorem Run.child_runs {E : Type} [Nonempty E] {ev : Dg → Backend E} {Says : Dg → (Nat → Word) → Prop}
    (run : Run H Q P (book fixed) sp mem fixed pre vault ret) (hs : IsComp H Q sp) (nb : ¬ Broken H Q)
    (signed : ∀ name, (spanKeysList mem)[Fold.ordersKey]? = some name → ∀ S, Says name S → Closing.OrdersSay H Q S)
    (righted : ∀ name, (spanKeysList mem)[Fold.rightsKey]? = some name → ∀ S, Says name S → Closing.RightsSay H Q S)
    (joined : Closing.Joined H Q ev Says (spanKeysList mem))
    (proof : Closing.Proofs H Q Says sp (spanKeysList mem)
      (Fold.dgS (SpanChildChecked.stream mem (spanKidBase mem)) (Fold.nameWords + Fold.instAt))
      pre (recAt mem (mem ret).1) (spanChildOuts mem (spanKidBase mem) (spanKidKey mem))) :
    chain H (spanKeysList mem) = fixed ∧
      Closing.Runs H Q ev Says run.span.inst pre run.span.s.post (spanChildOuts mem run.span.base run.span.key) := by
  have keys : Fold.blocksAt mem run.span.first run.span.cnt.toNat = spanKeysList mem := by
    rw [run.span.first_eq, run.span.cnt_eq]
    rfl
  have named := run.span.named
  rw [keys] at named
  rw [← run.span.base_eq, ← run.span.key_eq, run.root, run.span.retPost] at proof
  unfold SpanChildChecked.stream at proof
  rw [run.span.child.inst] at proof
  exact ⟨named.1, Closing.tree_runs hs nb named.2 signed righted joined proof⟩

/-- The exact state ABI projection: arguments, pre-root, post-root,
then the output spine, all in order. -/
def publicWords (mem : Heap) (pre vault : Dg) (ret : Word) : List Word :=
  vault.words ++ pre.words ++ (recAt mem (mem ret).1).words ++
    (List.range abi.nouts).map (spineWord mem (mem ret).2)

theorem Run.public_eq (run : Run H Q P bk sp mem fixed pre vault ret) :
    publicWords mem pre vault ret = frame run.span.s run.x := by
  unfold publicWords frame
  rw [run.root, run.span.retPost, run.span.words, show abi.nouts = 24 from rfl, run.outs, List.append_assoc
    (vault.words ++ pre.words ++ run.span.s.post.words)]

private theorem digest_layout (bytes : List UInt8) :
    (Keep.dgOfBytes bytes).words =
      (List.range 4).map (fun i => w64 (Keep.bytesNat ((bytes.drop (8 * i)).take 8))) := rfl

private theorem digest_words (d : Dg) : dgAt d.words 0 = d := rfl

/-- Word 32 uses digest bytes 0..7 in little-endian order. The last
three words use offsets 8, 16 and 24, respectively. -/
theorem Run.layout (run : Run H Q P bk sp mem fixed pre vault ret) :
    let ws := publicWords mem pre vault ret
    let bytes := PqTlsn.Spec.Keccak.keccak256Sponge (jointBytes run.span.s run.x)
    ws.take 32 = run.span.s.words ∧
    ws.drop 32 = (List.range 4).map (fun i => w64 (Keep.bytesNat ((bytes.drop (8 * i)).take 8))) := by
  obtain ⟨s, j⟩ := split_frame (checkFrame_iff.mpr run.public_eq)
  exact ⟨s, j.trans (digest_layout _)⟩

#tooth digest_order :
    (Keep.dgOfBytes ((List.range 32).map UInt8.ofNat)).words =
      [0x0706050403020100#64, 0x0f0e0d0c0b0a0908#64,
       0x1716151413121110#64, 0x1f1e1d1c1b1a1918#64] := by decide

theorem Run.cursor (run : Run H Q P bk sp mem fixed pre vault ret) (nb : ¬ Broken H Q) :
    run.x.consumed = run.span.i0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨old, top, root⟩, _⟩ := run.records
  obtain ⟨_, _, _, _, _, _, _, old', top', root'⟩ := run.span.opens
  have same := chain_eq nb top top' (root.symm.trans (run.span.spre.trans root'.symm))
  have inner := chain_eq nb old old' (List.cons.inj same).1
  exact congrArg Dg.b (List.cons.inj (List.cons.inj (List.cons.inj inner).2).2).1

/-- The receiver can decode the very slice the caller hashed. -/
def payloadBytes (mem : Heap) : List UInt8 :=
  let pn := mem (mem 9#64).1
  MlDsaBook.arrBytes mem pn.1 (128 + 193 * pn.2.toNat)

theorem Run.payload (run : Run H Q P bk sp mem fixed pre vault ret) :
    ∃ y, Keep.decodeKept (payloadBytes mem) = some y ∧ y.entries.length = (mem (mem 9#64).1).2.toNat ∧
      Records H Q run.span.s run.x y.entries y.done y.registry y.counts y.sums := by
  obtain ⟨_, even, _, _, _, _, _, _, _, first, last, updates, hash, size, padding, digest⟩ := run.records
  obtain ⟨y, read, length⟩ := decoded even updates
  rw [← pairAt_bytes] at digest
  exact ⟨y, read, length, records_of_runs even first last updates hash size padding digest read⟩

theorem Run.records_proved (run : Run H Q P bk sp mem fixed pre vault ret) :
    ∃ es d r c m, Records H Q run.span.s run.x es d r c m := by
  obtain ⟨y, _, _, records⟩ := run.payload
  exact ⟨y.entries, y.done, y.registry, y.counts, y.sums, records⟩

/-- The complete slice is canonical. In particular every flag is
exactly 0 or 1, so the receiver cannot normalize a different spelling. -/
theorem Run.encoded (run : Run H Q P bk sp mem fixed pre vault ret) {z : Keep.Payload}
    (read : Keep.decodeKept (payloadBytes mem) = some z) :
    payloadBytes mem = Keep.keptBytes z.done z.registry z.counts z.sums z.entries := by
  obtain ⟨_, even, _, _, _, _, _, _, _, _, _, updates, _⟩ := run.records
  obtain ⟨es, _, _, puts, bytes⟩ := updates.run.stream even (BitVec.isLt _)
  unfold payloadBytes at read ⊢
  dsimp only at read ⊢
  rw [bytes, Keep.decode_keptBytes _ _ _ _ _ puts.six] at read
  rw [← Option.some.inj read]
  exact bytes

/-- Compare the receiver's own opening and staged bytes with J from
the output spine. As for `settled_has`, the two ledger states have to
be established separately. A copy supplies no authority to advance. -/
theorem Run.copied (run : Run H Q P bk sp mem fixed pre vault ret) {u : Settled} {y : Opening}
    {before after : L2State} {t t' : Table}
    (old : Kept H Q before) (start : rootOf H before = run.span.s.pre)
    (next : Kept H Q after) (finish : rootOf H after = run.span.s.post)
    (has : t.Has H Q before) (cells : Keep.Cells t.records) {staged : List UInt8} {hints : List Nat}
    (copy : receiveRecords (dgAt ((publicWords mem pre vault ret).drop 32) 0) u y t staged hints = some t') :
    Broken H Q ∨ Keep.Clash (jointBytes u y) (jointBytes run.span.s run.x) ∨
      Keep.Clash staged (payloadBytes mem) ∨
      (u = run.span.s ∧ y = run.x ∧ Keep.Cells t'.records ∧ t'.Has H Q after ∧
        ∃ z, Keep.decodeKept (payloadBytes mem) = some z ∧
          t'.records.length = t.records.length + Keep.additions z.entries) := by
  obtain ⟨z, read, _, proved⟩ := run.payload
  have suffix := (split_frame (checkFrame_iff.mpr run.public_eq)).2
  rw [suffix, digest_words] at copy
  rcases settled_has proved old start next finish has cells copy with
      broken | outer | inner | ⟨statement, fields, valid, length, result⟩
  · exact .inl broken
  · exact .inr (.inl outer)
  · rw [← run.encoded read] at inner
    exact .inr (.inr (.inl inner))
  · exact .inr (.inr (.inr ⟨statement, fields, valid, result, z, read, length⟩))

theorem Run.compared (run : Run H Q P bk sp mem fixed pre vault ret) {t : Settled} {y : Opening}
    (accept : checkFrame t y (publicWords mem pre vault ret) = true) :
    run.span.s.words = t.words ∧ (run.span.s = t ∧ run.x = y ∨
      Keep.Clash (jointBytes run.span.s run.x) (jointBytes t y)) := by
  rw [run.public_eq] at accept
  exact Caller.compared accept

/-- The successful caller supplies both the opening and the checked
child. The physical parts, rows and committee comparison are separate
receiver obligations. -/
theorem Run.received (run : Run H Q P bk sp mem fixed pre vault ret)
    {ps : List Part} {read : Nat → Option Row}
    (range : rangeOK run.span.s run.x run.span.inst ps read = true)
    (committee : run.span.s.committee ≠ Dg.zero → run.span.s.committee = run.x.committee) :
    checkRange run.span.s run.x (publicWords mem pre vault ret) run.span.inst ps read = true :=
  checkRange_iff.mpr ⟨run.public_eq, range, run.sane.2.1, run.sane.2.2, committee⟩

/-- Comparing an independently reconstructed range retains both branches
of the original approval rule. No branch certifies the installed prior. -/
theorem Run.accepted (run : Run H Q P bk sp mem fixed pre vault ret)
    {s : Settled} {x : Opening} {ps : List Part} {read : Nat → Option Row}
    (ok : checkRange s x (publicWords mem pre vault ret) run.span.inst ps read = true) :
    (run.span.s = s ∧ run.x = x ∧ x.installed = run.span.inst ∧
      (s.committee ≠ Dg.zero → Approved H Q run.span.inst s) ∧
      (s.committee = Dg.zero → s.rotation = Dg.zero ∧ run.span.rs.length < 2^32 ∧
        run.span.acts = w64 (owes run.span.es run.span.i0 run.span.ds) ∧
        run.span.acts.toNat = owes run.span.es run.span.i0 run.span.ds ∧
        run.span.acts.toNat = run.span.rs.length + spanCalls run.span.es run.span.i0 run.span.ds)) ∨
      Keep.Clash (jointBytes run.span.s run.x) (jointBytes s x) := by
  rcases (run.compared (checkFrame_iff.mpr (checkRange_iff.mp ok).1)).2 with ⟨rfl, rfl⟩ | clash
  · exact .inl ⟨rfl, rfl, run.installed, run.span.approved, run.span.forced⟩
  · exact .inr clash

/-- What follows from comparing a receiver's own child and range to
the checked words, outside the explicit binding failure cases. -/
structure Matched (run : Run H Q P bk sp mem fixed pre vault ret)
    (s : Settled) (x : Opening) (child : Dg) : Prop where
  statement : run.span.s = s
  opening : run.x = x
  installed : x.installed = child
  verified : child = run.span.inst
  cursor : x.consumed = run.span.i0
  approved : s.committee ≠ Dg.zero → Approved H Q child s
  forced : s.committee = Dg.zero → s.rotation = Dg.zero ∧ run.span.rs.length < 2^32 ∧
    run.span.acts = w64 (owes run.span.es run.span.i0 run.span.ds) ∧
    run.span.acts.toNat = owes run.span.es run.span.i0 run.span.ds ∧
    run.span.acts.toNat = run.span.rs.length + spanCalls run.span.es run.span.i0 run.span.ds

def CheckedRange (run : Run H Q P bk sp mem fixed pre vault ret) (ws : List Word) : Prop :=
  ∀ s x child ps read, checkRange s x ws child ps read = true →
    Broken H Q ∨ Keep.Clash (jointBytes run.span.s run.x) (jointBytes s x) ∨ Matched run s x child

theorem Run.checked_range (run : Run H Q P bk sp mem fixed pre vault ret) {ws : List Word}
    (words : ws = frame run.span.s run.x) : CheckedRange run ws := by
  intro s x child ps read ok
  by_cases broken : Broken H Q
  · exact .inl broken
  have h := checkRange_iff.mp ok
  have installed := (exact_cut h.2.1).2.1
  have eq := run.public_eq.trans (words.symm.trans h.1)
  rcases (run.compared (checkFrame_iff.mpr eq)).2 with ⟨rfl, rfl⟩ | clash
  · have childEq := installed.symm.trans run.installed
    rw [childEq]
    exact .inr (.inr ⟨rfl, rfl, run.installed, rfl, run.cursor broken, run.span.approved, run.span.forced⟩)
  · exact .inr (.inl clash)

#tooth changed_trail : ∀ (run : Run H Q P bk sp mem fixed pre vault ret) (s : Settled) (x : Opening),
    run.x.trailIn ≠ x.trailIn →
    checkFrame s x (publicWords mem pre vault ret) = false ∨
      Keep.Clash (jointBytes run.span.s run.x) (jointBytes s x) := by
  intro run s x ne
  cases ok : checkFrame s x (publicWords mem pre vault ret) with
  | false => exact .inl rfl
  | true =>
    rcases (run.compared ok).2 with ⟨_, e⟩ | clash
    · exact (ne (congrArg Opening.trailIn e)).elim
    · exact .inr clash

#assert_std_axioms Run.payload Run.encoded Run.copied
#assert_std_axioms Run.child_proof Run.child_runs
#assert_std_axioms Run.layout Run.received Run.accepted Run.checked_range
#assert_std_axioms ids widths machine book_run Run.public_eq Run.cursor Run.records_proved Run.compared

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller
