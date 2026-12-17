import PanZk.WitnessedCall.CallHolds
import PanZk.WitnessedCall.RunBook

/-! # `PanZk.WitnessedCall.RunSound` — a verified run proof seals its transcript

`run_sealed`: from what a verifier checks of a run of witnessed calls (each call's signed
statement, records and template, `Call.CallCheck.Ok`; the chain of the statements' contexts,
`Transcript.Chained`; the carries, `CarryOk`) and an accepted proof of the run book whose
settled root is the fold the verifier recomputes from the run's identifier and the calls' roots
(`runRoot`), the transcript is sealed (`Transcript.Sealed realPrimitives`), or the book's
one-block sponge breaks (`Call.SpongeBreak`), or TurboSHAKE256 collides (`Call.VcCollision`).

The proof composes three facts. `runBook_sound`: every status-0 run of `run_root` satisfies
`rootC Hr bodyC Tables` (the call book's regions carried into the run book with `rsc_transfer`,
the two run regions from `step_satisfies` and `root_satisfies`, the anchors giving the tables).
`foldRoots_pins`: the settled root fixes the calls' roots in order. `holds_of_facts`: each call
whose root is the one its verifier data recomputes has a witness of `Holds`. The book's anchor
gate is a theorem (`runBook_anchors`), so nothing about the book itself is assumed.

`run_carried`: under the same hypotheses, every carry of the transcript carries the answer: the
later call's hole holds the text of the earlier call's committed answer as its response records
give it (`CarriedText`), or one of the same two hashes breaks. A committed hole and a committed
reveal are committed under 32-byte salts (`HoleAgrees`), so two openings of one commitment with
different texts are a `TurboSHAKE256` collision (`sealed_carried`).

`run_sealed_chain`: the same, with the chain. Any other chained transcript that ends at the same
signed statement is the same run, with the same statements and authorization digests in order, or
the chains hold a Keccak-256 collision (`head_pins`): the last statement fixes the run that was
sealed. -/

namespace PanZk.WitnessedCall.Run

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text (leWords4 table_of_row0 digestAt)
open PanZk.WitnessedCall.RecordBook (Hash8 spongeOf callBook ridBody callTextIds callStreamIds)
open PanZk.WitnessedCall.Call (realSponge Hr real_spongeOf rsc_transfer callContracts callBook_regions bodyC
  Tables CallFacts CallCheck SpongeBreak VcCollision holds_of_facts Hr_length leWords4_length)

set_option autoImplicit false

/-! ## 1. The run book's contracts and regions -/

/-- **The contract table of the run book**: the call book's, `run_step`'s over `call_body`'s
contract, and `run_root`'s with the tables its anchors certify. -/
def runContracts : BookContracts runBook := fun r =>
  if r = 44 then stepC Hr bodyC else if r = 45 then rootC Hr bodyC Tables else callContracts r

theorem callBook_ids : callBook.srcs.map SemSrc.regionId = List.range 44 := by
  have h := runBook_ids.1
  simp only [runBook, runBookOver, List.map_append] at h
  rw [show List.range 46 = List.range 44 ++ [44, 45] by decide] at h
  exact (List.append_inj h (by rw [List.length_map, callBook_length, List.length_range])).1

theorem callBook_regionId_lt (src : SemSrc) (h : src ∈ callBook.srcs) : src.regionId < 44 := by
  have hm : src.regionId ∈ callBook.srcs.map SemSrc.regionId := List.mem_map_of_mem h
  rw [callBook_ids] at hm
  exact List.mem_range.mp hm

theorem runContracts_call (r : Nat) (hr : r < 44) : runContracts r = callContracts r := by
  simp [runContracts, show r ≠ 44 by omega, show r ≠ 45 by omega]

/-- The run book's table asks no more of a region than the call book's. -/
theorem runContracts_call_le (r : Nat) (mem : Heap) (a0 a1 : BitVec 64) (cs : List (BitVec 64)) (ret : BitVec 64)
    (h : runContracts r mem a0 a1 cs ret) : callContracts r mem a0 a1 cs ret := by
  by_cases h44 : r = 44
  · subst h44; exact trivial
  by_cases h45 : r = 45
  · subst h45; exact trivial
  simpa [runContracts, h44, h45] using h

/-- The anchors `run_root` pins certify the two automata's tables. -/
theorem anchors_tables (mem : Heap) (h : AnchorsHold runContracts mem runAnchors) : Tables mem := by
  obtain ⟨r1, h1⟩ := h _ List.mem_cons_self
  obtain ⟨r2, h2⟩ := h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [runContracts_call _ (by decide)] at h1 h2
  exact ⟨table_of_row0 mem strScanStep 0#64 0#64 r1 h1,
    table_of_row0 mem Resp.respStep 0#64 Resp.table2Base r2 h2⟩

attribute [local irreducible] RegionSatisfiesContract in
/-- **Every region of the run book satisfies its contract** in `runContracts`, under the relation
`trace_sound_real` exports: the call book's regions by `callBook_regions` carried over, `run_step`
and `run_root` by `step_satisfies` and `root_satisfies` (proved under `spongeOf Hr`, which
`realSponge` implies). -/
theorem runBook_regions : ∀ src ∈ runBook.srcs, RegionSatisfiesContract runBook realSponge runContracts src := by
  intro src hsrc
  simp only [runBook, runBookOver, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsrc
  rcases hsrc with h | rfl | rfl
  · exact rsc_transfer callBook runBook realSponge realSponge callContracts runContracts src (fun _ h => h)
      runContracts_call_le
      (fun mem a0 a1 cs ret h' => by rw [runContracts_call _ (callBook_regionId_lt src h)]; exact h')
      (callBook_regions src h)
  · rw [callBook_length]
    refine rsc_transfer runBook runBook (spongeOf Hr) realSponge runContracts runContracts _ real_spongeOf
      (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) ?_
    exact step_satisfies runBook Hr runContracts 44 ridBody (by decide) (by decide)
      (by rw [runContracts_call ridBody (by decide)]; rfl)
  · rw [callBook_length]
    refine rsc_transfer runBook runBook (spongeOf Hr) realSponge runContracts runContracts _ real_spongeOf
      (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ h => h) ?_
    exact root_satisfies runBook Hr runContracts bodyC Tables 45 44 runAnchors (by decide)
      (fun p hp => by
        simp only [runAnchors, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> decide)
      anchors_tables rfl rfl

theorem runBook_srcs :
    runBook.srcs = callBook.srcs ++ [stepSrc 44 ridBody, rootSrc 45 44 runAnchors] := by
  unfold runBook runBookOver
  rw [callBook_length]

/-- **The run book passes the anchor gate at `run_root`**, decided over its regions' facts
(`SemBookFacts.checkBookAnchors_eq_facts`): the call book's from `Call.callFacts_eq`, so the kernel
evaluates only `run_step`'s and `run_root`'s, and compiles no region. -/
theorem runBook_anchors : checkBookAnchors runBook 45 = true := by
  rw [PanZk.Zkvm.SemBookFacts.checkBookAnchors_eq_facts, runBook_srcs, PanZk.Zkvm.SemBookFacts.facts_append,
    Call.callFacts_eq]
  decide +kernel

/-- **Soundness of the run book.** On any heap, every run of the entry `run_root` that ends with
status `0`, over the relation `trace_sound_real` exports, satisfies `rootC Hr bodyC Tables`: the
two automata's tables are in the arena, and the run's `n` calls (its `arg1`) each ran `call_body`
on the advice listed at its position with `CallFacts` of the record it returned, and the returned
record holds the fold of their roots from the starting words.

Who discharges the hypotheses: `hsem`, `SemVmLinkChecks.trace_sound_real` for an accepted proof of
`runBook`; `hentry`, `hok`, the statement's entry region and outcome
(`witnessed_call::run::check_run_statement`). The anchor gate is `runBook_anchors`. -/
theorem runBook_sound (mem : Heap) (rec : SRec)
    (hsem : BookSem runBook mem realSponge rec) (hentry : rec.region = BitVec.ofNat 64 45)
    (hok : rec.status = 0#64) :
    rootC Hr bodyC Tables mem rec.arg0 rec.arg1 rec.carry rec.ret :=
  prove_sembook_sound runBook 45 runBook_anchors realSponge runContracts runBook_regions mem rec hsem hentry hok

/-! ## 2. The settled root the verifier recomputes -/

/-- The roots the verifier recomputes, one a call, each from that call's data
(`Call.CallCheck.root`, `witnessed_call::call_settled_root`). -/
def callRoots : List CallRecord → List CallCheck → List (List (BitVec 64))
  | c :: cs, d :: ds => d.root c.inst :: callRoots cs ds
  | _, _ => []

/-- **The settled root of a run**, as the verifier recomputes it (`run::run_settled_root`): the
fold of the calls' roots from the four little-endian words of the run's identifier. -/
def runRoot (t : Transcript) (ds : List CallCheck) : List (BitVec 64) :=
  foldRoots Hr (leWords4 t.id) (callRoots t.calls ds)

theorem callRoots_length : ∀ (cs : List CallRecord) (ds : List CallCheck), ds.length = cs.length →
    (callRoots cs ds).length = cs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: cs, _ :: ds, h => by simp [callRoots, callRoots_length cs ds (by simpa using h)]

theorem callRoots_four : ∀ (cs : List CallRecord) (ds : List CallCheck), ∀ r ∈ callRoots cs ds, r.length = 4
  | [], _, r, h => by simp [callRoots] at h
  | _ :: _, [], r, h => by simp [callRoots] at h
  | c :: cs, d :: ds, r, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Hr_length _
    · exact callRoots_four cs ds r h

theorem callRoots_get : ∀ (cs : List CallRecord) (ds : List CallCheck) (j : Nat) (c : CallRecord) (d : CallCheck),
    cs[j]? = some c → ds[j]? = some d → (callRoots cs ds)[j]? = some (d.root c.inst)
  | [], _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | c0 :: cs, d0 :: ds, 0, c, d, hc, hd => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hd
    subst hc hd
    rfl
  | _ :: cs, _ :: ds, j + 1, c, d, hc, hd => by
    simp only [List.getElem?_cons_succ] at hc hd
    exact callRoots_get cs ds j c d hc hd

theorem foldRoots_length (a : List (BitVec 64)) (rs : List (List (BitVec 64))) (ha : a.length = 4) :
    (foldRoots Hr a rs).length = 4 :=
  Call.fold_length (fun d r => d ++ r) rs a ha

/-- An input a fold of four-word roots from four words hashes has eight words. -/
theorem foldHashed_length {a : List (BitVec 64)} {rs : List (List (BitVec 64))} {x : List (BitVec 64)}
    (ha : a.length = 4) (hr : ∀ r ∈ rs, r.length = 4) (h : FoldHashed Hr a rs x) : x.length = 8 := by
  obtain ⟨pre, r, post, hrs, rfl⟩ := h
  rw [List.length_append, foldRoots_length a pre ha, hr r (by rw [hrs]; simp)]

/-- The `j`-th root `CallsAt` lists is the record a status-0 call returned. -/
theorem callsAt_get (Call : RegionContract) (mem : Heap) : ∀ (p : BitVec 64) (roots : List (List (BitVec 64))),
    CallsAt Call mem p roots → ∀ (j : Nat) (r : List (BitVec 64)), roots[j]? = some r →
      ∃ a ret, Call mem a 0#64 [] ret ∧ recWords mem ret = r
  | _, [], _, _, _, h => by simp at h
  | _, _ :: _, ⟨⟨ret, hc, he⟩, _⟩, 0, r, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨_, ret, hc, he⟩
  | p, _ :: rest, ⟨_, hrest⟩, j + 1, r, h => by
    simp only [List.getElem?_cons_succ] at h
    exact callsAt_get Call mem (p + 1#64) rest hrest j r h

/-! ## 3. The witnesses -/

/-- Witnesses of every call, collected into one list. -/
theorem witnesses_of (P : Primitives) : ∀ (cs : List CallRecord),
    (∀ (j : Nat) (c : CallRecord), cs[j]? = some c → ∃ w, Holds P c.inst w) →
    ∃ ws : List CallWitness, ws.length = cs.length ∧
      ∀ (j : Nat) (c : CallRecord) (w : CallWitness), cs[j]? = some c → ws[j]? = some w → Holds P c.inst w
  | [], _ => ⟨[], rfl, fun _ _ _ h => by simp at h⟩
  | c :: cs, h => by
    obtain ⟨w, hw⟩ := h 0 c rfl
    obtain ⟨ws, hl, hws⟩ := witnesses_of P cs (fun j c' hc => h (j + 1) c' (by simpa using hc))
    refine ⟨w :: ws, by simp [hl], fun j c' w' hc hw' => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc hw'
      subst hc hw'
      exact hw
    | succ j =>
      simp only [List.getElem?_cons_succ] at hc hw'
      exact hws j c' w' hc hw'

/-! ## 4. The theorem -/

/-- **A verified proof of the run book seals the transcript.** For every transcript `t` and every
list `ds` of verifier data, one a call, each passing the verifier's checks of its call
(`CallCheck.Ok`), with the calls chained (`Transcript.Chained`) and every carry written in the
records (`CarryOk`): every accepted proof of `runBook` whose statement names `run_root` (45),
outcome `Ok`, `arg1` the number of calls and the settled root `runRoot t ds` gives a sealed
transcript (`Transcript.Sealed realPrimitives t`: witnesses under which every call satisfies
`Holds realPrimitives`), or the book's one-block sponge breaks, or TurboSHAKE256 collides.

Who discharges the hypotheses:
* the verifier's Rust, on public data: `hd` (per call: the signed statement parsed with pqtlsn's
  functions and its signatures checked by `verify_signed_statement`, the server identity, the
  record commitments, the template's layout, the reveals), `hchain` (`run::check_chain`),
  `hcarry` (each carry's two commitments in the public templates and reveals), and `hentry`,
  `hok`, `hn`, `hroot` (`run::check_run_statement`, which recomputes `runRoot` as
  `run::run_settled_root` over `call_settled_root` of each call); `hlen`, one data item a call;
* the proof system: `hsem` over `realSponge`, `SemVmLinkChecks.trace_sound_real` for an accepted
  proof of `runBook` (`prove_sembook_sound`'s premise; the book's anchor gate is the theorem
  `runBook_anchors`). -/
theorem run_sealed (t : Transcript) (ds : List CallCheck) (hlen : ds.length = t.calls.length)
    (hd : ∀ (j : Nat) (c : CallRecord) (d : CallCheck), t.calls[j]? = some c → ds[j]? = some d → d.Ok c.inst)
    (hchain : t.Chained) (hcarry : ∀ k ∈ t.carries, CarryOk t.calls k)
    (mem : Heap) (rec : SRec) (hsem : BookSem runBook mem realSponge rec)
    (hentry : rec.region = BitVec.ofNat 64 45) (hok : rec.status = 0#64)
    (hn : rec.arg1 = BitVec.ofNat 64 t.calls.length) (hroot : digestAt mem rec.ret = runRoot t ds) :
    t.Sealed realPrimitives ∨ SpongeBreak ∨ VcCollision := by
  by_cases hno : SpongeBreak
  · exact Or.inr (Or.inl hno)
  by_cases hvc : VcCollision
  · exact Or.inr (Or.inr hvc)
  refine Or.inl ?_
  obtain ⟨htab, roots, hrl, hcalls, hfold⟩ := runBook_sound mem rec hsem hentry hok
  have hn' : rec.arg1.toNat = t.calls.length := by
    rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hchain.2.2.1]
  have hfold' : foldRoots Hr (startWords mem rec.arg0) roots = foldRoots Hr (leWords4 t.id) (callRoots t.calls ds) :=
    hfold.symm.trans hroot
  -- the settled root fixes the calls' roots
  have hroots : roots = callRoots t.calls ds := by
    rcases foldRoots_pins Hr _ _ roots _ (callsAt_length _ _ _ _ hcalls) (callRoots_four _ _)
        (by rw [hrl, hn', callRoots_length _ _ hlen]) hfold' with ⟨_, h⟩ | ⟨x, y, hx, hy, hne, hxy⟩
    · exact h
    · exact absurd (Or.inl ⟨x, y, foldHashed_length rfl (callsAt_length _ _ _ _ hcalls) hx,
        foldHashed_length (leWords4_length _) (callRoots_four _ _) hy, hne, hxy⟩) hno
  -- each call has a witness
  obtain ⟨ws, hwl, hws⟩ := witnesses_of realPrimitives t.calls (fun j c hc => by
    have hj := (List.getElem?_eq_some_iff.mp hc).1
    have hdj : ds[j]? = some (ds[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hr := callRoots_get _ _ j c _ hc hdj
    rw [← hroots] at hr
    obtain ⟨a, ret, hb, hw⟩ := callsAt_get _ mem _ roots hcalls j _ hr
    have hb' : Tables mem → CallFacts mem a ret := hb
    rcases holds_of_facts c.inst _ (hd j c _ hc hdj) mem a ret ⟨htab, hb' htab⟩ hw with h | h | h
    · exact h
    · exact absurd h hno
    · exact absurd h hvc)
  exact ⟨ws, hchain, hwl, hws, hcarry⟩

/-! ## 5. Carried answers -/

/-- Under the real primitives, two different committed messages with one value commitment are a
`TurboSHAKE256` collision. -/
theorem vcCollision_of (s₁ v₁ s₂ v₂ : Bytes) (hne : toU8 (s₁ ++ v₁) ≠ toU8 (s₂ ++ v₂))
    (h : realPrimitives.valueCommit s₁ v₁ = realPrimitives.valueCommit s₂ v₂) : VcCollision := by
  have h' : ofU8 (Dsig.Emit.turboShake256List (toU8 (s₁ ++ v₁)) 0x2A 32) =
      ofU8 (Dsig.Emit.turboShake256List (toU8 (s₂ ++ v₂)) 0x2A 32) := h
  exact ⟨_, _, hne, ofU8_inj h'⟩

/-- What a carry of a run establishes: the destination call's hole holds the text of the source
call's committed answer, read from the source's response records. -/
def CarriedText (t : Transcript) (ws : List CallWitness) (k : Carry) : Prop :=
  ∃ (s d : CallRecord) (w v : CallWitness) (arr each : List PathSeg) (c : Bytes) (plain : Bytes)
    (resp : HttpResponse) (doc : JVal) (xs : JList),
    t.calls[k.src]? = some s ∧ t.calls[k.dst]? = some d ∧ ws[k.src]? = some w ∧ ws[k.dst]? = some v ∧
    s.inst.reveals[k.reveal]? = some (.committedText arr each c) ∧
    appStream realPrimitives true w.sats 0 w.responseRecords = some plain ∧ readResponse plain = some resp ∧
    responseView s.inst.form resp.body = some doc ∧ doc.at? arr = some (.arr xs) ∧
    v.holeValues k.hole = xs.textAt each

/-- **Every carry of a transcript sealed under the real primitives carries the answer**: the
destination's hole value is the text of the source's answer, or TurboSHAKE256 collides. -/
theorem sealed_carried (t : Transcript) (ws : List CallWitness) (h : t.SealedBy realPrimitives ws)
    (k : Carry) (hk : k ∈ t.carries) : CarriedText t ws k ∨ VcCollision := by
  obtain ⟨_, hlen, hholds, hcar⟩ := h
  obtain ⟨_, s, d, arr, each, c, hs, hd, hr, hh, hv⟩ := hcar k hk
  have hsl := (List.getElem?_eq_some_iff.mp hs).1
  have hdl := (List.getElem?_eq_some_iff.mp hd).1
  have hw : ws[k.src]? = some (ws[k.src]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hv' : ws[k.dst]? = some (ws[k.dst]'(by omega)) := List.getElem?_eq_getElem (by omega)
  obtain ⟨plain, resp, doc, xs, hp, hresp, hview, hxs, hor⟩ := carried_text realPrimitives s.inst d.inst _ _
    (hholds _ s _ hs hw) (hholds _ d _ hd hv') k.reveal k.hole arr each c hr hh hv
  rcases hor with he | ⟨hne, hcm⟩
  · exact Or.inl ⟨s, d, _, _, arr, each, c, plain, resp, doc, xs, hs, hd, hw, hv', hr, hp, hresp, hview, hxs, he⟩
  · exact Or.inr (vcCollision_of _ _ _ _ hne hcm)

/-- **A verified proof of the run book carries every answer it says it carries.** Under the
hypotheses of `run_sealed`: witnesses seal the transcript and, for every carry, the later call's
hole holds the text of the earlier call's committed answer as its response records give it
(`CarriedText`); or the book's one-block sponge breaks, or TurboSHAKE256 collides. Who discharges
each hypothesis: as for `run_sealed`. -/
theorem run_carried (t : Transcript) (ds : List CallCheck) (hlen : ds.length = t.calls.length)
    (hd : ∀ (j : Nat) (c : CallRecord) (d : CallCheck), t.calls[j]? = some c → ds[j]? = some d → d.Ok c.inst)
    (hchain : t.Chained) (hcarry : ∀ k ∈ t.carries, CarryOk t.calls k)
    (mem : Heap) (rec : SRec) (hsem : BookSem runBook mem realSponge rec)
    (hentry : rec.region = BitVec.ofNat 64 45) (hok : rec.status = 0#64)
    (hn : rec.arg1 = BitVec.ofNat 64 t.calls.length) (hroot : digestAt mem rec.ret = runRoot t ds) :
    (∃ ws, t.SealedBy realPrimitives ws ∧ ∀ k ∈ t.carries, CarriedText t ws k) ∨ SpongeBreak ∨ VcCollision := by
  by_cases hvc : VcCollision
  · exact Or.inr (Or.inr hvc)
  rcases run_sealed t ds hlen hd hchain hcarry mem rec hsem hentry hok hn hroot with ⟨ws, hws⟩ | h | h
  · refine Or.inl ⟨ws, hws, fun k hk => ?_⟩
    rcases sealed_carried t ws hws k hk with h | h
    · exact h
    · exact absurd h hvc
  · exact Or.inr (Or.inl h)
  · exact absurd h hvc

/-! ## 6. What a sealed transcript establishes -/

/-- **A verified run proof, with its transcript's last statement, establishes the run.** Under the
hypotheses of `run_sealed` for the transcript `t`: for every other chained transcript `t'` (the
verifier's `run::check_chain` on its statements) whose last call has the statement `t`'s last call
has, `t` is sealed (`Transcript.Sealed realPrimitives`), `t'` is the same run (the same identifier)
with the same signed statements and authorization digests in the same order (`head_pins`), and so
every call of `t'` is a witnessed call of that sealed run; or the run book's one-block sponge
breaks, or TurboSHAKE256 collides, or the two chains hash two different byte strings to one
Keccak-256 (`Collision`). Who discharges each hypothesis: as for `run_sealed`, and `h'` by the
verifier's chain check on `t'`. -/
theorem run_sealed_chain (t : Transcript) (ds : List CallCheck) (hlen : ds.length = t.calls.length)
    (hd : ∀ (j : Nat) (c : CallRecord) (d : CallCheck), t.calls[j]? = some c → ds[j]? = some d → d.Ok c.inst)
    (hchain : t.Chained) (hcarry : ∀ k ∈ t.carries, CarryOk t.calls k)
    (mem : Heap) (rec : SRec) (hsem : BookSem runBook mem realSponge rec)
    (hentry : rec.region = BitVec.ofNat 64 45) (hok : rec.status = 0#64)
    (hn : rec.arg1 = BitVec.ofNat 64 t.calls.length) (hroot : digestAt mem rec.ret = runRoot t ds)
    (t' : Transcript) (h' : t'.Chained) (c c' : CallRecord) (hl : t.calls.getLast? = some c)
    (hl' : t'.calls.getLast? = some c') (hst : c.inst.statement = c'.inst.statement) :
    (t.Sealed realPrimitives ∧ t.id = t'.id ∧ t.calls.map CallRecord.key = t'.calls.map CallRecord.key) ∨
      SpongeBreak ∨ VcCollision ∨ Collision t.id t.calls t'.id t'.calls := by
  rcases head_pins t t' hchain h' c c' hl hl' hst with ⟨hid, hkeys⟩ | hcol
  · rcases run_sealed t ds hlen hd hchain hcarry mem rec hsem hentry hok hn hroot with hs | h | h
    · exact Or.inl ⟨hs, hid, hkeys⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr hcol))

end PanZk.WitnessedCall.Run

#assert_std_axioms PanZk.WitnessedCall.Run.run_sealed_chain
#assert_std_axioms PanZk.WitnessedCall.Run.runBook_anchors PanZk.WitnessedCall.Run.runBook_regions
  PanZk.WitnessedCall.Run.runBook_sound
  PanZk.WitnessedCall.Run.run_sealed PanZk.WitnessedCall.Run.sealed_carried PanZk.WitnessedCall.Run.run_carried
