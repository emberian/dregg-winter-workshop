import PanZk.ToolCall.Statement
import PanZk.WitnessedCall.Run

/-! # `PanZk.ToolCall.Journal` — an agent's tool calls, sealed as one run

An agent's journal holds one `CallRecord` per call, refused calls included. Its witnessed records,
in order, are the entries of a sealed run (`PanZk.WitnessedCall.Run`): each one's statement signs a
context that opens to the run, its position among the witnessed calls, the previous witnessed
call's name and the record's authorization digest (`Opened`). So the run that the transcript's
fold certifies is exactly the journal's witnessed calls, and each carries its authorization.

* `opened_chained`: a journal whose witnessed records open their contexts at their places gives a
  chained run (`Run.ChainedFrom`) of exactly its witnessed calls.
* `sealed_witnessed`: in a sealed run of the journal, every witnessed record's instance holds of a
  witness (`Witnessed`): the request is its capability's, filled; the response is the server's.
* `sealed_once`: two records of the journal at different places never carry one statement, or the
  run's chain hashes two different byte strings to one Keccak-256 (`Run.Collision`). A witnessed
  call appears once in the journal.
* `SealedToolRun` adds what the receiver checks of each record (its admission and authority,
  `Established`; a refusal's clause is the admission's); `sealedToolRun_established` and
  `sealedToolRun_refusal` say what follows. It says nothing of a meter carried from call to call:
  that is `PanZk.ToolCall.Episode` (`sealedEpisode_spent`). -/

namespace PanZk.ToolCall

open PanZk.WitnessedCall PanZk.Bushel

set_option autoImplicit false

/-- The run entries of a journal: its witnessed records as `Run.CallRecord`s, in order. -/
def runCalls (j : List CallRecord) : List Run.CallRecord := j.filterMap CallRecord.witnessedCall

/-- The witnessed records of `j` open their contexts at their places of run `id`, the first at
position `i` after the call named `prev`: run `id`, position the number of witnessed records
before it, previous name that of the witnessed record before it, and the statement's context the
run's context for that place (`CallRecord.Linked`). -/
def Opened (id : Bytes) : Nat → Bytes → List CallRecord → Prop
  | _, _, [] => True
  | i, prev, r :: rs =>
    match r.outcome with
    | .witnessed inst run index prev' =>
      run = id ∧ index = i ∧ prev' = prev ∧ r.Linked ∧ Opened id (i + 1) (Run.callDigest inst.statement) rs
    | .refused _ => Opened id i prev rs

/-- **The journal's witnessed calls are a chained run.** -/
theorem opened_chained (id : Bytes) :
    ∀ (j : List CallRecord) (i : Nat) (prev : Bytes), Opened id i prev j → Run.ChainedFrom id i prev (runCalls j)
  | [], _, _, _ => trivial
  | r :: rs, i, prev, h => by
    unfold Opened at h
    unfold runCalls
    rw [List.filterMap_cons]
    cases ho : r.outcome with
    | witnessed inst run index prev' =>
      rw [ho] at h
      obtain ⟨hrun, hidx, hprev, hl, hrest⟩ := h
      subst hidx hprev
      have hw : r.witnessedCall = some ⟨inst, r.auth.digest⟩ := by simp [CallRecord.witnessedCall, ho]
      rw [hw]
      refine ⟨?_, opened_chained id rs _ _ hrest⟩
      unfold CallRecord.Linked at hl
      rw [ho] at hl
      rw [← hrun]
      exact hl
    | refused c =>
      rw [ho] at h
      have hw : r.witnessedCall = none := by simp [CallRecord.witnessedCall, ho]
      rw [hw]
      exact opened_chained id rs i prev h

/-- A witnessed record at place `p` of a journal is the run's entry at the number of witnessed
records before it. -/
theorem runCalls_get : ∀ (j : List CallRecord) (p : Nat) (r : CallRecord) (c : Run.CallRecord),
    j[p]? = some r → r.witnessedCall = some c → (runCalls (j.take p)).length < (runCalls j).length ∧
      (runCalls j)[(runCalls (j.take p)).length]? = some c
  | [], _, _, _, h, _ => by simp at h
  | r0 :: rs, 0, r, c, h, hw => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [runCalls, List.filterMap_cons, hw]
  | r0 :: rs, p + 1, r, c, h, hw => by
    simp only [List.getElem?_cons_succ] at h
    have ih := runCalls_get rs p r c h hw
    unfold runCalls at ih ⊢
    rw [List.take_succ_cons, List.filterMap_cons, List.filterMap_cons]
    cases hr0 : r0.witnessedCall with
    | none => exact ih
    | some c0 => simpa using ih

/-- Later witnessed records sit at later run positions. -/
theorem runCalls_take_lt (j : List CallRecord) (p q : Nat) (r : CallRecord) (c : Run.CallRecord)
    (hpq : p < q) (h : j[p]? = some r) (hw : r.witnessedCall = some c) :
    (runCalls (j.take p)).length < (runCalls (j.take q)).length := by
  have hsplit : j.take q = j.take p ++ (j.drop p).take (q - p) := by
    rw [← List.take_add, Nat.add_sub_cancel' (Nat.le_of_lt hpq)]
  have hdrop : (j.drop p)[0]? = some r := by simpa using h
  obtain ⟨d, hd⟩ : ∃ d, q - p = d + 1 := ⟨q - p - 1, by omega⟩
  rw [hsplit, hd]
  cases hj : j.drop p with
  | nil => rw [hj] at hdrop; simp at hdrop
  | cons x xs =>
    rw [hj] at hdrop
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hdrop
    subst hdrop
    simp [runCalls, List.filterMap_append, List.take_succ_cons, List.filterMap_cons, hw]

/-- What the transcript of a journal is: the journal's run entries under run id `id`. -/
def journalTranscript (id : Bytes) (j : List CallRecord) (carries : List Run.Carry) : Run.Transcript :=
  ⟨id, runCalls j, carries⟩

/-- **A witnessed call appears once in the journal.** Two records at different places of a journal
whose witnessed records open their contexts at their places, under a run id of 32 bytes, never
carry one statement; or the run's chain hashes two different byte strings to one Keccak-256. -/
theorem sealed_once (id : Bytes) (j : List CallRecord) (carries : List Run.Carry)
    (hid : id.length = 32 ∧ ByteRange id) (hlen : (runCalls j).length < 2 ^ 64)
    (ho : Opened id 0 Run.zero32 j) (p q : Nat) (r s : CallRecord) (c d : Run.CallRecord)
    (hp : j[p]? = some r) (hq : j[q]? = some s) (hr : r.witnessedCall = some c) (hs : s.witnessedCall = some d)
    (hst : c.inst.statement = d.inst.statement) :
    p = q ∨ Run.Collision id (runCalls j) id (runCalls j) := by
  let t := journalTranscript id j carries
  have hch : t.Chained := ⟨hid.1, hid.2, hlen, opened_chained id j 0 Run.zero32 ho⟩
  have gp := runCalls_get j p r c hp hr
  have gq := runCalls_get j q s d hq hs
  rcases Run.chain_pins t t hch hch _ _ c d gp.2 gq.2 hst with ⟨heq, _, _⟩ | hcol
  · left
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := runCalls_take_lt j p q r c hlt hp hr; omega
    · have := runCalls_take_lt j q p s d hlt hq hs; omega
  · exact Or.inr hcol

/-- **In a sealed run of the journal, every witnessed record's instance holds of a witness.** -/
theorem sealed_witnessed (P : Primitives) (id : Bytes) (j : List CallRecord) (carries : List Run.Carry)
    (hs : (journalTranscript id j carries).Sealed P) (p : Nat) (r : CallRecord) (c : Run.CallRecord)
    (hp : j[p]? = some r) (hr : r.witnessedCall = some c) : Witnessed P c.inst := by
  obtain ⟨ws, _, hwl, hholds, _⟩ := hs
  have g := runCalls_get j p r c hp hr
  have hk : (runCalls (j.take p)).length < ws.length := by
    rw [hwl]; exact g.1
  obtain ⟨w, hw⟩ : ∃ w, ws[(runCalls (j.take p)).length]? = some w :=
    ⟨_, List.getElem?_eq_getElem hk⟩
  exact ⟨w, hholds _ c w g.2 hw⟩

/-- **A sealed run of an agent's tool calls**, as a receiver holds it: the journal, the
capabilities its records name, and the transcript the fold certifies. Every witnessed record was
admitted under a grant delegated from its root, and its instance is its capability's; every
refusal names the clause the admission gives (or a capability the receiver does not know). -/
structure SealedToolRun (P : Primitives) (caps : List Capability) (id : Bytes) (j : List CallRecord)
    (carries : List Run.Carry) : Prop where
  opened : Opened id 0 Run.zero32 j
  sealed : (journalTranscript id j carries).Sealed P
  witnessed : ∀ r ∈ j, ∀ inst run index prev, r.outcome = .witnessed inst run index prev →
    ∃ cap ∈ caps, r.auth.capability = cap.digest ∧
      (∃ hops, chainValid (AuthGrant.self r.auth.root) hops ∧ chainLast (AuthGrant.self r.auth.root) hops = r.auth.grant) ∧
      callClause cap r.auth = none ∧ ∃ reveals, inst = cap.callInstance r.auth.args inst.statement reveals
  refused : ∀ r ∈ j, ∀ c, r.outcome = .refused c →
    c = .capability ∨ ∃ cap ∈ caps, r.auth.capability = cap.digest ∧ callClause cap r.auth = some c

/-- **Every witnessed call of a sealed tool run is established**: delegated, admitted, the
capability's, and witnessed. -/
theorem sealedToolRun_established {P : Primitives} {caps : List Capability} {id : Bytes}
    {j : List CallRecord} {carries : List Run.Carry} (h : SealedToolRun P caps id j carries)
    (p : Nat) (r : CallRecord) (inst : CallInstance) (run : Bytes) (index : Nat) (prev : Bytes)
    (hp : j[p]? = some r) (ho : r.outcome = .witnessed inst run index prev) :
    ∃ cap ∈ caps, Established P cap r.auth inst := by
  have hmem : r ∈ j := List.mem_of_getElem? hp
  obtain ⟨cap, hcap, _, hdel, hadm, reveals, hinst⟩ := h.witnessed r hmem inst run index prev ho
  have hw : r.witnessedCall = some ⟨inst, r.auth.digest⟩ := by simp [CallRecord.witnessedCall, ho]
  exact ⟨cap, hcap, hdel, hadm, ⟨inst.statement, reveals, hinst⟩, sealed_witnessed P id j carries h.sealed p r _ hp hw⟩

/-- **A refusal in a sealed tool run names a clause that holds of the call** (`callClause_some_fails`),
or names a capability the receiver does not hold. -/
theorem sealedToolRun_refusal {P : Primitives} {caps : List Capability} {id : Bytes}
    {j : List CallRecord} {carries : List Run.Carry} (h : SealedToolRun P caps id j carries)
    (r : CallRecord) (hr : r ∈ j) (c : Clause) (ho : r.outcome = .refused c) :
    c = .capability ∨ ∃ cap ∈ caps, c.Fails cap r.auth := by
  rcases h.refused r hr c ho with hc | ⟨cap, hcap, _, hcl⟩
  · exact Or.inl hc
  · exact Or.inr ⟨cap, hcap, callClause_some_fails cap r.auth c hcl⟩

end PanZk.ToolCall

#assert_std_axioms
  PanZk.ToolCall.opened_chained
  PanZk.ToolCall.runCalls_get
  PanZk.ToolCall.runCalls_take_lt
  PanZk.ToolCall.sealed_once
  PanZk.ToolCall.sealed_witnessed
  PanZk.ToolCall.sealedToolRun_established
  PanZk.ToolCall.sealedToolRun_refusal
