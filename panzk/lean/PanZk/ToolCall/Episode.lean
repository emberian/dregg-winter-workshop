import PanZk.ToolCall.Journal
import PanZk.ToolCall.Shapes

/-! # `PanZk.ToolCall.Episode` — an operatorless agent's tool calls in one episode, sealed

An operatorless agent (`panzk-zkvm`'s `commons_mind` and `dreggference-node`'s `open_agent`; on a
ledger, `PanZk.Zkvm.SovereignAgent`, whose `carriers_choose_nothing` is about these episodes) has no key and no operator. One episode of it is one keeper step: the host seals the
agent's mail, a beacon fixes the seed, and the thought is a function of the prompt and the seed
(proved, or signed by a bonded worker). Nobody chooses it. This file says which tool calls that
thought makes and what a sealed run of them establishes.

## Who presents, where a call sits, what names the run

* **No key presents.** The agent's tool grant is its own: root and holder are the agent, the
  scope, operations and slice are its plan's, and it expires with the epoch (`ToolPlan.grant`),
  as the agent's spending grant does (`CommonsMindSpec::epoch_grant`). The embedder that answers
  for it is the host that accepted the episode's keeper step; the keeper carries the calls to
  the broker and chooses none of them.
* **The calls are the thought's.** The agent's plan (`ToolPlan`; its spec pins the plan's digest,
  `CommonsMindSpec::tool_plan`) lists
  intents: a capability and, for each slot, where its value comes from (a literal of the plan, a
  sealed mail message, the thought itself). Each thought token that indexes an intent is one call
  of that intent, in the order of the thought (`ToolPlan.calls`); every slot value is shown, since
  everything an open-weights episode reads is public.
* **The run is the episode.** Its identifier is the Keccak-256 of the episode's canonical prompt
  digest (which covers the agent, the episode number, the constitution, the cortex and the sealed
  mail) and its beacon seed (`Episode.run`), both fixed before the first call.

The admission of each call is `callClause` with the meter chained through the episode
(`Episode.planned`): a refused call spends nothing and the next call sees the same meter.

## What a sealed episode establishes (`SealedEpisode`)

* `sealedEpisode_auths`, `sealedEpisode_outcome`: the journal is exactly the thought's calls, each
  with the authorization the plan gives it, and a call is witnessed exactly when it is admitted;
  a refusal names the admission's clause. So two sealed journals of one episode have the same
  authorizations and the same refusals (`sealedEpisode_determined`): whoever carries the calls can
  neither add, drop, reorder nor reword one.
* `sealedEpisode_spent`: the meter the episode leaves stays within the grant's slice.
* `sealedEpisode_established`: every witnessed call was admitted under the agent's grant, is its
  capability's request with the planned values, and the response is the server's
  (`Established`).
* `sealedEpisode_once`: a witnessed call appears once in the episode, or Keccak-256 collides.
* `sealedEpisode_one_episode`: a witnessed call of one sealed episode is a call of no other
  episode, or Keccak-256 collides.

What the receiver checks natively, and what it trusts, are `PanZk.ToolCall.Statement`'s; in
addition it checks the keeper step (the thought's evidence under the host's anchor) and recomputes
`Episode.planned` from the pinned plan. -/

namespace PanZk.ToolCall

open PanZk.WitnessedCall PanZk.Bushel

set_option autoImplicit false

/-! ## The plan -/

/-- Where a slot's value comes from in an episode. -/
inductive Source where
  /-- A literal the plan fixes. -/
  | lit (v : Bytes)
  /-- The text of the episode's sealed mail message `k` (empty when there is none). -/
  | mail (k : Nat)
  /-- The text of the episode's thought. -/
  | thought
  deriving DecidableEq, Repr

/-- One intent of an agent's plan: a capability and the source of each of its slots. -/
structure Intent where
  capability : Capability
  slots : List (Bytes × Source)

/-- An operatorless agent's tools: its intents, and the terms of its tool grant in each epoch. -/
structure ToolPlan where
  intents : List Intent
  scope : GrantScope
  ops : BitVec 64
  /-- Units of the slice one epoch's tool calls may spend. -/
  cap : BitVec 64

/-- Tokens as text: their decimal forms, separated by single spaces. -/
def tokenText (ts : List Nat) : Bytes := ascii (" ".intercalate (ts.map toString))

/-- The value of a source in an episode with thought `thought` and mail `mail`. -/
def Source.value (thought : List Nat) (mail : List (List Nat)) : Source → Bytes
  | .lit v => v
  | .mail k => tokenText (mail[k]?.getD [])
  | .thought => tokenText thought

/-- The slot fills of an intent in an episode: every value shown. -/
def Intent.args (i : Intent) (thought : List Nat) (mail : List (List Nat)) : List (Bytes × HoleView) :=
  i.slots.map fun s => (s.1, .shown (s.2.value thought mail))

/-- The intents a thought calls, in order: each token that indexes an intent. -/
def ToolPlan.calls (plan : ToolPlan) (thought : List Nat) : List Intent :=
  thought.filterMap fun t => plan.intents[t]?

/-- The agent's tool grant in `epoch`: its own, on the plan's scope, operations and slice,
expiring with the epoch. -/
def ToolPlan.grant (plan : ToolPlan) (agent : PrincipalId) (epoch : BitVec 64) : AuthGrant :=
  ⟨agent, agent, plan.scope, plan.ops, 0#64, plan.cap, epoch, []⟩

def Source.bytes : Source → Bytes
  | .lit v => [0] ++ framed v
  | .mail k => [1] ++ le8 k
  | .thought => [2]

def Intent.bytes (i : Intent) : Bytes :=
  framed i.capability.bytes ++ le8 i.slots.length ++ i.slots.flatMap fun s => framed s.1 ++ s.2.bytes

/-- The plan as bytes: what `dregg_toolcall::episode` loads. -/
def ToolPlan.bytes (plan : ToolPlan) : Bytes :=
  le8 plan.intents.length ++ plan.intents.flatMap Intent.bytes ++ scopeBytes plan.scope ++
    le8 plan.ops.toNat ++ le8 plan.cap.toNat

/-- The plan's 32-byte digest: what the agent's spec pins (`CommonsMindSpec::tool_plan`). -/
def ToolPlan.digest (plan : ToolPlan) : Bytes := keccak "toolcall/plan/v1" plan.bytes

/-! ## The episode -/

/-- One episode of an operatorless agent, as its accepted keeper step fixes it. -/
structure Episode where
  agent : PrincipalId
  /-- The canonical prompt digest (50 bytes). -/
  canonical : Bytes
  /-- The beacon seed (50 bytes). -/
  seed : Bytes
  thought : List Nat
  mail : List (List Nat)
  epoch : BitVec 64
  /-- The tool grant's meter before the episode. -/
  start : UInt64
  era : BitVec 64

/-- The run of the episode's witnessed calls: Keccak-256 of its canonical prompt and seed. -/
def Episode.run (e : Episode) : Bytes := keccak "toolcall/episode/v1" (e.canonical ++ e.seed)

/-- The authorization of a call of intent `i` at meter `m`. -/
def Episode.auth (plan : ToolPlan) (e : Episode) (i : Intent) (m : UInt64) : CallAuth :=
  ⟨e.agent, e.agent, plan.grant e.agent e.epoch, [], i.capability.digest, i.args e.thought e.mail, m, e.era⟩

/-- The calls of intents `is` from meter `m`: each one's capability, authorization and admission. A
call the admission refuses spends nothing. -/
def Episode.planFrom (plan : ToolPlan) (e : Episode) :
    UInt64 → List Intent → List (Capability × CallAuth × Option Clause)
  | _, [] => []
  | m, i :: is =>
    (i.capability, e.auth plan i m, callClause i.capability (e.auth plan i m)) ::
      e.planFrom plan (if (callClause i.capability (e.auth plan i m)).isNone then m + i.capability.price else m) is

/-- The meter after the calls of intents `is` from meter `m`. -/
def Episode.spentFrom (plan : ToolPlan) (e : Episode) : UInt64 → List Intent → UInt64
  | m, [] => m
  | m, i :: is =>
    e.spentFrom plan (if (callClause i.capability (e.auth plan i m)).isNone then m + i.capability.price else m) is

/-- **The episode's calls**: the thought's intents from the episode's meter. -/
def Episode.planned (plan : ToolPlan) (e : Episode) : List (Capability × CallAuth × Option Clause) :=
  e.planFrom plan e.start (plan.calls e.thought)

/-- The meter the episode leaves. -/
def Episode.spent (plan : ToolPlan) (e : Episode) : UInt64 := e.spentFrom plan e.start (plan.calls e.thought)

/-- A record is a planned call: its authorization, and witnessed when admitted, refused with the
admission's clause otherwise. -/
def Matches (r : CallRecord) (p : Capability × CallAuth × Option Clause) : Prop :=
  r.auth = p.2.1 ∧ match p.2.2 with
    | none => r.spends = true
    | some c => r.outcome = .refused c

/-- A journal is the planned calls, one record each, in order. -/
def Planned : List CallRecord → List (Capability × CallAuth × Option Clause) → Prop
  | [], [] => True
  | r :: rs, p :: ps => Matches r p ∧ Planned rs ps
  | _, _ => False

/-- **A sealed episode**, as a receiver holds it: the journal is the episode's calls, and it is a
sealed tool run (`SealedToolRun`) of the plan's capabilities under the episode's run. -/
structure SealedEpisode (P : Primitives) (plan : ToolPlan) (e : Episode) (j : List CallRecord)
    (carries : List Run.Carry) : Prop where
  planned : Planned j (e.planned plan)
  sealed : SealedToolRun P (plan.intents.map Intent.capability) e.run j carries

/-! ## What it establishes -/

theorem planned_auths : ∀ (j : List CallRecord) (ps : List (Capability × CallAuth × Option Clause)),
    Planned j ps → j.map CallRecord.auth = ps.map fun p => p.2.1
  | [], [], _ => rfl
  | r :: rs, p :: ps, ⟨hm, h⟩ => by simp [hm.1, planned_auths rs ps h]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem planned_get : ∀ (j : List CallRecord) (ps : List (Capability × CallAuth × Option Clause)),
    Planned j ps → ∀ (k : Nat) (r : CallRecord), j[k]? = some r → ∃ p, ps[k]? = some p ∧ Matches r p
  | [], [], _, _, _, hr => by simp at hr
  | r0 :: rs, p :: ps, ⟨hm, h⟩, 0, r, hr => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    exact ⟨p, rfl, hm⟩
  | _ :: rs, _ :: ps, ⟨_, h⟩, k + 1, r, hr => by
    simp only [List.getElem?_cons_succ] at hr ⊢
    exact planned_get rs ps h k r hr
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

/-- **The journal is the thought's calls.** The records' authorizations are the planned ones, in
order: the agent's own grant, the intent's capability and values, the chained meter. -/
theorem sealedEpisode_auths {P : Primitives} {plan : ToolPlan} {e : Episode} {j : List CallRecord}
    {carries : List Run.Carry} (h : SealedEpisode P plan e j carries) :
    j.map CallRecord.auth = (e.planned plan).map fun p => p.2.1 :=
  planned_auths j _ h.planned

/-- **A call is witnessed exactly when it is admitted.** The record at place `k` spends (is a
witnessed call) exactly when the planned call there is admitted, and is refused with clause `c`
exactly when the admission's clause is `c`. -/
theorem sealedEpisode_outcome {P : Primitives} {plan : ToolPlan} {e : Episode} {j : List CallRecord}
    {carries : List Run.Carry} (h : SealedEpisode P plan e j carries) (k : Nat) (r : CallRecord)
    (hr : j[k]? = some r) :
    ∃ p, (e.planned plan)[k]? = some p ∧ r.auth = p.2.1 ∧ (r.spends = true ↔ p.2.2 = none) ∧
      ∀ c, r.outcome = .refused c ↔ p.2.2 = some c := by
  obtain ⟨p, hp, ha, hm⟩ := planned_get j _ h.planned k r hr
  refine ⟨p, hp, ha, ?_, ?_⟩
  · cases hc : p.2.2 with
    | none => rw [hc] at hm; simpa using hm
    | some c => rw [hc] at hm; simp [CallRecord.spends, hm]
  · intro c
    cases hc : p.2.2 with
    | none =>
      rw [hc] at hm
      simp only [reduceCtorEq, iff_false]
      intro ho
      simp [CallRecord.spends, ho] at hm
    | some c' =>
      rw [hc] at hm
      rw [hm]
      simp only [Outcome.refused.injEq, Option.some.injEq]

/-- **Whoever carries the calls chooses none of them.** Two sealed journals of one episode under
one plan have the same authorizations, and at each place the same outcome kind and clause. -/
theorem sealedEpisode_determined {P P' : Primitives} {plan : ToolPlan} {e : Episode}
    {j j' : List CallRecord} {carries carries' : List Run.Carry}
    (h : SealedEpisode P plan e j carries) (h' : SealedEpisode P' plan e j' carries') :
    j.map CallRecord.auth = j'.map CallRecord.auth ∧
      ∀ (k : Nat) (r r' : CallRecord), j[k]? = some r → j'[k]? = some r' →
        r.spends = r'.spends ∧ ∀ c, r.outcome = .refused c ↔ r'.outcome = .refused c := by
  refine ⟨(sealedEpisode_auths h).trans (sealedEpisode_auths h').symm, ?_⟩
  intro k r r' hr hr'
  obtain ⟨p, hp, _, hs, hc⟩ := sealedEpisode_outcome h k r hr
  obtain ⟨p', hp', _, hs', hc'⟩ := sealedEpisode_outcome h' k r' hr'
  rw [hp] at hp'
  cases Option.some.inj hp'
  refine ⟨?_, fun c => (hc c).trans (hc' c).symm⟩
  cases hx : r.spends <;> cases hy : r'.spends <;> simp_all

/-- The meter stays within the slice from any meter within it. -/
theorem spentFrom_le (plan : ToolPlan) (e : Episode) :
    ∀ (is : List Intent) (m : UInt64), m.toNat ≤ plan.cap.toNat →
      (e.spentFrom plan m is).toNat ≤ plan.cap.toNat
  | [], _, hm => hm
  | i :: is, m, hm => by
    unfold Episode.spentFrom
    apply spentFrom_le plan e is
    split
    · rename_i hc
      have hn : callClause i.capability (e.auth plan i m) = none := Option.isNone_iff_eq_none.mp hc
      obtain ⟨_, _, _, _, _, _, _, _, hfit, _⟩ := (callClause_eq_none_iff _ _).mp hn
      have hcap : plan.cap.toNat < 2 ^ 64 := plan.cap.isLt
      simp only [Episode.auth, ToolPlan.grant] at hfit
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      exact hfit
    · exact hm

/-- **The episode stays within its slice.** From a meter within the plan's slice, the meter the
episode leaves is within it. -/
theorem sealedEpisode_spent (plan : ToolPlan) (e : Episode) (h0 : e.start.toNat ≤ plan.cap.toNat) :
    (e.spent plan).toNat ≤ plan.cap.toNat :=
  spentFrom_le plan e _ _ h0

/-- **Every witnessed call of a sealed episode is established** under the agent's grant
(`Established`): delegated from the agent's own grant, admitted, its capability's request with
the planned values, the response the server's. -/
theorem sealedEpisode_established {P : Primitives} {plan : ToolPlan} {e : Episode}
    {j : List CallRecord} {carries : List Run.Carry} (h : SealedEpisode P plan e j carries)
    (k : Nat) (r : CallRecord) (inst : CallInstance) (run : Bytes) (index : Nat) (prev : Bytes)
    (hk : j[k]? = some r) (ho : r.outcome = .witnessed inst run index prev) :
    ∃ cap ∈ plan.intents.map Intent.capability, Established P cap r.auth inst :=
  sealedToolRun_established h.sealed k r inst run index prev hk ho

/-- The transcript of a sealed tool run is chained, so its run identifier has 32 bytes and it has
fewer than `2 ^ 64` calls. -/
theorem sealedToolRun_chained {P : Primitives} {caps : List Capability} {id : Bytes}
    {j : List CallRecord} {carries : List Run.Carry} (h : SealedToolRun P caps id j carries) :
    (journalTranscript id j carries).Chained := by
  obtain ⟨_, hch, _⟩ := h.sealed
  exact hch

/-- **A witnessed call appears once in a sealed episode**, or the run's chain hashes two different
byte strings to one Keccak-256. -/
theorem sealedEpisode_once {P : Primitives} {plan : ToolPlan} {e : Episode} {j : List CallRecord}
    {carries : List Run.Carry} (h : SealedEpisode P plan e j carries) (p q : Nat) (r s : CallRecord)
    (c d : Run.CallRecord) (hp : j[p]? = some r) (hq : j[q]? = some s) (hr : r.witnessedCall = some c)
    (hs : s.witnessedCall = some d) (hst : c.inst.statement = d.inst.statement) :
    p = q ∨ Run.Collision e.run (runCalls j) e.run (runCalls j) := by
  obtain ⟨hl, hb, hn, _⟩ := sealedToolRun_chained h.sealed
  exact sealed_once e.run j carries ⟨hl, hb⟩ hn h.sealed.opened p q r s c d hp hq hr hs hst

/-- Two episodes with one run identifier have the same canonical prompt and seed, or the
identifier's Keccak-256 takes two different byte strings to one value. The digests are 50-byte
strings of bytes (the receiver reads them so). -/
theorem episode_run_pins (e e' : Episode) (hc : e.canonical.length = 50) (hc' : e'.canonical.length = 50)
    (hb : ByteRange (e.canonical ++ e.seed)) (hb' : ByteRange (e'.canonical ++ e'.seed))
    (h : e.run = e'.run) :
    (e.canonical = e'.canonical ∧ e.seed = e'.seed) ∨
      (toU8 (ascii "toolcall/episode/v1" ++ (e.canonical ++ e.seed)) ≠
          toU8 (ascii "toolcall/episode/v1" ++ (e'.canonical ++ e'.seed)) ∧
        PqTlsn.Spec.Keccak.keccak256Sponge (toU8 (ascii "toolcall/episode/v1" ++ (e.canonical ++ e.seed))) =
          PqTlsn.Spec.Keccak.keccak256Sponge (toU8 (ascii "toolcall/episode/v1" ++ (e'.canonical ++ e'.seed)))) := by
  by_cases heq : toU8 (ascii "toolcall/episode/v1" ++ (e.canonical ++ e.seed)) =
      toU8 (ascii "toolcall/episode/v1" ++ (e'.canonical ++ e'.seed))
  · left
    have hx := Run.toU8_inj (Run.byteRange_append (Run.byteRange_ascii _) hb)
      (Run.byteRange_append (Run.byteRange_ascii _) hb') heq
    have hy := List.append_cancel_left hx
    exact List.append_inj hy (hc.trans hc'.symm)
  · right
    refine ⟨heq, ?_⟩
    simp only [Episode.run, keccak, Run.keccak] at h
    exact Run.ofU8_inj h

/-- **A witnessed call belongs to one episode.** A statement witnessed in sealed episodes `e` and
`e'` gives the two episodes one canonical prompt and seed, or a Keccak-256 collision: in one of
the two runs' chains, or in the run identifiers. -/
theorem sealedEpisode_one_episode {P P' : Primitives} {plan plan' : ToolPlan} {e e' : Episode}
    {j j' : List CallRecord} {carries carries' : List Run.Carry}
    (h : SealedEpisode P plan e j carries) (h' : SealedEpisode P' plan' e' j' carries')
    (hc : e.canonical.length = 50) (hc' : e'.canonical.length = 50)
    (hb : ByteRange (e.canonical ++ e.seed)) (hb' : ByteRange (e'.canonical ++ e'.seed))
    (p q : Nat) (r s : CallRecord) (c d : Run.CallRecord) (hp : j[p]? = some r) (hq : j'[q]? = some s)
    (hr : r.witnessedCall = some c) (hs : s.witnessedCall = some d) (hst : c.inst.statement = d.inst.statement) :
    (e.canonical = e'.canonical ∧ e.seed = e'.seed) ∨ Run.Collision e.run (runCalls j) e'.run (runCalls j') ∨
      (toU8 (ascii "toolcall/episode/v1" ++ (e.canonical ++ e.seed)) ≠
          toU8 (ascii "toolcall/episode/v1" ++ (e'.canonical ++ e'.seed)) ∧
        PqTlsn.Spec.Keccak.keccak256Sponge (toU8 (ascii "toolcall/episode/v1" ++ (e.canonical ++ e.seed))) =
          PqTlsn.Spec.Keccak.keccak256Sponge (toU8 (ascii "toolcall/episode/v1" ++ (e'.canonical ++ e'.seed)))) := by
  have gp := runCalls_get j p r c hp hr
  have gq := runCalls_get j' q s d hq hs
  rcases Run.chain_pins (journalTranscript e.run j carries) (journalTranscript e'.run j' carries')
      (sealedToolRun_chained h.sealed) (sealedToolRun_chained h'.sealed) _ _ c d gp.2 gq.2 hst with
    ⟨_, hid, _⟩ | hcol
  · rcases episode_run_pins e e' hc hc' hb hb' hid with heq | hk
    · exact Or.inl heq
    · exact Or.inr (Or.inr hk)
  · exact Or.inr (Or.inl hcol)

/-! ## Known answers

`dregg-toolcall`'s tests check the same values. The plan: a note titled by the plan whose text is
the thought, a note titled by the first mail message, and a comment on the git host's issue; the
grant covers the notes host only, five units a note, twelve a slice. The thought `0 2 7 1 0` calls
a note (admitted, meter 5), the comment (another host: `scope`), nothing (7 indexes no intent), a
note (admitted, meter 10) and a note (`budget`: 15 would pass 12). -/

namespace Kat

open Shapes Shapes.Kat

def plan : ToolPlan where
  intents := [⟨notesAppend, [(ascii "title", .lit (ascii "episode")), (ascii "text", .thought)]⟩,
    ⟨notesAppend, [(ascii "title", .mail 0), (ascii "text", .lit (ascii "from mail"))]⟩,
    ⟨gitIssueComment, [(ascii "comment", .thought)]⟩]
  scope := .bushel (Capability.hostBushel notesAppend.server)
  ops := 4#64
  cap := 12#64

def episode : Episode where
  agent := 1#64
  canonical := List.replicate 50 0x11
  seed := List.replicate 50 0x22
  thought := [0, 2, 7, 1, 0]
  mail := [[9, 10]]
  epoch := 3#64
  start := 0
  era := 3#64

#guard tokenText [0, 2, 7, 1, 0] == ascii "0 2 7 1 0"
#guard tokenText [] == []
#guard (episode.planned plan).map (fun p => (p.2.1.spent.toNat, (p.2.2.map Clause.code).getD 0)) ==
  [(0, 0), (5, 2), (5, 0), (10, 4)]
#guard (episode.spent plan).toNat == 10
#guard hex episode.run == "a1a95d2d487464a08bbc323e567af5fcc59fedf7da11c22696c67beb9567bc94"
#guard hex plan.digest == "4543879f32142aa8996300bf28b8fcb0697be0ac1f06a1ccf8af470fa18e31e9"
#guard (episode.planned plan).map (fun p => hex p.2.1.digest) ==
  ["e33cbae78c8d1337a25a18243814b996f11e058cf0b35d13a9f5379943eaebe2",
   "89720709396c3d65b6bd9bd3bd0f71a2d48266ede0db52d9722f84e5c517ddc2",
   "41b619e6f1655ef366bd34c2ce0e13f8e5106b87c1cbb2e1a80c1ee2e1267d01",
   "fe870b86352f23d9b438e2775de76fbcbe47bd76bf0d08813304942d4346f878"]

end Kat

end PanZk.ToolCall

#assert_std_axioms
  PanZk.ToolCall.planned_auths
  PanZk.ToolCall.planned_get
  PanZk.ToolCall.sealedEpisode_auths
  PanZk.ToolCall.sealedEpisode_outcome
  PanZk.ToolCall.sealedEpisode_determined
  PanZk.ToolCall.spentFrom_le
  PanZk.ToolCall.sealedEpisode_spent
  PanZk.ToolCall.sealedEpisode_established
  PanZk.ToolCall.sealedEpisode_once
  PanZk.ToolCall.sealedEpisode_one_episode
  PanZk.ToolCall.episode_run_pins
