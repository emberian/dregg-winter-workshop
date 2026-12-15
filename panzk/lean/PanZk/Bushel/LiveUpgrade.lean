import PanZk.Bushel.AgentContinuation
import PanZk.Bushel.Meta

/-!
# Upgrades with outstanding agent calls

An image holds the current boundary, pending forms with optional evidence,
and a set of completed identifiers. A replacement must satisfy the floor
and cover every live handler requirement, including calls whose answers have yet to
arrive. Evidence is parked under the original form. Delivery checks the
owner and evidence again in the current world. It writes to the *current*
heap only when the target cell still has its captured value.

The model uses `AgentContinuation.resume` for the original tool, membrane,
time and capability checks. Its outcome describes a write to the captured
heap. The final commit below performs that write against the live heap and
checks cumulative spending. Read-after-write on other cells is an explicit
hypothesis. The hash, owner authentication, floor certificate checker and
storage implementation are parameters. A restart theorem assumes faithful
restoration of the complete image, including the consumed identifiers.
-/

namespace PanZk.Bushel.LiveUpgrade
open PanZk.Bushel.AgentContinuation

set_option autoImplicit false
set_option linter.unusedSectionVars false

abbrev Cell := Nat × Nat

structure Boundary (D : Type) where
  membrane : D
  heap : D
  spent : Nat

structure Request (D S E V : Type) where
  form : Form D S V
  capturedSpend : Nat
  handler : Option MethodEntry
  grantKey : Option D
  reply : Option E

abbrev Action (D V P : Type) := Option (FillStmt D V × P)

structure Image (D S E V C : Type) where
  code : C
  boundary : Boundary D
  pending : List (D × Request D S E V)
  spentIds : List D

structure Checks (D S E V P C : Type) where
  world : World D S E V P
  read : D → Cell → D
  floor : C → C → Bool
  methods : C → List MethodEntry
  capDigest : Nat → Nat → Option D
  reserveOwner : Form D S V → MethodEntry → Bool
  reserveController : Form D S V → MethodEntry → Bool
  ownerOK : Form D S V → E → Action D V P → Bool

variable {D S E V P C : Type} [DecidableEq D] [DecidableEq V]
variable (w : Checks D S E V P C) (s : Image D S E V C)

def find (id : D) : List (D × Request D S E V) → Option (Request D S E V)
  | [] => none
  | (k, r) :: rest => if k = id then some r else find id rest

def erase (id : D) (m : List (D × Request D S E V)) := m.filter (fun x => decide (x.1 ≠ id))

theorem find_erase (id : D) (m : List (D × Request D S E V)) :
    find id (erase id m) = none := by
  induction m with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨k, r⟩ := e
    by_cases hk : k = id <;> simp [erase, find, hk] at ih ⊢ <;> assumption

theorem find_erase_other (id j : D) (hne : j ≠ id) (m : List (D × Request D S E V)) :
    find j (erase id m) = find j m := by
  induction m with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨k, r⟩ := e
    by_cases hk : k = id
    · subst k
      simp [erase, find, Ne.symm hne] at ih ⊢
      exact ih
    · simp [erase, find, hk] at ih ⊢
      rw [ih]

theorem find_mem {id : D} {r : Request D S E V} {m : List (D × Request D S E V)}
    (h : find id m = some r) : (id,r) ∈ m := by
  induction m with
  | nil => cases h
  | cons e t ih =>
    obtain ⟨k, v⟩ := e
    by_cases hk : k = id
    · subst k
      simp [find] at h
      subst v
      exact List.mem_cons_self
    · simp [find, hk] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- Match all four fields and require an unambiguous selector. -/
def handles (table : List MethodEntry) : Option MethodEntry → Bool
  | none => true
  | some arm => decide (table.filter (fun m => decide (m.selector = arm.selector)) = [arm])

theorem handles_exact {table : List MethodEntry} {arm : MethodEntry}
    (ok : handles table (some arm) = true) :
    arm ∈ table ∧ ∀ m ∈ table, m.selector = arm.selector → m = arm := by
  have eq := of_decide_eq_true ok
  constructor
  · exact (List.mem_filter.mp (eq.symm ▸ List.mem_cons_self : arm ∈ table.filter
      (fun m => decide (m.selector = arm.selector)))).1
  · intro m mem key
    have hit : m ∈ table.filter (fun x => decide (x.selector = arm.selector)) :=
      List.mem_filter.mpr ⟨mem, decide_eq_true key⟩
    rw [eq] at hit
    simpa using hit

/-- Obligations are per agent image. The class check iterates through
all its images, as in the host's `missing_agent_handler`. -/
def supports (table : List MethodEntry) (now : Nat) : Bool :=
  s.pending.all (fun p => !live p.2.form now || handles table p.2.handler)

theorem supports_live {table : List MethodEntry} {now : Nat} (ok : supports s table now = true)
    {id : D} {r : Request D S E V} (waiting : find id s.pending = some r)
    (active : live r.form now = true) :
    handles table r.handler = true := by
  have hit := List.all_eq_true.mp ok _ (find_mem waiting)
  simpa [active] using hit

/-- The accepted certificate applies to the same method table whose
handlers the pending continuations need. Both ordinary upgrades and
ratchets reach this gate after passing the actual MetaBushel rule. -/
theorem certified_change {T : FloorTheory} {c : AuthCtx} {before after : MetaState}
    {table : List MethodEntry} {layout : Digest50} {cert : T.Cert} {ds : DeltaVec}
    (checked : metaStep T c before (.upgradeVk table layout cert) = .accepted (after, ds) ∨
      metaStep T c before (.ratchetOptimize table layout cert) = .accepted (after, ds))
    {now : Nat} (covers : supports s after.methodTable now = true) :
    T.Refines after.vk before.floorSpec ∧ T.FloorLive after.vk before.floorSpec ∧
    ds = [] ∧ after.methodTable = table ∧
    ∀ id (r : Request D S E V) (arm : MethodEntry), find id s.pending = some r → live r.form now = true →
      r.handler = some arm →
      after.methodTable.filter (fun m => decide (m.selector = arm.selector)) = [arm] := by
  have pinned : T.check (T.tableDigest table) before.floorSpec cert = true ∧
      after = before.upgraded T table layout ∧ ds = [] := by
    rcases checked with change | ratchet
    · obtain ⟨_,ok,_,rest⟩ := metaStep_upgrade_accepted change
      exact ⟨ok,rest⟩
    · obtain ⟨_,_,ok,_,_,rest⟩ := metaStep_ratchet_accepted ratchet
      exact ⟨ok,rest⟩
  obtain ⟨ok,rfl,rfl⟩ := pinned
  refine ⟨T.sound _ _ cert ok, T.live _ _ cert ok, rfl, rfl, ?_⟩
  intro id r arm waiting active required
  have accepted := supports_live s covers waiting active
  rw [required] at accepted
  exact of_decide_eq_true accepted

def install (next : C) (now : Nat) : Option (Image D S E V C) :=
  if w.floor s.code next && supports s (w.methods next) now
  then some { s with code := next } else none

theorem install_exact {next : C} {now : Nat} {t : Image D S E V C}
    (h : install w s next now = some t) :
    w.floor s.code next = true ∧
    (∀ p ∈ s.pending, live p.2.form now = true → handles (w.methods next) p.2.handler = true) ∧
    t = { s with code := next } := by
  unfold install at h
  split at h
  · rename_i hcheck
    cases h
    obtain ⟨floor,all⟩ := Bool.and_eq_true_iff.mp hcheck
    refine ⟨floor,?_,rfl⟩
    intro p mem active
    have ok := List.all_eq_true.mp all p mem
    simpa [active] using ok
  · cases h

theorem missing_arm_refused {next : C} {id : D} {r : Request D S E V} {now : Nat}
    (waiting : find id s.pending = some r) (active : live r.form now = true)
    (miss : handles (w.methods next) r.handler = false) :
    install w s next now = none := by
  cases h : install w s next now with
  | none => rfl
  | some t =>
    have ok := (install_exact w s h).2.1 _ (find_mem waiting) active
    simp [miss] at ok

def park (id : D) (e : E) (now : Nat) : Option (Image D S E V C) := do
  let r ← find id s.pending
  if id ∉ s.spentIds ∧ w.world.formDigest r.form = id ∧ r.reply.isNone = true ∧
      live r.form now = true ∧ w.world.toolVerifies r.form.spec id e = true then
    some { s with pending := (id, { r with reply := some e }) :: erase id s.pending }
  else none

theorem park_verified {id : D} {e : E} {now : Nat} {t : Image D S E V C}
    (h : park w s id e now = some t) :
    ∃ r, find id s.pending = some r ∧ r.reply = none ∧
      w.world.toolVerifies r.form.spec (w.world.formDigest r.form) e = true ∧
      find id t.pending = some { r with reply := some e } ∧
      t.boundary = s.boundary ∧ t.spentIds = s.spentIds ∧
      ∀ j, j ≠ id → find j t.pending = find j s.pending := by
  unfold park at h
  cases hfind : find id s.pending with
  | none => simp [hfind] at h
  | some r =>
    simp only [hfind, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i hc
      cases h
      refine ⟨r, rfl, Option.isNone_iff_eq_none.mp hc.2.2.1, ?_, ?_, rfl, rfl, ?_⟩
      · rw [hc.2.1]
        exact hc.2.2.2.2
      · simp [find]
      · intro j hj
        simp [find, Ne.symm hj, find_erase_other id j hj]
    · cases h

/-- The final effect is computed using the current boundary. -/
def commit (id : D) (r : Request D S E V) (e : E) (o : Outcome D) : Image D S E V C :=
  { s with
    boundary := { s.boundary with
      heap := w.world.write s.boundary.heap r.form.cell (w.world.output e)
      spent := s.boundary.spent + o.debit }
    pending := erase id s.pending
    spentIds := id :: s.spentIds }

/-- The second bound is necessary when a sibling has spent since capture. -/
def budget (f : Form D S V) (act : Action D V P) (o : Outcome D) : Bool :=
  match act, f.bounds with
  | none, _ => true
  | some _, none => false
  | some _, some b =>
    match w.world.invoke f.owner b.slot b.target b.op with
    | none => false
    | some g => decide (s.boundary.spent + o.debit ≤ g.cap)

def sameGrant (r : Request D S E V) (a : Action D V P) : Bool :=
  match a, r.form.bounds, r.grantKey with
  | none, _, _ => true
  | some _, some b, some d => decide (w.capDigest r.form.owner b.slot = some d)
  | _, _, _ => false

/-- Use fresh authority, including after a successful install. A refusal
leaves the original image available for a later delivery or expiry. -/
def deliver (id : D) (a : Action D V P) (now : Nat) :
    Option (Image D S E V C × Outcome D) := do
  let r ← find id s.pending
  let e ← r.reply
  if id ∉ s.spentIds ∧ w.world.formDigest r.form = id ∧
      handles (w.methods s.code) r.handler = true ∧ w.ownerOK r.form e a = true ∧
      sameGrant w r a = true ∧ r.form.cMembrane = s.boundary.membrane ∧ r.capturedSpend ≤ s.boundary.spent ∧
      w.read r.form.heap r.form.cell = w.read s.boundary.heap r.form.cell then
    let o ← resume w.world r.form e a now
    if budget w s r.form a o then
      let t := commit w s id r e o
      some (t, { o with heap := t.boundary.heap })
    else none
  else none

/-- Decompose an accepted delivery into the old evidence, live checks
and the single state update. -/
theorem deliver_inv {id : D} {a : Action D V P} {now : Nat}
    {t : Image D S E V C} {o : Outcome D}
    (h : deliver w s id a now = some (t,o)) :
    ∃ r e old, find id s.pending = some r ∧ r.reply = some e ∧
      id ∉ s.spentIds ∧ w.world.formDigest r.form = id ∧
      handles (w.methods s.code) r.handler = true ∧ w.ownerOK r.form e a = true ∧
      sameGrant w r a = true ∧ r.form.cMembrane = s.boundary.membrane ∧ r.capturedSpend ≤ s.boundary.spent ∧
      w.read r.form.heap r.form.cell = w.read s.boundary.heap r.form.cell ∧
      resume w.world r.form e a now = some old ∧
      budget w s r.form a old = true ∧
      t = commit w s id r e old ∧ o = { old with heap := t.boundary.heap } := by
  unfold deliver at h
  cases hr : find id s.pending with
  | none => simp [hr] at h
  | some r =>
    cases he : r.reply with
    | none => simp [hr, he] at h
    | some e =>
      simp only [hr, he, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · rename_i hc
        cases ho : resume w.world r.form e a now with
        | none => simp [ho] at h
        | some old =>
          simp only [ho, Option.bind_some] at h
          split at h
          · rename_i hb
            cases h
            exact ⟨r,e,old,rfl,he,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,
              hc.2.2.2.2.2.1,hc.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2,ho,hb,rfl,rfl⟩
          · cases h
      · cases h

/-- A successful delivery consumes the pending entry and marks its
identifier, preserving every other pending form and parked result. -/
theorem deliver_once {id : D} {a : Action D V P} {now : Nat}
    {t : Image D S E V C} {o : Outcome D}
    (h : deliver w s id a now = some (t,o)) :
    id ∉ s.spentIds ∧ t.spentIds = id :: s.spentIds ∧ find id t.pending = none ∧
    ∀ j, j ≠ id → find j t.pending = find j s.pending := by
  obtain ⟨r,e,old,_,_,fresh,_,_,_,_,_,_,_,_,_,rfl,_⟩ := deliver_inv w s h
  exact ⟨fresh, rfl, find_erase id _, fun j hj => find_erase_other id j hj _⟩

theorem spent_refused {id : D} (spent : id ∈ s.spentIds) (a : Action D V P) (now : Nat) :
    deliver w s id a now = none := by
  cases h : deliver w s id a now with
  | none => rfl
  | some pair =>
    obtain ⟨t,o⟩ := pair
    exact False.elim ((deliver_once w s h).1 spent)

/-- A write to a different cell survives. Neither the old heap nor its
old expenditure can replace the live one. -/
theorem deliver_frame
    (frame : ∀ heap cell value j, j ≠ cell →
      w.read (w.world.write heap cell value) j = w.read heap j)
    {id : D} {a : Action D V P} {now : Nat}
    {t : Image D S E V C} {o : Outcome D} {request : Request D S E V}
    (waiting : find id s.pending = some request)
    (h : deliver w s id a now = some (t,o)) :
    t.boundary.spent = s.boundary.spent + o.debit ∧
    t.boundary.membrane = s.boundary.membrane ∧
    (∀ j, j ≠ request.form.cell → w.read t.boundary.heap j = w.read s.boundary.heap j) := by
  obtain ⟨r,e,old,hr,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := deliver_inv w s h
  have eq := Option.some.inj (hr.symm.trans waiting)
  subst request
  exact ⟨rfl,rfl,fun j hj => frame _ _ _ j hj⟩

/-- Even a parked result needs a live current grant at the moment of
delivery. The bound is cumulative and checked in the same action. -/
theorem deliver_confined {id : D} {a : FillStmt D V × P} {now : Nat}
    {t : Image D S E V C} {o : Outcome D}
    (h : deliver w s id (some a) now = some (t,o)) :
    ∃ r e vk b g,
      find id s.pending = some r ∧ r.reply = some e ∧
      w.ownerOK r.form e (some a) = true ∧ w.world.toolVerifies r.form.spec id e = true ∧
      r.form.membrane = some vk ∧ r.form.bounds = some b ∧
      w.world.fillVerifies vk a.1 a.2 = true ∧
      w.world.invoke r.form.owner b.slot b.target b.op = some g ∧
      now ≤ g.expiry ∧ g.caveats = 0 ∧
      o.debit = a.1.debit ∧ o.debit ≤ b.maxSpend ∧ t.boundary.spent ≤ g.cap ∧
      o.asset = some b.asset := by
  obtain ⟨r,e,old,hr,he,_,key,_,auth,_,_,_,_,ok,cap,rfl,rfl⟩ := deliver_inv w s h
  obtain ⟨vk,b,g,hm,hb,_,_,proof,_,grant,amount,limit,_,expiry,caveats,asset⟩ :=
    resume_action_confined w.world r.form ok
  have tool := resume_tool_verified w.world r.form ok
  rw [key] at tool
  simp [budget,hb,grant] at cap
  exact ⟨r,e,vk,b,g,hr,he,auth,tool,hm,hb,proof,grant,expiry,caveats,amount,limit,cap,asset⟩

theorem revoked_refused {id : D} {r : Request D S E V} {b : Bounds}
    (waiting : find id s.pending = some r) (bounds : r.form.bounds = some b)
    (revoked : w.world.invoke r.form.owner b.slot b.target b.op = none)
    (a : FillStmt D V × P) (now : Nat) :
    deliver w s id (some a) now = none := by
  cases h : deliver w s id (some a) now with
  | none => rfl
  | some pair =>
    obtain ⟨t,o⟩ := pair
    obtain ⟨r',e,vk,b',g,hr,_,_,_,_,hb,_,hg,_⟩ := deliver_confined w s h
    have eq := Option.some.inj (hr.symm.trans waiting)
    subst r'
    have eb := Option.some.inj (hb.symm.trans bounds)
    subst b'
    rw [revoked] at hg
    cases hg

/-- A parked reply survives a replacement together with all its captured
bindings. A sibling may still be waiting when this check is performed. -/
theorem install_keeps_reply {next : C} {t : Image D S E V C}
    {id : D} {r : Request D S E V} {e : E}
    (waiting : find id s.pending = some r) (parked : r.reply = some e)
    {now : Nat} (active : live r.form now = true) (ok : install w s next now = some t) :
    find id t.pending = some r ∧ r.reply = some e ∧ handles (w.methods t.code) r.handler = true ∧
    t.boundary = s.boundary ∧ t.spentIds = s.spentIds := by
  obtain ⟨_,all,rfl⟩ := install_exact w s ok
  exact ⟨waiting,parked,all _ (find_mem waiting) active,rfl,rfl⟩

/-- Eligibility for a reservation checks a specific method on a
specific form. Its mere presence in the candidate table is insufficient. -/
def admitted (r : Request D S E V) (now : Nat) : Bool :=
  live r.form now && decide (r.form.heap = s.boundary.heap) &&
  decide (r.form.cMembrane = s.boundary.membrane) &&
  decide (r.capturedSpend = s.boundary.spent) &&
  decide (r.grantKey = r.form.bounds.bind (fun b => w.capDigest r.form.owner b.slot)) &&
  match r.handler with
  | some arm => w.reserveOwner r.form arm && w.reserveController r.form arm
  | none => true

theorem reserve_joint {r : Request D S E V} {now : Nat} {arm : MethodEntry}
    (method : r.handler = some arm) (ok : admitted w s r now = true) :
    w.reserveOwner r.form arm = true ∧ w.reserveController r.form arm = true := by
  exact Bool.and_eq_true_iff.mp (by simpa [method] using
    (Bool.and_eq_true_iff.mp (show admitted w s r now = true from ok)).2)

/-- A grant reissued under the same slot still must match the identity
captured at suspension. Its amount and expiration alone are insufficient. -/
theorem rebound_refused {id : D} {r : Request D S E V} {b : Bounds} {d : D}
    (waiting : find id s.pending = some r) (bounds : r.form.bounds = some b)
    (captured : r.grantKey = some d) (rebound : w.capDigest r.form.owner b.slot ≠ some d)
    (a : FillStmt D V × P) (now : Nat) :
    deliver w s id (some a) now = none := by
  cases h : deliver w s id (some a) now with
  | none => rfl
  | some pair =>
    obtain ⟨t,o⟩ := pair
    obtain ⟨r',_,_,hr,_,_,_,_,_,key,_⟩ := deliver_inv w s h
    have eq := Option.some.inj (hr.symm.trans waiting)
    subst r'
    simp [sameGrant, bounds, captured, rebound] at key

/-- A faithful restart may reorder the maps. It must preserve the
entries, their pointwise meaning, and consumption markers. -/
structure Restores (a b : Image D S E V C) : Prop where
  code : b.code = a.code
  boundary : b.boundary = a.boundary
  pending : b.pending.Perm a.pending
  lookup : ∀ id, find id b.pending = find id a.pending
  spent : b.spentIds.Perm a.spentIds

theorem restore_preserves_coverage {t : Image D S E V C} (restored : Restores s t)
    (table : List MethodEntry) (now : Nat) :
    supports s table now = true ↔ supports t table now = true := by
  unfold supports
  rw [List.all_eq_true, List.all_eq_true]
  simp only [restored.pending.mem_iff]

/-- Holding the current world fixed, a faithful restore keeps the same
delivery result. Changing the current world can independently revoke
an action even if the bytes of the image agree. -/
theorem restore_preserves_delivery {t : Image D S E V C} (restored : Restores s t)
    (id : D) (a : Action D V P) (now : Nat) :
    (deliver w s id a now).map Prod.snd = (deliver w t id a now).map Prod.snd := by
  have same : budget w t = budget w s := by
    funext f a o
    unfold budget
    rw [restored.boundary]
  simp only [deliver, restored.lookup, restored.spent.mem_iff, restored.code, restored.boundary,
    same, commit, Option.bind_eq_bind]
  cases find id s.pending with
  | none => rfl
  | some r =>
    simp only [Option.bind_some]
    cases r.reply with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      split
      · cases resume w.world r.form e a now with
        | none => rfl
        | some o =>
          simp only [Option.bind_some]
          split <;> rfl
      · rfl

/-- A rejected operation has no committed effects. A replaced image may
re-enter the transition system only with its complete state restored. -/
inductive Step (P : Type) : Image D S E V C → Image D S E V C → Prop where
  | upgrade {s t : Image D S E V C} (w : Checks D S E V P C) (next : C)
      (now : Nat) (ok : install w s next now = some t) : Step P s t
  | parked {s t : Image D S E V C} (w : Checks D S E V P C) (id : D) (e : E) (now : Nat)
      (ok : park w s id e now = some t) : Step P s t
  | delivered {s t : Image D S E V C} (w : Checks D S E V P C) (id : D) (a : Action D V P)
      (now : Nat) (o : Outcome D)
      (ok : deliver w s id a now = some (t,o)) : Step P s t
  | restart {s t : Image D S E V C} (same : Restores s t) : Step P s t
  | suspend {s : Image D S E V C} (w : Checks D S E V P C) (now : Nat)
      (id : D) (r : Request D S E V) (auth : admitted w s r now = true)
      (key : w.world.formDigest r.form = id) (fresh : id ∉ s.spentIds)
      (unused : find id s.pending = none) (waiting : r.reply = none) :
      Step P s { s with pending := (id,r) :: s.pending }
  | expire {s : Image D S E V C} (id : D) (r : Request D S E V) (now : Nat)
      (waiting : find id s.pending = some r) (dead : live r.form now = false) :
      Step P s { s with pending := erase id s.pending }

inductive History (P : Type) : Image D S E V C → Image D S E V C → Prop where
  | start {s : Image D S E V C} : History P s s
  | next {s t u : Image D S E V C} (prior : History P s t) (step : Step P t u) : History P s u

theorem spent_monotone {id : D} {t : Image D S E V C}
    (path : History (P := P) s t) (used : id ∈ s.spentIds) : id ∈ t.spentIds := by
  induction path with
  | start => exact used
  | next prior step ih =>
    cases step with
    | upgrade env _ _ h =>
      obtain ⟨_,_,rfl⟩ := install_exact env _ h
      exact ih
    | parked env _ _ _ h =>
      obtain ⟨_,_,_,_,_,_,same,_⟩ := park_verified env _ h
      rw [same]
      exact ih
    | delivered env _ _ _ _ h =>
      rw [(deliver_once env _ h).2.1]
      exact List.mem_cons_of_mem _ (ih)
    | restart same => exact same.spent.mem_iff.mpr ih
    | suspend | expire => exact ih

/-- One-shot even after other deliveries, unrelated upgrades, later
suspensions, expiries and faithful restarts. The world may change at
each intervening operation. -/
theorem no_second_delivery {id : D} {a : Action D V P} {now : Nat}
    {t u : Image D S E V C} {o : Outcome D}
    (accepted : deliver w s id a now = some (t,o))
    (path : History (P := P) t u) (later : Checks D S E V P C)
    (a' : Action D V P) (when' : Nat) : deliver later u id a' when' = none := by
  have used : id ∈ t.spentIds := by
    rw [(deliver_once w s accepted).2.1]
    exact List.mem_cons_self
  exact spent_refused later u (spent_monotone t path used) a' when'

/-- Even when a fresh grant exists, changing the captured target before
delivery prevents overwriting the new value. -/
theorem changed_cell_refused {id : D} {r : Request D S E V}
    (waiting : find id s.pending = some r)
    (changed : w.read r.form.heap r.form.cell ≠ w.read s.boundary.heap r.form.cell)
    (a : Action D V P) (now : Nat) : deliver w s id a now = none := by
  cases h : deliver w s id a now with
  | none => rfl
  | some pair =>
    obtain ⟨t,o⟩ := pair
    obtain ⟨r',_,_,hr,_,_,_,_,_,_,_,_,same,_⟩ := deliver_inv w s h
    have eq := Option.some.inj (hr.symm.trans waiting)
    subst r'
    exact False.elim (changed same)

namespace Example

abbrev Pair := Nat × Nat
abbrev State := Image Pair Nat Nat Nat Nat
abbrev Env := Checks Pair Nat Nat Nat Nat Nat

def mk (available : Bool) (cap : Nat) : Env where
  world := {
    formDigest := fun f => f.cell
    toolVerifies := fun spec id e => decide (spec = id.1 ∧ e = spec + 10)
    output := fun e => (e,0)
    write := fun heap cell value => if cell.1 = 1 then (value.1, heap.2) else (heap.1,value.1)
    fillVerifies := fun _ stmt proof => decide (proof = stmt.debit)
    invoke := fun _ _ _ _ => if available then some ⟨cap,7,0⟩ else none
  }
  read := fun heap cell => if cell.1 = 1 then (heap.1,0) else (heap.2,0)
  floor := fun old new => decide (old < new)
  methods := fun code => (List.range code).map fun i => ⟨BitVec.ofNat 64 (i+1),0#400,false,false⟩
  capDigest := fun _ _ => if available then some (2,3) else none
  reserveOwner := fun _ _ => true
  reserveController := fun _ _ => true
  ownerOK := fun f _ _ => decide (f.owner = 8)

def request (k : Nat) : Request Pair Nat Nat Nat :=
  { form :=
      { owner := 8, cMembrane := (0,0), heap := (0,0), spec := k, cell := (k,0)
        membrane := some 3, bounds := some ⟨2,(5,5),1,9,6⟩, expiry := some 9 }
    capturedSpend := 0, handler := some ⟨BitVec.ofNat 64 k,0#400,false,false⟩
    grantKey := some (2,3), reply := none }

def two : State :=
  { code := 0, boundary := ⟨(0,0),(0,0),0⟩,
    pending := [((1,0),request 1), ((2,0),request 2)], spentIds := [] }

def action : Action Pair Nat Nat := some (⟨3,(0,0),1,4⟩,4)

def smaller : Action Pair Nat Nat := some (⟨3,(0,0),1,3⟩,3)

def parkedImage : Option State := park (mk true 7) two (1,0) 11 3

/-- A candidate that handles the parked reply but omits its still waiting
sibling is refused. At delivery a revoked grant or expired grant fails.
A second valid reply updates a disjoint cell and charges the remaining
budget. A seven-unit cap no longer covers the second four-unit charge. -/
def exercise : Bool := (do
  let s ← parkedImage
  let env := mk true 7
  guard (install env s 1 4).isNone
  guard (install env s 1 10).isSome
  let wrong := { env with methods := fun _ => [⟨1#64,1#400,false,false⟩, ⟨2#64,0#400,false,false⟩] }
  let duplicate := { env with methods := fun _ => env.methods 2 ++ env.methods 1 }
  guard (install wrong s 2 4).isNone
  guard (install duplicate s 2 4).isNone
  let t ← install env s 2 4
  let changed := { env with capDigest := fun _ _ => some (2,4) }
  guard (deliver changed t (1,0) action 5).isNone
  guard (deliver (mk false 7) t (1,0) action 5).isNone
  guard (deliver env t (1,0) action 8).isNone
  let (u,_) ← deliver env t (1,0) action 5
  guard (deliver env u (1,0) action 5).isNone
  let v ← park env u (2,0) 12 6
  guard (deliver env v (2,0) action 7).isNone
  let (last,_) ← deliver env v (2,0) smaller 7
  pure (decide (last.boundary.heap = (11,12) ∧ last.boundary.spent = 7 ∧
      last.pending.isEmpty = true ∧ last.spentIds = [(2,0),(1,0)])) : Option Bool).getD false

theorem two_replies : exercise = true := by decide +kernel

end Example

#assert_std_axioms certified_change restore_preserves_coverage restore_preserves_delivery
#assert_std_axioms reserve_joint rebound_refused handles_exact
#assert_std_axioms install_exact missing_arm_refused park_verified install_keeps_reply
#assert_std_axioms deliver_frame deliver_once deliver_confined revoked_refused
#assert_std_axioms spent_monotone no_second_delivery changed_cell_refused Example.two_replies

end PanZk.Bushel.LiveUpgrade
