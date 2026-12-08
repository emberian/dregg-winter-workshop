/-!
# Agent tool-call continuations: the resume rule

A model of `panzk-zkvm/src/agent_continuation.rs::verify_resume`. An agent's turn that calls a
tool stops as a `Form`: it pins the umem boundary the turn stopped at, the call's spec, the cell
the result goes to, and (optionally) the membrane circuit and the `Bounds` an action must stay
within. `resume` takes the tool's evidence and an optional membrane fill and returns the outcome,
or nothing.

The tool verifier, the membrane verifier, the hash that writes a cell and the capability table
are parameters (`World`): the theorems hold for every choice of them, so they say what the
resume rule itself guarantees, on top of whatever those verifiers guarantee.

* `resume_tool_verified`: an accepted resume carries evidence the tool verifier accepted for
  this form's spec and this form's digest.
* `resume_boundary_determined`: the next boundary is the form's boundary with the evidence's
  output written to the form's cell; the hidden-state commitment does not move.
* `resume_action_confined`: an accepted action is a verified fill of the form's membrane at the
  form's hidden state that the membrane accepted, and its debit is within the form's limit and
  within an unexpired, caveat-free capability the table gives the owner for the form's slot,
  target and operation; the only asset it moves is the form's.
* `resume_no_action_moves_nothing`, `resume_without_bounds_refuses_action`.
* `resume_channels_fixed_by_form`: two accepted resumes of one form, with any evidence and any
  fills, move the same asset and write the same cell of the same hidden state. What a tool
  returns chooses the written value and (through the agent) the debit, and nothing else.
-/

namespace PanZk.Bushel.AgentContinuation

/-- What a resumed turn may do with the agent's capability. -/
structure Bounds where
  slot : Nat
  target : Nat × Nat
  op : Nat
  asset : Nat
  maxSpend : Nat

/-- The capability the table gives for a slot, target and operation. -/
structure Grant where
  cap : Nat
  expiry : Nat
  caveats : Nat

/-- A suspended turn. `cMembrane` and `heap` are the two parts of its umem boundary. -/
structure Form (Digest Spec Vk : Type) where
  owner : Nat
  cMembrane : Digest
  heap : Digest
  spec : Spec
  cell : Nat × Nat
  membrane : Option Vk
  bounds : Option Bounds
  expiry : Option Nat

/-- The public statement of a membrane fill: the circuit, the hidden state it was filled at, and
the circuit's accept word and debit. -/
structure FillStmt (Digest Vk : Type) where
  vk : Vk
  cMembrane : Digest
  accept : Nat
  debit : Nat

/-- Everything the resume rule takes as given. -/
structure World (Digest Spec Evidence Vk Proof : Type) where
  formDigest : Form Digest Spec Vk → Digest
  toolVerifies : Spec → Digest → Evidence → Bool
  output : Evidence → Digest
  write : Digest → Nat × Nat → Digest → Digest
  fillVerifies : Vk → FillStmt Digest Vk → Proof → Bool
  invoke : Nat → Nat → Nat × Nat → Nat → Option Grant

/-- What an accepted resume does. -/
structure Outcome (Digest : Type) where
  cMembrane : Digest
  heap : Digest
  debit : Nat
  asset : Option Nat

variable {Digest Spec Evidence Vk Proof : Type} [DecidableEq Digest] [DecidableEq Vk]

/-- The form has not expired at era `now`. -/
def live (f : Form Digest Spec Vk) (now : Nat) : Bool :=
  match f.expiry with
  | none => true
  | some e => decide (now ≤ e)

/-- The check of an action against the form and the capability table: the debit it may make. -/
def actionDebit (W : World Digest Spec Evidence Vk Proof) (f : Form Digest Spec Vk)
    (a : FillStmt Digest Vk × Proof) (now : Nat) : Option (Nat × Nat) :=
  match f.membrane, f.bounds with
  | some vk, some b =>
    if a.1.vk = vk ∧ a.1.cMembrane = f.cMembrane ∧ W.fillVerifies vk a.1 a.2 = true ∧ a.1.accept = 1
        ∧ a.1.debit ≤ b.maxSpend then
      match W.invoke f.owner b.slot b.target b.op with
      | some g =>
        if a.1.debit ≤ g.cap ∧ now ≤ g.expiry ∧ g.caveats = 0 then some (a.1.debit, b.asset) else none
      | none => none
    else none
  | _, _ => none

/-- `verify_resume`. -/
def resume (W : World Digest Spec Evidence Vk Proof) (f : Form Digest Spec Vk) (ev : Evidence)
    (act : Option (FillStmt Digest Vk × Proof)) (now : Nat) : Option (Outcome Digest) :=
  if live f now = true ∧ W.toolVerifies f.spec (W.formDigest f) ev = true then
    let heap := W.write f.heap f.cell (W.output ev)
    match act with
    | none => some ⟨f.cMembrane, heap, 0, none⟩
    | some a =>
      match actionDebit W f a now with
      | some (debit, asset) => some ⟨f.cMembrane, heap, debit, some asset⟩
      | none => none
  else none

variable (W : World Digest Spec Evidence Vk Proof) (f : Form Digest Spec Vk)

theorem resume_tool_verified {ev act now o} (h : resume W f ev act now = some o) :
    W.toolVerifies f.spec (W.formDigest f) ev = true := by
  unfold resume at h
  split at h
  · rename_i hc; exact hc.2
  · cases h

theorem resume_boundary_determined {ev act now o} (h : resume W f ev act now = some o) :
    o.cMembrane = f.cMembrane ∧ o.heap = W.write f.heap f.cell (W.output ev) := by
  unfold resume at h
  split at h
  · cases act with
    | none => simp at h; subst h; exact ⟨rfl, rfl⟩
    | some a =>
      simp only at h
      split at h
      · simp at h; subst h; exact ⟨rfl, rfl⟩
      · cases h
  · cases h

theorem actionDebit_confined {a now debit asset} (h : actionDebit W f a now = some (debit, asset)) :
    ∃ vk b g, f.membrane = some vk ∧ f.bounds = some b ∧ a.1.vk = vk ∧ a.1.cMembrane = f.cMembrane
      ∧ W.fillVerifies vk a.1 a.2 = true ∧ a.1.accept = 1
      ∧ W.invoke f.owner b.slot b.target b.op = some g
      ∧ debit = a.1.debit ∧ debit ≤ b.maxSpend ∧ debit ≤ g.cap ∧ now ≤ g.expiry ∧ g.caveats = 0
      ∧ asset = b.asset := by
  unfold actionDebit at h
  split at h
  · rename_i vk b hm hb
    split at h
    · rename_i hc
      split at h
      · rename_i g hg
        split at h
        · rename_i hgc
          simp at h
          obtain ⟨hd, ha⟩ := h
          exact ⟨vk, b, g, hm, hb, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hg, hd.symm,
            hd ▸ hc.2.2.2.2, hd ▸ hgc.1, hgc.2.1, hgc.2.2, ha.symm⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- An accepted action is inside the form's membrane, the form's limit and the owner's capability. -/
theorem resume_action_confined {ev a now o} (h : resume W f ev (some a) now = some o) :
    ∃ vk b g, f.membrane = some vk ∧ f.bounds = some b ∧ a.1.vk = vk ∧ a.1.cMembrane = f.cMembrane
      ∧ W.fillVerifies vk a.1 a.2 = true ∧ a.1.accept = 1
      ∧ W.invoke f.owner b.slot b.target b.op = some g
      ∧ o.debit = a.1.debit ∧ o.debit ≤ b.maxSpend ∧ o.debit ≤ g.cap ∧ now ≤ g.expiry ∧ g.caveats = 0
      ∧ o.asset = some b.asset := by
  unfold resume at h
  split at h
  · simp only at h
    split at h
    · rename_i debit asset hd
      simp at h; subst h
      obtain ⟨vk, b, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
        actionDebit_confined W f hd
      exact ⟨vk, b, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by simp [h13]⟩
    · cases h
  · cases h

/-- Without an action nothing is debited and no asset moves. -/
theorem resume_no_action_moves_nothing {ev now o} (h : resume W f ev none now = some o) :
    o.debit = 0 ∧ o.asset = none := by
  unfold resume at h
  split at h
  · simp at h; subst h; exact ⟨rfl, rfl⟩
  · cases h

/-- A form that pins no bounds takes no action, whatever the fill and its proof. -/
theorem resume_without_bounds_refuses_action {ev a now} (hb : f.bounds = none) :
    resume W f ev (some a) now = none := by
  have : actionDebit W f a now = none := by
    unfold actionDebit
    split
    · rename_i h; rw [hb] at h; cases h
    · rfl
  unfold resume
  split
  · simp [this]
  · rfl

/-- Two accepted resumes of one form move the same asset, keep the same hidden state and write
the same cell: the evidence and the fill choose only the written value and the debit. -/
theorem resume_channels_fixed_by_form {ev ev' a a' now now' o o'}
    (h : resume W f ev (some a) now = some o) (h' : resume W f ev' (some a') now' = some o') :
    o.asset = o'.asset ∧ o.cMembrane = o'.cMembrane
      ∧ o.heap = W.write f.heap f.cell (W.output ev) ∧ o'.heap = W.write f.heap f.cell (W.output ev') := by
  obtain ⟨_, b, _, _, hb, _, _, _, _, _, _, _, _, _, _, ha⟩ := resume_action_confined W f h
  obtain ⟨_, b', _, _, hb', _, _, _, _, _, _, _, _, _, _, ha'⟩ := resume_action_confined W f h'
  have hbb : b = b' := by rw [hb] at hb'; exact Option.some.inj hb'
  have hm := resume_boundary_determined W f h
  have hm' := resume_boundary_determined W f h'
  exact ⟨by rw [ha, ha', hbb], by rw [hm.1, hm'.1], hm.2, hm'.2⟩

end PanZk.Bushel.AgentContinuation
