-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.BlockLaneCheck
import Dreggference.Evm.SegSponge

/-!
# From a frame's published records to its memory and hash answers

`FrameMem.toAccess` puts a placeholder zero in every source-time column.
Balance on these rows would reject a second access to the same key. Fill
the checker columns, check the two multisets and the order, then forget
only the checker columns. `MemTable.check` checks these exact rows and the
range circuits against the very same table words.

This is a reference checker on the opened data. The route through compact
Keccak-f calls uses `MemTable.holds_of_calls` instead of replaying the sponge.
-/

namespace Dreggference.Evm.Seg
open Jaune Sym FrameMem Dsig.Piop.MemCheck
set_option autoImplicit false

section
variable {K V : Type}

private theorem forgetSrc (s : Access K V → Nat) (c : Option V) (t : Nat)
    (xs : List (Access K V)) (f : Option V) :
    VChain c t (xs.map (withSrc s)) f → VChain c t xs f := by
  induction xs generalizing c t with
  | nil => exact id
  | cons x xs ih =>
    rintro ⟨read, time, rest⟩
    exact ⟨read, time, ih _ _ rest⟩

variable [DecidableEq K] [DecidableEq V]

/-- The checker's source times do not change any program read or write. -/
theorem valid_of_filled {init fin : List (K × V)} {xs : List (Access K V)}
    (h : Valid init (fillSrc xs) fin) : Valid init xs fin := by
  intro k
  obtain ⟨ys, perm, chain⟩ := h k
  rw [accOf_fillSrc] at perm
  obtain ⟨zs, hz, rfl⟩ := perm_map_exists _ _ _ perm
  exact ⟨zs, hz, forgetSrc _ _ _ _ _ chain⟩

/-- The two lists retain multiplicity, including repeated reads. -/
def checkAccesses (init : List (K × V)) (xs : List (Access K V)) (fin : List (K × V)) : Bool :=
  let rows := fillSrc xs
  decide (init.map Prod.fst).Nodup &&
    ((init.map fun (e : K × V) => (e.1, e.2, 0)) ++ rows.map fun (a : Access K V) => (a.key, a.wr, a.time)).isPerm
      ((rows.map fun (a : Access K V) => (a.key, a.rd, a.src)) ++ fillFin xs fin) &&
    rows.all fun a => decide (a.src < a.time)

/-- Exact on tables with unique boundary keys. In particular valid traces
with multiple accesses to one cell have accepting checker columns. -/
theorem checkAccesses_iff (init : List (K × V)) (xs : List (Access K V)) (fin : List (K × V)) :
    checkAccesses init xs fin = true ↔
      (init.map Prod.fst).Nodup ∧ (fin.map Prod.fst).Nodup ∧ Valid init xs fin := by
  simp only [checkAccesses, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff, List.all_eq_true]
  constructor
  · rintro ⟨⟨hi, bal⟩, ord⟩
    have he : finVals (fillFin xs fin) = fin := by simp [finVals, fillFin, Function.comp_def]
    have hv := valid_of_checks (acc := fillSrc xs) (fin := fillFin xs fin) hi bal ord
    rw [he] at hv
    exact ⟨hi, hv.2, valid_of_filled hv.1⟩
  · rintro ⟨hi, hf, hv⟩
    have hc := complete hi hf hv
    exact ⟨⟨hi, hc.1⟩, hc.2⟩
end

/-- The only free write field is the old value, by step and address.
Keep even a step with no accesses since it too advances the clock. -/
def fillWrites (old : Nat → Nat → Nat) : Nat → List (Step Nat) → List (Step Nat)
  | _, [] => []
  | i, s :: ss => { s with writes := s.writes.map fun r => (r.1, old i r.1, r.2.2) } ::
      fillWrites old (i+1) ss

theorem strip_fillWrites (old : Nat → Nat → Nat) (i : Nat) (ss : List (Step Nat)) :
    (fillWrites old i ss).map stripStep = ss.map stripStep := by
  induction ss generalizing i with
  | nil => rfl
  | cons s ss ih =>
    rw [fillWrites, List.map_cons, List.map_cons, ih]
    simp [stripStep, Function.comp_def]

namespace MemTable

def steps (tb : MemTable) (env : Env) (ps : List (Stage × SegPlan)) (old : Nat → Nat → Nat) :=
  fillWrites old 0 (ps.flatMap fun x => instSteps env x.1.base x.2 x.1.pubIo (tb.rv x))

def checkMemory (tb : MemTable) (env : Env) (ps : List (Stage × SegPlan)) (old : Nat → Nat → Nat) : Bool :=
  (tb.other.all fun a => decide (a.key.1 ≠ tb.frame)) &&
  (tb.init.all fun e => decide (e.1.1 = tb.frame → e.2 = 0)) &&
  checkAccesses tb.init
    (accs tb.t0 (frameOps (fun A => (tb.frame, A)) (tb.steps env ps old)) ++ tb.other) tb.fin

private theorem initial_zero (tb : MemTable) (h : ∀ e ∈ tb.init, e.1.1 = tb.frame → e.2 = 0)
    (A : Nat) : lookup tb.init (tb.frame, A) = none ∨ lookup tb.init (tb.frame, A) = some 0 := by
  unfold lookup
  cases he : tb.init.find? (·.1 = (tb.frame, A)) with
  | none => exact .inl rfl
  | some e =>
    have eq := List.find?_some he
    have key : e.1 = (tb.frame, A) := of_decide_eq_true eq
    exact .inr (congrArg some (h e (List.mem_of_find?_eq_some he) (congrArg Prod.fst key)))

theorem holds_of_memory {tb : MemTable} {env : Env} {ps : List (Stage × SegPlan)}
    {old : Nat → Nat → Nat} (hm : tb.checkMemory env ps old = true)
    (hk : ∀ x ∈ ps, KeccakReqs x.2 x.1.pubIo (tb.rv x)) : tb.Holds env ps := by
  simp only [checkMemory, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, checkAccesses_iff] at hm
  exact ⟨⟨tb.steps env ps old, strip_fillWrites old 0 _, hm.2.2.2⟩, hm.1.1,
    initial_zero tb hm.1.2, hk⟩

/-- Coprocessor route. Every request uses its own published fields and
reads precisely the values used to generate the checked memory rows. -/
theorem holds_of_calls {tb : MemTable} {env : Env} {ps : List (Stage × SegPlan)}
    {old : Nat → Nat → Nat} (hm : tb.checkMemory env ps old = true)
    (calls : ∀ x ∈ ps, ∀ j, j < x.2.spec.nr →
      let msg := reqBytes x.2 x.1.pubIo (tb.rv x) j
      let ans := reqAnswer x.2 x.1.pubIo j
      ans.length = 4 ∧ ∃ w, (spongeKey (PanZk.Keccak.Keccak256Slab.k256Blocks msg.length)).Sat
        (ans ++ rateWords msg) w) : tb.Holds env ps :=
  holds_of_memory hm fun x hx => keccakReqs_of_calls (calls x hx)

/-- Replay route. Bound work on untrusted lengths before expanding any
ranges, including those expanded in `instSteps`. -/
def check (tb : MemTable) (env : Env) (ps : List (Stage × SegPlan)) (old : Nat → Nat → Nat)
    (maxBytes : Nat) : Bool :=
  (ps.all fun x => (List.range x.2.spec.nr).all fun j =>
    decide (pubNat x.1.pubIo (x.2.spec.nrb + x.2.spec.nr + j) ≤ maxBytes)) &&
  tb.checkMemory env ps old &&
  ps.all fun x => checkReqs x.2 x.1.pubIo (tb.rv x)

theorem check_sound {tb : MemTable} {env : Env} {ps : List (Stage × SegPlan)}
    {old : Nat → Nat → Nat} {maxBytes : Nat} (ok : tb.check env ps old maxBytes = true) :
    tb.Holds env ps := by
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨_, hm⟩, hk⟩ := ok
  exact holds_of_memory hm fun x hx => checkReqs_sound (List.all_eq_true.mp hk x hx)

end MemTable

/-- From the block's one extraction, membership and the table checks to
every lifted memory read and every EVM range answer of the frame. -/
theorem checked_frame_mems {cls : BlockKeys.Members} (batch : BlockKeys.Proved cls)
    {k : KeyFrame} (covered : BlockKeys.checkFrame cls k = true)
    {s : Stage} {rest : List Stage} (key : k.key = .segs (s :: rest))
    {env : Env} (chain : SegChain k.feats k.code env (s :: rest))
    (zero : env.mem s.base = fun _ => 0) {ps : List (Stage × SegPlan)}
    (plan : planned k.feats k.code (s :: rest) = some ps)
    {old : Nat → Nat → Nat} {maxBytes : Nat} (ok : k.mtab.check env ps old maxBytes = true) :
    MemsOk k.feats k.code env (s :: rest) := by
  exact chain_memsOk (BlockKeys.checked_segments batch covered key) chain zero plan (MemTable.check_sound ok)

#tooth read_after_write :
    let start := [((2, 32), 0)]
    let stop := [((2, 32), 17)]
    let write : Access (Nat × Nat) Nat := ⟨(2,32), 2, 0, 0, 17⟩
    let read : Access (Nat × Nat) Nat := ⟨(2,32), 3, 0, 17, 17⟩
    checkAccesses start [write, read] stop = true ∧
    checkAccesses start [write, {read with rd := 0}] stop = false ∧
    checkAccesses start [write, read, read] stop = false := by decide

#assert_std_axioms valid_of_filled checkAccesses_iff strip_fillWrites MemTable.holds_of_calls
  MemTable.check_sound checked_frame_mems read_after_write
end Dreggference.Evm.Seg
