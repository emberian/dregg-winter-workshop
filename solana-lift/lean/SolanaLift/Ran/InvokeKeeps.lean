-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Ran.InvokeSizes
import SolanaLift.Ran.Step
import SolanaLift.Ran.Defs
import Dsig.Tooth

/-!
# What a function of the runtime leaves of the memory

In the older layout no function of the runtime moves or resizes a region: each asks first whether there is room for what it writes, and writes no more. `Safe x R`: a run of `x` that goes through leaves the memory laid out as
`L`, and of what it sees beside the machine nothing but the transaction and the allocator's mark is another (`Held`); of its result `R` holds. `handler_one`: so it is of every function of the runtime, the invocations among them.
-/

namespace SolanaLift.Ran
open Svm Svm.Sys SolanaLift.Layout
open Cpi (exec Shape)

set_option autoImplicit false

/-- The state is laid out as `L`, and sees what `e₀` has but for the transaction and the allocator's mark. -/
structure Held (L : Memory) (e₀ : InvokeCtx) (s : SysState) : Prop where
  flat : s.memCfg.vasAdjust = false
  shape : Shape s.vm.mem { L with resizeDelta := s.vm.mem.resizeDelta }
  ctx : ∃ h t, s.ctx = { e₀ with heapSz := h, txn := t }

/-- From any such state, `x` comes to one when it goes through, with `R` of its result. -/
def Safe (L : Memory) (e₀ : InvokeCtx) {α : Type} (x : SysM α) (R : α → Prop) : Prop :=
  ∀ s a s', Held L e₀ s → exec x s = (.ok a, s') → Held L e₀ s' ∧ R a

theorem Held.mem {L : Memory} {e₀ : InvokeCtx} {s : SysState} (h : Held L e₀ s) {m : Memory} (k : Shape m s.vm.mem) (s' : SysState) (hm : s'.vm.mem = m) (hc : s'.ctx = s.ctx) (hf : s'.memCfg = s.memCfg) : Held L e₀ s' := by
  have q := h.shape
  refine ⟨by rw [hf]; exact h.flat, ?_, by rw [hc]; exact h.ctx⟩
  rw [hm]
  exact ⟨k.rodata.trans q.rodata, k.stack.trans q.stack, k.heap.trans q.heap, k.input.trans q.input, rfl⟩

theorem Held.size {L : Memory} {e₀ : InvokeCtx} {s : SysState} (h : Held L e₀ s) (r : RegionId) : (s.vm.mem.bytes r).size = (L.bytes r).size :=
  (h.shape.size r).trans (by cases r <;> rfl)

namespace Safe
variable {L : Memory} {e₀ : InvokeCtx} {α β γ : Type} {R : α → Prop} {Q : β → Prop}

theorem mono {x : SysM α} {R' : α → Prop} (h : Safe L e₀ x R) (w : ∀ a, R a → R' a) : Safe L e₀ x R' := fun s a s' i e => ⟨(h s a s' i e).1, w a (h s a s' i e).2⟩
theorem any {x : SysM α} (h : Safe L e₀ x R) : Safe L e₀ x fun _ => True := h.mono fun _ _ => trivial
theorem pure {a : α} (h : R a) : Safe L e₀ (Pure.pure a : SysM α) R := fun s b s' i e => by cases e; exact ⟨i, h⟩
theorem throw (e : Halt SyscallErr) : Safe L e₀ (MonadExcept.throw e : SysM α) R := fun _ _ _ _ e => by cases e
theorem fail (e : SyscallErr) : Safe L e₀ (Sys.fail e : SysM α) R := throw _

theorem bind {x : SysM α} {f : α → SysM β} (h : Safe L e₀ x R) (hf : ∀ a, R a → Safe L e₀ (f a) Q) : Safe L e₀ (x >>= f) Q := fun s b s' i e => by
  obtain ⟨a, s₁, e1, e2⟩ := Cpi.Kept.ok_bind e
  obtain ⟨i1, r⟩ := h s a s₁ i e1
  exact hf a r s₁ b s' i1 e2

theorem fail_bind (e : SyscallErr) (f : α → SysM β) : Safe L e₀ ((Sys.fail e : SysM α) >>= f) Q := fun _ _ _ _ e => by cases e
theorem throw_bind (e : Halt SyscallErr) (f : α → SysM β) : Safe L e₀ ((MonadExcept.throw e : SysM α) >>= f) Q := fun _ _ _ _ e => by cases e
theorem ite {c : Prop} [Decidable c] {x y : SysM α} (h : c → Safe L e₀ x R) (h' : ¬ c → Safe L e₀ y R) : Safe L e₀ (if c then x else y) R := by
  split
  · exact h ‹_›
  · exact h' ‹_›

theorem forIn_list (xs : List γ) (init : β) (f : γ → β → SysM (ForInStep β)) (h0 : Q init) (h : ∀ x ∈ xs, ∀ b, Q b → Safe L e₀ (f x b) fun r => match r with | .done b => Q b | .yield b => Q b) : Safe L e₀ (forIn xs init f) Q := by
  induction xs generalizing init with
  | nil => exact pure h0
  | cons x rest ih =>
    rw [List.forIn_cons]
    refine bind (h x (List.mem_cons_self ..) init h0) fun r q => ?_
    cases r with
    | done b => exact pure q
    | yield b => exact ih b q fun x m => h x (List.mem_cons_of_mem _ m)

theorem forIn_range (r : Std.Legacy.Range) (init : β) (f : Nat → β → SysM (ForInStep β)) (h0 : Q init) (h : ∀ x b, Q b → Safe L e₀ (f x b) fun r => match r with | .done b => Q b | .yield b => Q b) : Safe L e₀ (forIn r init f) Q := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact forIn_list _ _ _ h0 fun x _ => h x

theorem forIn_array (xs : Array γ) (init : β) (f : γ → β → SysM (ForInStep β)) (h0 : Q init) (h : ∀ x ∈ xs, ∀ b, Q b → Safe L e₀ (f x b) fun r => match r with | .done b => Q b | .yield b => Q b) : Safe L e₀ (forIn xs init f) Q := by
  rw [← Array.forIn_toList]; exact forIn_list _ _ _ h0 fun x m => h x (by simpa using m)

theorem forIn'_range (r : Std.Legacy.Range) (init : β) (f : (x : Nat) → x ∈ r → β → SysM (ForInStep β)) (h0 : Q init) (h : ∀ x m b, Q b → Safe L e₀ (f x m b) fun r => match r with | .done b => Q b | .yield b => Q b) : Safe L e₀ (forIn' r init f) Q := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have go : ∀ (xs : List Nat) (init : β) (f : (x : Nat) → x ∈ xs → β → SysM (ForInStep β)), Q init → (∀ x m b, Q b → Safe L e₀ (f x m b) fun r => match r with | .done b => Q b | .yield b => Q b) → Safe L e₀ (forIn' xs init f) Q := by
    intro xs
    induction xs with
    | nil => intro i f h0 _; exact pure h0
    | cons x rest ih =>
      intro i f h0 h
      rw [List.forIn'_cons]
      refine bind (h x _ i h0) fun r q => ?_
      cases r with
      | done b => exact pure q
      | yield b => exact ih b _ q fun x m => h x _
  exact go _ _ _ h0 fun x m => h x _

/-! ### What only looks -/

theorem same {x : SysM α} (h : ∀ s a s', exec x s = (.ok a, s') → s' = at_ s s'.vm.cu s.ctx.txn s.vm.mem) : Safe L e₀ x fun _ => True := fun s a s' i e => by
  have k := h s a s' e
  exact ⟨i.mem (.refl _) s' (by rw [k]; rfl) (by rw [k]; rfl) (by rw [k]; rfl), trivial⟩

theorem quiet {x : SysM α} (h : Quiet x) : Safe L e₀ x fun _ => True := same h

theorem setR0 (n : Nat) : Safe L e₀ (Sys.setR0 n) fun _ => True := fun s a s' i e => by cases e; exact ⟨i.mem (.refl _) _ rfl rfl rfl, trivial⟩
theorem charge (n : Nat) : Safe L e₀ (Sys.charge n) fun _ => True := quiet (.charge n)
theorem chargeMemOp (n : Nat) : Safe L e₀ (Sys.chargeMemOp n) fun _ => True := charge _
theorem checkAlign : Safe L e₀ Sys.checkAlign fun _ => True := quiet .checkAlign
theorem getMem : Safe L e₀ Sys.getMem fun _ => True := quiet .getMem
theorem ld (va al n : Nat) : Safe L e₀ (Sys.ld va al n) fun _ => True := quiet (Quiet.ld _ _ _)
theorem sliceLd (va al n : Nat) : Safe L e₀ (Sys.sliceLd va al n) fun _ => True := quiet (Quiet.sliceLd _ _ _)
theorem readBytes (l : Loc) (n : Nat) : Safe L e₀ (Sys.readBytes l n) fun b => b.size ≤ n := fun s a s' i e => by
  obtain ⟨rfl, h⟩ := Cpi.Kept.readBytes_size e; exact ⟨i, h⟩
theorem readSlice (l : Option Loc) (n : Nat) : Safe L e₀ (Sys.readSlice l n) fun _ => True := quiet (Quiet.readSlice _ _)
theorem readSliceDescs (va n : Nat) (m : Option (Nat × SyscallErr)) : Safe L e₀ (Sys.readSliceDescs va n m) fun _ => True := quiet (Quiet.readSliceDescs _ _ _)
theorem readDescBytes (d : SliceDesc) : Safe L e₀ (Sys.readDescBytes d) fun _ => True := quiet (.readDescBytes d)
theorem pubkeyOf (b : ByteArray) : Safe L e₀ (Sys.pubkeyOf b) fun _ => True := quiet (.pubkeyOf b)
theorem readPubkey (l : Loc) : Safe L e₀ (Sys.readPubkey l) fun _ => True := quiet (.readPubkey l)
theorem loadU64 (l : Loc) : Safe L e₀ (Sys.loadU64 l) fun _ => True := bind getMem fun _ _ => pure trivial
theorem readSerialized (l : Option Loc) (n : Nat) : Safe L e₀ (Sys.readSerialized l n) fun _ => True := by
  unfold Sys.readSerialized
  cases l with
  | none => exact pure trivial
  | some l => exact bind getMem fun _ _ => pure trivial

/-- What the call sees is `e₀`, but for the transaction and the mark. -/
def Ctx (e₀ c : InvokeCtx) : Prop := ∃ h t, c = { e₀ with heapSz := h, txn := t }

theorem getCtx : Safe L e₀ Sys.getCtx (Ctx e₀) := fun s a s' i e => by cases e; exact ⟨i, i.ctx⟩
theorem get_ {f : SysState → SysM β} (h : ∀ s, Held L e₀ s → Safe L e₀ (f s) Q) : Safe L e₀ ((get : SysM SysState) >>= f) Q := fun s b s' i e => h s i s b s' i e
theorem getMem_ {f : Memory → SysM β} (h : ∀ m : Memory, (∀ r, (m.bytes r).size = (L.bytes r).size) → Safe L e₀ (f m) Q) : Safe L e₀ (Sys.getMem >>= f) Q := fun s b s' i e => h _ i.size s b s' i e

theorem modifyCtx {f : InvokeCtx → InvokeCtx} (h : ∀ c, Ctx e₀ c → Ctx e₀ (f c)) : Safe L e₀ (Sys.modifyCtx f) fun _ => True := fun s a s' i e => by
  cases e; exact ⟨⟨i.flat, i.shape, h _ i.ctx⟩, trivial⟩

theorem liftTxn (f : TxnCtx → Except InstrError TxnCtx) : Safe L e₀ (Sys.liftTxn f) fun _ => True := by
  unfold Sys.liftTxn
  refine bind getCtx fun c _ => ?_
  split
  · exact modifyCtx fun c ⟨h, t, e⟩ => by subst e; exact ⟨h, _, rfl⟩
  · exact fail _

/-! ### Places to write -/

theorem fit_ {s : SysState} (i : Held L e₀ s) {l : Loc} {n : Nat} (h : 0 < n → l.off + n ≤ (s.vm.mem.bytes l.region).size) : Fits L l n := by
  by_cases n0 : n = 0
  · exact .inl n0
  · exact .inr (by rw [← i.size]; exact h (by omega))

theorem st (va al n : Nat) : Safe L e₀ (Sys.st va al n) fun l => n ≤ longMax ∧ Fits L l n := fun s l s' i e => by
  have big : n ≤ longMax := by
    unfold Sys.st at e
    split at e
    · obtain ⟨_, _, e, _⟩ := Cpi.Kept.ok_bind e; cases e
    · omega
  obtain ⟨rfl, t⟩ := Cpi.Kept.st_ok i.flat e
  exact ⟨i, big, fit_ i fun n0 => Cpi.Kept.translate_fits n0 t⟩

theorem touchSt (va n : Nat) : Safe L e₀ (Sys.touchSt va n) fun _ => True := fun s a s' i e => by
  rw [Cpi.Kept.touchSt_ok i.flat e]; exact ⟨i, trivial⟩

/-- There is room for `n` bytes at the place, if there is one. -/
def Fit (L : Memory) (n : Nat) (o : Option Loc) : Prop := n ≤ longMax ∧ ∀ l, o = some l → Fits L l n

theorem sliceSt (va al n : Nat) : Safe L e₀ (Sys.sliceSt va al n) (Fit L n) := by
  unfold Sys.sliceSt
  exact ite (fun _ => fail_bind _ _) fun _ => ite (fun _ => pure ⟨by omega, fun _ h => by cases h⟩) fun _ => bind (st _ _ _) fun l h => pure ⟨h.1, fun _ e => by cases e; exact h.2⟩

/-- Each of the places has room for what was asked for it. -/
def Fit_ (L : Memory) : List Query → List (Option Loc) → Prop
  | [], [] => True
  | q :: qs, o :: os => Fit L q.sz o ∧ Fit_ L qs os
  | _, _ => False

theorem fit_snoc : ∀ (qs : List Query) (os : List (Option Loc)) (q : Query) (o : Option Loc), Fit_ L qs os → Fit L q.sz o → Fit_ L (qs ++ [q]) (os ++ [o])
  | [], [], _, _, _, h => ⟨h, trivial⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: qs, _ :: os, q, o, h, h' => ⟨h.1, fit_snoc qs os q o h.2 h'⟩

theorem locs (qs : List Query) : ∀ (pre : List Query) (xs : Array (Option Loc × Nat)), Fit_ L pre (xs.toList.map (·.1)) →
    Safe L e₀ (forIn qs xs fun q r => do
      let l ← if q.isSlice then Sys.sliceSt q.vaddr q.align q.sz else some <$> Sys.st q.vaddr q.align q.sz
      Pure.pure (.yield (r.push (l, q.sz)))) fun xs => Fit_ L (pre ++ qs) (xs.toList.map (·.1)) := by
  induction qs with
  | nil => intro pre xs h; rw [List.append_nil]; exact pure h
  | cons q qs ih =>
    intro pre xs h
    rw [List.forIn_cons]
    refine bind (R := fun r => ∃ l, r = .yield (xs.push (l, q.sz)) ∧ Fit L q.sz l) (ite (fun _ => bind (sliceSt _ _ _) fun l h => pure ⟨_, rfl, h⟩) fun _ => ?_) fun r h' => ?_
    · rw [map_eq_pure_bind]; exact bind (bind (Q := Fit L q.sz) (st _ _ _) fun l h => pure ⟨h.1, fun _ e => by cases e; exact h.2⟩) fun l h => pure ⟨_, rfl, h⟩
    · obtain ⟨l, rfl, hl⟩ := h'
      have := ih (pre ++ [q]) (xs.push (l, q.sz)) (by simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]; exact fit_snoc _ _ _ _ h hl)
      rwa [List.append_assoc] at this

theorem translateMut (qs : List Query) : Safe L e₀ (Sys.translateMut qs) (Fit_ L qs) := by
  unfold Sys.translateMut
  refine bind (R := fun _ => True) (forIn_list _ _ _ trivial fun q _ _ _ => ite (fun _ => bind (touchSt _ _) fun _ _ => pure trivial) fun _ => pure trivial) fun _ _ => ?_
  refine bind (R := fun xs : Array (Option Loc × Nat) => Fit_ L qs (xs.toList.map (·.1))) (locs qs [] #[] trivial) fun xs h => ?_
  refine bind (R := fun _ => True) (forIn_array _ _ _ trivial fun x _ _ _ => ?_) fun _ _ => pure h
  obtain ⟨li, i⟩ := x
  refine bind (R := fun _ => True) (forIn_array _ _ _ trivial fun y _ _ _ => ?_) fun _ _ => pure trivial
  split
  · exact ite (fun _ => fail_bind _ _) fun _ => pure trivial
  · exact pure trivial

/-- Installing a fixed memory preserves the layout independently of the incoming resize counter. -/
theorem setMem_store (m : Memory) (h : Shape m { L with resizeDelta := m.resizeDelta }) :
    Safe L e₀ (Sys.setMem m) fun _ => True := fun s a s' i e => by
  cases e
  exact ⟨⟨i.flat, h, i.ctx⟩, trivial⟩

/-- Every counter value works. A changed layout, by contrast, fails even on a fresh flat state. -/
theorem setMem_store_iff (m : Memory) :
    (Safe L e₀ (Sys.setMem m) fun _ => True) ↔ Shape m { L with resizeDelta := m.resizeDelta } := by
  refine ⟨fun safe => ?_, setMem_store m⟩
  let s : SysState := ⟨⟨⟨.replicate 16 0, 0, [], L⟩, 0⟩, e₀, ⟨false, false, false⟩⟩
  have held : Held L e₀ s := ⟨rfl, .refl L, e₀.heapSz, e₀.txn, rfl⟩
  exact (safe s () { s with vm := { s.vm with mem := m } } held rfl).1.shape

#tooth tooth_setMem_changed_heap : ∀ (L : Memory) (e₀ : InvokeCtx),
    ¬ Safe L e₀ (Sys.setMem { L with heap := L.heap.push 0 }) (fun _ => True) := by
  intro L e₀ safe
  have bad : (L.heap.push 0).size = L.heap.size := ((setMem_store_iff _).mp safe).heap
  simp at bad

#assert_std_axioms setMem_store setMem_store_iff tooth_setMem_changed_heap

theorem storeU64 (l : Loc) (v : Nat) : Safe L e₀ (Sys.storeU64 l v) fun _ => True := fun s a s' i e => by
  cases e; exact ⟨i.mem (Cpi.shape_store _ _ _ _) _ rfl rfl rfl, trivial⟩

theorem writeBytes {l : Loc} {n : Nat} (h : Fits L l n) (b : ByteArray) (k : b.size ≤ n) : Safe L e₀ (Sys.writeBytes l b) fun _ => True := fun s a s' i e => by
  rw [Cpi.Sim.writeBytes_run] at e
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  refine ⟨i.mem (m := Cpi.put s.vm.mem l b) ?_ _ rfl rfl rfl, trivial⟩
  by_cases b0 : b.size = 0
  · unfold Cpi.put
    rw [copy_empty _ _ _ b0]
    cases l.region with
    | input j =>
      refine { Shape.refl _ with input := ?_ }
      apply Array.ext_getElem?; intro k
      simp only [Memory.setBytes, Memory.bytes, Array.getElem?_map, Array.getElem?_modify]
      split
      · rename_i c; subst c; cases s.vm.mem.input[j]? <;> rfl
      · rfl
    | _ => exact .refl _
  · refine Shape.put ?_
    rw [i.size]
    rcases h with h | h <;> omega

theorem writeSlice {o : Option Loc} {n : Nat} (h : Fit L n o) (b : ByteArray) (k : b.size ≤ n) : Safe L e₀ (Sys.writeSlice o b) fun _ => True := by
  cases o with
  | none => exact pure trivial
  | some l => exact writeBytes (h.2 l rfl) b k

/-- One place. -/
theorem one {f : List (Option Loc) → SysM β} (va al n : Nat) (sl : Bool) (h : ∀ o, Fit L n o → Safe L e₀ (f [o]) Q) : Safe L e₀ (Sys.translateMut [{ vaddr := va, align := al, sz := n, isSlice := sl }] >>= f) Q :=
  bind (translateMut _) fun os k => by
    match os, k with
    | [o], k => exact h o k.1

end Safe
end SolanaLift.Ran
