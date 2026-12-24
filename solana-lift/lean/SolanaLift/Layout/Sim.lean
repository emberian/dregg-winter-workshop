-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Cut

/-!
# Two runs of one syscall, over the one buffer and over regions

`Rel P s t`: the states of a program under the older layout, `s`, and under today's, `t`: all is equal but the input, which `t` has cut into regions. `Sim s t x y R`: from there `y` over the regions either stops
at an address that is in no region (`Strays`), or does what `x` does over the buffer: both go on, with results related by `R`, in states so related again, or both stop with the same error.

`Step` is what such a piece of a syscall keeps: whose turn it is, which region may be written, what those have that may not, and how much longer the regions are than what was counted for them.
-/

namespace SolanaLift.Layout
open Svm Svm.Sys
open Cpi (exec)

set_option autoImplicit false

/-! ## What a step over the regions keeps -/

/-- All the bytes of the regions. -/
def total (m : Memory) : Nat := (m.input.toList.map (·.data.size)).sum

/-- `m'` comes of `m` by writes where that is allowed, and by regions that grew. -/
structure Grown (m m' : Memory) : Prop where
  count : m'.input.size = m.input.size
  parts : ∀ (i : Nat) (r : InputRegion), m.input[i]? = some r → ∃ r' : InputRegion, m'.input[i]? = some r' ∧ r'.writable = r.writable ∧ r.data.size ≤ r'.data.size ∧ (r.writable = false → r'.data = r.data)
  tally : m'.resizeDelta - total m' = m.resizeDelta - total m
  stack : m'.stack.size = m.stack.size
  heap : m'.heap.size = m.heap.size
  rodata : m'.rodata = m.rodata
  /-- A region grows as long as the transaction may. -/
  cap : m.resizeDelta ≤ maxAccountDataGrowthPerTxn → m'.resizeDelta ≤ maxAccountDataGrowthPerTxn
  /-- And no further than an account may. -/
  bound : ∀ (i : Nat) (r r' : InputRegion), m.input[i]? = some r → m'.input[i]? = some r' → r'.data.size = r.data.size ∨ r'.data.size ≤ accSzMax

namespace Grown

theorem refl (m : Memory) : Grown m m := ⟨rfl, fun _ r h => ⟨r, h, rfl, Nat.le_refl _, fun _ => rfl⟩, rfl, rfl, rfl, rfl, id, fun i r r' h h' => by rw [h] at h'; cases h'; exact .inl rfl⟩

theorem trans {a b c : Memory} (h : Grown a b) (g : Grown b c) : Grown a c :=
  ⟨g.count.trans h.count, fun i r hr => by
    obtain ⟨r1, h1, w1, s1, d1⟩ := h.parts i r hr
    obtain ⟨r2, h2, w2, s2, d2⟩ := g.parts i r1 h1
    exact ⟨r2, h2, w2.trans w1, Nat.le_trans s1 s2, fun e => (d2 (w1.trans e)).trans (d1 e)⟩,
    g.tally.trans h.tally, g.stack.trans h.stack, g.heap.trans h.heap, g.rodata.trans h.rodata, fun c => g.cap (h.cap c), fun i r r' hr hr' => by
      obtain ⟨r1, h1, -⟩ := h.parts i r hr
      rcases g.bound i r1 r' h1 hr' with x | x
      · rw [x]; exact h.bound i r r1 hr h1
      · exact .inr x⟩

theorem fits {a b : Memory} (h : Grown a b) {l : Loc} {n : Nat} (f : Fits a l n) : Fits b l n := by
  rcases f with f | f
  · exact .inl f
  · by_cases n0 : n = 0
    · exact .inl n0
    refine .inr (Nat.le_trans f ?_)
    cases hr : l.region with
    | unmapped => exact Nat.le_refl _
    | rodata => exact Nat.le_of_eq (congrArg ByteArray.size h.rodata.symm)
    | stack => exact Nat.le_of_eq h.stack.symm
    | heap => exact Nat.le_of_eq h.heap.symm
    | input i =>
      cases e : a.input[i]? with
      | none => simp [Memory.bytes, e]
      | some r => obtain ⟨r', h1, _, h2, _⟩ := h.parts i r e; rw [bytes_input e, bytes_input h1]; exact h2

end Grown

theorem sum_set {r r' : InputRegion} : ∀ (l : List InputRegion) (i : Nat), l[i]? = some r → ((l.set i r').map (·.data.size)).sum + r.data.size = (l.map (·.data.size)).sum + r'.data.size
  | [], _, h => by cases h
  | x :: l, 0, h => by cases h; simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; omega
  | x :: l, i + 1, h => by
    have := sum_set (r' := r') l i (by simpa using h)
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega

theorem total_set (m : Memory) {i : Nat} {r r' : InputRegion} (h : m.input[i]? = some r) :
    (((m.input.toList.set i r').map (·.data.size)).sum : Nat) + r.data.size = total m + r'.data.size :=
  sum_set _ _ (by rw [Array.getElem?_toList]; exact h)

theorem grown_grow (m : Memory) (c : MemCfg) (va : U64) (n : Nat) : Grown m (m.growForWrite c va n) := by
  unfold Memory.growForWrite
  split
  · exact .refl _
  · dsimp only
    split
    · exact .refl _
    · rename_i x hx
      split
      · exact .refl _
      · split
        · exact .refl _
        · split
          · exact .refl _
          · rename_i gw g
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false] at gw
            refine ⟨by simp, fun i r h => ?_, ?_, rfl, rfl, rfl, fun c => by show m.resizeDelta + _ ≤ _; omega, fun i r r' h h' => ?_⟩
            · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
              split
              · rename_i e; subst e
                rw [hx] at h; cases h
                rw [ite_eq_left (Array.getElem?_eq_some_iff.1 hx).1]
                exact ⟨_, rfl, rfl, by simp only [ByteArray.size_append]; omega, fun e => by rw [gw.1] at e; cases e⟩
              · exact ⟨r, h, rfl, Nat.le_refl _, fun _ => rfl⟩
            · have := total_set m (r' := { x with data := x.data ++ Bytes.zeros (min (min x.addressSpaceReserved accSzMax) (x.data.size + ((maxAccountDataGrowthPerTxn : Int) - m.resizeDelta).toNat) - x.data.size) }) hx
              simp only [total, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds] at this ⊢
              simp only [ByteArray.size_append, Path.zeros_size] at this
              omega
            · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h'
              split at h'
              · rename_i e; subst e
                rw [ite_eq_left (Array.getElem?_eq_some_iff.1 hx).1] at h'
                cases h'
                right
                simp only [ByteArray.size_append, Path.zeros_size]; omega
              · rw [h] at h'; cases h'; exact .inl rfl

/-- A write of as many bytes as there are, where that is allowed. -/
theorem grown_set (m : Memory) (r : RegionId) (D : ByteArray) (s : D.size = (m.bytes r).size) (w : ∀ i x, r = .input i → m.input[i]? = some x → x.writable = true) : Grown m (m.setBytes r D) := by
  cases r with
  | input i =>
    refine ⟨by simp [Memory.setBytes], fun j x hx => ?_, ?_, rfl, rfl, rfl, id, fun j x x' hx hx' => .inl ?_⟩
    · simp only [Memory.setBytes, Array.getElem?_modify, hx]
      split
      · rename_i e; subst e
        refine ⟨_, rfl, rfl, ?_, fun e => by rw [w _ _ rfl hx] at e; cases e⟩
        rw [bytes_input hx] at s; exact Nat.le_of_eq s.symm
      · exact ⟨x, rfl, rfl, Nat.le_refl _, fun _ => rfl⟩
    · show m.resizeDelta - (total _ : Int) = m.resizeDelta - total m
      congr 2
      unfold total
      congr 1
      apply List.ext_getElem (by simp [Memory.setBytes])
      intro k h1 h2
      simp only [Memory.setBytes, List.getElem_map, Array.getElem_toList, Array.getElem_modify]
      split
      · rename_i e; subst e
        have hk : i < m.input.size := by simpa using h2
        rw [s, bytes_input (Array.getElem?_eq_getElem hk)]
      · rfl
    · simp only [Memory.setBytes, Array.getElem?_modify, hx] at hx'
      split at hx'
      · rename_i e; subst e; cases hx'
        rw [bytes_input hx] at s; exact s
      · cases hx'; rfl
  | stack => exact ⟨rfl, fun _ r h => ⟨r, h, rfl, Nat.le_refl _, fun _ => rfl⟩, rfl, s, rfl, rfl, id, fun i r r' h h' => by rw [show (m.setBytes .stack D).input = m.input from rfl, h] at h'; cases h'; exact .inl rfl⟩
  | heap => exact ⟨rfl, fun _ r h => ⟨r, h, rfl, Nat.le_refl _, fun _ => rfl⟩, rfl, rfl, s, rfl, id, fun i r r' h h' => by rw [show (m.setBytes .heap D).input = m.input from rfl, h] at h'; cases h'; exact .inl rfl⟩
  | _ => exact .refl _

/-! ## Related states -/

/-- The two contexts of one instruction. Of the transaction only what the syscalls read but for the invocations: they never look at an account. -/
structure CtxSame (s t : InvokeCtx) : Prop where
  instr : s.instr = t.instr
  deprecated : s.isDeprecated = t.isDeprecated
  heapSz : s.heapSz = t.heapSz
  sysvars : s.sysvars = t.sysvars
  stakes : s.epochStakes = t.epochStakes
  features : ∀ x, x ≠ .virtual_address_space_adjustments → x ≠ .account_data_direct_mapping → s.features.active x = t.features.active x
  metas : s.accMetas = t.accMetas.map fun m => { m with regionIdx := none }
  keys : s.txn.keys = t.txn.keys
  returnData : s.txn.returnData = t.txn.returnData
  stack : s.txn.stack = t.txn.stack
  trace : s.txn.trace = t.txn.trace

structure Rel (P : Plan) (s t : SysState) : Prop where
  reg : s.vm.reg = t.vm.reg
  pc : s.vm.pc = t.vm.pc
  frames : s.vm.frames = t.vm.frames
  cu : s.vm.cu = t.vm.cu
  mem : Cut P s.vm.mem t.vm.mem
  lower : s.memCfg.lowerRodata = t.memCfg.lowerRodata
  gaps : s.memCfg.stackGaps = t.memCfg.stackGaps
  older : s.memCfg.vasAdjust = false
  ctx : CtxSame s.ctx t.ctx

/-- What becomes of the context of a syscall that invokes nothing. -/
def Still (c c' : InvokeCtx) : Prop := ∃ h rd, c' = { c with heapSz := h, txn := { c.txn with returnData := rd } }

theorem Still.refl (c : InvokeCtx) : Still c c := ⟨_, _, rfl⟩
theorem Still.trans {a b c : InvokeCtx} (h : Still a b) (g : Still b c) : Still a c := by
  obtain ⟨_, _, rfl⟩ := h; obtain ⟨_, _, rfl⟩ := g; exact ⟨_, _, rfl⟩

structure Step (s t s' t' : SysState) : Prop where
  sctx : Still s.ctx s'.ctx
  tctx : Still t.ctx t'.ctx
  scfg : s'.memCfg = s.memCfg
  tcfg : t'.memCfg = t.memCfg
  delta : s'.vm.mem.resizeDelta = s.vm.mem.resizeDelta
  grown : Grown t.vm.mem t'.vm.mem

theorem Step.refl (s t : SysState) : Step s t s t := ⟨.refl _, .refl _, rfl, rfl, rfl, .refl _⟩
theorem Step.trans {s t s' t' s'' t'' : SysState} (h : Step s t s' t') (g : Step s' t' s'' t'') : Step s t s'' t'' :=
  ⟨h.sctx.trans g.sctx, h.tctx.trans g.tctx, g.scfg.trans h.scfg, g.tcfg.trans h.tcfg, g.delta.trans h.delta, h.grown.trans g.grown⟩

/-! ## Two runs -/

/-- An access at an address that is in no region. -/
def Strays : Halt SyscallErr → Prop
  | .failed (.accessViolation ..) => True
  | _ => False

/-- From `s` and `t`, if they are related, `y` over the regions strays, or `x` over the buffer does the same. -/
def Sim (P : Plan) (s t : SysState) {α : Type} (x y : SysM α) (R : α → α → SysState → Prop) : Prop :=
  Rel P s t → match exec y t with
    | (.ok b, t') => ∃ a s', exec x s = (.ok a, s') ∧ Rel P s' t' ∧ Step s t s' t' ∧ R a b t'
    | (.error e, t') => Strays e ∨ ∃ s', exec x s = (.error e, s') ∧ Rel P s' t'

/-- The same result. -/
def Eqv {α : Type} : α → α → SysState → Prop := fun a b _ => a = b

namespace Sim
variable {P : Plan} {s t : SysState} {α β γ : Type} {R : α → α → SysState → Prop} {R' : β → β → SysState → Prop}

theorem pure {a b : α} (h : R a b t) : Sim P s t (Pure.pure a) (Pure.pure b) R := fun r => ⟨a, s, rfl, r, .refl _ _, h⟩
theorem same (a : α) : Sim P s t (Pure.pure a) (Pure.pure a) Eqv := pure rfl

theorem throw (e : Halt SyscallErr) : Sim P s t (MonadExcept.throw e : SysM α) (MonadExcept.throw e) R := fun r => .inr ⟨s, rfl, r⟩
theorem fail (e : SyscallErr) : Sim P s t (Sys.fail e : SysM α) (Sys.fail e) R := throw _

theorem bind {x y : SysM α} {f g : α → SysM β} (h : Sim P s t x y R) (hf : ∀ a b s' t', Step s t s' t' → R a b t' → Sim P s' t' (f a) (g b) R') : Sim P s t (x >>= f) (y >>= g) R' := by
  intro r
  have h := h r
  rw [Cpi.Sim.run_bind]
  split at h
  · rename_i b t' e
    obtain ⟨a, s', e', r', st, q⟩ := h
    have k := hf a b s' t' st q r'
    rw [e]
    dsimp only
    split at k
    · rename_i b' t'' e2
      obtain ⟨a', s'', e3, r'', st', q'⟩ := k
      rw [e2]
      exact ⟨a', s'', by rw [Cpi.Sim.run_bind, e']; exact e3, r'', st.trans st', q'⟩
    · rename_i e2 t'' e3
      rw [e3]
      rcases k with k | ⟨s'', e4, r''⟩
      · exact .inl k
      · exact .inr ⟨s'', by rw [Cpi.Sim.run_bind, e']; exact e4, r''⟩
  · rename_i e t' e1
    rw [e1]
    rcases h with h | ⟨s', e2, r'⟩
    · exact .inl h
    · exact .inr ⟨s', by rw [Cpi.Sim.run_bind, e2], r'⟩

/-- With the same result, once. -/
theorem then_ {x y : SysM α} {f g : α → SysM β} (h : Sim P s t x y Eqv) (hf : ∀ a s' t', Step s t s' t' → Sim P s' t' (f a) (g a) R') : Sim P s t (x >>= f) (y >>= g) R' :=
  bind h fun a b s' t' st e => by cases e; exact hf a s' t' st

theorem weaken {x y : SysM α} {R₂ : α → α → SysState → Prop} (h : Sim P s t x y R) (w : ∀ a b t', Grown t.vm.mem t'.vm.mem → R a b t' → R₂ a b t') : Sim P s t x y R₂ := by
  intro r
  have h := h r
  split at h
  · obtain ⟨a, s', e', r', st, q⟩ := h
    exact ⟨a, s', e', r', st, w _ _ _ st.grown q⟩
  · exact h

/-- What is known of related states may be used. -/
theorem using_ {x y : SysM α} (h : Rel P s t → Sim P s t x y R) : Sim P s t x y R := fun r => h r r

theorem ite {c : Prop} [Decidable c] {x x' y y' : SysM α} (h : c → Sim P s t x y R) (h' : ¬ c → Sim P s t x' y' R) : Sim P s t (if c then x else x') (if c then y else y') R := by
  split
  · exact h ‹_›
  · exact h' ‹_›

theorem fail_bind (e : SyscallErr) (f g : α → SysM β) : Sim P s t ((Sys.fail e : SysM α) >>= f) ((Sys.fail e : SysM α) >>= g) R' := fun r => .inr ⟨s, rfl, r⟩

theorem get_ {f g : SysState → SysM β} (h : Rel P s t → Sim P s t (f s) (g t) R') : Sim P s t ((get : SysM SysState) >>= f) ((get : SysM SysState) >>= g) R' := using_ h
theorem getCtx_ {f g : InvokeCtx → SysM β} (h : Rel P s t → Sim P s t (f s.ctx) (g t.ctx) R') : Sim P s t (Sys.getCtx >>= f) (Sys.getCtx >>= g) R' := using_ h
theorem getMem_ {f g : Memory → SysM β} (h : Rel P s t → Sim P s t (f s.vm.mem) (g t.vm.mem) R') : Sim P s t (Sys.getMem >>= f) (Sys.getMem >>= g) R' := using_ h

theorem forIn_list (xs : List γ) (init : β) (f g : γ → β → SysM (ForInStep β)) (h : ∀ x ∈ xs, ∀ b s' t', Step s t s' t' → Sim P s' t' (f x b) (g x b) Eqv) : Sim P s t (forIn xs init f) (forIn xs init g) Eqv := by
  induction xs generalizing init s t with
  | nil => exact same init
  | cons x rest ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine then_ (h x (List.mem_cons_self ..) init s t (.refl _ _)) fun r s' t' st => ?_
    cases r with
    | done b => exact same b
    | yield b => exact ih b fun x hx b s'' t'' st' => h x (List.mem_cons_of_mem _ hx) b s'' t'' (st.trans st')

theorem forIn_range (r : Std.Legacy.Range) (init : β) (f g : Nat → β → SysM (ForInStep β)) (h : ∀ x b s' t', Step s t s' t' → Sim P s' t' (f x b) (g x b) Eqv) : Sim P s t (forIn r init f) (forIn r init g) Eqv := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  exact forIn_list _ _ _ _ fun x _ => h x

theorem forIn_array (xs : Array γ) (init : β) (f g : γ → β → SysM (ForInStep β)) (h : ∀ x b s' t', Step s t s' t' → Sim P s' t' (f x b) (g x b) Eqv) : Sim P s t (forIn xs init f) (forIn xs init g) Eqv := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact forIn_list _ _ _ _ fun x _ => h x

theorem of_exec {x y x' y' : SysM α} (hx : exec x s = exec x' s) (hy : exec y t = exec y' t) (h : Sim P s t x' y' R) : Sim P s t x y R := by
  unfold Sim at h ⊢; rw [hx, hy]; exact h

/-! ### The meter, the registers, the context -/

/-- A change of both states that is no failure. -/
theorem change {x y : SysM α} {a b : α} {s' t' : SysState} (hx : exec x s = (.ok a, s')) (hy : exec y t = (.ok b, t')) (h : Rel P s t → Rel P s' t' ∧ Step s t s' t' ∧ R a b t') : Sim P s t x y R := by
  intro r
  rw [hy]
  obtain ⟨h1, h2, h3⟩ := h r
  exact ⟨a, s', hx, h1, h2, h3⟩

theorem charge (c : Nat) : Sim P s t (Sys.charge c) (Sys.charge c) Eqv := by
  unfold Sys.charge
  refine get_ fun r => ?_
  rw [r.cu]
  refine ite (fun _ => ?_) fun _ => change rfl rfl fun r => ⟨{ r with cu := rfl }, { Step.refl s t with }, rfl⟩
  exact bind (R := Eqv) (change rfl rfl fun r => ⟨{ r with cu := rfl }, { Step.refl s t with }, rfl⟩) fun _ _ _ _ _ _ => fail _

theorem chargeMemOp (c : Nat) : Sim P s t (Sys.chargeMemOp c) (Sys.chargeMemOp c) Eqv := charge _

theorem setR0 (x : Nat) : Sim P s t (Sys.setR0 x) (Sys.setR0 x) Eqv :=
  change rfl rfl fun r => ⟨{ r with reg := by show s.vm.reg.set 0 _ = t.vm.reg.set 0 _; rw [r.reg] }, { Step.refl s t with }, rfl⟩

theorem checkAlign : Sim P s t Sys.checkAlign Sys.checkAlign Eqv := by
  refine change (a := !s.ctx.isDeprecated) (b := !t.ctx.isDeprecated) rfl rfl fun r => ⟨r, .refl _ _, ?_⟩
  show _ = _; rw [r.ctx.deprecated]

/-! ### Addresses -/

/-- `n` bytes at `l` are in a region, which may be written if `w`. -/
structure Good (P : Plan) (w : Bool) (n : Nat) (l : Loc) (m : Memory) : Prop where
  fits : Fits m l n
  there : ∀ i, l.region = .input i → i < P.n
  write : w = true → ∀ i r, l.region = .input i → m.input[i]? = some r → r.writable = true

theorem _root_.SolanaLift.Layout.Grown.good {a b : Memory} (h : Grown a b) {w : Bool} {n : Nat} {l : Loc} (g : Good P w n l a) : Good P w n l b :=
  ⟨h.fits g.fits, g.there, fun e i r hr hi => by
    have hs : i < a.input.size := by rw [← h.count]; exact (Array.getElem?_eq_some_iff.1 hi).1
    obtain ⟨r', h1, h2, -⟩ := h.parts i _ (Array.getElem?_eq_getElem hs)
    rw [hi] at h1; cases h1
    exact h2.trans (g.write e i _ hr (Array.getElem?_eq_getElem hs))⟩

/-- The place of the same bytes in the one buffer, which are there. -/
def At (P : Plan) (w : Bool) (n : Nat) : Loc → Loc → SysState → Prop := fun a b t => a = P.flat b ∧ Good P w n b t.vm.mem ∧ n ≤ longMax

theorem translate_region {m : Memory} {c : MemCfg} {va : U64} {n i : Nat} {w : Bool} {l : Loc} (h : m.translate c va n w = some l) (hr : l.region = .input i) : ∃ r, m.input[i]? = some r ∧ (w = true → r.writable = true) := by
  unfold Memory.translate at h
  dsimp only at h
  split at h <;> (repeat' split at h) <;> first | (cases h; done) | (cases h; cases hr; done) | skip
  rename_i r hx _ hw
  cases h; cases hr
  exact ⟨r, hx, fun e => by simpa [e] using hw⟩

theorem finish {l? l'? : Option Loc} {va n al : Nat} {w : Bool} (hal : al ∣ 8) (hn : n ≤ longMax) (h : ∀ l, l'? = some l → l? = some (P.flat l) ∧ Good P w n l t.vm.mem) :
    Sim P s t (Sys.finishTranslate l? va n al w) (Sys.finishTranslate l'? va n al w) (At P w n) := by
  unfold Sys.finishTranslate
  cases l'? with
  | none => exact fun _ => .inl trivial
  | some l =>
    obtain ⟨e, g⟩ := h l rfl
    subst e
    dsimp only
    have un : ((P.flat l).region = .unmapped ∧ (P.flat l).off = 0) ↔ (l.region = .unmapped ∧ l.off = 0) := by
      obtain ⟨r, o⟩ := l; cases r <;> simp [Plan.flat]
    by_cases c : l.region = .unmapped ∧ l.off = 0
    · simp only [un.2 c, c, and_self, ite_true]; exact fun _ => .inl trivial
    · rw [ite_eq_right c, ite_eq_right (fun h => c (un.1 h))]
      refine then_ checkAlign fun b s' t' st => getMem_ fun r => ?_
      have hm : s'.vm.mem.hostAddr (P.flat l) % al = t'.vm.mem.hostAddr l % al := by
        have := r.mem.host g.there
        rw [← Nat.mod_mod_of_dvd _ hal, this, Nat.mod_mod_of_dvd _ hal]
      rw [hm]
      exact ite (fun _ => fail_bind _ _ _) fun _ => pure ⟨rfl, st.grown.good g, hn⟩

theorem ld (va al n : Nat) (hal : al ∣ 8) : Sim P s t (Sys.ld va al n) (Sys.ld va al n) (At P false n) := by
  unfold Sys.ld
  refine ite (fun _ => fail_bind _ _ _) fun big => get_ fun r => finish hal (by omega) fun l h => ?_
  obtain ⟨h1, h2⟩ := r.mem.translate r.lower r.gaps h
  refine ⟨h1, h2, fun i hi => ?_, fun e => by cases e⟩
  obtain ⟨x, hx, -⟩ := translate_region h hi
  rw [← r.mem.count]; exact (Array.getElem?_eq_some_iff.1 hx).1

theorem grown_ (r : Rel P s t) (va : U64) (n : Nat) : Rel P { s with vm := { s.vm with toMachine := s.vm.toMachine.setMem (s.vm.mem.growForWrite s.memCfg va n) } }
      { t with vm := { t.vm with toMachine := t.vm.toMachine.setMem (t.vm.mem.growForWrite t.memCfg va n) } } ∧
    Step s t { s with vm := { s.vm with toMachine := s.vm.toMachine.setMem (s.vm.mem.growForWrite s.memCfg va n) } }
      { t with vm := { t.vm with toMachine := t.vm.toMachine.setMem (t.vm.mem.growForWrite t.memCfg va n) } } := by
  have e : s.vm.mem.growForWrite s.memCfg va n = s.vm.mem := Cpi.growForWrite_flat _ r.older _ _ _
  rw [e]
  exact ⟨{ r with mem := r.mem.grow _ _ _ }, { Step.refl s t with grown := grown_grow _ _ _ _ }⟩

theorem st_good (r : Rel P s t) {va : U64} {n : Nat} {l : Loc} (h : (t.vm.mem.growForWrite t.memCfg va n).translate t.memCfg va n true = some l) :
    (s.vm.mem.growForWrite s.memCfg va n).translate s.memCfg va n true = some (P.flat l) ∧ Good P true n l (t.vm.mem.growForWrite t.memCfg va n) := by
  have r' := (grown_ r va n).1
  obtain ⟨h1, h2⟩ := r'.mem.translate r.lower r.gaps h
  refine ⟨h1, h2, fun i hi => ?_, fun _ i x hi hx => ?_⟩
  · obtain ⟨x, hx, -⟩ := translate_region h hi
    rw [← r'.mem.count]; exact (Array.getElem?_eq_some_iff.1 hx).1
  · obtain ⟨y, hy, hw⟩ := translate_region h hi
    rw [hx] at hy; cases hy; exact hw rfl

theorem st (va al n : Nat) (hal : al ∣ 8) : Sim P s t (Sys.st va al n) (Sys.st va al n) (At P true n) := by
  unfold Sys.st
  refine ite (fun _ => fail_bind _ _ _) fun big => get_ fun r => ?_
  dsimp only
  exact bind (R := fun _ _ t' => t'.vm.mem = t.vm.mem.growForWrite t.memCfg (UInt64.ofNat va) n) (change rfl rfl fun r => ⟨(grown_ r _ _).1, (grown_ r _ _).2, rfl⟩)
    fun _ _ s' t' _ e => finish hal (by omega) fun l h => by rw [e]; exact st_good r h

theorem touchSt (va n : Nat) : Sim P s t (Sys.touchSt va n) (Sys.touchSt va n) Eqv := by
  unfold Sys.touchSt
  refine get_ fun r => ?_
  dsimp only
  refine bind (R := Eqv) (change rfl rfl fun r => ⟨(grown_ r _ _).1, (grown_ r _ _).2, rfl⟩) fun _ _ s' t' _ _ => ?_
  cases h : (t.vm.mem.growForWrite t.memCfg (UInt64.ofNat va) n).translate t.memCfg (UInt64.ofNat va) n true with
  | none => exact fun _ => .inl trivial
  | some l =>
    rw [(st_good r h).1]
    dsimp only
    have un : ((P.flat l).region = .unmapped ∧ (P.flat l).off = 0) ↔ (l.region = .unmapped ∧ l.off = 0) := by
      obtain ⟨r, o⟩ := l; cases r <;> simp [Plan.flat]
    by_cases c : l.region = .unmapped ∧ l.off = 0
    · simp only [un.2 c, c, and_self, ite_true]; exact fun _ => .inl trivial
    · rw [ite_eq_right c, ite_eq_right (fun h => c (un.1 h))]; exact same _

/-- A slice, which has no address when it is empty. -/
def AtO (P : Plan) (w : Bool) (n : Nat) : Option Loc → Option Loc → SysState → Prop := fun a b t => a = b.map P.flat ∧ (b = none → n = 0) ∧ n ≤ longMax ∧ ∀ l, b = some l → 0 < n ∧ Good P w n l t.vm.mem

theorem sliceLd (va al n : Nat) (hal : al ∣ 8) : Sim P s t (Sys.sliceLd va al n) (Sys.sliceLd va al n) (AtO P false n) := by
  unfold Sys.sliceLd
  refine ite (fun _ => fail_bind _ _ _) fun big => ?_
  exact ite (fun e => pure ⟨rfl, fun _ => e, by omega, fun _ h => by cases h⟩) fun n0 => bind (ld va al n hal) fun a b _ _ _ g => pure ⟨by rw [g.1]; rfl, (fun h => by cases h), by omega, fun l h => by cases h; exact ⟨by omega, g.2.1⟩⟩

theorem sliceSt (va al n : Nat) (hal : al ∣ 8) : Sim P s t (Sys.sliceSt va al n) (Sys.sliceSt va al n) (AtO P true n) := by
  unfold Sys.sliceSt
  refine ite (fun _ => fail_bind _ _ _) fun big => ?_
  exact ite (fun e => pure ⟨rfl, fun _ => e, by omega, fun _ h => by cases h⟩) fun n0 => bind (st va al n hal) fun a b _ _ _ g => pure ⟨by rw [g.1]; rfl, (fun h => by cases h), by omega, fun l h => by cases h; exact ⟨by omega, g.2.1⟩⟩

/-! ### Bytes -/

theorem readBytes {l : Loc} {w : Bool} {n : Nat} (g : Good P w n l t.vm.mem) : Sim P s t (Sys.readBytes (P.flat l) n) (Sys.readBytes l n) Eqv :=
  change rfl rfl fun r => ⟨r, .refl _ _, r.mem.read g.fits⟩

theorem readSlice {a b : Option Loc} {w : Bool} {n : Nat} (g : AtO P w n a b t) : Sim P s t (Sys.readSlice a n) (Sys.readSlice b n) Eqv := by
  obtain ⟨rfl, -, -, g⟩ := g
  cases b with
  | none => exact same _
  | some l => exact readBytes (g l rfl).2

theorem writeBytes {l : Loc} {n : Nat} (g : Good P true n l t.vm.mem) (x : ByteArray) (h : x.size ≤ n) : Sim P s t (Sys.writeBytes (P.flat l) x) (Sys.writeBytes l x) Eqv := by
  have f : Fits t.vm.mem l x.size := by
    rcases g.fits with e | e
    · exact .inl (by omega)
    · exact .inr (by omega)
  refine change rfl rfl fun r => ⟨{ r with mem := r.mem.write x f }, { Step.refl s t with delta := ?_, grown := ?_ }, rfl⟩
  · show (Memory.setBytes _ _ _).resizeDelta = _
    cases (P.flat l).region <;> rfl
  · refine grown_set _ _ _ ?_ fun i y e hy => g.write rfl i y e hy
    by_cases n0 : x.size = 0
    · rw [copy_empty _ _ _ n0]
    · have := f.resolve_left n0
      rw [Cpi.size_copy _ _ _ (by omega)]; omega

theorem writeSlice {a b : Option Loc} {n : Nat} (g : AtO P true n a b t) (x : ByteArray) (h : x.size ≤ n) : Sim P s t (Sys.writeSlice a x) (Sys.writeSlice b x) Eqv := by
  obtain ⟨rfl, -, -, g⟩ := g
  cases b with
  | none => exact same _
  | some l => exact writeBytes (g l rfl).2 x h

theorem readSliceDescs (va cnt : Nat) (mx : Option (Nat × SyscallErr)) : Sim P s t (Sys.readSliceDescs va cnt mx) (Sys.readSliceDescs va cnt mx) Eqv := by
  unfold Sys.readSliceDescs
  refine bind (sliceLd _ _ _ ⟨1, rfl⟩) fun a b s' t' st g => ?_
  have e : satMul cnt SliceDesc.size = cnt * SliceDesc.size := by
    have := g.2.2.1
    change min (cnt * SliceDesc.size) (2 ^ 64 - 1) ≤ 2 ^ 63 - 1 at this
    show min (cnt * SliceDesc.size) (2 ^ 64 - 1) = _
    omega
  rw [e] at g
  have go : Sim P s' t' (do let raw ← Sys.readSlice a (cnt * SliceDesc.size); Pure.pure ((Array.range cnt).map fun i => SliceDesc.codec.readAt SliceDesc.size raw (i * SliceDesc.size)))
      (do let raw ← Sys.readSlice b (cnt * SliceDesc.size); Pure.pure ((Array.range cnt).map fun i => SliceDesc.codec.readAt SliceDesc.size raw (i * SliceDesc.size))) Eqv := then_ (readSlice g) fun _ _ _ _ => same _
  cases mx with
  | none => exact go
  | some p =>
    obtain ⟨limit, err⟩ := p
    dsimp only
    split
    · exact fail_bind _ _ _
    · exact go

theorem readDescBytes (d : SliceDesc) : Sim P s t (Sys.readDescBytes d) (Sys.readDescBytes d) Eqv := by
  unfold Sys.readDescBytes
  exact bind (sliceLd _ _ _ ⟨8, rfl⟩) fun a b _ _ _ g => readSlice g

/-- A loop that never ends early, whose two runs have accumulators related by `I` of what is behind it. -/
theorem forIn_inv {I : List γ → β → β → SysState → Prop} {f g : γ → β → SysM (ForInStep β)} (mono : ∀ l a b t t', Grown t.vm.mem t'.vm.mem → I l a b t → I l a b t') (xs : List γ) :
    ∀ (pre : List γ) (a b : β) (s t : SysState), I pre a b t →
      (∀ pre x a b s' t', x ∈ xs → I pre a b t' → Sim P s' t' (f x a) (g x b) fun c d t'' => ∃ a' b', c = .yield a' ∧ d = .yield b' ∧ I (pre ++ [x]) a' b' t'') →
      Sim P s t (forIn xs a f) (forIn xs b g) (I (pre ++ xs)) := by
  induction xs with
  | nil => intro pre a b s t h _; rw [List.append_nil]; exact pure h
  | cons x xs ih =>
    intro pre a b s t h go
    rw [List.forIn_cons, List.forIn_cons]
    refine bind (go pre x a b s t (List.mem_cons_self ..) h) fun c d s' t' st q => ?_
    obtain ⟨a', b', rfl, rfl, q⟩ := q
    have := ih (pre ++ [x]) a' b' s' t' q fun pre y a b s t m => go pre y a b s t (List.mem_cons_of_mem _ m)
    rwa [List.append_assoc] at this

/-! ### Several places to write -/

def Outs (P : Plan) : List Query → List (Option Loc) → List (Option Loc) → SysState → Prop
  | [], [], [], _ => True
  | q :: qs, a :: as, b :: bs, t => AtO P true q.sz a b t ∧ Outs P qs as bs t
  | _, _, _, _ => False

/-- What the second loop of `translateMut` has gathered. -/
def Got (P : Plan) (qs : List Query) (a b : Array (Option Loc × Nat)) (t : SysState) : Prop :=
  a = b.map (fun x => (x.1.map P.flat, x.2)) ∧ b.toList.map (·.2) = qs.map (·.sz) ∧ ∀ x ∈ b, (x.1 = none → x.2 = 0) ∧ x.2 ≤ longMax ∧ ∀ l, x.1 = some l → 0 < x.2 ∧ Good P true x.2 l t.vm.mem

theorem got_outs : ∀ (qs : List Query) (b : List (Option Loc × Nat)) (t : SysState), b.map (·.2) = qs.map (·.sz) →
    (∀ x ∈ b, (x.1 = none → x.2 = 0) ∧ x.2 ≤ longMax ∧ ∀ l, x.1 = some l → 0 < x.2 ∧ Good P true x.2 l t.vm.mem) → Outs P qs (b.map fun x => x.1.map P.flat) (b.map (·.1)) t
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | q :: qs, x :: b, t, h, g => by
    simp only [List.map_cons, List.cons.injEq] at h
    have k := g x (List.mem_cons_self ..)
    rw [h.1] at k
    exact ⟨⟨rfl, k.1, k.2.1, k.2.2⟩, got_outs qs b t h.2 fun y m => g y (List.mem_cons_of_mem _ m)⟩

/-- Two places overlap in the one buffer when they are in one region and overlap there. -/
theorem overlap (m : Memory) (r : Cut P s.vm.mem m) {l l' : Loc} {n n' : Nat} (h : 0 < n) (h' : 0 < n') (g : Good P true n l m) (g' : Good P true n' l' m) :
    ((P.flat l).region = (P.flat l').region ∧ overlaps (P.flat l).off n (P.flat l').off n' = true) ↔ (l.region = l'.region ∧ overlaps l.off n l'.off n' = true) := by
  have f := g.fits.resolve_left (by omega)
  have f' := g'.fits.resolve_left (by omega)
  obtain ⟨x, o⟩ := l; obtain ⟨x', o'⟩ := l'
  have ne : ∀ (i j : Nat), i ≠ j → RegionId.input i ≠ .input j := fun i j h e => h (by cases e; rfl)
  cases x <;> cases x' <;> simp only [Plan.flat, reduceCtorEq, false_and, true_and]
  rename_i i j
  dsimp only at f f'
  obtain ⟨a, ha, hi, fa⟩ := r.lt h f
  obtain ⟨b, hb, hj, fb⟩ := r.lt h' f'
  have pa := (r.parts _ _ ha).fits
  have pb := (r.parts _ _ hb).fits
  by_cases e : i = j
  · subst e
    simp only [true_and, overlaps, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  · have apart : P.at_ i + P.room i ≤ P.at_ j ∨ P.at_ j + P.room j ≤ P.at_ i := by
      rcases Nat.lt_or_gt_of_ne e with e | e
      · exact .inl (P.after e hj)
      · exact .inr (P.after e hi)
    simp only [RegionId.input.injEq, e, false_and, iff_false, overlaps, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem translateMut (qs : List Query) (hal : ∀ q ∈ qs, q.align ∣ 8) (hz : ∀ q ∈ qs, q.isSlice = false → 0 < q.sz) : Sim P s t (Sys.translateMut qs) (Sys.translateMut qs) (Outs P qs) := by
  unfold Sys.translateMut
  refine bind (R := Eqv) (forIn_list _ _ _ _ fun q _ _ _ _ _ => ite (fun _ => then_ (touchSt _ _) fun _ _ _ _ => same _) fun _ => same _) fun _ _ s1 t1 _ _ => ?_
  refine bind (R := Got P qs) ?_ fun a b s2 t2 st2 q => ?_
  · refine forIn_inv (I := Got P) (fun l a b t t' g h => ⟨h.1, h.2.1, fun x m => ⟨(h.2.2 x m).1, (h.2.2 x m).2.1, fun l e => ⟨((h.2.2 x m).2.2 l e).1, g.good ((h.2.2 x m).2.2 l e).2⟩⟩⟩) qs [] _ _ _ _ ⟨by simp, rfl, fun _ m => by simp at m⟩ ?_
    intro pre x a b s' t' m h
    have push : ∀ {s'' t'' : SysState} {u v : Option Loc}, Grown t'.vm.mem t''.vm.mem → AtO P true x.sz u v t'' → Got P (pre ++ [x]) (a.push (u, x.sz)) (b.push (v, x.sz)) t'' := by
      intro s'' t'' u v g ⟨h1, h2, h3, h4⟩
      refine ⟨by rw [h.1, h1]; simp, by simp [h.2.1], fun y m => ?_⟩
      rcases Array.mem_push.1 m with m | rfl
      · exact ⟨(h.2.2 y m).1, (h.2.2 y m).2.1, fun l e => ⟨((h.2.2 y m).2.2 l e).1, g.good ((h.2.2 y m).2.2 l e).2⟩⟩
      · exact ⟨h2, h3, h4⟩
    cases e : x.isSlice with
    | true =>
      simp only [ite_true]
      exact bind (sliceSt _ _ _ (hal x m)) fun u v s'' t'' st g => pure ⟨_, _, rfl, rfl, push (s'' := s'') st.grown g⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, map_eq_pure_bind, bind_assoc, pure_bind]
      refine bind (st _ _ _ (hal x m)) fun u v s'' t'' st g => pure ⟨_, _, rfl, rfl, push (s'' := s'') st.grown ⟨by rw [g.1]; rfl, (fun h => by cases h), g.2.2, fun l h => by cases h; exact ⟨hz x m e, g.2.1⟩⟩⟩
  · obtain ⟨rfl, q2, q3⟩ := q
    have fin : ∀ {s' t' : SysState}, Step s2 t2 s' t' → Sim P s' t' (Pure.pure ((b.map fun x => (x.1.map P.flat, x.2)).toList.map (·.1)) : SysM (List (Option Loc))) (Pure.pure (b.toList.map (·.1))) (Outs P qs) := fun st => by
      refine pure ?_
      have := got_outs qs b.toList _ q2 fun x m => ⟨(q3 x (by simpa using m)).1, (q3 x (by simpa using m)).2.1, fun l e => ⟨((q3 x (by simpa using m)).2.2 l e).1, st.grown.good ((q3 x (by simpa using m)).2.2 l e).2⟩⟩
      simpa [Array.toList_map, Function.comp_def] using this
    refine bind (R := Eqv) ?_ fun _ _ s' t' st _ => fin st
    rw [← Array.forIn_toList, ← Array.forIn_toList, Array.zipIdx_map]
    simp only [Array.toList_map, List.forIn_map]
    refine forIn_list _ _ _ _ fun x m u s3 t3 st3 => ?_
    obtain ⟨⟨l, n⟩, i⟩ := x
    have m : (l, n) ∈ b := by
      have := List.mem_iff_getElem?.1 m
      obtain ⟨k, hk⟩ := this
      rw [Array.getElem?_toList, Array.getElem?_zipIdx] at hk
      cases hb : b[k]? with
      | none => rw [hb] at hk; cases hk
      | some y => rw [hb] at hk; cases hk; exact Array.mem_of_getElem? hb
    dsimp only [Prod.map, id]
    refine then_ ?_ fun _ _ _ _ => same _
    rw [← Array.map_extract, ← Array.forIn_toList, ← Array.forIn_toList, Array.toList_map, List.forIn_map]
    refine forIn_list _ _ _ _ fun y m' u s4 t4 st4 => ?_
    obtain ⟨l', n'⟩ := y
    have m' : (l', n') ∈ b := by
      rw [Array.toList_extract] at m'
      simpa using List.mem_of_mem_drop (List.mem_of_mem_take m')
    cases l with
    | none => exact same _
    | some l =>
      cases l' with
      | none => exact same _
      | some l' =>
        dsimp only [Option.map_some]
        have g := (q3 _ m).2.2 l rfl
        have g' := (q3 _ m').2.2 l' rfl
        have gr := st3.grown.trans st4.grown
        refine using_ fun r => ?_
        simp only [overlap (s := s4) t4.vm.mem r.mem g.1 g'.1 (gr.good g.2) (gr.good g'.2)]
        exact ite (fun _ => fail_bind _ _ _) fun _ => same _

theorem outs_one {q : Query} {a b : List (Option Loc)} (h : Outs P [q] a b t) : ∃ u v, a = [u] ∧ b = [v] ∧ AtO P true q.sz u v t := by
  cases a with
  | nil => cases h
  | cons u a => cases b with
    | nil => cases h
    | cons v b => cases a with
      | cons _ _ => cases b <;> cases h.2
      | nil => cases b with
        | cons _ _ => cases h.2
        | nil => exact ⟨u, v, rfl, rfl, h.1⟩

theorem outs_cons {q : Query} {qs : List Query} {a b : List (Option Loc)} (h : Outs P (q :: qs) a b t) : ∃ u v a' b', a = u :: a' ∧ b = v :: b' ∧ AtO P true q.sz u v t ∧ Outs P qs a' b' t := by
  cases a with
  | nil => cases h
  | cons u a => cases b with
    | nil => cases h
    | cons v b => exact ⟨u, v, a, b, rfl, rfl, h⟩

/-- One place to write. -/
theorem mut1 {x y : List (Option Loc) → SysM β} (va al n : Nat) (sl : Bool) (hal : al ∣ 8) (hn : sl = false → 0 < n) (h : ∀ a b s' t', Step s t s' t' → AtO P true n a b t' → Sim P s' t' (x [a]) (y [b]) R') :
    Sim P s t (Sys.translateMut [{ vaddr := va, align := al, sz := n, isSlice := sl }] >>= x) (Sys.translateMut [{ vaddr := va, align := al, sz := n, isSlice := sl }] >>= y) R' :=
  bind (translateMut _ (fun q m => by simp at m; subst m; exact hal) (fun q m e => by simp at m; subst m; exact hn e)) fun a b s' t' st o => by
    obtain ⟨u, v, rfl, rfl, g⟩ := outs_one o
    exact h u v s' t' st g

/-- What was there stays there. -/
theorem _root_.SolanaLift.Layout.Step.ato {s' t' : SysState} (st : Step s t s' t') {w : Bool} {n : Nat} {a b : Option Loc} (g : AtO P w n a b t) : AtO P w n a b t' :=
  ⟨g.1, g.2.1, g.2.2.1, fun l e => ⟨(g.2.2.2 l e).1, st.grown.good (g.2.2.2 l e).2⟩⟩
theorem _root_.SolanaLift.Layout.Step.at_ {s' t' : SysState} (st : Step s t s' t') {w : Bool} {n : Nat} {a b : Loc} (g : At P w n a b t) : At P w n a b t' := ⟨g.1, st.grown.good g.2.1, g.2.2⟩

end Sim

#assert_std_axioms Sim.translateMut Sim.readSliceDescs Sim.writeSlice
end SolanaLift.Layout
