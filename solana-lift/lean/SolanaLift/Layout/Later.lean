-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Sync

/-!
# The caller gets what became of the accounts

After the callee has run, the older runtime writes each account that it could write back into the caller's buffer, data and all. Today's writes the headers, and gives each region its account's data when all headers are written. In between, the regions are
behind the buffer. `later G b` is `b` with the data that some of its regions will have; the buffer is that memory, uncut, at each step (`Cut P a (later G b)`).
-/

namespace SolanaLift.Layout
open Svm Svm.Sys SolanaLift.Refine SolanaLift.Path
open Cpi (exec)

set_option autoImplicit false
attribute [local irreducible] near

/-- The memory `b` when the regions of which `G` says something have that data. -/
def later (G : Nat → Option ByteArray) (b : Memory) : Memory := { b with input := b.input.mapIdx fun i r => match G i with | some d => { r with data := d } | none => r }

/-- The place is in no region that will change. -/
def Free (G : Nat → Option ByteArray) (l : Loc) : Prop := ∀ i, l.region = .input i → G i = none

section
variable {G : Nat → Option ByteArray} {P : Plan} {a b : Memory}

theorem later_get (i : Nat) : (later G b).input[i]? = (b.input[i]?).map fun r => match G i with | some d => { r with data := d } | none => r := by simp [later]

theorem later_none : later (fun _ => none) b = b := by
  unfold later
  have : (b.input.mapIdx fun i r => r) = b.input := by apply Array.ext <;> simp
  simp only [this]

theorem later_bytes {l : Loc} (h : Free G l) : (later G b).bytes l.region = b.bytes l.region := by
  cases hr : l.region with
  | input i =>
    simp only [Memory.bytes, later_get, h i hr]
    cases b.input[i]? <;> rfl
  | _ => rfl

theorem later_set {l : Loc} (h : Free G l) (d : ByteArray) : (later G b).setBytes l.region d = later G (b.setBytes l.region d) := by
  cases hr : l.region with
  | input i =>
    simp only [Memory.setBytes, later]
    congr 1
    apply Array.ext (by simp)
    intro k h1 h2
    simp only [Array.getElem_modify, Array.getElem_mapIdx]
    by_cases c : i = k
    · subst c; simp only [ite_true, h i hr]
    · simp only [c, ite_false]
  | _ => rfl

theorem later_good {w : Bool} {n : Nat} {l : Loc} (h : Free G l) (g : Sim.Good P w n l b) : Sim.Good P w n l (later G b) := by
  refine ⟨?_, g.there, fun e i r hi hr => ?_⟩
  · unfold Fits; rw [later_bytes h]; exact g.fits
  · rw [later_get, h i hi] at hr
    cases hb : b.input[i]? with
    | none => rw [hb] at hr; cases hr
    | some x => rw [hb] at hr; cases hr; exact g.write e i _ hi hb

theorem later_store {l : Loc} (h : Free G l) (n : Nat) (v : U64) : (later G b).store l n v = later G (b.store l n v) := by unfold Memory.store; rw [later_bytes h, later_set h]

/-- A word written to both. -/
theorem Cut.later_store (C : Cut P a (later G b)) {l : Loc} {n : Nat} (n0 : 0 < n) (h : Free G l) (g : Sim.Good P true n l b) (v : U64) : Cut P (a.store (P.flat l) n v) (later G (b.store l n v)) := by
  rw [← SolanaLift.Layout.later_store h]; exact C.store n0 (later_good h g).fits v

/-- Bytes written to both. -/
theorem Cut.later_write (C : Cut P a (later G b)) {l : Loc} (h : Free G l) (x : ByteArray) (g : Sim.Good P true x.size l b) :
    Cut P (a.setBytes (P.flat l).region (x.copySlice 0 (a.bytes (P.flat l).region) (P.flat l).off x.size)) (later G (b.setBytes l.region (x.copySlice 0 (b.bytes l.region) l.off x.size))) := by
  rw [← later_set h, ← later_bytes h]; exact C.write x (later_good h g).fits

/-- What is written elsewhere leaves a place as good as it was. -/
theorem good_set {w : Bool} {n : Nat} {l : Loc} (g : Sim.Good P w n l b) (r : RegionId) (d : ByteArray) (sz : d.size = (b.bytes r).size) : Sim.Good P w n l (b.setBytes r d) := by
  refine ⟨?_, g.there, fun e i x hi hx => ?_⟩
  · have : ((b.setBytes r d).bytes l.region).size = (b.bytes l.region).size := by
      by_cases c : r = l.region
      · subst c
        rw [Cpi.bytes_setBytes, ite_eq_left rfl]
        cases hl : l.region with
        | input i =>
          rw [hl] at sz
          dsimp only
          split
          · exact sz
          · rename_i c; simp [Memory.bytes, Array.getElem?_eq_none (Nat.le_of_not_lt c)]
        | stack => rw [hl] at sz; exact sz
        | heap => rw [hl] at sz; exact sz
        | _ => rfl
      · rw [bytes_set _ _ _ _ c]
    unfold Fits; rw [this]; exact g.fits
  · cases r with
    | input j =>
      simp only [Memory.setBytes, Array.getElem?_modify] at hx
      split at hx
      · cases hb : b.input[i]? with
        | none => rename_i c; subst c; rw [hb] at hx; cases hx
        | some y => rename_i c; subst c; rw [hb] at hx; cases hx; exact (show y.writable = true from g.write e _ y hi hb)
      · exact g.write e i x hi hx
    | _ => exact g.write e i x hi hx

theorem good_store {w : Bool} {n m : Nat} {l l' : Loc} (g : Sim.Good P w n l b) (v : U64) : Sim.Good P w n l (b.store l' m v) := good_set g _ _ (by simp [storeLE64])

/-- **A region's place in the buffer is filled** with other data, and zeros after it. -/
theorem Cut.fill (C : Cut P a (later G b)) {X : Nat} (hX : X < P.n) (hG : G X = none) {d : ByteArray} (hd : d.size ≤ P.room X) {a' : Memory} (h1 : a'.rodata = a.rodata) (h2 : a'.stack = a.stack) (h3 : a'.heap = a.heap)
    (one : a'.input = #[P.whole (a'.bytes (.input 0))]) (long : (a'.bytes (.input 0)).size = P.end_)
    (outside : ∀ k, k < P.end_ → ¬ (P.at_ X ≤ k ∧ k < P.at_ X + P.room X) → (a'.bytes (.input 0)).get! k = (a.bytes (.input 0)).get! k)
    (inside : ∀ k, k < d.size → (a'.bytes (.input 0)).get! (P.at_ X + k) = d.get! k) (zero : ∀ k, d.size ≤ k → k < P.room X → (a'.bytes (.input 0)).get! (P.at_ X + k) = 0) :
    Cut P a' (later (fun i => if i = X then some d else G i) b) := by
  refine ⟨h1.trans C.rodata, h2.trans C.stack, h3.trans C.heap, one, long, by simp [later]; simpa [later] using C.count, fun i r hr => ?_⟩
  rw [later_get] at hr
  cases hb : b.input[i]? with
  | none => rw [hb] at hr; cases hr
  | some x =>
    rw [hb] at hr
    simp only [Option.map_some, Option.some.injEq] at hr
    have q : Part P (a.bytes (.input 0)) i (match G i with | some d => { x with data := d } | none => x) := C.parts i _ (by rw [later_get, hb]; rfl)
    have hi : i < P.n := by rw [← C.count]; simp only [later, Array.size_mapIdx]; exact (Array.getElem?_eq_some_iff.1 hb).1
    by_cases c : i = X
    · subst c
      rw [ite_eq_left rfl] at hr
      subst hr
      simp only [hG] at q
      exact ⟨q.place, q.room, hd, inside, zero, q.host⟩
    · rw [ite_eq_right c] at hr
      subst hr
      have le := P.le_end hi
      have apart : P.at_ i + P.room i ≤ P.at_ X ∨ P.at_ X + P.room X ≤ P.at_ i := by
        rcases Nat.lt_or_gt_of_ne c with e | e
        · exact .inl (P.after e hX)
        · exact .inr (P.after e hi)
      have fits := q.fits
      exact ⟨q.place, q.room, q.fits, fun k hk => by rw [outside _ (by omega) (by omega)]; exact q.same k hk, fun k k1 k2 => by rw [outside _ (by omega) (by omega)]; exact q.zero k k1 k2, q.host⟩

theorem later_idx (o : Nat) : (later G b).inputIdx o = b.inputIdx o := by
  unfold Memory.inputIdx
  have e : (later G b).input.map (fun r => decide (o < r.vaddrOffset + r.addressSpaceReserved)) = b.input.map (fun r => decide (o < r.vaddrOffset + r.addressSpaceReserved)) := by
    apply Array.ext (by simp [later])
    intro i h1 h2
    simp only [later, Array.getElem_map, Array.getElem_mapIdx]
    cases G i <;> rfl
  have e2 := congrArg (fun xs => xs.findIdx? id) e
  simp only [Array.findIdx?_map] at e2
  have n : (later G b).input.size = b.input.size := by simp [later]
  rw [n]
  exact congrArg (fun o => Option.getD o (b.input.size - 1)) e2

/-- A place in a region that is as it will be is found, and nothing grows. -/
theorem Cut.later_place (C : Cut P a (later G b)) (small : P.end_ ≤ 2 ^ 32) {i o n : Nat} (hi : i < P.n) (hG : G i = none) (n0 : 0 < n) (h1 : P.at_ i ≤ o) {r : InputRegion} (hr : b.input[i]? = some r) (h2 : o + n ≤ P.at_ i + r.data.size) (hw : r.writable = true) (c : MemCfg) :
    b.growForWrite c (UInt64.ofNat (inputRegionStart.toNat + o)) n = b ∧ b.translate c (UInt64.ofNat (inputRegionStart.toNat + o)) n true = some ⟨.input i, o - P.at_ i⟩ := by
  have hr' : (later G b).input[i]? = some r := by rw [later_get, hr, hG]; rfl
  have p := C.parts i r hr'
  have := P.le_end hi; have := p.fits
  obtain ⟨e1, e2, -⟩ := input_addr (o := o) (by omega)
  have ix : b.inputIdx o = i := by rw [← later_idx (G := G)]; exact C.idx_of hi h1 (by omega)
  constructor
  · unfold Memory.growForWrite
    split
    · rfl
    · simp only [e2, ix, hr, p.place]
      rw [ite_eq_left (by omega)]
  · unfold Memory.translate
    dsimp only
    rw [e1, e2]
    simp only [ix, hr, p.place, hw]
    rw [ite_eq_right (by omega)]
    rfl

/-- A translation for writing goes through where the place is aligned, and nothing grows. -/
theorem st_goes {va al n : Nat} {s : SysState} {l : Loc} (big : n ≤ longMax) (g : s.vm.mem.growForWrite s.memCfg (UInt64.ofNat va) n = s.vm.mem) (h : s.vm.mem.translate s.memCfg (UInt64.ofNat va) n true = some l) (nu : l.region ≠ .unmapped)
    (h8 : s.vm.mem.hostAddr l % al = 0) : exec (Sys.st va al n) s = (.ok l, s) := by
  unfold Sys.st
  rw [ite_eq_right (by omega), Cpi.Sim.run_bind]
  show exec (Sys.setMem _ >>= _) s = _
  rw [Cpi.Sim.run_bind]
  show exec (Sys.finishTranslate ((s.vm.mem.growForWrite s.memCfg _ _).translate s.memCfg _ _ _) _ _ _ _) { s with vm := { s.vm with toMachine := s.vm.toMachine.setMem (s.vm.mem.growForWrite s.memCfg _ _) } } = _
  rw [g, h]
  unfold Sys.finishTranslate
  dsimp only
  rw [ite_eq_right (fun c => nu c.1), Cpi.Sim.run_bind]
  show exec (Sys.getMem >>= _) s = _
  rw [Cpi.Sim.run_bind]
  show exec (if _ ∧ (s.vm.mem.hostAddr l) % al ≠ 0 then _ else _) s = _
  rw [ite_eq_right (by simp [h8])]
  rfl

/-- The one buffer has a place for every address. -/
theorem whole_place (one : a.input = #[P.whole (a.bytes (.input 0))]) (long : (a.bytes (.input 0)).size = P.end_) (small : P.end_ ≤ 2 ^ 32) {o n : Nat} (n0 : 0 < n) (fit : o + n ≤ P.end_) (c : MemCfg) :
    a.translate c (UInt64.ofNat (inputRegionStart.toNat + o)) n true = some ⟨.input 0, o⟩ := by
  obtain ⟨e1, e2, -⟩ := input_addr (o := o) (by omega)
  have e0 : a.input[0]? = some (P.whole (a.bytes (.input 0))) := by
    conv => lhs; rw [one]
    simp
  have ix : a.inputIdx o = 0 := by
    unfold Memory.inputIdx
    rw [one]
    by_cases h : o < P.end_ <;> simp [List.findIdx?_cons, Plan.whole, h]
  unfold Memory.translate
  dsimp only
  rw [e1, e2]
  simp only [ix, e0]
  simp only [Plan.whole, long, Nat.sub_zero, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  rw [ite_eq_right (by omega)]

/-- A word stored outside of the input leaves the input, and is stored the same where the rest is the same. -/
theorem store_outside {a a' : Memory} {l : Loc} (h : ∀ i, l.region ≠ .input i) (r : a'.rodata = a.rodata) (s : a'.stack = a.stack) (p : a'.heap = a.heap) (n : Nat) (v : U64) :
    (a'.store l n v).rodata = (a.store l n v).rodata ∧ (a'.store l n v).stack = (a.store l n v).stack ∧ (a'.store l n v).heap = (a.store l n v).heap ∧ (a'.store l n v).input = a'.input ∧ (a'.store l n v).resizeDelta = a'.resizeDelta := by
  obtain ⟨g, o⟩ := l
  cases g with
  | input i => exact absurd rfl (h i)
  | stack => exact ⟨r, by show storeLE64 a'.stack _ _ _ = storeLE64 a.stack _ _ _; rw [s], p, rfl, rfl⟩
  | heap => exact ⟨r, s, by show storeLE64 a'.heap _ _ _ = storeLE64 a.heap _ _ _; rw [p], rfl, rfl⟩
  | _ => exact ⟨r, s, p, rfl, rfl⟩

end

/-! ## One account written back -/

section
variable {T₀ : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {f f' : FeatureSet} {ch : Chained regions} {ne : 0 < regions.size} {s t : SysState}

/-- What a write into the one buffer leaves of it. -/
structure Wrote0 (P : Plan) (a a' : Memory) (o : Nat) (x : ByteArray) : Prop where
  rodata : a'.rodata = a.rodata
  stack : a'.stack = a.stack
  heap : a'.heap = a.heap
  delta : a'.resizeDelta = a.resizeDelta
  one : a'.input = #[P.whole (a'.bytes (.input 0))]
  long : (a'.bytes (.input 0)).size = P.end_
  get : ∀ k, k < P.end_ → (a'.bytes (.input 0)).get! k = if o ≤ k ∧ k < o + x.size then x.get! (k - o) else (a.bytes (.input 0)).get! k

theorem buffer_write {P : Plan} {a : Memory} (long : (a.bytes (.input 0)).size = P.end_) (one : a.input = #[P.whole (a.bytes (.input 0))]) {o : Nat} (x : ByteArray) (h : o + x.size ≤ P.end_) :
    Wrote0 P a (a.setBytes (.input 0) (x.copySlice 0 (a.bytes (.input 0)) o x.size)) o x := by
  have w := wrote_copy x (a.bytes (.input 0)) o (by omega)
  have e : (a.setBytes (.input 0) (x.copySlice 0 (a.bytes (.input 0)) o x.size)).bytes (.input 0) = x.copySlice 0 (a.bytes (.input 0)) o x.size := by
    rw [Cpi.bytes_setBytes, ite_eq_left rfl]
    dsimp only
    rw [ite_eq_left (by rw [one]; simp)]
  refine ⟨rfl, rfl, rfl, rfl, ?_, by rw [e, w.size, long], fun k hk => by rw [e]; exact w.get k (by omega)⟩
  rw [e]
  simp only [Memory.setBytes]
  conv => lhs; rw [one]
  simp [Plan.whole]

theorem Wrote0.refl {P : Plan} {a : Memory} (long : (a.bytes (.input 0)).size = P.end_) (one : a.input = #[P.whole (a.bytes (.input 0))]) (o : Nat) : Wrote0 P a a o ByteArray.empty :=
  ⟨rfl, rfl, rfl, rfl, one, long, fun k _ => by rw [ite_eq_right (by simp only [ByteArray.size_empty]; omega)]⟩

/-- The older runtime clears what is left of longer data. -/
theorem older_zeros {P : Plan} {a : Memory} (long : (a.bytes (.input 0)).size = P.end_) (one : a.input = #[P.whole (a.bytes (.input 0))]) {o p n : Nat} (hp : p < n) (le : o + n ≤ P.end_) (c : Nat) (U : TxnCtx) :
    ∃ a', exec (Sys.zeroSerialized (some ⟨.input 0, o⟩) p n) (at_ s c U a) = (.ok (), at_ s c U a') ∧ Wrote0 P a a' (o + p) (Bytes.zeros (n - p)) := by
  refine ⟨_, ?_, buffer_write long one _ (by rw [Path.zeros_size]; omega)⟩
  unfold Sys.zeroSerialized
  dsimp only
  rw [Cpi.Sim.run_bind]
  have st : min (o + n) ((at_ s c U a).vm.mem.bytes (.input 0)).size = o + n := by show min (o + n) (a.bytes (.input 0)).size = _; omega
  show exec (if o + p < min (o + n) ((at_ s c U a).vm.mem.bytes (.input 0)).size then _ else _) (at_ s c U a) = _
  rw [st, ite_eq_left (by omega), show o + n - (o + p) = n - p by omega]
  rfl

/-- And writes the new data. -/
theorem older_write {P : Plan} {a : Memory} (long : (a.bytes (.input 0)).size = P.end_) (one : a.input = #[P.whole (a.bytes (.input 0))]) {o : Nat} (d : ByteArray) (le : o + d.size ≤ P.end_) (c : Nat) (U : TxnCtx) :
    ∃ a', exec (Sys.writeSerialized (if d.size = 0 then none else some ⟨.input 0, o⟩) d) (at_ s c U a) = (.ok (), at_ s c U a') ∧ Wrote0 P a a' o d := by
  by_cases d0 : d.size = 0
  · refine ⟨a, by rw [ite_eq_left d0]; rfl, ?_⟩
    have := Wrote0.refl long one o
    exact ⟨this.rodata, this.stack, this.heap, this.delta, this.one, this.long, fun k hk => by rw [ite_eq_right (by omega)]⟩
  · rw [ite_eq_right d0]
    exact ⟨_, rfl, buffer_write long one d le⟩

/-- What today's runtime writes of an account back to the caller, when it goes through. -/
def todays (ca : CallerAccount) (y : Account) (room : Nat) : SysM Unit := do
  storeU64 ca.lamports y.lamports
  writeBytes ca.owner y.owner.bytes
  let prev ← loadU64 ca.len
  if y.data.size > room then (fail (.instr .invalidRealloc) : SysM Unit) else
    if prev ≠ y.data.size then do
      storeU64 ca.len y.data.size
      storeU64 (← st (ca.vmDataAddr - 8) 8 8) y.data.size
    else pure ()

/-- And the older one. -/
def olders (ca : CallerAccount) (y : Account) (room : Nat) : SysM Unit := do
  storeU64 ca.lamports y.lamports
  writeBytes ca.owner y.owner.bytes
  let prev ← loadU64 ca.len
  if y.data.size > room then (fail (.instr .invalidRealloc) : SysM Unit) else
    if prev ≠ y.data.size then do
      (if y.data.size < prev then
        if ca.serializedLen < y.data.size then (fail (.instr .accountDataTooSmall) : SysM Unit) else zeroSerialized ca.data y.data.size ca.serializedLen
      else pure ())
      let data ← sliceSt ca.vmDataAddr 1 y.data.size
      storeU64 ca.len y.data.size
      storeU64 (← st (ca.vmDataAddr - 8) 8 8) y.data.size
      writeSerialized data y.data
    else if ca.serializedLen ≠ y.data.size then (fail (.instr .accountDataTooSmall) : SysM Unit) else writeSerialized ca.data y.data

theorem todays_eq {instr : InstrInfo} {t : SysState} {U : TxnCtx} {b : Memory} {c : Nat} {ca : CallerAccount} {j : Nat} {y : Account} (ix : t.ctx.instr = instr) (dep : t.ctx.isDeprecated = false) (v2 : t.ctx.features.active .virtual_address_space_adjustments = true)
    (v3 : t.ctx.features.active .account_data_direct_mapping = true) (hj : j < instr.accounts.size) (ey : U.accounts[idxOf instr j]? = some y) (ci : ca.indexInCaller = j) :
    exec (Sys.updateCallerAccount ca) (at_ t c U b) = exec (todays ca y (ca.origDataLen + 10240)) (at_ t c U b) := by
  unfold Sys.updateCallerAccount todays
  rw [Cpi.Sim.run_bind, show exec Sys.getCtx (at_ t c U b) = (.ok { t.ctx with txn := U }, at_ t c U b) from rfl]
  simp only [ix, ci, instrAcct_eq hj, ey, Option.map_some, v2, v3, dep, Bool.true_and, Bool.not_true, Bool.false_eq_true, ite_false, reservedFor, show maxPermittedDataIncrease = 10240 from rfl]
  refine congrFun (congrArg _ ?_) _
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun prev => ?_)))
  split
  · rfl
  · split
    · exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => bind_pure _))
    · rfl

theorem olders_eq {instr : InstrInfo} {s : SysState} {U : TxnCtx} {a : Memory} {c : Nat} {ca : CallerAccount} {j : Nat} {y : Account} (ix : s.ctx.instr = instr) (dep : s.ctx.isDeprecated = false) (v1 : s.ctx.features.active .virtual_address_space_adjustments = false)
    (hj : j < instr.accounts.size) (ey : U.accounts[idxOf instr j]? = some y) (ci : ca.indexInCaller = j) : exec (Sys.updateCallerAccount ca) (at_ s c U a) = exec (olders ca y (ca.origDataLen + 10240)) (at_ s c U a) := by
  unfold Sys.updateCallerAccount olders
  rw [Cpi.Sim.run_bind, show exec Sys.getCtx (at_ s c U a) = (.ok { s.ctx with txn := U }, at_ s c U a) from rfl]
  simp only [ix, ci, instrAcct_eq hj, ey, Option.map_some, v1, dep, Bool.false_and, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, reservedFor, show maxPermittedDataIncrease = 10240 from rfl]
  refine congrFun (congrArg _ ?_) _
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun prev => ?_)))
  split
  · rfl
  · split
    · split
      · split
        · rfl
        · simp only [ne_eq, not_true, ite_false]
      · simp only [ne_eq, not_true, ite_false, pure_bind]
    · split <;> rfl

theorem exec_step {α β : Type} {x : SysM α} {a : α} {s s' : SysState} (h : exec x s = (.ok a, s')) (g : α → SysM β) : exec (x >>= g) s = exec (g a) s' := by rw [Cpi.Sim.run_bind, h]

theorem at_storeU64 (t : SysState) (c : Nat) (U : TxnCtx) (b : Memory) (l : Loc) (v : Nat) : exec (Sys.storeU64 l v) (at_ t c U b) = (.ok (), at_ t c U (b.store l 8 (UInt64.ofNat v))) := rfl
theorem at_writeBytes (t : SysState) (c : Nat) (U : TxnCtx) (b : Memory) (l : Loc) (x : ByteArray) : exec (Sys.writeBytes l x) (at_ t c U b) = (.ok (), at_ t c U (b.setBytes l.region (x.copySlice 0 (b.bytes l.region) l.off x.size))) := rfl
theorem at_loadU64 (t : SysState) (c : Nat) (U : TxnCtx) (b : Memory) (l : Loc) : exec (Sys.loadU64 l) (at_ t c U b) = (.ok (b.load l 8).toNat, at_ t c U b) := rfl

/-- A word stored in the one buffer. -/
theorem word0 (P : Plan) (q : Nat) (v : U64) (h : q + 8 ≤ P.end_) : ∃ x : ByteArray, x.size = 8 ∧ ∀ (a : Memory), (a.bytes (.input 0)).size = P.end_ → a.input = #[P.whole (a.bytes (.input 0))] → Wrote0 P a (a.store ⟨.input 0, q⟩ 8 v) q x := by
  refine ⟨⟨(List.range 8).toArray.map fun k => UInt8.ofNat (v.toNat / 256 ^ k % 256)⟩, by simp [ByteArray.size], fun a long one => ?_⟩
  have w := wrote_store (a.bytes (.input 0)) q 8 v.toNat (by omega)
  have e : (a.store ⟨.input 0, q⟩ 8 v).bytes (.input 0) = storeLE (a.bytes (.input 0)) q v.toNat 8 := by
    unfold Memory.store storeLE64
    rw [Cpi.bytes_setBytes, ite_eq_left rfl]
    dsimp only
    rw [ite_eq_left (by rw [one]; simp)]
  refine ⟨rfl, rfl, rfl, rfl, ?_, by rw [e, w.size, long], fun k hk => ?_⟩
  · rw [e]
    simp only [Memory.store, Memory.setBytes]
    conv => lhs; rw [one]
    simp [Plan.whole, storeLE64]
  · rw [e, w.get k (by omega)]
    have : (ByteArray.mk ((List.range 8).toArray.map fun k => UInt8.ofNat (v.toNat / 256 ^ k % 256))).size = 8 := by simp [ByteArray.size]
    rw [this]
    split
    · rename_i c
      have hk : k - q < 8 := by omega
      simp [ByteArray.get!, hk]
    · rfl

/-- The rest of `todays`, and of `olders`, after the header's first two fields. -/
theorem rest_one (dep : s.memCfg.vasAdjust = false) (small : (planOf regions ch ne).end_ ≤ 2 ^ 32) {G : Nat → Option ByteArray} {a b : Memory} (C : Cut (planOf regions ch ne) a (later G b)) (U U' : TxnCtx) {d : ByteArray} {j m n lenAt : Nat} {h dd : RegionDesc}
    (p : Placed T₀ instr regions j m h dd) (hG : G m = none ∧ G (m + 1) = none) {ca ca' : CallerAccount} {t₀ : SysState} (cp : Copy (planOf regions ch ne) T₀ instr regions lenAt j n true ca ca' t₀)
    (gn : Sim.Good (planOf regions ch ne) true 8 ca'.len b) {rh rd : InputRegion} (hrh : b.input[m]? = some rh ∧ rh.data.size = h.regionSz ∧ rh.writable = true) (hrd : b.input[m + 1]? = some rd)
    (tidy : ∀ k, n ≤ k → k < rd.data.size → rd.data.get! k = 0) (al : near T₀ instr j % 8 = 0) (lo : h.vaddrOffset ≤ near T₀ instr j) (align : t.ctx.isDeprecated = false) (c : Nat) (t' : SysState) (room : d.size ≤ (acctOf T₀ instr j).data.size + 10240)
    (run : exec (if n ≠ d.size then (do Sys.storeU64 ca'.len d.size; Sys.storeU64 (← Sys.st (ca'.vmDataAddr - 8) 8 8) d.size) else pure () : SysM Unit) (at_ t c U' b) = (.ok (), t')) :
    ∃ a' b', t' = at_ t c U' b' ∧ exec (if n ≠ d.size then do
        (if d.size < n then if ca.serializedLen < d.size then (fail (.instr .accountDataTooSmall) : SysM Unit) else zeroSerialized ca.data d.size ca.serializedLen else pure ())
        let data ← sliceSt ca.vmDataAddr 1 d.size
        storeU64 ca.len d.size
        storeU64 (← st (ca.vmDataAddr - 8) 8 8) d.size
        writeSerialized data d
      else if ca.serializedLen ≠ d.size then (fail (.instr .accountDataTooSmall) : SysM Unit) else writeSerialized ca.data d) (at_ s c U a) = (.ok (), at_ s c U a') ∧
      Cut (planOf regions ch ne) a' (later (fun i => if i = m + 1 then some d else G i) b') ∧ a'.resizeDelta = a.resizeDelta ∧
      (b' = b ∨ b' = (b.store ca'.len 8 (UInt64.ofNat d.size)).store ⟨.input m, near T₀ instr j + 80 - h.vaddrOffset⟩ 8 (UInt64.ofNat d.size)) := by
  have hX := (Array.getElem?_eq_some_iff.1 p.data).1
  have hm := (Array.getElem?_eq_some_iff.1 p.head).1
  have atX := place_of (ch := ch) (ne := ne) p.data
  have atm := place_of (ch := ch) (ne := ne) p.head
  rw [p.dataAt.1, p.dataAt.2.2] at atX
  have le := (planOf regions ch ne).le_end (i := m + 1) hX
  rw [atX.1, atX.2] at le
  -- What the buffer has at the account's place before.
  have part : Part (planOf regions ch ne) (a.bytes (.input 0)) (m + 1) rd := C.parts _ _ (by rw [later_get, hrd, hG.2]; rfl)
  have rest : ∀ k, n ≤ k → k < (acctOf T₀ instr j).data.size + 10240 → (a.bytes (.input 0)).get! (near T₀ instr j + 88 + k) = 0 := fun k h1 h2 => by
    rw [← atX.1]
    by_cases c : k < rd.data.size
    · rw [part.same k c]; exact tidy k h1 c
    · exact part.zero k (by omega) (by rw [atX.2]; exact h2)
  by_cases e : n = d.size
  · rw [ite_eq_right (by simpa using e)] at run
    cases run
    rw [ite_eq_right (by simpa using e), cp.bytes.1, cp.bytes.2, ite_eq_right (by simpa using e), e]
    obtain ⟨a', h1, w⟩ := older_write (s := s) C.long C.one (o := near T₀ instr j + 88) d (by omega) c U
    have done_ : Cut (planOf regions ch ne) a' (later (fun i => if i = m + 1 then some d else G i) b) := by
      refine C.fill (X := m + 1) (d := d) hX hG.2 (by rw [atX.2]; exact room) w.rodata w.stack w.heap w.one w.long (fun k hk no => ?_) (fun k hk => ?_) (fun k h1 h2 => ?_)
      · rw [w.get k hk, ite_eq_right (by rw [atX.1, atX.2] at no; omega)]
      · rw [atX.1, w.get _ (by omega), ite_eq_left (by omega)]; congr 1; omega
      · rw [atX.2] at h2
        rw [atX.1, w.get _ (by omega), ite_eq_right (by omega)]; exact rest k (by omega) h2
    exact ⟨a', b, rfl, h1, done_, w.delta, .inl rfl⟩
  · rw [ite_eq_left e] at run
    -- The region of the header, where the length is written once more.
    have hh := p.headAt
    have addr : ∀ x : Nat, inputRegionStart.toNat + near T₀ instr j + 88 - 8 = inputRegionStart.toNat + (near T₀ instr j + 80) := fun _ => by omega
    have fn : Free G ca'.len := fun i hi => absurd hi (cp.len.2.1 i)
    let v := UInt64.ofNat d.size
    have C3 := C.later_store (by decide) fn gn v
    rw [exec_step (at_storeU64 t c U' b ca'.len d.size), cp.dataAddr.2, addr 0] at run
    -- Where `b` with the new length has the header.
    have b3m : (b.store ca'.len 8 v).input[m]? = some rh := by
      unfold Memory.store Memory.setBytes
      split
      · exact hrh.1
      · exact hrh.1
      · exact hrh.1
      · exact hrh.1
      · rename_i i hi; exact absurd hi (cp.len.2.1 i)
    obtain ⟨g1, g2⟩ := C3.later_place small hm hG.1 (by decide) (by rw [atm.1]; omega) b3m (o := near T₀ instr j + 80) (n := 8) (by rw [atm.1, hrh.2.1]; omega) hrh.2.2 t.memCfg
    obtain ⟨l', t1, e1, e2⟩ := Cpi.Kept.ok_bind run
    obtain ⟨rfl, tr⟩ := st_still (t := at_ t c U' (b.store ca'.len 8 v)) g1 e1
    have tr := g2.symm.trans tr
    cases tr
    rw [at_storeU64] at e2
    cases e2
    rw [atm.1]
    -- The older runtime.
    have sl : ca.serializedLen = n := cp.bytes.2
    obtain ⟨az, ez, zr, zs, zh, zd, zo, zl, zg⟩ : ∃ az, exec (if d.size < n then if ca.serializedLen < d.size then (fail (.instr .accountDataTooSmall) : SysM Unit) else zeroSerialized ca.data d.size ca.serializedLen else pure ()) (at_ s c U a) = (.ok (), at_ s c U az) ∧
        az.rodata = a.rodata ∧ az.stack = a.stack ∧ az.heap = a.heap ∧ az.resizeDelta = a.resizeDelta ∧ az.input = #[(planOf regions ch ne).whole (az.bytes (.input 0))] ∧ (az.bytes (.input 0)).size = (planOf regions ch ne).end_ ∧
        ∀ k, k < (planOf regions ch ne).end_ → (az.bytes (.input 0)).get! k = if near T₀ instr j + 88 + d.size ≤ k ∧ k < near T₀ instr j + 88 + n then 0 else (a.bytes (.input 0)).get! k := by
      by_cases lt : d.size < n
      · have sh := cp.short
        obtain ⟨az, h1, w⟩ := older_zeros (s := s) C.long C.one (o := near T₀ instr j + 88) lt (by omega) c U
        refine ⟨az, ?_, w.rodata, w.stack, w.heap, w.delta, w.one, w.long, fun k hk => ?_⟩
        · rw [ite_eq_left lt, sl, ite_eq_right (by omega), cp.bytes.1, ite_eq_right (by omega)]; exact h1
        · rw [w.get k hk, Path.zeros_size]
          by_cases x : near T₀ instr j + 88 + d.size ≤ k ∧ k < near T₀ instr j + 88 + n
          · rw [ite_eq_left (by omega), ite_eq_left x, Cpi.get_zeros]
          · rw [ite_eq_right (by omega), ite_eq_right x]
      · exact ⟨a, by rw [ite_eq_right lt]; rfl, rfl, rfl, rfl, rfl, C.one, C.long, fun k _ => by rw [ite_eq_right (by omega)]⟩
    have non := cp.len.2.1
    obtain ⟨p1, p2, p3, p4, p5⟩ := store_outside (a := a) (a' := az) non zr zs zh 8 v
    have b5 : (az.store ca'.len 8 v).bytes (.input 0) = az.bytes (.input 0) := by simp only [Memory.bytes, p4]
    have b5' : (a.store ca'.len 8 v).bytes (.input 0) = a.bytes (.input 0) := by simp only [Memory.bytes, (store_outside (a := a) (a' := a) non rfl rfl rfl 8 v).2.2.2.1]
    have o5 : (az.store ca'.len 8 v).input = #[(planOf regions ch ne).whole ((az.store ca'.len 8 v).bytes (.input 0))] := by rw [p4, b5]; exact zo
    have l5 : ((az.store ca'.len 8 v).bytes (.input 0)).size = (planOf regions ch ne).end_ := by rw [b5]; exact zl
    have o5' : (a.store ca'.len 8 v).input = #[(planOf regions ch ne).whole ((a.store ca'.len 8 v).bytes (.input 0))] := by rw [(store_outside (a := a) (a' := a) non rfl rfl rfl 8 v).2.2.2.1, b5']; exact C.one
    have l5' : ((a.store ca'.len 8 v).bytes (.input 0)).size = (planOf regions ch ne).end_ := by rw [b5']; exact C.long
    obtain ⟨wx, ws, wf⟩ := word0 (planOf regions ch ne) (near T₀ instr j + 80) v (by omega)
    have w6 := wf _ l5 o5
    have w4 := wf _ l5' o5'
    obtain ⟨a7, e7, w7⟩ := older_write (s := s) w6.long w6.one (o := near T₀ instr j + 88) d (by omega) c U
    have esl : exec (Sys.sliceSt ca.vmDataAddr 1 d.size) (at_ s c U az) = (.ok (if d.size = 0 then none else some ⟨.input 0, near T₀ instr j + 88⟩), at_ s c U az) := by
      rw [cp.dataAddr.1, Nat.add_assoc]
      have big : ¬ d.size > longMax := by unfold longMax; omega
      unfold Sys.sliceSt
      rw [ite_eq_right big]
      by_cases d0 : d.size = 0
      · rw [ite_eq_left d0, ite_eq_left d0]; rfl
      · rw [ite_eq_right d0, ite_eq_right d0, exec_step (st_goes (s := at_ s c U az) (by omega) (Cpi.growForWrite_flat _ dep _ _ _) (whole_place zo zl small (by omega) (by omega) _) (fun h => by cases h) (Nat.mod_one _))]
        rfl
    have eh : exec (Sys.st (ca.vmDataAddr - 8) 8 8) (at_ s c U (az.store ca'.len 8 v)) = (.ok ⟨.input 0, near T₀ instr j + 80⟩, at_ s c U (az.store ca'.len 8 v)) := by
      rw [cp.dataAddr.1, addr 0]
      refine st_goes (s := at_ s c U (az.store ca'.len 8 v)) (by decide) (Cpi.growForWrite_flat _ dep _ _ _) (whole_place o5 l5 small (by decide) (by omega) _) (fun h => by cases h) ?_
      show (Memory.hostAddr (az.store ca'.len 8 v) ⟨.input 0, near T₀ instr j + 80⟩) % 8 = 0
      have : (az.store ca'.len 8 v).input[0]? = some ((planOf regions ch ne).whole ((az.store ca'.len 8 v).bytes (.input 0))) := by
        conv => lhs; rw [o5]
        simp
      simp only [Memory.hostAddr, this, Plan.whole, Option.map_some, Option.getD_some]
      omega
    have run' : exec (do
        (if d.size < n then if ca.serializedLen < d.size then (fail (.instr .accountDataTooSmall) : SysM Unit) else zeroSerialized ca.data d.size ca.serializedLen else pure ())
        let data ← sliceSt ca.vmDataAddr 1 d.size
        storeU64 ca.len d.size
        storeU64 (← st (ca.vmDataAddr - 8) 8 8) d.size
        writeSerialized data d) (at_ s c U a) = (.ok (), at_ s c U a7) := by
      rw [exec_step ez, exec_step esl, cp.len.1, exec_step (at_storeU64 s c U az ca'.len d.size), exec_step eh, exec_step (at_storeU64 s c U _ _ d.size)]
      exact e7
    -- The two as one.
    have gh : Sim.Good (planOf regions ch ne) true 8 ⟨.input m, near T₀ instr j + 80 - h.vaddrOffset⟩ (b.store ca'.len 8 v) := by
      refine ⟨.inr ?_, fun i hi => by cases hi; exact hm, fun _ i r hi hr => by cases hi; rw [b3m] at hr; cases hr; exact hrh.2.2⟩
      show _ ≤ ((b.store ca'.len 8 v).bytes (.input m)).size
      rw [bytes_input b3m, hrh.2.1]; dsimp only; omega
    have C4 := C3.later_store (by decide) (fun i hi => by cases hi; exact hG.1) gh v
    have fl : (planOf regions ch ne).flat ca'.len = ca'.len := Plan.flat_other _ non
    rw [fl, Plan.flat_input, atm.1, show h.vaddrOffset + (near T₀ instr j + 80 - h.vaddrOffset) = near T₀ instr j + 80 by omega] at C4
    have before : ∀ k, k < (planOf regions ch ne).end_ → (a7.bytes (.input 0)).get! k = if near T₀ instr j + 88 ≤ k ∧ k < near T₀ instr j + 88 + d.size then d.get! (k - (near T₀ instr j + 88)) else
        if near T₀ instr j + 80 ≤ k ∧ k < near T₀ instr j + 80 + 8 then wx.get! (k - (near T₀ instr j + 80)) else if near T₀ instr j + 88 + d.size ≤ k ∧ k < near T₀ instr j + 88 + n then 0 else (a.bytes (.input 0)).get! k := fun k hk => by
      rw [w7.get k hk, w6.get k hk, ws, b5, zg k hk]
    have done_ : Cut (planOf regions ch ne) a7 (later (fun i => if i = m + 1 then some d else G i) ((b.store ca'.len 8 v).store ⟨.input m, near T₀ instr j + 80 - h.vaddrOffset⟩ 8 v)) := by
      have sh := cp.short
      refine C4.fill (X := m + 1) (d := d) hX hG.2 (by rw [atX.2]; exact room) (w7.rodata.trans (w6.rodata.trans (p1.trans w4.rodata.symm))) (w7.stack.trans (w6.stack.trans (p2.trans w4.stack.symm))) (w7.heap.trans (w6.heap.trans (p3.trans w4.heap.symm))) w7.one w7.long
        (fun k hk no => ?_) (fun k hk => ?_) (fun k h1 h2 => ?_)
      · rw [atX.1, atX.2] at no
        rw [before k hk, ite_eq_right (by omega), w4.get k hk, ws, b5']
        by_cases x : near T₀ instr j + 80 ≤ k ∧ k < near T₀ instr j + 80 + 8
        · rw [ite_eq_left x, ite_eq_left x]
        · rw [ite_eq_right x, ite_eq_right x, ite_eq_right (by omega)]
      · rw [atX.1, before _ (by omega), ite_eq_left (by omega)]; congr 1; omega
      · rw [atX.2] at h2
        rw [atX.1, before _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases x : k < n
        · rw [ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega)]; exact rest k (by omega) h2
    exact ⟨a7, _, rfl, by rw [ite_eq_left e]; exact run', done_, w7.delta.trans (w6.delta.trans (p5.trans zd)), .inr rfl⟩

end
end SolanaLift.Layout
