-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Quiet

/-!
# What the caller says of the accounts that it passes on

For each account of the instruction that a program invokes, `sol_invoke_signed_c` finds the caller's own copy: the pointers have to be those that the loader gave, so they lead to the account's header in the input. `caller_account`: over regions it finds
what it finds over the one buffer (`Copy`), and neither memory is changed by looking.
-/

namespace SolanaLift.Layout
open Svm Svm.Sys SolanaLift.Refine SolanaLift.Path
open Cpi (exec)

set_option autoImplicit false

section
variable {P : Plan} {a b : Memory}

/-- The region of an address. -/
theorem Cut.idx_of (C : Cut P a b) {i o : Nat} (hi : i < P.n) (h1 : P.at_ i ≤ o) (h2 : o < P.at_ i + P.room i) : b.inputIdx o = i := by
  unfold Memory.inputIdx
  have hs : i < b.input.size := by rw [C.count]; exact hi
  have p := C.parts _ _ (Array.getElem?_eq_getElem hs)
  have : b.input.findIdx? (fun r => decide (o < r.vaddrOffset + r.addressSpaceReserved)) = some i := by
    rw [Array.findIdx?_eq_some_iff_getElem]
    refine ⟨hs, by rw [p.place, p.room]; simpa using h2, fun k hk => ?_⟩
    have q := C.parts _ _ (Array.getElem?_eq_getElem (show k < b.input.size by omega))
    have := P.after hk hi
    rw [q.place, q.room]; simp only [decide_eq_true_eq]; omega
  rw [this]; rfl

/-- An address of the input, by its number. -/
theorem input_addr {o : Nat} (h : o < 2 ^ 32) : (UInt64.ofNat (inputRegionStart.toNat + o) >>> 32).toNat = 4 ∧ (UInt64.ofNat (inputRegionStart.toNat + o) &&& 0xffffffff).toNat = o ∧ (UInt64.ofNat (inputRegionStart.toNat + o) >>> 32) = 4 := by
  have e : (UInt64.ofNat (inputRegionStart.toNat + o)).toNat = 4 * 2 ^ 32 + 0 + o := by
    rw [UInt64.toNat_ofNat']; simp only [show inputRegionStart.toNat = 17179869184 from rfl]; omega
  obtain ⟨h1, h2⟩ := split_addr (R := 4) (k := 0) (off := o) (len := 1) (size := 2 ^ 32) e (by decide) (by omega) (Nat.le_refl _)
  exact ⟨h1, by omega, UInt64.toNat_inj.mp h1⟩

/-- A store where there is room for it makes nothing grow. -/
theorem Cut.grow_none (C : Cut P a b) {c : MemCfg} {i o n : Nat} (hi : i < P.n) (h1 : P.at_ i ≤ o) (n0 : 0 < n) {r : InputRegion} (hr : b.input[i]? = some r) (h2 : o + n ≤ P.at_ i + r.data.size) (small : P.end_ ≤ 2 ^ 32) :
    b.growForWrite c (UInt64.ofNat (inputRegionStart.toNat + o)) n = b := by
  have p := C.parts _ _ hr
  have := p.fits; have := P.le_end hi
  obtain ⟨e1, e2, e3⟩ := input_addr (o := o) (by omega)
  unfold Memory.growForWrite
  split
  · rfl
  · simp only [e2, C.idx_of hi h1 (by omega), hr, p.place]
    rw [ite_eq_left (by omega)]

/-- Nor does one outside of the input. -/
theorem grow_outside {b : Memory} {c : MemCfg} {va n : Nat} (h : va < inputRegionStart.toNat) : b.growForWrite c (UInt64.ofNat va) n = b := by
  have h : va < 17179869184 := h
  have : (UInt64.ofNat va >>> 32) ≠ 4 := fun e => by
    have := congrArg UInt64.toNat e
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat'] at this
    simp only [UInt64.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow] at this
    omega
  unfold Memory.growForWrite
  rw [ite_eq_left (by simp [this])]

/-- What a translation for writing finds, when nothing grows. -/
theorem st_still {va al n : Nat} {t t' : SysState} {l : Loc} (g : t.vm.mem.growForWrite t.memCfg (UInt64.ofNat va) n = t.vm.mem) (h : exec (Sys.st va al n) t = (.ok l, t')) :
    t' = t ∧ t.vm.mem.translate t.memCfg (UInt64.ofNat va) n true = some l := by
  unfold Sys.st at h
  split at h
  · obtain ⟨_, _, e, _⟩ := Cpi.Kept.ok_bind h; cases e
  · obtain ⟨s₀, s₁, e1, h⟩ := Cpi.Kept.ok_bind h
    cases e1
    dsimp only at h
    rw [g] at h
    obtain ⟨_, s₂, e2, h⟩ := Cpi.Kept.ok_bind h
    cases e2
    have := Cpi.Kept.finish_ok h
    exact ⟨this.1, this.2⟩

/-- The region of an address of the input where it is translated. -/
theorem Cut.translate_at (C : Cut P a b) {c : MemCfg} {i o n : Nat} (hi : i < P.n) (h1 : P.at_ i ≤ o) (h2 : o < P.at_ i + P.room i) (small : P.end_ ≤ 2 ^ 32) {w : Bool} {l : Loc}
    (h : b.translate c (UInt64.ofNat (inputRegionStart.toNat + o)) n w = some l) : l = ⟨.input i, o - P.at_ i⟩ := by
  have := P.le_end hi
  obtain ⟨e1, e2, -⟩ := input_addr (o := o) (by omega)
  have hs : i < b.input.size := by rw [C.count]; exact hi
  have p := C.parts _ _ (Array.getElem?_eq_getElem hs)
  unfold Memory.translate at h
  dsimp only at h
  rw [e1, e2] at h
  simp only [C.idx_of hi h1 h2, Array.getElem?_eq_getElem hs, p.place] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

/-- A place outside of the input is one in both. -/
theorem translate_outside {b : Memory} {c : MemCfg} {va n : Nat} (hv : va < inputRegionStart.toNat) {w : Bool} {l : Loc} (h : b.translate c (UInt64.ofNat va) n w = some l) : ∀ i, l.region ≠ .input i := by
  have hv : va < 17179869184 := hv
  have r4 : (UInt64.ofNat va >>> 32).toNat < 4 := by
    rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat']
    simp only [UInt64.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
    omega
  intro i e
  unfold Memory.translate at h
  dsimp only at h
  generalize (UInt64.ofNat va >>> 32).toNat = R at h r4
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; cases e; done) | (exfalso; omega)

end

/-! ## One account's copy -/

/-- What stays the same while a program runs: the instruction, where its accounts were laid out, and the two feature sets. -/
structure Caller (T₀ : TxnCtx) (instr : InstrInfo) (regions : Array RegionDesc) (metas : Array AccMeta) (f f' : FeatureSet) (c c' : InvokeCtx) : Prop where
  known : Known T₀ instr regions metas
  layouts : Layouts f f'
  ix : c'.instr = instr
  regs : c'.regions = regions
  older : ∃ n, c.regions = #[wholeRegion n]
  notes : c'.accMetas = metas
  feats : c.features = f ∧ c'.features = f'
  count : instr.accounts.size ≤ maxInstrAccounts

/-- The caller's copy of the account in place `j`, as both runtimes find it: `n` is the length that the caller says. -/
structure Copy (P : Plan) (T₀ : TxnCtx) (instr : InstrInfo) (regions : Array RegionDesc) (lenAt j n : Nat) (w : Bool) (ca ca' : CallerAccount) (t : SysState) : Prop where
  index : ca.indexInCaller = j ∧ ca'.indexInCaller = j
  writable : ca.writable = w ∧ ca'.writable = w
  orig : ca.origDataLen = (acctOf T₀ instr j).data.size ∧ ca'.origDataLen = (acctOf T₀ instr j).data.size
  dataAddr : ca.vmDataAddr = inputRegionStart.toNat + near T₀ instr j + 88 ∧ ca'.vmDataAddr = inputRegionStart.toNat + near T₀ instr j + 88
  lamports : ∀ m h d, Placed T₀ instr regions j m h d → ca'.lamports = ⟨.input m, near T₀ instr j + 72 - h.vaddrOffset⟩
  lamports' : ca.lamports = P.flat ca'.lamports ∧ Sim.Good P true 8 ca'.lamports t.vm.mem
  owner : ∀ m h d, Placed T₀ instr regions j m h d → ca'.owner = ⟨.input m, near T₀ instr j + 40 - h.vaddrOffset⟩
  owner' : ca.owner = P.flat ca'.owner ∧ Sim.Good P true 32 ca'.owner t.vm.mem
  len : ca.len = ca'.len ∧ (∀ i, ca'.len.region ≠ .input i) ∧ Sim.Good P true 8 ca'.len t.vm.mem ∧ t.vm.mem.translate t.memCfg (UInt64.ofNat lenAt) 8 true = some ca'.len
  says : (t.vm.mem.load ca'.len 8).toNat = n
  short : n ≤ (acctOf T₀ instr j).data.size + 10240
  bytes : ca.data = (if n = 0 then none else some ⟨.input 0, near T₀ instr j + 88⟩) ∧ ca.serializedLen = n

/-! ## Looking changes nothing -/

/-- The same state with other units. -/
abbrev with_ (s : SysState) (c : Nat) : SysState := at_ s c s.ctx.txn s.vm.mem

/-- From `s` and `t`, with any units: when `y` goes through over regions, `x` does over the one buffer, with results related by `R`, and both spend the same units and change nothing else. -/
def Looks {α β : Type} (s t : SysState) (x : SysM α) (y : SysM β) (R : α → β → Prop) : Prop :=
  ∀ c b t', exec y (with_ t c) = (.ok b, t') → ∃ c' a, t' = with_ t c' ∧ exec x (with_ s c) = (.ok a, with_ s c') ∧ R a b

namespace Looks
variable {α β γ δ : Type} {s t : SysState} {P : Plan}

theorem rel (r : Rel P s t) (c : Nat) : Rel P (with_ s c) (with_ t c) := { r with cu := rfl }

theorem pure {a : α} {b : β} {R : α → β → Prop} (h : R a b) : Looks s t (Pure.pure a) (Pure.pure b) R := fun c b' t' h' => by
  cases h'; exact ⟨c, a, rfl, rfl, h⟩

theorem bind {x : SysM α} {y : SysM β} {f : α → SysM γ} {g : β → SysM δ} {R : α → β → Prop} {R' : γ → δ → Prop} (h : Looks s t x y R) (hf : ∀ a b, R a b → Looks s t (f a) (g b) R') :
    Looks s t (x >>= f) (y >>= g) R' := fun c d t' e => by
  obtain ⟨b, t1, e1, e2⟩ := Cpi.Kept.ok_bind e
  obtain ⟨c, a, rfl, h1, q⟩ := h c b t1 e1
  obtain ⟨c', a', h2, h3, q'⟩ := hf a b q c d t' e2
  exact ⟨c', a', h2, by rw [Cpi.Sim.run_bind, h1]; exact h3, q'⟩

theorem of_sim {x y : SysM α} {R : α → α → SysState → Prop} (r : Rel P s t) (h : ∀ c, Sim P (with_ s c) (with_ t c) x y R) (qx : Quiet x) (qy : Quiet y) : Looks s t x y fun a b => ∃ c, R a b (with_ t c) := fun c b t' e => by
  have h := h c (rel r c)
  rw [e] at h
  obtain ⟨a, s', e', r', st, q⟩ := h
  have h1 := qx _ a s' e'
  have h2 := qy _ b t' e
  refine ⟨t'.vm.cu, a, h2, ?_, t'.vm.cu, by rw [h2] at q; exact q⟩
  rw [e', ← r'.cu]; exact congrArg _ h1

/-- With the same result. -/
theorem of_same {x y : SysM α} (r : Rel P s t) (h : ∀ c, Sim P (with_ s c) (with_ t c) x y Eqv) (qx : Quiet x) (qy : Quiet y) : Looks s t x y fun a b => a = b := fun c b t' e => by
  obtain ⟨c', a, h1, h2, _, q⟩ := of_sim r h qx qy c b t' e
  exact ⟨c', a, h1, h2, q⟩

theorem fail (e : SyscallErr) (x : SysM α) {R : α → β → Prop} : Looks s t x (Sys.fail e : SysM β) R := fun _ _ _ h => by cases h
theorem fail_bind (e : SyscallErr) (g : γ → SysM β) (x : SysM α) {R : α → β → Prop} : Looks s t x ((Sys.fail e : SysM γ) >>= g) R := fun _ _ _ h => by cases h

theorem ite {c : Prop} [Decidable c] {x x' : SysM α} {y y' : SysM β} {R : α → β → Prop} (h : c → Looks s t x y R) (h' : ¬ c → Looks s t x' y' R) : Looks s t (if c then x else x') (if c then y else y') R := by
  split
  · exact h ‹_›
  · exact h' ‹_›

theorem getCtx {f : InvokeCtx → SysM α} {g : InvokeCtx → SysM β} {R : α → β → Prop} (h : Looks s t (f s.ctx) (g t.ctx) R) : Looks s t (Sys.getCtx >>= f) (Sys.getCtx >>= g) R := h

theorem charge (r : Rel P s t) (n : Nat) : Looks s t (Sys.charge n) (Sys.charge n) fun _ _ => True := fun c b t' e => by
  obtain ⟨c', a, h1, h2, -⟩ := of_same r (fun c => Sim.charge n) (Quiet.charge n) (Quiet.charge n) c b t' e
  exact ⟨c', a, h1, h2, trivial⟩

/-- A place to write, where nothing grows. -/
theorem st (r : Rel P s t) {va al n : Nat} (hal : al ∣ 8) (g : t.vm.mem.growForWrite t.memCfg (UInt64.ofNat va) n = t.vm.mem) :
    Looks s t (Sys.st va al n) (Sys.st va al n) fun a b => a = P.flat b ∧ Sim.Good P true n b t.vm.mem ∧ t.vm.mem.translate t.memCfg (UInt64.ofNat va) n true = some b := fun c b t' e => by
  have h := Sim.st (P := P) (s := with_ s c) (t := with_ t c) va al n hal (rel r c)
  rw [e] at h
  obtain ⟨a, s', e', r', st, q⟩ := h
  obtain ⟨h1, h2⟩ := st_still (t := with_ t c) g e
  obtain ⟨h3, -⟩ := Cpi.Kept.st_ok (s := with_ s c) r.older e'
  subst h1; subst h3
  exact ⟨c, a, rfl, e', q.1, q.2.1, h2⟩

/-- A word that is read. -/
theorem load (r : Rel P s t) {l : Loc} {w : Bool} (g : Sim.Good P w 8 l t.vm.mem) : Looks s t (Sys.loadU64 (P.flat l)) (Sys.loadU64 l) fun a b => a = b ∧ (t.vm.mem.load l 8).toNat = b := fun c b t' e => by
  have e : (Except.ok (t.vm.mem.load l 8).toNat, with_ t c) = ((Except.ok b : Except (Halt SyscallErr) Nat), t') := e
  obtain ⟨e1, rfl⟩ := Prod.mk.inj e
  obtain rfl := Except.ok.inj e1
  refine ⟨c, (s.vm.mem.load (P.flat l) 8).toNat, rfl, rfl, ?_, rfl⟩
  rw [r.mem.load g.fits]

/-- Something that the older runtime alone looks at. -/
theorem apart {x : SysM α} {a : α} (h : ∀ c, exec x (with_ s c) = (.ok a, with_ s c)) (b : β) : Looks s t x (Pure.pure b) fun u v => u = a ∧ v = b := fun c b' t' e => by
  cases e
  exact ⟨c, a, rfl, h c, rfl, rfl⟩

end Looks

variable {T₀ : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {f f' : FeatureSet} {ch : Chained regions} {ne : 0 < regions.size} {s t : SysState}

theorem place_of {k : Nat} {d : RegionDesc} (h : regions[k]? = some d) : (planOf regions ch ne).at_ k = d.vaddrOffset ∧ (planOf regions ch ne).room k = d.addressSpaceReserved := by
  simp only [planOf, h, Option.map_some, Option.getD_some, and_self]

/-- A place of an account's header that is written. -/
theorem header_place (K : Known T₀ instr regions metas) (r : Rel (planOf regions ch ne) s t) (small : (planOf regions ch ne).end_ ≤ 2 ^ 32) (plain : ∀ (k : Nat) (d : RegionDesc) (r : InputRegion), regions[k]? = some d → t.vm.mem.input[k]? = some r → d.account = none → r.data.size = d.regionSz)
    {j : Nat} (hj : j < instr.accounts.size) (fj : Fresh instr j) {o n al : Nat} (n0 : 0 < n) (ho : o + n ≤ 88) (hal : al ∣ 8) :
    Looks s t (Sys.st (inputRegionStart.toNat + near T₀ instr j + o) al n) (Sys.st (inputRegionStart.toNat + near T₀ instr j + o) al n) fun a b =>
      a = (planOf regions ch ne).flat b ∧ Sim.Good (planOf regions ch ne) true n b t.vm.mem ∧ ∀ m h d, Placed T₀ instr regions j m h d → b = ⟨.input m, near T₀ instr j + o - h.vaddrOffset⟩ := by
  obtain ⟨m, h, d, p, -⟩ := K.table.placed j hj fj
  have hm := (Array.getElem?_eq_some_iff.1 p.head).1
  have hs : m < t.vm.mem.input.size := by rw [r.mem.count]; exact hm
  have at_ := place_of (ch := ch) (ne := ne) p.head
  have sz := plain m h _ p.head (Array.getElem?_eq_getElem hs) p.headBuf.2.1
  have fits := (r.mem.parts m _ (Array.getElem?_eq_getElem hs)).fits
  have hp := p.headAt
  -- The account's record begins in its own region: the header is written as one piece.
  have lo : h.vaddrOffset ≤ near T₀ instr j := by
    rcases K.table.of_ m h p.head with x | ⟨j', m', h', _, _, _, p', _⟩
    · omega
    · have := p.headBuf.1; rw [p'.dataOf.1] at this; cases this
  rw [show inputRegionStart.toNat + near T₀ instr j + o = inputRegionStart.toNat + (near T₀ instr j + o) by omega]
  have g : t.vm.mem.growForWrite t.memCfg (UInt64.ofNat (inputRegionStart.toNat + (near T₀ instr j + o))) n = t.vm.mem :=
    r.mem.grow_none hm (by rw [at_.1]; omega) n0 (Array.getElem?_eq_getElem hs) (by rw [at_.1, sz]; omega) small
  intro c b t' e
  obtain ⟨c, a, h1, h2, h3, h4, h5⟩ := Looks.st r hal g c b t' e
  refine ⟨c, a, h1, h2, h3, h4, fun m' h' d' p' => ?_⟩
  obtain rfl : m' = m := by have := K.table.one _ _ _ _ j p'.data p.data p'.dataOf.2.1 p.dataOf.2.1; omega
  have := p'.head; rw [p.head] at this; cases this
  have := r.mem.translate_at hm (by rw [at_.1]; omega) (by rw [at_.1, at_.2] at *; omega) small h5
  rw [this, at_.1]

attribute [local irreducible] near

/-- In the one buffer every place can be written. -/
theorem older_place {P : Plan} (r : Rel P s t) (small : P.end_ ≤ 2 ^ 32) {o n : Nat} (n0 : 0 < n) (fit : o + n ≤ P.end_) : exec (Sys.sliceSt (inputRegionStart.toNat + o) 1 n) s = (.ok (some ⟨.input 0, o⟩), s) := by
  obtain ⟨e1, e2, -⟩ := input_addr (o := o) (by omega)
  have big : ¬ n > longMax := by unfold longMax; omega
  have g : s.vm.mem.growForWrite s.memCfg (UInt64.ofNat (inputRegionStart.toNat + o)) n = s.vm.mem := Cpi.growForWrite_flat _ r.older _ _ _
  have tr : s.vm.mem.translate s.memCfg (UInt64.ofNat (inputRegionStart.toNat + o)) n true = some ⟨.input 0, o⟩ := by
    have e0 : s.vm.mem.input[s.vm.mem.inputIdx o]? = some (P.whole (s.vm.mem.bytes (.input 0))) := by
      rw [r.mem.idx_a]
      conv => lhs; rw [r.mem.one]
      simp
    unfold Memory.translate
    dsimp only
    rw [e1, e2]
    rw [r.mem.idx_a] at e0
    simp only [r.mem.idx_a, e0]
    simp only [Plan.whole, r.mem.long, Nat.sub_zero, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by omega)]
  have st_ : exec (Sys.st (inputRegionStart.toNat + o) 1 n) s = (.ok ⟨.input 0, o⟩, s) := by
    unfold Sys.st
    rw [ite_eq_right big, Cpi.Sim.run_bind]
    show exec (Sys.setMem _ >>= _) s = _
    rw [Cpi.Sim.run_bind]
    show exec (Sys.finishTranslate ((s.vm.mem.growForWrite s.memCfg _ _).translate s.memCfg _ _ _) _ _ _ _) { s with vm := { s.vm with toMachine := s.vm.toMachine.setMem (s.vm.mem.growForWrite s.memCfg _ _) } } = _
    rw [g, tr]
    unfold Sys.finishTranslate
    dsimp only
    rw [ite_eq_right (by simp), Cpi.Sim.run_bind]
    show exec (Sys.getMem >>= _) s = _
    rw [Cpi.Sim.run_bind]
    show exec (if _ ∧ (s.vm.mem.hostAddr ⟨.input 0, o⟩) % 1 ≠ 0 then _ else _) s = _
    rw [ite_eq_right (by simp [Nat.mod_one])]
    rfl
  unfold Sys.sliceSt
  rw [ite_eq_right big, ite_eq_right (by omega), Cpi.Sim.run_bind, st_]
  rfl

/-- What stays the same while a program runs. -/
structure Seen (T₀ : TxnCtx) (instr : InstrInfo) (regions : Array RegionDesc) (metas : Array AccMeta) (ch : Chained regions) (ne : 0 < regions.size) (f f' : FeatureSet) (s t : SysState) : Prop where
  caller : Caller T₀ instr regions metas f f' s.ctx t.ctx
  rel : Rel (planOf regions ch ne) s t
  small : (planOf regions ch ne).end_ ≤ 2 ^ 32
  plain : ∀ (k : Nat) (d : RegionDesc) (r : InputRegion), regions[k]? = some d → t.vm.mem.input[k]? = some r → d.account = none → r.data.size = d.regionSz
  headers : ∀ (k : Nat) (d : RegionDesc) (r : InputRegion), regions[k]? = some d → t.vm.mem.input[k]? = some r → d.account = none → r.writable = true
  notDeprecated : t.ctx.isDeprecated = false

/-- **The caller's copy of an account is found the same.** -/
theorem caller_account (S : Seen T₀ instr regions metas ch ne f f' s t) {j : Nat} (hj : j < instr.accounts.size) (fj : Fresh instr j) (infosVa : Nat) (raw : ByteArray) (k : Nat) (w : Bool) :
    Looks s t (Sys.translateCallerAccount .c infosVa raw k j w) (Sys.translateCallerAccount .c infosVa raw k j w) fun ca ca' => ∃ n, Copy (planOf regions ch ne) T₀ instr regions (infosVa + k * 56 + 16) j n w ca ca' t := by
  have K := S.caller.known
  obtain ⟨m, h, d, p, note⟩ := K.table.placed j hj fj
  have hn : j < metas.size := by rw [K.table.size]; exact hj
  have note' : metas[j]? = some (noted T₀ instr j (some m)) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn, Option.getD_some] at note
    rw [Array.getElem?_eq_getElem hn, note]
  have m1 : (t.ctx.accMetas[j]?.getD {}) = noted T₀ instr j (some m) := by rw [S.caller.notes, note']; rfl
  have m2 : (s.ctx.accMetas[j]?.getD {}) = noted T₀ instr j none := by rw [S.rel.ctx.metas, S.caller.notes, Array.getElem?_map, note']; rfl
  unfold Sys.translateCallerAccount
  refine Looks.getCtx ?_
  dsimp only
  rw [m1, m2]
  generalize CpiAbi.cInfoCodec.readAt CpiAbi.c.infoSize raw (k * CpiAbi.c.infoSize) = info
  generalize CpiAbi.rustInfoCodec.readAt CpiAbi.c.infoSize raw (k * CpiAbi.c.infoSize) = rinfo
  dsimp only [noted]
  refine Looks.ite (fun _ => Looks.fail_bind _ _ _) fun _ => Looks.ite (fun _ => Looks.fail_bind _ _ _) fun ow => ?_
  refine Looks.bind (R := fun a b => a = info.lamportsAddr ∧ b = info.lamportsAddr) (Looks.pure ⟨rfl, rfl⟩) fun x y q => ?_
  obtain ⟨rfl, rfl⟩ := q
  refine Looks.ite (fun _ => Looks.fail_bind _ _ _) fun la => ?_
  have la := Decidable.not_not.1 la
  have ow := Decidable.not_not.1 ow
  rw [la, ow]
  refine Looks.bind (header_place K S.rel S.small S.plain hj fj (by decide) (by decide) ⟨1, rfl⟩) fun lam lam' q1 => ?_
  refine Looks.bind (header_place K S.rel S.small S.plain hj fj (by decide) (by decide) ⟨8, rfl⟩) fun own own' q2 => ?_
  refine Looks.bind (R := fun a b => a = (info.dataAddr, infosVa + k * CpiAbi.c.infoSize + CpiAbi.cDataLenOff) ∧ b = (info.dataAddr, infosVa + k * CpiAbi.c.infoSize + CpiAbi.cDataLenOff)) (Looks.pure ⟨rfl, rfl⟩) fun x y q => ?_
  obtain ⟨rfl, rfl⟩ := q
  dsimp only
  refine Looks.ite (fun _ => Looks.fail_bind _ _ _) fun da => Looks.ite (fun _ => Looks.fail_bind _ _ _) fun out => ?_
  have da := Decidable.not_not.1 da
  have out : infosVa + k * CpiAbi.c.infoSize + CpiAbi.cDataLenOff < inputRegionStart.toNat := Nat.lt_of_not_ge out
  refine Looks.bind (Looks.st S.rel (⟨8, rfl⟩) (grow_outside out)) fun ln ln' q3 => ?_
  obtain ⟨rfl, gl, tl⟩ := q3
  have nin := translate_outside out tl
  have fl : (planOf regions ch ne).flat ln' = ln' := Plan.flat_other _ nin
  refine Looks.bind (Looks.load S.rel gl) fun q y e => ?_
  obtain ⟨rfl, hq⟩ := e
  have dep : s.ctx.isDeprecated = false := S.rel.ctx.deprecated.trans S.notDeprecated
  have v1 : s.ctx.features.active .virtual_address_space_adjustments = false := by rw [S.caller.feats.1]; exact S.caller.layouts.older
  have v2 : t.ctx.features.active .virtual_address_space_adjustments = true := by rw [S.caller.feats.2]; exact S.caller.layouts.regions
  have v3 : t.ctx.features.active .account_data_direct_mapping = true := by rw [S.caller.feats.2]; exact S.caller.layouts.direct
  rw [dep, S.notDeprecated]
  simp only [reservedFor, v1, v2, v3, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, ite_true, show maxPermittedDataIncrease = 10240 from rfl]
  refine Looks.ite (fun _ => Looks.fail_bind _ _ _) fun short => ?_
  have short := Nat.le_of_not_gt short
  -- Where the older runtime finds the data.
  have dat : ∀ c, exec (Sys.sliceSt info.dataAddr 1 q) (with_ s c) = (.ok (if q = 0 then none else some ⟨.input 0, near T₀ instr j + 88⟩), with_ s c) := fun c => by
    rw [da]
    by_cases q0 : q = 0
    · subst q0; rfl
    · have le := (planOf regions ch ne).le_end (i := m + 1) (Array.getElem?_eq_some_iff.1 p.data).1
      rw [(place_of p.data).1, (place_of p.data).2, p.dataAt.1, p.dataAt.2.2] at le
      rw [ite_eq_right q0, Nat.add_assoc]
      exact older_place (Looks.rel S.rel c) S.small (by omega) (by omega)
  refine Looks.bind (Looks.apart dat _) fun x y e => ?_
  obtain ⟨rfl, rfl⟩ := e
  simp only [pure_bind]
  refine Looks.bind (Looks.charge S.rel _) fun _ _ _ => Looks.pure ?_
  exact ⟨q, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨da, da⟩, q1.2.2, ⟨q1.1, q1.2.1⟩, q2.2.2, ⟨q2.1, q2.2.1⟩, ⟨fl, nin, gl, tl⟩, hq, short, ⟨rfl, rfl⟩⟩

end SolanaLift.Layout
