-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Layout.Refresh

/-!
# A program that invokes another

`invoked`: when `sol_invoke_signed_c` goes through over regions, it does over the one buffer, and between the two worlds all is again as it was, if the callee goes through in both (`Follows`). Two things are left out by name:

* the caller leaves bytes behind (`Litters`). It passes on an account and says that it is shorter than it is, and past the end that it says there are bytes other than zero. The older layout has them in its buffer still when the account grows again;
  today's cuts them off;
* the callee is one of those that are left out (`Out`).
-/

namespace SolanaLift.Layout
open Svm Svm.Sys SolanaLift.Refine SolanaLift.Path
open Cpi (exec)

set_option autoImplicit false
attribute [local irreducible] near

/-- The caller as the runtime finds it at the call: each account has what its region has. -/
def pulled (t : SysState) : SysState := { t with ctx := { t.ctx with txn := pullAccounts t.ctx.regions t.ctx.instr t.ctx.txn t.vm.mem } }

/-- The accounts are given what the caller made of its copies. -/
def given (cas : Array CallerAccount) : SysM (Array Bool) := forIn cas (#[] : Array Bool) fun ca r => do let b ← Sys.updateCalleeAccount ca; pure (.yield (r.push (ca.writable || b)))

/-- The table as it is given to an instruction that is invoked. -/
def traced (T : TxnCtx) (callee : InstrInfo) : TxnCtx := { T with trace := T.trace.push { instr := callee, stackHeight := T.stackHeight + 1 } }

/-- The program at `t` invokes `callee`, which begins with the accounts `U` and `u` units. -/
def Invokes (a b c d e : Nat) (t : SysState) (callee : InstrInfo) (U : TxnCtx) (u : Nat) : Prop :=
  ∃ cas t₁ fl t₂, exec (asked a b c d e) (pulled t) = (.ok (callee, cas), t₁) ∧ exec (given cas) t₁ = (.ok fl, t₂) ∧ U = traced t₂.ctx.txn callee ∧ u = t₂.vm.cu

/-- It passes on an account that has bytes other than zero past the end that it says. -/
def Litters (a b c d e : Nat) (t : SysState) : Prop :=
  ∃ callee cas t₁ ca x k, exec (asked a b c d e) (pulled t) = (.ok (callee, cas), t₁) ∧ ca ∈ cas ∧ (pulled t).ctx.txn.accounts[idxOf t.ctx.instr ca.indexInCaller]? = some x ∧ (t.vm.mem.load ca.len 8).toNat ≤ k ∧ k < x.data.size ∧ x.data.get! k ≠ 0

/-- What the copies get. -/
def writes (cas : Array CallerAccount) (fl : Array Bool) : SysM Unit := do
  forIn cas PUnit.unit fun ca _ => (if ca.writable = true then Sys.updateCallerAccount ca else pure ()) >>= fun _ => pure (ForInStep.yield PUnit.unit)
  let ctx ← getCtx
  if ctx.features.active .virtual_address_space_adjustments then
    forIn (cas.zip fl) PUnit.unit fun x _ => (if x.2 = true then Sys.updateCallerRegion x.1 else pure ()) >>= fun _ => pure (ForInStep.yield PUnit.unit)
  else pure ()

/-- What is done when the accounts are up to date. -/
def runs (invoke : Invoker) (callee : InstrInfo) (cas : Array CallerAccount) (fl : Array Bool) : SysM Unit := do
  let s ← get
  let o := invoke (traced s.ctx.txn callee) callee s.vm.cu
  set { s with vm := { s.vm with cu := o.cu }, ctx := { s.ctx with txn := o.txn } }
  match o.result with
    | .error h => throw (h.map .instr)
    | .ok () => setR0 0 >>= fun _ => writes cas fl

theorem bind_eq {α β : Type} {x y : SysM α} {f g : α → SysM β} (h : x = y) (h' : ∀ a, f a = g a) : x >>= f = y >>= g := by subst h; exact congrArg _ (funext h')

theorem second_eq (invoke : Invoker) (callee : InstrInfo) (cas : Array CallerAccount) : second invoke callee cas = given cas >>= runs invoke callee cas := by
  unfold second given runs writes traced
  have turn : ∀ {ζ : Type} (xs : Array ζ) (p : ζ → Bool) (x : ζ → SysM Unit), (forIn xs PUnit.unit fun z _ => if p z = true then x z >>= fun _ => pure (ForInStep.yield PUnit.unit) else pure (ForInStep.yield PUnit.unit)) =
      (forIn xs PUnit.unit fun z _ => (if p z = true then x z else pure ()) >>= fun _ => pure (ForInStep.yield PUnit.unit) : SysM PUnit) := fun xs p x => by
    congr 1; funext z _; split
    · rfl
    · exact (pure_bind _ _).symm
  dsimp only
  refine bind_eq rfl fun fl => bind_eq rfl fun s => bind_eq rfl fun _ => ?_
  generalize (invoke _ callee s.vm.cu).result = r
  cases r with
  | error h => rfl
  | ok u =>
    refine bind_eq rfl fun _ => bind_eq (turn cas (·.writable) Sys.updateCallerAccount) fun _ => bind_eq rfl fun ctx => ?_
    split
    · exact (bind_pure _).trans (turn (cas.zip fl) (·.2) fun x => Sys.updateCallerRegion x.1)
    · rfl

/-- The state with zero for the syscall's result. -/
def zeroed (s : SysState) : SysState := { s with vm := { s.vm with toMachine := s.vm.toMachine.setReg 0 (UInt64.ofNat 0) } }

theorem runs_run (invoke : Invoker) (callee : InstrInfo) (cas : Array CallerAccount) (fl : Array Bool) (s : SysState) (c : Nat) (U : TxnCtx) (a : Memory) :
    exec (runs invoke callee cas fl) (at_ s c U a) = match (invoke (traced U callee) callee c).result with
      | .ok () => exec (writes cas fl) (at_ (zeroed s) (invoke (traced U callee) callee c).cu (invoke (traced U callee) callee c).txn a)
      | .error h => (.error (h.map .instr), at_ s (invoke (traced U callee) callee c).cu (invoke (traced U callee) callee c).txn a) := by
  unfold runs
  rw [Cpi.Sim.run_bind]
  show exec (match (invoke (traced U callee) callee c).result with | .error h => (throw (h.map .instr) : SysM Unit) | .ok () => setR0 0 >>= fun _ => writes cas fl) (at_ s (invoke (traced U callee) callee c).cu (invoke (traced U callee) callee c).txn a) = _
  generalize invoke (traced U callee) callee c = o
  rcases o with ⟨V, u, r⟩
  cases r with
  | error h => rfl
  | ok x => rfl

/-- Between the two worlds after a call. -/
structure Again (lag : Nat) (P : Plan) (T₀ : TxnCtx) (instr : InstrInfo) (regions : Array RegionDesc) (amb : Nat → Prop) (s t s' t' : SysState) : Prop where
  older : ∃ c V a, s' = at_ (zeroed s) c V a
  today : ∃ c V b, t' = at_ (zeroed t) c V b
  cu : s'.vm.cu = t'.vm.cu
  worlds : Worlds lag T₀ instr regions amb s'.ctx.txn t'.ctx.txn s'.vm.mem t'.vm.mem
  cut : Cut P s'.vm.mem t'.vm.mem
  kin : Kin t.ctx.txn t'.ctx.txn
  sane : Sane t'.ctx.txn
  roomy : Roomy regions t'.vm.mem
  still : ∀ k, (Writes instr k → ∃ x, t.ctx.txn.accounts[k]? = some x ∧ x.executable = true) → Rests t.ctx.txn t'.ctx.txn k
  rest : ∀ k, (∀ j, j < instr.accounts.size → idxOf instr j ≠ k) → s'.ctx.txn.accounts[k]? = s.ctx.txn.accounts[k]?

theorem Tables.traced {L : Nat → Prop} {U U' : TxnCtx} (h : Tables L U U') (callee : InstrInfo) : Tables L (traced U callee) (traced U' callee) :=
  ⟨h.keys, h.returnData, h.stack, by simp only [SolanaLift.Layout.traced, TxnCtx.stackHeight, h.trace, h.stack], h.current, h.datas, h.size, h.acct⟩

section
variable {T₀ : TxnCtx} {instr : InstrInfo} {regions : Array RegionDesc} {metas : Array AccMeta} {lag : Nat} {f f' : FeatureSet} {ch : Chained regions} {ne : 0 < regions.size} {s t : SysState} {amb : Nat → Prop}

/-- **An invocation that goes through today goes through in the older layout.** -/
theorem invoked {Out : TxnCtx → InstrInfo → Nat → Prop} {invoke invoke' : Invoker} (fo : Follows Out invoke invoke') (C : Caller T₀ instr regions metas f f' s.ctx t.ctx) (r : Rel (planOf regions ch ne) s t) (small : (planOf regions ch ne).end_ ≤ 2 ^ 32)
    (dep : t.ctx.isDeprecated = false) (gaps : t.memCfg.stackGaps = false) (res : Resolves t.ctx.txn instr) (W : Worlds lag T₀ instr regions amb s.ctx.txn t.ctx.txn s.vm.mem t.vm.mem) (away : ∀ j, j < instr.accounts.size → ¬ amb (idxOf instr j)) (theirs : ∀ (k : Nat) (x : Account), amb k → t.ctx.txn.accounts[k]? = some x → ¬ Keeper x.owner) (sane : Sane t.ctx.txn)
    (room : Roomy regions t.vm.mem) (own : ∀ p, t.ctx.txn.programKey? instr = some p → ¬ Keeper p) {a b c d e : Nat} {t' : SysState} (ok : exec (Sys.invokeSigned .c invoke' a b c d e) t = (.ok (), t')) :
    Litters a b c d e t ∨ (∃ callee U u, Invokes a b c d e t callee U u ∧ Out U callee u) ∨ ∃ s', exec (Sys.invokeSigned .c invoke a b c d e) s = (.ok (), s') ∧ Again lag (planOf regions ch ne) T₀ instr regions amb s t s' t' := by
  have K := C.known
  have n : regions.size = t.vm.mem.input.size := r.mem.count.symm
  obtain ⟨look, kin1, tame1⟩ := W.looked K n
  have tame1 := tame1 room
  have P₁ := W.pull K n away
  have sane1 := sane.tame kin1 own tame1
  have there1 := P₁.there
  have pe : pulled t = at_ t t.vm.cu (pullAccounts regions instr t.ctx.txn t.vm.mem) t.vm.mem := by unfold pulled; rw [C.regs, C.ix]; rfl
  by_cases lit : Litters a b c d e t
  · exact .inl lit
  refine .inr ?_
  generalize hT : pullAccounts regions instr t.ctx.txn t.vm.mem = T₁ at *
  obtain ⟨on, hon⟩ := C.older
  have flat : Cpi.flatRegions s.ctx.regions = true := by rw [hon]; simp [Cpi.flatRegions, wholeRegion]
  have sp : ({ s with ctx := { s.ctx with txn := pullAccounts s.ctx.regions s.ctx.instr s.ctx.txn s.vm.mem } } : SysState) = s := by
    rw [Cpi.pull_flat flat, W.delta]
  rw [Cpi.invokeSigned_run] at ok
  dsimp only at ok
  rw [show ({ t with ctx := { t.ctx with txn := pullAccounts t.ctx.regions t.ctx.instr t.ctx.txn t.vm.mem } } : SysState) = pulled t from rfl] at ok
  rcases hx : exec (Sys.invokeSignedCore .c invoke' a b c d e) (pulled t) with ⟨rr, x⟩
  rw [hx] at ok
  obtain ⟨⟩ | ⟨⟨⟩⟩ := rr
  · rename_i h; cases h <;> cases ok
  have ok : Cpi.withMemory x (pushAccounts x.ctx.regions x.ctx.instr x.ctx.txn x.vm.mem) = t' := (Prod.mk.inj ok).2
  rw [core_eq, asked_leads] at hx
  obtain ⟨⟨callee, cas'⟩, t₂, h1, h2⟩ := Cpi.Kept.ok_bind hx
  -- The instruction, and the caller's copies.
  have S₁ : Seen T₀ instr regions metas ch ne f f' s (pulled t) := by
    rw [pe]
    exact ⟨⟨C.known, C.layouts, C.ix, C.regs, C.older, C.notes, C.feats, C.count⟩, { r with ctx := { r.ctx with keys := P₁.same.keys, returnData := P₁.same.returnData, stack := P₁.same.stack, trace := P₁.same.trace } }, small, W.plain, W.headers, dep⟩
  have pT : (pulled t).ctx.txn = T₁ := by rw [pe]; rfl
  have progs : ∀ (j : Nat) (x x' : Account), j < instr.accounts.size → s.ctx.txn.accounts[idxOf instr j]? = some x → (pulled t).ctx.txn.accounts[idxOf instr j]? = some x' → x.executable = x'.executable ∧ (x'.executable = true → x.data.size = x'.data.size) := fun j x x' hj h1 h2 => by
    rw [pT] at h2
    obtain ⟨-, -, g3, g4⟩ := P₁.same.acct _ _ _ h1 h2
    refine ⟨g3, fun ex => congrArg ByteArray.size (g4 ?_)⟩
    rintro (l | ⟨j', hj', fj', e', o⟩)
    · exact away j hj l
    · have kp := sane1.flagged _ _ h2 ex
      rw [← e'] at h2
      obtain ⟨m, h, d, p, -⟩ := K.table.placed j' hj' fj'
      obtain ⟨rg, -, hr, -⟩ := W.region j' m h d hj' fj' p
      have o2 := (look j' m h d rg x' hj' fj' p hr h2).2.trans o
      exact own _ (by rw [← kin1.program instr]; exact owned_key hj' h2 (TxnCtx.canDataBeChanged_ok o2).2) kp
  obtain ⟨c1, ⟨callee₀, cas⟩, e2, h3, h4⟩ := asked_same S₁ a b c d e progs (by rw [pT]; exact P₁.same.size) t.vm.cu (callee, cas') t₂ (by
    rw [show with_ (pulled t) t.vm.cu = pulled t from rfl]; exact h1)
  obtain ⟨rfl, al, lo, -, es, Cp⟩ := h4
  dsimp only at Cp al h3 h2
  rw [second_eq] at h2
  obtain ⟨fl, t₃, h5, h6⟩ := Cpi.Kept.ok_bind h2
  -- The accounts are brought up to date.
  have small1 : ∀ j x, j < instr.accounts.size → T₁.accounts[idxOf instr j]? = some x → x.data.size ≤ maxPermittedDataLength := fun j x _ h => sane1.sizes _ x h
  have live : ∀ j m h d (r : InputRegion) (x : Account), j < instr.accounts.size → Fresh instr j → Placed T₀ instr regions j m h d → (pulled t).vm.mem.input[m + 1]? = some r → T₁.accounts[idxOf instr j]? = some x → r.data = x.data := fun j m h d r x hj fj p hr hx => (look j m h d r x hj fj p hr hx).1
  obtain ⟨c2, U', U, fl0, rfl, h7, Y⟩ := synced S₁ P₁ Cp live small1 c1 fl t₃ (by rw [e2, pe] at h5; exact h5)
  -- The callee.
  have kinU := kin1.trans Y.kin
  have tameU : ∀ (k : Nat) (x y : Account), T₁.accounts[k]? = some x → U'.accounts[k]? = some y → Tame (T₁.programKey? instr) (Writes instr k) x y := fun k x y hx hy => by
    by_cases en : ∃ (q : Nat) (e : Entry), es[q]? = some e ∧ idxOf instr e.j = k
    · obtain ⟨q, e, he, rfl⟩ := en
      obtain ⟨x2, y2, _, g1, g2, -, -, -, g⟩ := Y.each q e (Array.getElem?_eq_some_iff.1 he).1 he
      rw [hx] at g1; rw [hy] at g2; cases g1; cases g2; exact g
    · rw [(Y.rest k fun q e _ he c => en ⟨q, e, he, c.symm⟩).1, hx] at hy
      cases hy; exact .refl _ _ _
  have saneU : Sane U' := sane1.tame Y.kin (by rw [kin1.program instr]; exact own) tameU
  have fresh_es : ∀ (p : Nat) (e : Entry), es[p]? = some e → e.j < instr.accounts.size ∧ Fresh instr e.j ∧ e.n ≤ (acctOf T₀ instr e.j).data.size + 10240 := fun p e he => by
    obtain ⟨g1, g2, -, _, _, _, _, cp⟩ := Cp.copy p e he; exact ⟨g1, g2, cp.short⟩
  have mem_ : ∀ {j : Nat}, j < callee₀.accounts.size → callee₀.accounts.getD j default ∈ callee₀.accounts.toList := fun {j} hj => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]; simp
  have all_ : ∀ {j : Nat}, j < callee₀.accounts.size → (∃ x, T₁.accounts[idxOf callee₀ j]? = some x ∧ x.executable = true) ∨ ∃ (q : Nat) (e : Entry), es[q]? = some e ∧ idxOf instr e.j = idxOf callee₀ j := fun {j} hj => by
    have := Cp.all _ (by rw [List.take_of_length_le (by simp)]; exact mem_ hj)
    rw [pT] at this; exact this
  have named : Named (traced U' callee₀) callee₀ := by
    refine ⟨fun j hj => ?_, fun j hj _ => ?_, asked_data a b c d e _ _ _ h1⟩
    · obtain ⟨g1, -, g3⟩ := al.first _ (mem_ hj)
      show (callee₀.accounts.getD j default).indexInTxn < 256
      rw [← g3]; exact K.few _ g1
    · obtain ⟨g1, g2, g3⟩ := al.first _ (mem_ hj)
      obtain ⟨q1, q2⟩ := res _ g1 g2
      change (t.ctx.txn.accounts[idxOf instr _]?).isSome = true at q1
      change (t.ctx.txn.keys[idxOf instr _]?).isSome = true at q2
      rw [g3] at q1 q2
      have q1 := (Array.getElem?_eq_some_iff.1 (Option.eq_some_of_isSome q1)).1
      refine ⟨?_, by show (U'.keys[_]?).isSome = true; rw [kinU.keys]; exact q2⟩
      show (U'.accounts[_]?).isSome = true
      rw [Array.getElem?_eq_getElem (by rw [kinU.size]; exact q1)]; rfl
  have none_ : ∀ j, j < callee₀.accounts.size → ¬ (Loose amb instr t.ctx.txn (idxOf callee₀ j) ∧ ∀ (p : Nat) (e : Entry), p < es.size → es[p]? = some e → idxOf callee₀ j ≠ idxOf instr e.j) := fun j hj ⟨l, no⟩ => by
    rcases all_ hj with ⟨x, hx, ex⟩ | ⟨q, e, he, eq⟩
    · obtain ⟨g1, g2, g3⟩ := al.first _ (mem_ hj)
      change idxOf instr _ = idxOf callee₀ j at g3
      rcases l with l | ⟨j', hj', fj', e', o⟩
      · rw [← g3] at l; exact away _ g1 l
      · have kp := sane1.flagged _ _ hx ex
        rw [← e'] at hx
        obtain ⟨m, h, d, p, -⟩ := K.table.placed j' hj' fj'
        obtain ⟨rg, -, hr, -⟩ := W.region j' m h d hj' fj' p
        have o2 := (look j' m h d rg x hj' fj' p hr hx).2.trans o
        exact own _ (by rw [← kin1.program instr]; exact owned_key hj' hx (TxnCtx.canDataBeChanged_ok o2).2) kp
    · exact no q e (Array.getElem?_eq_some_iff.1 he).1 he eq.symm
  -- What it is not given is no account of the runtime's.
  have theirs1 : ∀ (k : Nat) (x : Account), (Loose amb instr t.ctx.txn k ∧ ∀ (p : Nat) (e : Entry), p < es.size → es[p]? = some e → k ≠ idxOf instr e.j) → U'.accounts[k]? = some x → ¬ Keeper x.owner := fun k x ⟨l, no⟩ hx => by
    rw [(Y.rest k no).1] at hx
    rcases l with l | ⟨j, hj, fj, rfl, o⟩
    · have h0 := Array.getElem?_eq_getElem (xs := t.ctx.txn.accounts) (i := k) (by rw [← kin1.size]; exact (Array.getElem?_eq_some_iff.1 hx).1)
      have := ((tame1 k _ _ h0 hx).rests own fun ⟨j, hj, _, e⟩ => (away j hj (by rw [e]; exact l)).elim).2.1
      rw [this]; exact theirs k _ l h0
    · obtain ⟨m, h, d, p, -⟩ := K.table.placed j hj fj
      obtain ⟨rg, -, hr, -⟩ := W.region j m h d hj fj p
      have o2 := (look j m h d rg x hj fj p hr hx).2.trans o
      exact own _ (by rw [← kin1.program instr]; exact owned_key hj hx (TxnCtx.canDataBeChanged_ok o2).2)
  rw [runs_run] at h6
  have ran : (invoke' (traced U' callee₀) callee₀ c2).result = .ok () := by
    cases hr : (invoke' (traced U' callee₀) callee₀ c2).result with
    | ok u => rfl
    | error h => rw [hr] at h6; cases h6
  rw [ran] at h6
  rcases fo _ callee₀ c2 _ _ (Y.pair.same.traced callee₀) none_ theirs1 (show U.resizeDelta ≤ U'.resizeDelta from Y.pair.behind K) Y.pair.cap (saneU.same rfl rfl rfl) named ran with out | F
  · refine .inl ⟨callee₀, _, c2, ⟨cas', t₂, fl, _, h1, h5, rfl, rfl⟩, out⟩
  refine .inr ?_
  generalize ho' : invoke' (traced U' callee₀) callee₀ c2 = o' at *
  generalize ho : invoke (traced U callee₀) callee₀ c2 = o at *
  obtain ⟨V', u', r'⟩ := o'
  obtain ⟨V, u, r0⟩ := o
  obtain ⟨F1, F2, F3, F4, F5, F6, F7, F9, F8⟩ := F
  dsimp only at F1 F2 F3 F4 F5 F6 F7 F8 F9 h6 ran
  subst F2
  have kinV : Kin T₁ V' := Y.kin.trans ⟨F4.keys, F4.current, F4.size⟩
  -- The copies are written back.
  unfold writes at h6
  obtain ⟨⟨⟩, t₄, h8, h9⟩ := Cpi.Kept.ok_bind h6
  have S₂ : Seen T₀ instr regions metas ch ne f f' (zeroed s) (zeroed (pulled t)) :=
    ⟨S₁.caller, { S₁.rel with reg := by show s.vm.reg.set 0 _ = (pulled t).vm.reg.set 0 _; rw [S₁.rel.reg] }, small, S₁.plain, S₁.headers, S₁.notDeprecated⟩
  have Cp2 : Copies (planOf regions ch ne) T₀ instr regions b c callee₀ (zeroed (pulled t)) callee₀.accounts.size es cas cas' := by
    refine ⟨Cp.size, fun q e he => ?_, Cp.from_, Cp.all, Cp.oneJ, Cp.oneK⟩
    obtain ⟨g1, g2, g3, ca, ca', g4, g5, cp⟩ := Cp.copy q e he
    exact ⟨g1, g2, g3, ca, ca', g4, g5, ⟨cp.index, cp.writable, cp.orig, cp.dataAddr, cp.lamports, cp.lamports', cp.owner, cp.owner', cp.len, cp.says, cp.short, cp.bytes⟩⟩
  have clean : ∀ (p : Nat) (e : Entry) (x : Account), es[p]? = some e → T₁.accounts[idxOf instr e.j]? = some x → ∀ k, e.n ≤ k → k < x.data.size → x.data.get! k = 0 := fun p e x he hx k k1 k2 => by
    obtain ⟨g1, g2, g3, ca, ca', g4, g5, cp⟩ := Cp.copy p e he
    refine Classical.byContradiction fun nz => lit ⟨callee₀, cas', t₂, ca', x, k, h1, Array.mem_of_getElem? g5, ?_, ?_, k2, nz⟩
    · rw [pT, C.ix, cp.index.2]; exact hx
    · have := cp.says; change (t.vm.mem.load ca'.len 8).toNat = _ at this; omega
  have hasV : ∀ j, j < instr.accounts.size → Fresh instr j → ∃ v, V'.accounts[idxOf instr j]? = some v := fun j hj fj => by
    obtain ⟨x, hx⟩ := there1 j hj fj
    exact ⟨_, Array.getElem?_eq_getElem (by rw [kinV.size]; exact (Array.getElem?_eq_some_iff.1 hx).1)⟩
  have notL : ∀ (q : Nat) (e : Entry), es[q]? = some e → ¬ (Loose amb instr t.ctx.txn (idxOf instr e.j) ∧ ∀ (p : Nat) (e' : Entry), p < es.size → es[p]? = some e' → idxOf instr e.j ≠ idxOf instr e'.j) := fun q e he h => h.2 q e (Array.getElem?_eq_some_iff.1 he).1 he rfl
  have apart_ : ∀ (p q : Nat) (c1 c2 : CallerAccount), cas'[p]? = some c1 → cas'[q]? = some c2 → p ≠ q → c1.len.region ≠ c2.len.region ∨ c2.len.off + 8 ≤ c1.len.off ∨ c1.len.off + 8 ≤ c2.len.off := fun p q c1 c2 hp hq pq => by
    have sz := Cp.size.2
    obtain ⟨x1, ep⟩ : ∃ x, es[p]? = some x := ⟨_, Array.getElem?_eq_getElem (by rw [← sz]; exact (Array.getElem?_eq_some_iff.1 hp).1)⟩
    obtain ⟨x2, eq⟩ : ∃ x, es[q]? = some x := ⟨_, Array.getElem?_eq_getElem (by rw [← sz]; exact (Array.getElem?_eq_some_iff.1 hq).1)⟩
    have kk := Cp.oneK p q _ _ ep eq pq
    obtain ⟨-, -, kp, _, _, -, w1, cp1⟩ := Cp.copy p _ ep
    obtain ⟨-, -, kq, _, _, -, w2, cp2⟩ := Cp.copy q _ eq
    rw [hp] at w1; rw [hq] at w2; cases w1; cases w2
    have t1 := cp1.len.2.2.2; have t2 := cp2.len.2.2.2
    have gp : (pulled t).memCfg.stackGaps = false := gaps
    generalize x1.k = k1 at *; generalize x2.k = k2 at *
    rcases Nat.lt_or_gt_of_ne kk with lt | lt
    · rcases cells_apart gp (by omega) (by omega) t1 t2 with h | h
      · exact .inl h
      · exact .inr (.inr h)
    · rcases cells_apart gp (by omega) (by omega) t2 t1 with h | h
      · exact .inl h.symm
      · exact .inr (.inl h)
  obtain ⟨a', b', rfl, h10, Tu⟩ := write_all S₂ Cp2 (U := V) (U' := V') (fun p e he => by
      obtain ⟨g1, g2, -⟩ := fresh_es p e he
      obtain ⟨y, hy⟩ := hasV _ g1 g2
      obtain ⟨x, hx⟩ := F3.get hy
      obtain ⟨q1, q2, -, q4⟩ := F3.acct _ _ _ hx hy
      exact ⟨x, y, hx, hy, q1, q2, q4 (notL p e he)⟩)
    (fun p e m h d rg he _ pl hr k k1 k2 => by
      obtain ⟨g1, g2, -⟩ := fresh_es p e he
      obtain ⟨x, hx⟩ := there1 _ g1 g2
      have dx := live _ m h d rg x g1 g2 pl hr hx
      rw [dx] at k2 ⊢; exact clean p e x he hx k k1 k2) apart_ u t₄ h8
  -- And the regions.
  rw [Cpi.Sim.run_bind, show exec Sys.getCtx (at_ (zeroed (pulled t)) u V' b') = (.ok { (pulled t).ctx with txn := V' }, at_ (zeroed (pulled t)) u V' b') from rfl] at h9
  dsimp only at h9
  have v1 : s.ctx.features.active .virtual_address_space_adjustments = false := by rw [C.feats.1]; exact C.layouts.older
  have v2 : (pulled t).ctx.features.active .virtual_address_space_adjustments = true := by show t.ctx.features.active _ = true; rw [C.feats.2]; exact C.layouts.regions
  have v3 : (zeroed (pulled t)).ctx.features.active .account_data_direct_mapping = true := by show t.ctx.features.active _ = true; rw [C.feats.2]; exact C.layouts.direct
  rw [ite_eq_left v2, ← Array.forIn_toList] at h9
  have szfl : fl.size = es.size := Y.size
  have zips : ∀ x ∈ (cas'.zip fl).toList, ∃ (q : Nat) (e : Entry), es[q]? = some e ∧ cas'[q]? = some x.1 ∧ fl[q]? = some x.2 := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hx
    simp only [Array.length_toList, Array.size_zip] at hq
    refine ⟨q, _, Array.getElem?_eq_getElem (by omega), ?_, ?_⟩ <;> simp <;> omega
  obtain ⟨b₁, h11, Rn, flagged⟩ := renewed (t := zeroed (pulled t)) C.ix dep v3 (V := V') (c := u) K (cas'.zip fl).toList b' fun x hx => by
    obtain ⟨q, e, he, hc, -⟩ := zips x hx
    obtain ⟨g1, g2, -, _, _, -, w, cp⟩ := Cp.copy q e he
    rw [hc] at w; cases w
    obtain ⟨m, h, d, p, note⟩ := K.table.placed e.j g1 g2
    obtain ⟨v, hv⟩ := hasV _ g1 g2
    refine ⟨e.j, m, h, d, v, g1, cp.index.2, p, ?_, hv, by rw [Tu.evo.count]; show m + 1 < t.vm.mem.input.size; rw [← n]; exact (Array.getElem?_eq_some_iff.1 p.data).1⟩
    show (t.ctx.accMetas[e.j]?).bind _ = _
    rw [C.notes]
    have hn : e.j < metas.size := by rw [K.table.size]; exact g1
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn, Option.getD_some] at note
    rw [Array.getElem?_eq_getElem hn, note]; rfl
  rw [h11] at h9
  obtain rfl := (Prod.mk.inj h9).2
  -- Who may write what, afterwards.
  have wr_ : ∀ {j : Nat}, j < callee₀.accounts.size → TxnCtx.isWritableIdx callee₀ j = (callee₀.accounts.getD j default).isWritable := fun {j} hj => by
    simp only [TxnCtx.isWritableIdx, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  have still : ∀ k, (∀ (p : Nat) (e : Entry), es[p]? = some e → e.w = true → idxOf instr e.j ≠ k) → Rests U V k ∧ Rests U' V' k := fun k no => by
    have today : Rests U' V' k := F7 k fun ⟨j, hj, w, ek⟩ => ?_
    · refine ⟨fun x y hx hy => ?_, today⟩
      by_cases nm : ∃ j, j < callee₀.accounts.size ∧ idxOf callee₀ j = k
      · obtain ⟨j, hj, rfl⟩ := nm
        have hu := Array.getElem?_eq_getElem (xs := U'.accounts) (i := idxOf callee₀ j) (by rw [← Y.pair.same.size]; exact (Array.getElem?_eq_some_iff.1 hx).1)
        have hv := Array.getElem?_eq_getElem (xs := V'.accounts) (i := idxOf callee₀ j) (by rw [← F3.size]; exact (Array.getElem?_eq_some_iff.1 hy).1)
        obtain ⟨-, b2, b3, b4⟩ := Y.pair.same.acct _ _ _ hx hu
        obtain ⟨-, d2, d3, d4⟩ := F3.acct _ _ _ hy hv
        obtain ⟨e1, e2, e3⟩ := today _ _ hu hv
        exact ⟨by rw [d4 (none_ j hj), e1, b4 (none_ j hj)], by rw [d2, e2, b2], by rw [d3, e3, b3]⟩
      · have : V.accounts[k]? = U.accounts[k]? := F9 k fun j hj e => nm ⟨j, hj, e⟩
        rw [this, hx] at hy; cases hy; exact ⟨rfl, rfl, rfl⟩
    rcases all_ hj with ⟨x, hx, ex⟩ | ⟨q, e, he, eq⟩
    · rw [ek] at hx
      have hs := (Array.getElem?_eq_some_iff.1 hx).1
      have hu := Array.getElem?_eq_getElem (xs := U'.accounts) (i := k) (by rw [Y.kin.size]; exact hs)
      exact ⟨_, hu, (tameU k x _ hx hu).flag.trans ex⟩
    · obtain ⟨a2, m2, i2, w2, -⟩ := Cp.from_ q e he
      have := al.alike a2 (List.mem_of_mem_take m2) _ (mem_ hj) (i2.trans eq)
      exact absurd (eq.trans ek) (no q e he (by rw [← w2, this, ← wr_ hj]; exact w))
  have right : ∀ j m h d (rg : InputRegion), j < instr.accounts.size → Fresh instr j → Placed T₀ instr regions j m h d → b₁.input[m + 1]? = some rg → rg.writable = (V'.canDataBeChanged instr j).isOk := fun j m h d rg hj fj p hr => by
    by_cases fg : ∃ x ∈ (cas'.zip fl).toList, x.2 = true ∧ x.1.indexInCaller = j
    · obtain ⟨x, hx, ft, rfl⟩ := fg
      exact flagged x hx ft m h d rg p hr
    · have hm : m + 1 < t.vm.mem.input.size := by rw [← n]; exact (Array.getElem?_eq_some_iff.1 p.data).1
      obtain ⟨rz, e1⟩ : ∃ rz, t.vm.mem.input[m + 1]? = some rz := ⟨_, Array.getElem?_eq_getElem hm⟩
      obtain ⟨rb, g1, -, -, g4⟩ := Tu.evo.parts (m + 1) rz e1
      obtain rfl := g4 ⟨d, j, p.data, p.dataOf.2.1⟩
      obtain ⟨r1, g5, g6⟩ := Rn.parts _ _ g1
      rw [hr] at g5; cases g5
      rcases g6 with rfl | ⟨d', j', q1, q2, rfl⟩
      · obtain ⟨r2, x', q1, q2, q3, -⟩ := W.region j m h d hj fj p
        rw [e1] at q1; cases q1
        obtain ⟨x, hx⟩ := there1 j hj fj
        obtain ⟨v, hv⟩ := hasV j hj fj
        have lk := (look j m h d _ x hj fj p e1 hx).2
        rw [q3, ← lk, change_eq hj hx, change_eq hj hv, kinV.program instr]
        -- Its owner is the same.
        have hu := Array.getElem?_eq_getElem (xs := U'.accounts) (i := idxOf instr j) (by rw [Y.kin.size]; exact (Array.getElem?_eq_some_iff.1 hx).1)
        suffices ow : v.owner = x.owner by rw [ow]
        by_cases en : ∃ (q : Nat) (e : Entry), es[q]? = some e ∧ e.j = j
        · obtain ⟨q, e, he, rfl⟩ := en
          have hq := (Array.getElem?_eq_some_iff.1 he).1
          obtain ⟨x2, y2, b2, k1, k2, -, k4, k5, -⟩ := Y.each q e hq he
          rw [hx] at k1; cases k1
          have hq' : q < cas'.size := by rw [Cp.size.2]; exact hq
          obtain ⟨-, -, -, _, _, -, w2, cp⟩ := Cp.copy q e he
          have bf : b2 = false := by
            cases b2 with
            | false => rfl
            | true =>
              refine (fg ⟨(cas'[q], true), ?_, rfl, ?_⟩).elim
              · refine List.mem_iff_getElem?.2 ⟨q, ?_⟩
                rw [Array.getElem?_toList, Array.getElem?_zip_eq_some]
                exact ⟨Array.getElem?_eq_getElem hq', k4⟩
              · rw [Array.getElem?_eq_getElem hq'] at w2; cases w2; exact cp.index.2
          obtain ⟨w3, -, w5⟩ := k5 bf
          have := (still (idxOf instr e.j) fun q' e' he' w' c => by
            have : e'.j = e.j := fresh_one K.few (fresh_es q' e' he').1 hj (fresh_es q' e' he').2.1 fj c
            by_cases qq : q' = q
            · subst qq; rw [he] at he'; cases he'; rw [w3] at w'; cases w'
            · exact Cp.oneJ q' q e' e he' he qq this).2 y2 v k2 hv
          rw [this.2.1, w5]
        · have no : ∀ (q : Nat) (e : Entry), es[q]? = some e → idxOf instr e.j ≠ idxOf instr j := fun q e he c => en ⟨q, e, he, fresh_one K.few (fresh_es q e he).1 hj (fresh_es q e he).2.1 fj c⟩
          have e3 := (Y.rest (idxOf instr j) fun q e _ he => (no q e he).symm).1
          exact ((still (idxOf instr j) fun q e he _ => no q e he).2 x v (e3.trans hx) hv).2.1
      · rw [p.data] at q1; cases q1
        rw [p.dataOf.2.1] at q2; cases q2; rfl
  -- The two memories are one again.
  obtain ⟨W', C'⟩ := settled (ch := ch) (ne := ne) K W n P₁ look (kinV.program instr) Y.kin.size (fun p p' e e' h h' ej => by
      by_cases pq : p = p'
      · subst pq; rw [h] at h'; cases h'; rfl
      · exact absurd ej (Cp.oneJ p p' e e' h h' pq)) fresh_es clean Y ⟨F3, F5, F6, F4.size, still⟩ Tu
  have pushed_ := push_eq K Rn hasV right
  have saneV : Sane V' := F8
  refine ⟨Cpi.withMemory (at_ (zeroed s) u V a') { a' with resizeDelta := V.resizeDelta }, ?_, ⟨⟨u, V, _, rfl⟩, ⟨u, V', refreshed regions instr V' b', ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [Cpi.invokeSigned_run]
    dsimp only
    rw [sp, core_eq, asked_leads, exec_step (show exec (asked a b c d e) s = _ by have := h3; rw [show with_ s t.vm.cu = s by rw [← r.cu]; rfl] at this; exact this), second_eq, exec_step (show exec (given cas) _ = _ from h7), runs_run, ho, F1]
    dsimp only
    unfold writes
    rw [exec_step (s := at_ (zeroed s) u V s.vm.mem) h10, Cpi.Sim.run_bind, show exec Sys.getCtx (at_ (zeroed s) u V a') = (.ok { s.ctx with txn := V }, at_ (zeroed s) u V a') from rfl]
    dsimp only
    rw [ite_eq_right (by rw [v1]; decide)]
    show (Except.ok (), Cpi.withMemory (at_ (zeroed s) u V a') (pushAccounts s.ctx.regions s.ctx.instr V a')) = _
    rw [Cpi.push_flat flat]
  all_goals try rw [← ok]
  all_goals try simp only [show (at_ (zeroed (pulled t)) u V' b₁).ctx.regions = regions from C.regs, show (at_ (zeroed (pulled t)) u V' b₁).ctx.instr = instr from C.ix, show (at_ (zeroed (pulled t)) u V' b₁).ctx.txn = V' from rfl, show (at_ (zeroed (pulled t)) u V' b₁).vm.mem = b₁ from rfl, pushed_]
  · rfl
  · rfl
  · exact W'
  · exact C'
  · exact kin1.trans kinV
  · exact saneV
  · intro k d rg j hd hr ha
    change (refreshed regions instr V' b').input[k]? = some rg at hr
    simp only [refreshed, Array.getElem?_mapIdx, hd, ha] at hr
    cases hb : b'.input[k]? with
    | none => rw [hb] at hr; cases hr
    | some x =>
      rw [hb] at hr; cases hr
      dsimp only
      rcases K.table.of_ k d hd with y | ⟨j', m, h, hj, fj, -, p, -⟩
      · rw [y.2.1] at ha; cases ha
      · obtain rfl : j' = j := by have := p.dataOf.2.1; rw [ha] at this; exact (Option.some.inj this).symm
        obtain ⟨v, hv⟩ := hasV j' hj fj
        rw [get_acct hv]; exact saneV.sizes _ v hv
  · intro k cls x v hx hv
    change V'.accounts[k]? = some v at hv
    have ow1 : ∀ p, T₁.programKey? instr = some p → ¬ Keeper p := by rw [kin1.program instr]; exact own
    have h1 := Array.getElem?_eq_getElem (xs := T₁.accounts) (i := k) (by rw [kin1.size]; exact (Array.getElem?_eq_some_iff.1 hx).1)
    have h2 := Array.getElem?_eq_getElem (xs := U'.accounts) (i := k) (by rw [kinU.size]; exact (Array.getElem?_eq_some_iff.1 hx).1)
    obtain ⟨a1, a2, a3⟩ := (tame1 k _ _ hx h1).rests own fun w => by
      obtain ⟨z, hz, ex⟩ := cls w; rw [hx] at hz; cases hz; exact sane.flagged k _ hx ex
    obtain ⟨b1, b2, b3⟩ := (tameU k _ _ h1 h2).rests ow1 fun w => by
      obtain ⟨z, hz, ex⟩ := cls w; rw [hx] at hz; cases hz; exact sane1.flagged k _ h1 (a3.trans ex)
    obtain ⟨d1, d2, d3⟩ := F7 k (fun ⟨j, hj, w, ek⟩ => by
      obtain ⟨g1, g2, g3⟩ := al.first _ (mem_ hj)
      obtain ⟨z, hz, ex⟩ := cls ⟨_, g1, al.writes _ (mem_ hj) (by rw [← wr_ hj]; exact w), g3.trans ek⟩
      rw [hx] at hz; cases hz
      exact ⟨_, h2, b3.trans (a3.trans ex)⟩) _ v h2 hv
    exact ⟨d1.trans (b1.trans a1), d2.trans (b2.trans a2), d3.trans (b3.trans a3)⟩
  · intro k no
    show V.accounts[k]? = _
    have e1 : V.accounts[k]? = U.accounts[k]? := F9 k fun j hj e => by
      obtain ⟨g1, -, g3⟩ := al.first _ (mem_ hj)
      exact no _ g1 (g3.trans e)
    exact e1.trans (Y.rest k fun p e _ he c => no e.j (fresh_es p e he).1 c.symm).2

end
#assert_std_axioms invoked
end SolanaLift.Layout
