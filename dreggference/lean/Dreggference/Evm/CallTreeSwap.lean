-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CallTreeAcc

/-!
# What a frame's instructions read of the world's state

A call tree's frames run Jaune's own instructions on the frame state (`CallTreeAcc.Tree.acc`). For
the tree's published accesses to describe every state they replay on, each such instruction must
read the world's state only at the keys the accesses record. `CallTreeAcc.step_swap` is that fact
for the call instructions. This module states it, in the same form, for the other instructions a
tree runs: on a frame state whose world's state is `S`, the instruction ends as it does on the same
frame state with its own world's state `S0`, with `S` in place of `S0` (`reState`, `reStateX`),
whenever the two states' views (`BlockLog.view`) agree at the key the instruction reads.

* `stepCore_reCtx`: no instruction but `SSTORE` reads the transaction's original state
  (`TransactionContext.originalState`, which a frame's context carries).
* `stepCore_reState`: every plain instruction but `SSTORE` reads the world's state only at
  `rdKey` (the account of `BALANCE`, `EXTCODESIZE`, `EXTCODEHASH`, `EXTCODECOPY`; the recipient of
  `SELFBALANCE`; the slot of `SLOAD`), unless Keccak-256 has a collision. `effStep_reState`,
  `effRun_reState`: the tree's bare-machine forms.
-/

namespace Dreggference.Evm.Sym
open Jaune Dreggference.Evm.BlockLog Dreggference.Evm.StateTrie
set_option autoImplicit false

/-! ## The original state -/

/-- A call context whose transaction's original state is `O`. -/
def reCtx (O : State) (ctx : CallContext) : CallContext :=
  { ctx with tx := { ctx.tx with originalState := O } }

/-- **No plain instruction but `SSTORE` reads the original state.** -/
theorem stepCore_reCtx (O : State) (pc : Nat) (ctx : CallContext) (s : Frame.State) (op : PlainOp)
    (hop : op ≠ .sstore) : PlainOp.stepCore pc (reCtx O ctx) s op = PlainOp.stepCore pc ctx s op := by
  cases op <;> first | exact absurd rfl hop | rfl

/-! ## The world's state -/

/-- A plain instruction's outcome with the world's state of the frame state it carries replaced by
`S`. -/
def reStateX (S : State) :
    Except (ExceptionalHalt × Frame.State) Frame.State → Except (ExceptionalHalt × Frame.State) Frame.State
  | .ok s => .ok (reState S s)
  | .error (h, s) => .error (h, reState S s)

/-- The key of the view a plain instruction reads of the world's state, given its stack. -/
def rdKey (ctx : CallContext) : PlainOp → List U256 → Option Key
  | .balance, a :: _ => some (.acct a.toAddress)
  | .extcodesize, a :: _ => some (.acct a.toAddress)
  | .extcodehash, a :: _ => some (.acct a.toAddress)
  | .extcodecopy, a :: _ => some (.acct a.toAddress)
  | .selfbalance, _ => some (.acct ctx.recipient)
  | .sload, k :: _ => some (.slot ctx.recipient k)
  | _, _ => none

theorem reState_withMachine (S : State) (s : Frame.State) (m : Machine) :
    (reState S s).withMachine m = reState S (s.withMachine m) := rfl

theorem liftMachine_reState (core : Machine → Except (ExceptionalHalt × Machine) Machine) (S : State)
    (s : Frame.State) : (reState S s).liftMachine core = reStateX S (s.liftMachine core) := by
  unfold Frame.State.liftMachine
  rw [show (reState S s).machine = s.machine from rfl]
  cases core s.machine <;> rfl

theorem liftLog_reState (r : Except (ExceptionalHalt × Machine) (Machine × Log)) (S : State) (s : Frame.State) :
    (reState S s).liftLog r = reStateX S (s.liftLog r) := by
  unfold Frame.State.liftLog
  rcases r with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

theorem applyReadTouch_reState (rules : ForkRules) (t : ReadTouch) (S : State) (s : Frame.State) :
    (reState S s).applyReadTouch rules t = reState S (s.applyReadTouch rules t) := by
  obtain ⟨w, r⟩ := t
  rcases w with _ | ⟨_⟩ | ⟨_, _⟩ <;> rcases r with _ | ⟨_⟩ | ⟨_, _⟩ <;> rfl

theorem liftRead_reState (rules : ForkRules)
    (core core' : Machine → Except (ExceptionalHalt × Machine × ReadTouch) (Machine × ReadTouch)) (S : State)
    (s : Frame.State) (h : core' s.machine = core s.machine) :
    (reState S s).liftRead rules core' = reStateX S (s.liftRead rules core) := by
  unfold Frame.State.liftRead
  rw [show (reState S s).machine = s.machine from rfl, h]
  rcases core s.machine with ⟨_, _, _⟩ | ⟨_, _⟩ <;>
    simp only [reStateX, reState_withMachine, applyReadTouch_reState] <;> rfl

theorem applyStoreTouch_transient_reState (rules : ForkRules) (a : Address) (t : StoreTouch) (S : State)
    (s : Frame.State) (ht : ∀ k v, t.write ≠ some (.storage k v)) :
    (reState S s).applyStoreTouch rules a t = reState S (s.applyStoreTouch rules a t) := by
  obtain ⟨rd, wk, nr, ra, w⟩ := t
  rcases w with _ | ⟨k, v⟩ | ⟨k, v⟩
  · rcases rd <;> rcases wk <;> rcases nr <;> cases ra <;> rfl
  · exact absurd rfl (ht k v)
  · rcases rd <;> rcases wk <;> rcases nr <;> cases ra <;> rfl

/-- A read row's step on two read views with the same accessed sets, whose read results agree at
the popped key. -/
theorem readRow_step_congr (row : ReadRow) (rules : ForkRules) (ctx : CallContext) (v v' : ReadView)
    (m : Machine) (ha : v'.accessedAddresses = v.accessedAddresses)
    (hk : v'.accessedStorageKeys = v.accessedStorageKeys)
    (hres : ∀ key m', row.target.pop m = .ok (key, m') →
      ∀ q w r, row.result.finish ctx v'.world key q w r m' = row.result.finish ctx v.world key q w r m') :
    row.step rules ctx v' m = row.step rules ctx v m := by
  obtain ⟨w', aa', ak'⟩ := v'
  obtain ⟨w, aa, ak⟩ := v
  simp only at ha hk
  subst ha hk
  unfold ReadRow.step
  split
  · rfl
  · cases hp : row.target.pop m with
    | error _ => rfl
    | ok p =>
      obtain ⟨key, m'⟩ := p
      dsimp only
      have hq : row.price.quote rules ctx ⟨w', aa', ak'⟩ key = row.price.quote rules ctx ⟨w, aa', ak'⟩ key := by
        obtain ⟨avail, target, price, result⟩ := row
        cases price <;> rfl
      rw [hq]
      exact hres key m' hp _ _ _

/-- What reads see of an account: its balance, its code and whether it is empty. -/
structure AcctSame (S S0 : State) (a : Address) : Prop where
  bal : (S.get a).balance = (S0.get a).balance
  code : (S.get a).code = (S0.get a).code
  empty : (S.get a).isEmpty ↔ (S0.get a).isEmpty

theorem acctSame_of_view (hc : ¬ Collision) {S S0 : State} {a : Address}
    (h : view S (.acct a) = view S0 (.acct a)) : AcctSame S S0 a := by
  have hw := acctW_eq_of_view h
  refine ⟨U256.toNat_inj _ _ (congrArg AcctW.balance hw), code_eq_of_kec (congrArg AcctW.code hw) hc, ?_⟩
  rw [acctW_empty_iff hc, acctW_empty_iff hc, hw]

/-- The states `S` and `S0` agree where an instruction reads the world's state at `x`. -/
def RdSame (S S0 : State) : Option Key → Prop
  | some (.acct a) => AcctSame S S0 a
  | some (.slot a k) => (S.get a).storage.get k = (S0.get a).storage.get k
  | none => True

theorem rdSame_of_view (hc : ¬ Collision) {S S0 : State} {x : Option Key}
    (h : ∀ k, x = some k → view S k = view S0 k) : RdSame S S0 x := by
  rcases x with _ | ⟨a⟩ | ⟨a, k⟩
  · trivial
  · exact acctSame_of_view hc (h _ rfl)
  · have := h _ rfl
    simp only [view, Val.word.injEq] at this
    exact U256.toNat_inj _ _ this

theorem pop_ok {m m' : Machine} {k : U256} (h : m.pop = .ok (k, m')) :
    ∃ rest, m.stack = k :: rest := by
  unfold Machine.pop at h
  split at h
  · cases h
  · rename_i x xs hst
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨xs, by rw [hst, h.1]⟩

theorem popToAddress_ok {m m' : Machine} {a : Address} (h : m.popToAddress = .ok (a, m')) :
    ∃ x rest, m.stack = x :: rest ∧ a = x.toAddress := by
  unfold Machine.popToAddress at h
  split at h
  · cases h
  · rename_i x m1 hp
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rest, hr⟩ := pop_ok hp
    exact ⟨x, rest, hr, h.1.symm⟩

theorem finish_push_congr {t : ReadTarget} (f : CallContext → World → t.Key → U256) (ctx : CallContext)
    (w w' : World) (key : t.Key) (q : Nat) (wa r : Option ReadAccessKey) (m : Machine)
    (h : f ctx w' key = f ctx w key) :
    (ReadResult.push f).finish ctx w' key q wa r m = (ReadResult.push f).finish ctx w key q wa r m := by
  simp only [ReadResult.finish, h]

theorem tstore_noStorage (row : TstoreRow) (opcodes : OpcodeRules) (st : Bool) (m : Machine) :
    (∀ e m' t, row.step opcodes st m = .error (e, m', t) → ∀ k v, t.write ≠ some (.storage k v)) ∧
    (∀ m' t, row.step opcodes st m = .ok (m', t) → ∀ k v, t.write ≠ some (.storage k v)) := by
  unfold TstoreRow.step
  refine ⟨fun e m' t h k v => ?_, fun m' t h k v => ?_⟩ <;> (repeat' split at h) <;> (cases h) <;> simp

/-- **A plain instruction reads the world's state only at `rdKey`.** For every plain instruction
but `SSTORE`, on a frame state whose world's state is replaced by `S`: the same outcome (halt or
the state it goes on with) with the world's state replaced by `S`, whenever `S` agrees with the
frame state's own world's state where the instruction reads it (`RdSame` at `rdKey`). -/
theorem stepCore_reState {pc : Nat} {ctx : CallContext} {s : Frame.State} {op : PlainOp} (S : State)
    (hop : op ≠ .sstore) (hv : RdSame S s.world.state (rdKey ctx op s.machine.stack)) :
    PlainOp.stepCore pc ctx (reState S s) op = reStateX S (PlainOp.stepCore pc ctx s op) := by
  unfold PlainOp.stepCore
  rcases hf : PlainOp.family op with row | row | row | row | row | kind
  · simp only [Family.step]; exact liftMachine_reState _ S s
  · simp only [Family.step]; exact liftMachine_reState _ S s
  · simp only [Family.step]; exact liftMachine_reState _ S s
  · simp only [Family.step]; exact liftLog_reState _ S s
  · simp only [Family.step]
    refine liftRead_reState _ _ _ S s (readRow_step_congr row _ ctx s.readView (reState S s).readView s.machine rfl rfl ?_)
    intro key m' hpop q w r
    cases op <;> simp only [PlainOp.family, reduceCtorEq, Family.read.injEq] at hf <;> subst hf
    · obtain ⟨x, rest, hst, rfl⟩ := popToAddress_ok hpop
      simp only [rdKey, hst] at hv
      exact finish_push_congr _ _ _ _ _ _ _ _ _ hv.bal
    · obtain ⟨x, rest, hst, rfl⟩ := popToAddress_ok hpop
      simp only [rdKey, hst] at hv
      apply finish_push_congr
      show (State.get S x.toAddress).code.size.toU256 = (State.get s.world.state x.toAddress).code.size.toU256
      rw [hv.code]
    · obtain ⟨x, rest, hst, rfl⟩ := popToAddress_ok hpop
      simp only [rdKey, hst] at hv
      simp only [ReadResult.finish]
      rw [show ((reState S s).readView.world.state.get x.toAddress).code =
        (s.readView.world.state.get x.toAddress).code from hv.code]
    · obtain ⟨x, rest, hst, rfl⟩ := popToAddress_ok hpop
      simp only [rdKey, hst] at hv
      apply finish_push_congr
      show (if (State.get S x.toAddress).isEmpty then 0 else _) = (if (State.get s.world.state x.toAddress).isEmpty then 0 else _)
      by_cases he : (State.get s.world.state x.toAddress).isEmpty
      · rw [if_pos he, if_pos (hv.empty.mpr he)]
      · rw [if_neg he, if_neg (fun h => he (hv.empty.mp h))]
        rw [show ((reState S s).readView.world.state.get x.toAddress).code =
          (s.readView.world.state.get x.toAddress).code from hv.code]
    · simp only [rdKey] at hv
      exact finish_push_congr _ _ _ _ _ _ _ _ _ hv.bal
    · obtain ⟨rest, hst⟩ := pop_ok hpop
      simp only [rdKey, hst] at hv
      exact finish_push_congr _ _ _ _ _ _ _ _ _ hv
    · exact finish_push_congr _ _ _ _ _ _ _ _ _ rfl
  · cases kind with
    | persistent => exact absurd (by cases op <;> simp_all [PlainOp.family]) hop
    | transient =>
      simp only [Family.step, Frame.State.liftStore]
      rw [show (reState S s).machine = s.machine from rfl]
      have hn := tstore_noStorage (TstoreRow.ofRules ctx.block.rules) ctx.block.rules.opcodes ctx.isStatic s.machine
      generalize (TstoreRow.ofRules ctx.block.rules).step ctx.block.rules.opcodes ctx.isStatic s.machine = r at hn ⊢
      rcases r with ⟨e, m, t⟩ | ⟨m, t⟩
      · simp only [reStateX, reState_withMachine]
        rw [applyStoreTouch_transient_reState _ _ _ S _ (hn.1 e m t rfl)]
      · simp only [reStateX, reState_withMachine]
        rw [applyStoreTouch_transient_reState _ _ _ S _ (hn.2 m t rfl)]

#assert_std_axioms acctSame_of_view rdSame_of_view stepCore_reState

end Dreggference.Evm.Sym
