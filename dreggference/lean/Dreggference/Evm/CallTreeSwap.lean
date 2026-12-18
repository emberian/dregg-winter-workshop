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
  `effRun_reState`, `extcopy_reState`: the tree's bare-machine forms, in either original state.
* `effStep_sstore_reState`: `SSTORE` reads the world's state and the original state only at its
  slot, and writes that slot.
* `Expr.eval_reCtx` (with `Data`, `Store`, `Mem`, `Size`): a tree's terms read nothing of the
  original state.
* `transfer_reState`: a message's value transfer reads the world's state only at the caller's and
  the recipient's nonce, balance and code (`AcctEq`), and leaves `xferSt`.

Not yet stated in this form: a call child's entry (`enter`: the transfer above, then a precompile's
run and `settle`), its settlement (`settle` of a finished call reads the recipient's emptiness,
`recordTouch`, a read `Tree.acc` does not yet record) and the caller's resumption (`resumeCaller`).
-/

namespace Dreggference.Evm.Sym
open Jaune Dreggference.Evm.BlockLog Dreggference.Evm.StateTrie
set_option autoImplicit false

/-! ## The original state -/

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

/-! ## `SSTORE` -/

theorem sstoreRow_congr (row : SstoreRow) (st : Bool) (f g : U256 → SlotView) (m : Machine) (k v : U256)
    (X : List U256) (hs : m.stack = k :: v :: X) (h : f k = g k) : row.step st f m = row.step st g m := by
  unfold SstoreRow.step
  simp only [Machine.pop, hs, h]

theorem applyStoreTouch_reState_write (rules : ForkRules) (a : Address) (t : StoreTouch) (S : State)
    (s : Frame.State) {k v : U256} (ht : t.write = some (.storage k v)) :
    (reState S s).applyStoreTouch rules a t = reState (S.setStorageValue a k v) (s.applyStoreTouch rules a t) := by
  obtain ⟨rd, wk, nr, ra, w⟩ := t
  simp only at ht
  subst ht
  rcases rd <;> rcases wk <;> rcases nr <;> cases ra <;> rfl

theorem haltView_applyStoreTouch_reState (rules : ForkRules) (a : Address) (t : StoreTouch) (S : State)
    (s : Frame.State) :
    HaltView.of ((reState S s).applyStoreTouch rules a t) = HaltView.of (s.applyStoreTouch rules a t) := by
  obtain ⟨rd, wk, nr, ra, w⟩ := t
  rcases rd <;> rcases wk <;> rcases nr <;> cases ra <;> rcases w with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- **`SSTORE` reads the world's state and the original state only at its slot.** On a frame state
whose world's state is replaced by `S`, in a context whose transaction's original state is `O`,
`SSTORE` of `v` to slot `k` halts as it does on the frame state itself, or goes on in the same state
with the world's state `S` with the slot written, whenever `S` holds the frame's current word at the
slot and `O` its original word. -/
theorem effStep_sstore_reState {ctx : CallContext} {k v : U256} {e : Frame.State} (O S : State)
    (hcur : (S.get ctx.recipient).storage.get k = (e.world.state.get ctx.recipient).storage.get k)
    (horig : (O.get ctx.recipient).storage.get k = (ctx.tx.originalState.get ctx.recipient).storage.get k) :
    effStep (reCtx O ctx) .sstore [k, v] (reState S e) =
      match effStep ctx .sstore [k, v] e with
      | .ok e' => .ok (reState (S.setStorageValue ctx.recipient k v) e')
      | .error h => .error h := by
  unfold effStep
  rw [stepCore_sstore, stepCore_sstore, show (reState S e).withMachine { (reState S e).machine with stack := [k, v] } =
    reState S (e.withMachine { e.machine with stack := [k, v] }) from rfl]
  generalize he1 : e.withMachine { e.machine with stack := [k, v] } = e1
  have hst : e1.machine.stack = [k, v] := by rw [← he1]; rfl
  have hw : e1.world = e.world := by rw [← he1]; rfl
  unfold Frame.State.liftStore
  rw [show (reState S e1).machine = e1.machine from rfl]
  have hslot : (reState S e1).slotView ctx.recipient (reCtx O ctx).tx.originalState k =
      e1.slotView ctx.recipient ctx.tx.originalState k := by
    simp only [Frame.State.slotView, Frame.State.originalStorageValue, Frame.State.storageValue,
      Frame.State.account, Frame.State.state, Frame.State.createdAccounts, reState, reCtx, horig, hcur, hw]
  rw [show (reCtx O ctx).block = ctx.block from rfl, show (reCtx O ctx).isStatic = ctx.isStatic from rfl,
    show (reCtx O ctx).recipient = ctx.recipient from rfl,
    sstoreRow_congr _ _ _ (e1.slotView ctx.recipient ctx.tx.originalState) e1.machine k v [] hst hslot]
  cases hr : (SstoreRow.ofRules ctx.block.rules).step ctx.isStatic (e1.slotView ctx.recipient ctx.tx.originalState)
      e1.machine with
  | error p =>
    obtain ⟨_, m, t⟩ := p
    show Except.error (HaltView.of ((reState S e1).withMachine m |>.applyStoreTouch _ _ t)) = _
    rw [reState_withMachine, haltView_applyStoreTouch_reState]
  | ok p =>
    obtain ⟨m, t⟩ := p
    obtain ⟨key, nv, rs, _, hstk, _, _, _, _, _, _, ht⟩ := SstoreRow.step_ok hr
    rw [hst] at hstk
    injection hstk with h1 hstk
    injection hstk with h2 _
    subst h1 h2
    simp only [reState_withMachine]
    rw [applyStoreTouch_reState_write _ _ _ S _ (by rw [ht])]
    rfl

/-! ## The tree's instructions -/

/-- **An observing or plain instruction of a tree, on another world's state.** (`Tree.eff`'s
`effRun`.) -/
theorem effRun_reState {ctx : CallContext} {op : PlainOp} {args : List U256} {e : Frame.State} (O S : State)
    (hop : op ≠ .sstore) (hv : RdSame S e.world.state (rdKey ctx op args)) :
    effRun (reCtx O ctx) op args (reState S e) =
      match effRun ctx op args e with
      | .ok (e', outs) => .ok (reState S e', outs)
      | .error h => .error h := by
  unfold effRun
  rw [stepCore_reCtx O _ _ _ _ hop, show (reState S e).withMachine { (reState S e).machine with stack := args } =
    reState S (e.withMachine { e.machine with stack := args }) from rfl, stepCore_reState S hop hv]
  cases PlainOp.stepCore 0 ctx (e.withMachine { e.machine with stack := args }) op with
  | error p => obtain ⟨_, _⟩ := p; rfl
  | ok _ => rfl

/-- `Tree.sload`'s and `Tree.eff`'s `effStep`, on another world's state. -/
theorem effStep_reState {ctx : CallContext} {op : PlainOp} {args : List U256} {e : Frame.State} (O S : State)
    (hop : op ≠ .sstore) (hv : RdSame S e.world.state (rdKey ctx op args)) :
    effStep (reCtx O ctx) op args (reState S e) =
      match effStep ctx op args e with
      | .ok e' => .ok (reState S e')
      | .error h => .error h := by
  unfold effStep
  rw [stepCore_reCtx O _ _ _ _ hop, show (reState S e).withMachine { (reState S e).machine with stack := args } =
    reState S (e.withMachine { e.machine with stack := args }) from rfl, stepCore_reState S hop hv]
  cases PlainOp.stepCore 0 ctx (e.withMachine { e.machine with stack := args }) op with
  | error p => obtain ⟨_, _⟩ := p; rfl
  | ok _ => rfl

theorem bareCall_reState (S : State) (e : Frame.State) (vs : List U256) (msize off : Nat) (bs : Bytes) :
    bareCall (reState S e) vs msize off bs = reState S (bareCall e vs msize off bs) := rfl

/-- `Tree.extcopy`'s `EXTCODECOPY`, on another world's state: it reads the copied account's code. -/
theorem extcopy_reState {ctx : CallContext} {vs : List U256} {e : Frame.State} {msize : Nat} (O S : State)
    (hv : RdSame S e.world.state (rdKey ctx .extcodecopy vs)) :
    PlainOp.stepCore 0 (reCtx O ctx) (bareCall (reState S e) vs msize 0 []) .extcodecopy =
      reStateX S (PlainOp.stepCore 0 ctx (bareCall e vs msize 0 []) .extcodecopy) := by
  rw [stepCore_reCtx O _ _ _ _ (by intro h; cases h), bareCall_reState]
  exact stepCore_reState S (by intro h; cases h) hv

#assert_std_axioms sstoreRow_congr effStep_sstore_reState effRun_reState effStep_reState extcopy_reState

/-! ## A tree's expressions do not read the original state -/

theorem EnvOp.read_reCtx (O : State) (ctx : CallContext) (e : EnvOp) : e.read (reCtx O ctx) = e.read ctx := by
  cases e <;> rfl

theorem Op1.fn_reCtx (O : State) (ctx : CallContext) (o : Op1) (x : U256) : o.fn (reCtx O ctx) x = o.fn ctx x := by
  cases o <;> rfl

mutual
/-- **An expression does not read the transaction's original state.** -/
theorem Expr.eval_reCtx (env : Env) (O : State) : ∀ e : Expr, e.eval { env with ctx := reCtx O env.ctx } = e.eval env
  | .lit _ => rfl
  | .env x => EnvOp.read_reCtx O env.ctx x
  | .obs _ => rfl
  | .rdsize _ => rfl
  | .arg b _ => by simp only [Expr.eval, Expr.eval_reCtx env O b]; rfl
  | .op1 o a => by simp only [Expr.eval, Expr.eval_reCtx env O a]; exact Op1.fn_reCtx O env.ctx o _
  | .op2 _ a b => by simp only [Expr.eval, Expr.eval_reCtx env O a, Expr.eval_reCtx env O b]
  | .op3 _ a b c => by simp only [Expr.eval, Expr.eval_reCtx env O a, Expr.eval_reCtx env O b, Expr.eval_reCtx env O c]
  | .keccak ws => by simp only [Expr.eval, Data.bytes_reCtx env O ws]
  | .word d => by simp only [Expr.eval, Data.bytes_reCtx env O d]
  | .load h k => by simp only [Expr.eval, Expr.eval_reCtx env O k, Store.eval_reCtx env O h]
theorem Data.bytes_reCtx (env : Env) (O : State) : ∀ d : Data, d.bytes { env with ctx := reCtx O env.ctx } = d.bytes env
  | .nil => rfl
  | .cons w ws => by simp only [Data.bytes, Expr.eval_reCtx env O w, Data.bytes_reCtx env O ws]
  | .part e _ _ ws => by simp only [Data.bytes, Expr.eval_reCtx env O e, Data.bytes_reCtx env O ws]
  | .cd b _ _ ws => by simp only [Data.bytes, Expr.eval_reCtx env O b, Data.bytes_reCtx env O ws]; rfl
  | .lit _ ws => by simp only [Data.bytes, Data.bytes_reCtx env O ws]
  | .rd _ _ _ ws => by simp only [Data.bytes, Data.bytes_reCtx env O ws]
  | .zeros _ ws => by simp only [Data.bytes, Data.bytes_reCtx env O ws]
  | .mem h c _ _ ws => by
    simp only [Data.bytes, Mem.byte_reCtx env O h, Expr.eval_reCtx env O c, Data.bytes_reCtx env O ws]
theorem Store.eval_reCtx (env : Env) (O : State) : ∀ h : Store, h.eval { env with ctx := reCtx O env.ctx } = h.eval env
  | .init => rfl
  | .write h k v => by
    funext x
    simp only [Store.eval, Expr.eval_reCtx env O k, Expr.eval_reCtx env O v, Store.eval_reCtx env O h]
theorem Mem.byte_reCtx (env : Env) (O : State) : ∀ h : Mem, h.byte { env with ctx := reCtx O env.ctx } = h.byte env
  | .zero => rfl
  | .entry _ => rfl
  | .write h c _ d => by
    funext j
    simp only [Mem.byte, Mem.byte_reCtx env O h, Expr.eval_reCtx env O c, Data.bytes_reCtx env O d]
end

theorem Size.eval_reCtx (env : Env) (O : State) : ∀ s : Size, s.eval { env with ctx := reCtx O env.ctx } = s.eval env
  | .lit _ => rfl
  | .entry _ => rfl
  | .after s x _ => by simp only [Size.eval, Size.eval_reCtx env O s, Expr.eval_reCtx env O x]

#assert_std_axioms Expr.eval_reCtx Data.bytes_reCtx Store.eval_reCtx Mem.byte_reCtx Size.eval_reCtx

/-! ## A message's value transfer -/

/-- The nonce, balance and code of an account agree between two states. -/
structure AcctEq (S S0 : State) (a : Address) : Prop where
  nonce : (S.get a).nonce = (S0.get a).nonce
  bal : (S.get a).balance = (S0.get a).balance
  code : (S.get a).code = (S0.get a).code

theorem acctEq_of_view (hc : ¬ Collision) {S S0 : State} {a : Address}
    (h : view S (.acct a) = view S0 (.acct a)) : AcctEq S S0 a := by
  have hw := acctW_eq_of_view h
  exact ⟨UInt64.toNat_inj.1 (congrArg AcctW.nonce hw), U256.toNat_inj _ _ (congrArg AcctW.balance hw),
    code_eq_of_kec (congrArg AcctW.code hw) hc⟩

theorem isEmpty_congr {x y : Account} (h1 : x.nonce = y.nonce) (h2 : x.balance = y.balance)
    (h3 : x.code = y.code) : x.isEmpty ↔ y.isEmpty := by
  unfold Account.isEmpty; rw [h1, h2, h3]

theorem acctEq_setBalance {S S0 : State} {a b : Address} {v : U256} (ha : AcctEq S S0 a) (hb : AcctEq S S0 b) :
    AcctEq (S.setBalance a v) (S0.setBalance a v) b := by
  have e1 := TxEnvelope.get_setBalance S a b v
  have e2 := TxEnvelope.get_setBalance S0 a b v
  by_cases hba : b = a
  · subst hba
    rw [if_pos rfl] at e1 e2
    have he : ((S.get b).withBalance v).isEmpty ↔ ((S0.get b).withBalance v).isEmpty :=
      isEmpty_congr ha.nonce rfl ha.code
    by_cases h0 : ((S0.get b).withBalance v).isEmpty
    · have h1 : ((S.get b).withBalance v).clearIfEmpty = .nil := if_pos (he.mpr h0)
      have h2 : ((S0.get b).withBalance v).clearIfEmpty = .nil := if_pos h0
      rw [h1] at e1; rw [h2] at e2
      exact ⟨by rw [e1, e2], by rw [e1, e2], by rw [e1, e2]⟩
    · have h1 : ((S.get b).withBalance v).clearIfEmpty = (S.get b).withBalance v := if_neg (fun h => h0 (he.mp h))
      have h2 : ((S0.get b).withBalance v).clearIfEmpty = (S0.get b).withBalance v := if_neg h0
      rw [h1] at e1; rw [h2] at e2
      exact ⟨by rw [e1, e2]; exact ha.nonce, by rw [e1, e2]; rfl, by rw [e1, e2]; exact ha.code⟩
  · rw [if_neg hba] at e1 e2
    exact ⟨by rw [e1, e2]; exact hb.nonce, by rw [e1, e2]; exact hb.bal, by rw [e1, e2]; exact hb.code⟩

/-- The world's state a message's value transfer leaves, when it moves value and succeeds. -/
def xferSt (m : Message) (S : State) : State :=
  if m.transfersValue ∧ m.context.value ≠ 0 then
    (S.setBalance m.context.caller (S.balance m.context.caller - m.context.value)).addBalance
      m.context.recipient m.context.value
  else S

/-- **A value transfer reads the world's state only at its two accounts.** On a world whose state
is replaced by `S`, a message's value transfer fails as it does on the world itself, or leaves the
same world with the state `xferSt m S`, whenever `S` agrees with the world's state at the caller's
and the recipient's nonce, balance and code. -/
theorem transfer_reState (m : Message) (w : World) (S : State)
    (hc : m.transfersValue ∧ m.context.value ≠ 0 → AcctEq S w.state m.context.caller)
    (hr : m.transfersValue ∧ m.context.value ≠ 0 → AcctEq S w.state m.context.recipient) :
    m.transfer { w with state := S } =
      match m.transfer w with
      | .ok w1 => .ok { w1 with state := xferSt m S }
      | .error f => .error f := by
  unfold Message.transfer xferSt
  by_cases hx : m.transfersValue ∧ m.context.value ≠ 0
  · have hc := hc hx
    have hr := hr hx
    simp only [hx, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    simp only [World.subtractBalance, State.subtractBalance, State.balance, hc.bal]
    by_cases hb : (w.state.get m.context.caller).balance < m.context.value
    · simp only [hb, ↓reduceIte]; rfl
    · simp only [hb, ↓reduceIte, Option.bind_some, bind, World.addBalance, World.clearStorageWritesIfEmpty,
        KeySet.clearIfEmpty, State.addBalance, State.balance]
      generalize (w.state.get m.context.caller).balance - m.context.value = v1
      have h1c := acctEq_setBalance (v := v1) hc hc
      have h1r := acctEq_setBalance (v := v1) hc hr
      simp only [h1r.bal]
      have h2r := acctEq_setBalance (v := ((w.state.setBalance m.context.caller v1).get m.context.recipient).balance +
        m.context.value) h1r h1r
      simp only [isEmpty_congr h1c.nonce h1c.bal h1c.code, isEmpty_congr h2r.nonce h2r.bal h2r.code]
      rfl
  · simp only [hx, ↓reduceIte]

#assert_std_axioms acctEq_of_view acctEq_setBalance transfer_reState

end Dreggference.Evm.Sym
