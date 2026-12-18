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

* `enter_re`: entering a call child reads the world's state only at its transfer's accounts and, for
  a precompile, where its settlement does; `runPrecompile_re`: a precompile reads nothing of it.
* `settle_re`, `SettleAgree`: a call's settlement reads whether its recipient exists and is empty
  (a finished child's touch; a failed child's RIPEMD-160 flag). Existence is a fact of Jaune's state
  map that the view (`BlockLog.view`) does not show, so it is a condition of its own, not a read.
* `resumeCaller_re`: the caller's resumption reads nothing of the world's state; it takes the
  child's world after a success and the checkpoint's after a failure.
* `stepCore_error_reState`, `effRun_error_reState`, `effStep_error_reState`: an instruction but
  `SSTORE` that halts halts alike on every world's state (a halted read records no access).

**`Tree.acc_re`: two states on which a frame's accesses replay run it alike.** For a shaped
(`Tree.shaped`), linked frame whose accesses replay on the view of its own world and on the view of
another state `S`, in an original state that agrees at the slots they mention (`OrigAt`), with
children that run alike (`ChildRe`): from the same frame state with the world's state `S` the frame
has the same accesses, is linked, and ends the same (gas left, refund, logs, output, ending), but
for the world's state.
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
  | .keccakR h x l => by
    simp only [Expr.eval, Mem.byte_reCtx env O h, Expr.eval_reCtx env O x, Expr.eval_reCtx env O l]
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
  | .copy h c s o l => by
    funext j
    simp only [Mem.byte, Mem.byte_reCtx env O h, Expr.eval_reCtx env O c, Expr.eval_reCtx env O o,
      Expr.eval_reCtx env O l]
    cases s <;> rfl
end

theorem Size.eval_reCtx (env : Env) (O : State) : ∀ s : Size, s.eval { env with ctx := reCtx O env.ctx } = s.eval env
  | .lit _ => rfl
  | .entry _ => rfl
  | .after s x _ => by simp only [Size.eval, Size.eval_reCtx env O s, Expr.eval_reCtx env O x]
  | .afterR s x l => by
    simp only [Size.eval, Size.eval_reCtx env O s, Expr.eval_reCtx env O x, Expr.eval_reCtx env O l]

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

/-! ## The caller's resumption -/

/-- A settled result with the state of the world it hands back (a success's) replaced by `S`. -/
def reRes (S : State) : Frame.Result → Frame.Result
  | .success out gl sg w sub tr => .success out gl sg { w with state := S } sub tr
  | r => r

/-- A resumption's outcome with the world's state of the frame state it carries replaced by `S`. -/
def reResume (S : State) : Except (Except Fault Frame.Exit) Frame.State → Except (Except Fault Frame.Exit) Frame.State
  | .ok s => .ok (reState S s)
  | .error (.ok (.halted reason s)) => .error (.ok (.halted reason (reState S s)))
  | e => e

theorem reRes_failed (S : State) (r : Frame.Result) : (reRes S r).failed = r.failed := by
  cases r <;> rfl

/-- **The caller's resumption reads nothing of the world's state.** Without state gas, resuming a
caller whose checkpoint's world has the state `S` with a result whose world has the state `S'`
ends as resuming with the original checkpoint and result does, with the world's state `S'` after a
success and `S` after a failure. -/
theorem resumeCaller_re {rules : ForkRules} (hsg : rules.stateGas = none) (child : Frame) (p : Pending)
    (O S S' : State) (r : Frame.Result) :
    resumeCaller rules ⟨reMsg O child.message, reState S child.checkpoint⟩ p (.ok (reRes S' r)) =
      reResume (if r.failed then S else S') (resumeCaller rules child p (.ok r)) := by
  have hsome : rules.stateGas.isSome = false := by rw [hsg]; rfl
  have hfin : ∀ r' m, finishTarget p.target (reRes S' r') m = finishTarget p.target r' m := by
    intro r' m; cases r' <;> (try rfl) <;> (unfold finishTarget; cases p.target <;> rfl)
  unfold resumeCaller resume
  simp only [hsome, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hfin]
  cases r with
  | success o gl sg w sub tr =>
    have e2 : (Frame.Result.success o gl sg ⟨S', w.transientStorage, w.storageWrites⟩ sub tr).trail = tr := rfl
    simp only [reRes, Frame.Result.failed, Bool.false_eq_true, ↓reduceIte]
    simp only [e2]
    by_cases hl : (absorbMeters rules p child.checkpoint.machine
        (.success o gl sg ⟨S', w.transientStorage, w.storageWrites⟩ sub tr)).stack.length < 1024
    · have hl' : (absorbMeters rules p child.checkpoint.machine (.success o gl sg w sub tr)).stack.length < 1024 := hl
      simp only [hl, hl', ↓reduceIte, reResume, reState]; rfl
    · have hl' : ¬ (absorbMeters rules p child.checkpoint.machine (.success o gl sg w sub tr)).stack.length < 1024 := hl
      simp only [hl, hl', ↓reduceIte, reResume, reState]; rfl
  | revert o gl sg tr =>
    by_cases hl : (absorbMeters rules p child.checkpoint.machine (.revert o gl sg tr)).stack.length < 1024 <;>
      simp only [reRes, Frame.Result.failed, ↓reduceIte, hl, reResume, reState] <;> rfl
  | halt rs sg tr =>
    by_cases hl : (absorbMeters rules p child.checkpoint.machine (.halt rs sg tr)).stack.length < 1024 <;>
      simp only [reRes, Frame.Result.failed, ↓reduceIte, hl, reResume, reState] <;> rfl

#assert_std_axioms resumeCaller_re

/-! ## A child's settlement -/

/-- A frame's exit with the world's state of the frame state it carries replaced by `S`. -/
def reExit (S : State) : Frame.Exit → Frame.Exit
  | .finished out s => .finished out (reState S s)
  | .reverted out s => .reverted out (reState S s)
  | .halted h s => .halted h (reState S s)

/-- **Where a call's settlement reads the world's state**, for a child whose checkpoint's world has
the state `Sc` and whose exit's world has the state `S` in place of their own: a finished child
records a touch of its recipient when that account exists and is empty in the world it finished
in; a failed child sets the RIPEMD-160 flag when its recipient exists and is empty in the world it
was entered on (read only for RIPEMD-160's address under the touched-account sweep). Existence is
a fact of Jaune's state map that the view does not show. -/
def SettleAgree (child : Frame) (Sc S : State) : Frame.Exit → Prop
  | .finished _ s => accountExistsAndIsEmpty S child.message.context.recipient ↔
      accountExistsAndIsEmpty s.world.state child.message.context.recipient
  | _ => accountExistsAndIsEmpty Sc child.message.context.recipient ↔
      accountExistsAndIsEmpty child.checkpoint.world.state child.message.context.recipient

/-- **A call's settlement reads the world's state only where `SettleAgree` says.** Settling a call
child whose checkpoint and exit carry the world's states `Sc` and `S`, in a context with the
original state `O`, gives the settled result of the original child and exit with the success's
world's state `S`. -/
theorem settle_re {child : Frame} (hk : child.message.kind = .call) (O Sc S : State) (x : Frame.Exit)
    (h : SettleAgree child Sc S x) :
    Jaune.settle ⟨reMsg O child.message, reState Sc child.checkpoint⟩ (reExit S x) =
      (Jaune.settle child x).map (reRes S) := by
  have hk' : (reMsg O child.message).kind = .call := hk
  have hent : (⟨reMsg O child.message, reState Sc child.checkpoint⟩ : Frame).enteredWorld.state = Sc := by
    simp only [Frame.enteredWorld, hk']; rfl
  have hent0 : child.enteredWorld.state = child.checkpoint.world.state := by
    simp only [Frame.enteredWorld, hk]
  cases x with
  | finished out s =>
    simp only [SettleAgree] at h
    simp only [Jaune.settle, reExit, hk, hk', Except.map]
    show Except.ok (Frame.Result.ofSuccess out ((reState S s).recordTouch _ true _)) = _
    simp only [Frame.State.recordTouch, Frame.State.withSubstate, reState, Frame.Result.ofSuccess, reRes]
    rw [show (reMsg O child.message).context.recipient = child.message.context.recipient from rfl,
      show (reMsg O child.message).context.block = child.message.context.block from rfl]
    simp only [h]
  | reverted out s =>
    simp only [SettleAgree] at h
    have hd : decide (accountExistsAndIsEmpty Sc child.message.context.recipient) =
        decide (accountExistsAndIsEmpty child.checkpoint.world.state child.message.context.recipient) := by
      by_cases h1 : accountExistsAndIsEmpty child.checkpoint.world.state child.message.context.recipient
      · rw [decide_eq_true h1, decide_eq_true (h.mpr h1)]
      · rw [decide_eq_false h1, decide_eq_false (fun h2 => h1 (h.mp h2))]
    simp only [Jaune.settle, reExit, Except.map, reRes]
    rw [hent, hent0, show (reMsg O child.message).context.recipient = child.message.context.recipient from rfl,
      show (reMsg O child.message).context.block = child.message.context.block from rfl, hd]
    rfl
  | halted r s =>
    simp only [SettleAgree] at h
    have hd : decide (accountExistsAndIsEmpty Sc child.message.context.recipient) =
        decide (accountExistsAndIsEmpty child.checkpoint.world.state child.message.context.recipient) := by
      by_cases h1 : accountExistsAndIsEmpty child.checkpoint.world.state child.message.context.recipient
      · rw [decide_eq_true h1, decide_eq_true (h.mpr h1)]
      · rw [decide_eq_false h1, decide_eq_false (fun h2 => h1 (h.mp h2))]
    simp only [Jaune.settle, reExit, Except.map, reRes]
    rw [hent, hent0, show (reMsg O child.message).context.recipient = child.message.context.recipient from rfl,
      show (reMsg O child.message).context.block = child.message.context.block from rfl, hd]
    rfl

#assert_std_axioms settle_re

/-! ## Entering a child -/

/-- An entry with its running frame's world's state replaced by `S` and its context's original
state by `O`, and a settled success's world's state by `S`. -/
def reEntry (O S : State) : Frame.Entry → Frame.Entry
  | .run cr => .run ⟨cr.pc, reCtx O cr.context, reState S cr.state⟩
  | .done r => .done (r.map (reRes S))

theorem reMsg_transfer (O : State) (m : Message) (w : World) : (reMsg O m).transfer w = m.transfer w := rfl

/-- A precompile reads nothing of the world's state: its input is the call data, the gas left and
the fork. -/
theorem runPrecompile_re (O S : State) (cr : Frame.Running) (a : Address) :
    runPrecompile ⟨cr.pc, reCtx O cr.context, reState S cr.state⟩ a = (runPrecompile cr a).map (reExit S) := by
  unfold runPrecompile Frame.Exit.ofPrecompileResult
  simp only [Frame.Running.precompileInput, reCtx, reState, Frame.State.gasLeft]
  generalize Precompile.run _ a = res
  cases res with
  | ok c o => rfl
  | error r c => cases r <;> rfl

/-- **Entering a call child reads the world's state only at its value transfer's accounts, and a
precompile's settlement where `SettleAgree` says.** For a call child whose checkpoint's world has
the state `Sc` and whose context has the original state `O`: unless the child's value transfer
fails, the child is entered as the original child is, with the world's state the transfer leaves on
`Sc` (`xferSt`) and the original state `O`; a precompile settles as the original's, with that
world's state. Who discharges the hypotheses: `hc`, `hr` the read/write table (the transfer's
account reads, `xferAcc`); `hpre` a precompile child's settlement (`settle_re`). -/
theorem enter_re {child : Frame} (hk : child.message.kind = .call) (O Sc : State)
    (hc : child.message.transfersValue ∧ child.message.context.value ≠ 0 →
      AcctEq Sc child.checkpoint.world.state child.message.context.caller)
    (hr : child.message.transfersValue ∧ child.message.context.value ≠ 0 →
      AcctEq Sc child.checkpoint.world.state child.message.context.recipient)
    (hpre : ∀ w a x, child.message.transfer child.checkpoint.world = .ok w →
      child.message.codeAddress = some a →
      (!child.message.disablePrecompiles && child.message.context.block.rules.isPrecompile a) = true →
      runPrecompile (Frame.entered child child.startState w) a = .ok x →
      SettleAgree child Sc (xferSt child.message Sc) x) :
    enter ⟨reMsg O child.message, reState Sc child.checkpoint⟩ =
      reEntry O (xferSt child.message Sc) (enter child) := by
  have hk' : (reMsg O child.message).kind = .call := hk
  unfold enter enterWith
  simp only [Frame.enteredWorld, hk, hk']
  rw [reMsg_transfer, show (reState Sc child.checkpoint).world = { child.checkpoint.world with state := Sc } from rfl,
    transfer_reState _ _ Sc hc hr]
  cases ht : child.message.transfer child.checkpoint.world with
  | error f => rfl
  | ok w =>
    have hrun : Frame.entered ⟨reMsg O child.message, reState Sc child.checkpoint⟩
        (Frame.startState ⟨reMsg O child.message, reState Sc child.checkpoint⟩)
        { w with state := xferSt child.message Sc } =
        ⟨(Frame.entered child child.startState w).pc, reCtx O (Frame.entered child child.startState w).context,
          reState (xferSt child.message Sc) (Frame.entered child child.startState w).state⟩ := rfl
    dsimp only
    rw [hrun, show (reMsg O child.message).codeAddress = child.message.codeAddress from rfl,
      show (reMsg O child.message).disablePrecompiles = child.message.disablePrecompiles from rfl,
      show (reMsg O child.message).context.block = child.message.context.block from rfl]
    cases hca : child.message.codeAddress with
    | none => rfl
    | some a =>
      dsimp only
      split
      · rename_i hpc
        rw [runPrecompile_re]
        simp only [reEntry]
        cases hp : runPrecompile (Frame.entered child child.startState w) a with
        | error f => rfl
        | ok x =>
          show Frame.Entry.done (Jaune.settle _ (reExit _ x)) = Frame.Entry.done ((Jaune.settle child x).map (reRes _))
          rw [settle_re hk O Sc _ x (hpre w a x ht hca hpc hp)]
      · rfl

#assert_std_axioms runPrecompile_re enter_re

/-! ## An instruction that halts halts on every world's state -/

/-- A read's result halts the same on every world: the world gives only the word it pushes or the
bytes it copies. -/
theorem finish_error_world {t : ReadTarget} (res : ReadResult t) (ctx : CallContext) (w w' : World)
    (key : t.Key) (q : Nat) (wa r : Option ReadAccessKey) (m : Machine) {x : ExceptionalHalt × Machine × ReadTouch}
    (h : res.finish ctx w key q wa r m = .error x) : res.finish ctx w' key q wa r m = .error x := by
  cases res with
  | push f =>
    simp only [ReadResult.finish] at h ⊢
    cases hc : m.chargeGas q with
    | error p => rw [hc] at h; exact h
    | ok m1 =>
      rw [hc] at h
      dsimp only at h ⊢
      simp only [Machine.push] at h ⊢
      by_cases hl : m1.stack.length < 1024
      · rw [if_pos hl] at h; cases h
      · rw [if_neg hl] at h ⊢; exact h
  | copyCode perWord =>
    simp only [ReadResult.finish] at h ⊢
    cases h1 : m.popToNat with
    | error p => rw [h1] at h; exact h
    | ok p1 =>
      obtain ⟨d, m1⟩ := p1
      rw [h1] at h; dsimp only at h ⊢
      cases h2 : m1.popToNat with
      | error p => rw [h2] at h; exact h
      | ok p2 =>
        obtain ⟨o, m2⟩ := p2
        rw [h2] at h; dsimp only at h ⊢
        cases h3 : m2.popToNat with
        | error p => rw [h3] at h; exact h
        | ok p3 =>
          obtain ⟨n, m3⟩ := p3
          rw [h3] at h; dsimp only at h ⊢
          cases h4 : m3.chargeGas (q + perWord * ceilDiv n 32 + m3.memoryExpansionCost [(d, n)]) with
          | error p => rw [h4] at h; exact h
          | ok m4 => rw [h4] at h; cases h

theorem readRow_step_error (row : ReadRow) (rules : ForkRules) (ctx : CallContext) (v v' : ReadView)
    (m : Machine) (ha : v'.accessedAddresses = v.accessedAddresses)
    (hk : v'.accessedStorageKeys = v.accessedStorageKeys) {x : ExceptionalHalt × Machine × ReadTouch}
    (h : row.step rules ctx v m = .error x) : row.step rules ctx v' m = .error x := by
  obtain ⟨w', aa', ak'⟩ := v'
  obtain ⟨w, aa, ak⟩ := v
  simp only at ha hk
  subst ha hk
  unfold ReadRow.step at h ⊢
  split
  · rename_i hav; rw [if_pos hav] at h; exact h
  · rename_i hav
    rw [if_neg hav] at h
    cases hp : row.target.pop m with
    | error p => rw [hp] at h; exact h
    | ok p =>
      obtain ⟨key, m'⟩ := p
      rw [hp] at h
      dsimp only at h ⊢
      have hq : row.price.quote rules ctx ⟨w', aa', ak'⟩ key = row.price.quote rules ctx ⟨w, aa', ak'⟩ key := by
        obtain ⟨avail, target, price, result⟩ := row
        cases price <;> rfl
      rw [hq]
      exact finish_error_world _ _ _ _ _ _ _ _ _ h

/-- **A plain instruction but `SSTORE` that halts halts alike on every world's state.** -/
theorem stepCore_error_reState {pc : Nat} {ctx : CallContext} {s : Frame.State} {op : PlainOp} (S : State)
    (hop : op ≠ .sstore) {h : ExceptionalHalt} {s1 : Frame.State}
    (he : PlainOp.stepCore pc ctx s op = .error (h, s1)) :
    PlainOp.stepCore pc ctx (reState S s) op = .error (h, reState S s1) := by
  unfold PlainOp.stepCore at he ⊢
  rcases hf : PlainOp.family op with row | row | row | row | row | kind <;> rw [hf] at he
  · simp only [Family.step] at he ⊢; rw [liftMachine_reState, he]; rfl
  · simp only [Family.step] at he ⊢; rw [liftMachine_reState, he]; rfl
  · simp only [Family.step] at he ⊢; rw [liftMachine_reState, he]; rfl
  · simp only [Family.step] at he ⊢; rw [liftLog_reState, show (reState S s).machine = s.machine from rfl, he]; rfl
  · simp only [Family.step, Frame.State.liftRead] at he ⊢
    cases hc : row.step ctx.block.rules ctx s.readView s.machine with
    | ok p => rw [hc] at he; cases he
    | error x =>
      obtain ⟨e, m, t⟩ := x
      rw [hc] at he
      simp only [Except.error.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [show (reState S s).machine = s.machine from rfl,
        readRow_step_error row _ ctx s.readView (reState S s).readView s.machine rfl rfl hc]
      simp only [reState_withMachine, applyReadTouch_reState]
  · cases kind with
    | persistent => exact absurd (by cases op <;> simp_all [PlainOp.family]) hop
    | transient =>
      simp only [Family.step, Frame.State.liftStore] at he ⊢
      rw [show (reState S s).machine = s.machine from rfl]
      have hn := tstore_noStorage (TstoreRow.ofRules ctx.block.rules) ctx.block.rules.opcodes ctx.isStatic s.machine
      generalize (TstoreRow.ofRules ctx.block.rules).step ctx.block.rules.opcodes ctx.isStatic s.machine = r at hn he ⊢
      rcases r with ⟨e, m, t⟩ | ⟨m, t⟩
      · simp only [Except.error.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp only [reState_withMachine]
        rw [applyStoreTouch_transient_reState _ _ _ S _ (hn.1 e m t rfl)]
      · cases he

theorem effRun_error_reState {ctx : CallContext} {op : PlainOp} {args : List U256} {e : Frame.State} (O S : State)
    (hop : op ≠ .sstore) {v : HaltView} (h : effRun ctx op args e = .error v) :
    effRun (reCtx O ctx) op args (reState S e) = .error v := by
  unfold effRun at h ⊢
  rw [stepCore_reCtx O _ _ _ _ hop, show (reState S e).withMachine { (reState S e).machine with stack := args } =
    reState S (e.withMachine { e.machine with stack := args }) from rfl]
  cases hs : PlainOp.stepCore 0 ctx (e.withMachine { e.machine with stack := args }) op with
  | ok s => rw [hs] at h; cases h
  | error p =>
    obtain ⟨hh, s1⟩ := p
    rw [hs] at h
    rw [stepCore_error_reState S hop hs]
    cases h; rfl

theorem effStep_error_reState {ctx : CallContext} {op : PlainOp} {args : List U256} {e : Frame.State} (O S : State)
    (hop : op ≠ .sstore) {v : HaltView} (h : effStep ctx op args e = .error v) :
    effStep (reCtx O ctx) op args (reState S e) = .error v := by
  unfold effStep at h ⊢
  rw [stepCore_reCtx O _ _ _ _ hop, show (reState S e).withMachine { (reState S e).machine with stack := args } =
    reState S (e.withMachine { e.machine with stack := args }) from rfl]
  cases hs : PlainOp.stepCore 0 ctx (e.withMachine { e.machine with stack := args }) op with
  | ok s => rw [hs] at h; cases h
  | error p =>
    obtain ⟨hh, s1⟩ := p
    rw [hs] at h
    rw [stepCore_error_reState S hop hs]
    cases h; rfl

#assert_std_axioms finish_error_world readRow_step_error stepCore_error_reState effRun_error_reState effStep_error_reState

/-! ## Two states on which a frame's accesses replay run it alike -/

/-- The slots an access list mentions hold the same words in two original states. -/
def OrigAt (O O' : State) (L : List Acc) : Prop :=
  ∀ a k, Acc.firstIn (.slot a k) L ≠ none → (O.get a).storage.get k = (O'.get a).storage.get k

theorem OrigAt.right {O O' : State} {as bs : List Acc} (h : OrigAt O O' (as ++ bs)) : OrigAt O O' bs := by
  intro a k hk
  apply h a k
  rw [Acc.firstIn_append]
  cases hf : Acc.firstIn (.slot a k) as with
  | none => simpa [Option.or] using hk
  | some r => simp [Option.or]

theorem OrigAt.left {O O' : State} {as bs : List Acc} (h : OrigAt O O' (as ++ bs)) : OrigAt O O' as := by
  intro a k hk
  apply h a k
  rw [Acc.firstIn_append]
  cases hf : Acc.firstIn (.slot a k) as with
  | none => exact absurd hf hk
  | some r => simp [Option.or]

theorem OrigAt.tail {O O' : State} {x : Acc} {L : List Acc} (h : OrigAt O O' (x :: L)) : OrigAt O O' L :=
  OrigAt.right (as := [x]) h

theorem OrigAt.frame {O O' : State} {evs L : List Acc} {keep : Bool} (h : OrigAt O O' (.frame evs keep :: L)) :
    OrigAt O O' evs := by
  have h' := OrigAt.left (as := [.frame evs keep]) h
  intro a k hk
  apply h' a k
  simp only [Acc.firstIn, Acc.firstAt]
  cases hf : Acc.firstIn (.slot a k) evs with
  | none => exact absurd hf hk
  | some r => simp

/-- Reads of one view's words replaying on another view: the two agree at every key read. -/
theorem steps_selfRd_agree {f h g : Key → Val} : ∀ (ks : List Key) (rest : List Acc),
    Acc.steps h (selfRd f ks ++ rest) = some g → (∀ k ∈ ks, h k = f k) ∧ Acc.steps h rest = some g
  | [], rest, hs => ⟨fun _ hk => (by cases hk), hs⟩
  | k :: ks, rest, hs => by
    simp only [selfRd, List.map_cons, List.cons_append] at hs
    obtain ⟨h1, h2⟩ := steps_rd hs
    obtain ⟨h3, h4⟩ := steps_selfRd_agree ks rest h2
    refine ⟨fun x hx => ?_, h4⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h3 x hx

theorem selfRd_congr {f f' : Key → Val} : ∀ (ks : List Key), (∀ k ∈ ks, f k = f' k) → selfRd f ks = selfRd f' ks
  | [], _ => rfl
  | k :: ks, h => by
    show Acc.rd k (f k) :: selfRd f ks = Acc.rd k (f' k) :: selfRd f' ks
    rw [h k (List.mem_cons_self ..), selfRd_congr ks (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- An observing instruction reads the world's state at the key its frame's accesses record:
`BALANCE`, `EXTCODESIZE`, `EXTCODEHASH` and `SLOAD` of one word and `SELFBALANCE`, each pushing one
observation; never `EXTCODECOPY` or `SSTORE` (which have nodes of their own). Every other plain
instruction reads nothing of it. -/
def effReads : PlainOp → Nat → Nat → Bool
  | .balance, 1, 1 | .extcodesize, 1, 1 | .extcodehash, 1, 1 | .sload, 1, 1 | .selfbalance, 0, 1 => true
  | .balance, _, _ | .extcodesize, _, _ | .extcodehash, _, _ | .sload, _, _ | .selfbalance, _, _ => false
  | .extcodecopy, _, _ | .sstore, _, _ => false
  | _, _, _ => true

/-- **A tree whose instructions read the world's state where its accesses record**: every observing
node is `effReads`, every call node is a call instruction with its operands. A function of the tree,
which the receiver evaluates on the tree it derives from the code (the lifter's `effSpec` and
`callStep` build such nodes). -/
def Tree.shaped : Tree → Bool
  | .charge _ k | .grow _ _ _ k | .sload _ k | .sstore _ _ k | .log _ _ k | .guard _ _ k | .extcopy _ _ _ k =>
    k.shaped
  | .branch _ nz z => nz.shaped && z.shaped
  | .eff op args out k => effReads op args.length out.length && k.shaped
  | .call op args _ _ _ _ k => (callArity op == some args.length) && k.shaped
  | .ret _ _ | .revert _ _ | .stop | .selfdestruct _ _ | .invalid => true
  | .growR .. | .logR .. | .callR .. | .retR .. | .revertR .. => false

theorem rdKey_cases (ctx : CallContext) (op : PlainOp) (vs : List U256) :
    rdKey ctx op vs = none ∨ op = .balance ∨ op = .extcodesize ∨ op = .extcodehash ∨ op = .extcodecopy ∨
      op = .selfbalance ∨ op = .sload := by
  cases op <;> simp [rdKey]

theorem rdSame_of_reads (hc : ¬ Collision) {ctx : CallContext} {op : PlainOp} {vs : List U256} {out : List Nat}
    {S S0 : State} (h : effReads op vs.length out.length = true)
    (hv : ∀ key i, obsKey ctx op vs = some key → out = [i] → view S key = view S0 key) :
    RdSame S S0 (rdKey ctx op vs) := by
  rcases rdKey_cases ctx op vs with hn | hop
  · rw [hn]; trivial
  · rcases hop with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> rcases out with _ | ⟨i, _ | ⟨j, out⟩⟩ <;>
      simp only [effReads, List.length_nil, List.length_cons, reduceCtorEq] at h <;>
      first
        | (simp only [rdKey]; trivial)
        | exact rdSame_of_view hc (fun k hk => by
            simp only [rdKey, Option.some.injEq] at hk; subst hk; exact hv _ i rfl rfl)

/-- A call tree's result with the world's state of a finished or reverted frame replaced by `S`. -/
def Res.re (S : State) : Res → Res
  | .finished o s => .finished o (reState S s)
  | .reverted o s => .reverted o (reState S s)
  | r => r

theorem keepOf_re (S : State) (x : Option (Except Fault Frame.Result)) :
    keepOf (x.map (Except.map (reRes S))) = keepOf x := by
  rcases x with _ | (_ | r) <;> try rfl
  simp only [Option.map, Except.map, keepOf, reRes_failed]

theorem haltView_reState (S : State) (s : Frame.State) : HaltView.of (reState S s) = HaltView.of s := rfl

theorem callKeys_congr (hc : ¬ Collision) (rules : ForkRules) (ctx : CallContext) (op : MessageOp) (vs : List U256)
    {S S0 : State} (h : view S (.acct (vs.getD 1 0).toAddress) = view S0 (.acct (vs.getD 1 0).toAddress)) :
    callKeys rules ctx op vs S = callKeys rules ctx op vs S0 := by
  have hcd := code_eq_of_kec (congrArg AcctW.code (acctW_eq_of_view h)) hc
  simp only [callKeys]
  rw [hcd]

/-- **What a frame needs of its children for two states to run it alike**: for every linked call
child and every state `Sc` in place of its checkpoint's world's state, if the child's accesses
(transfer, then its own) replay on the views of both, in an original state `O` that agrees with the
child's at the slots they mention, then the child settles as `sub` says with its world's view the
replay's (as `ChildOk`), and the child entered from `Sc` in `O` has the same accesses, is linked, and
settles as the original with its success's world's state some `S'` whose view is the replay's. -/
def ChildRe (subOk : Frame → Prop) (sub : Frame → Option (Except Fault Frame.Result)) (subAcc : Frame → List Acc)
    (block : BlockContext) (O : State) : Prop :=
  ∀ (child : Frame) (Sc : State) (Wc We : AcctW) (g1 g2 : Key → Val), child.message.kind = .call →
    child.message.context.block = block → subOk child → XferOk child.message Wc We →
    Acc.steps (view child.checkpoint.world.state) (xferAcc child.message Wc We ++ subAcc child) = some g1 →
    Acc.steps (view Sc) (xferAcc child.message Wc We ++ subAcc child) = some g2 →
    OrigAt O child.message.context.tx.originalState (xferAcc child.message Wc We ++ subAcc child) →
    (∀ r, sub child = some (.ok r) → r.failed = false → ∃ w, resWorld r = some w ∧ view w.state = g1) ∧
    subAcc ⟨reMsg O child.message, reState Sc child.checkpoint⟩ = subAcc child ∧
    subOk ⟨reMsg O child.message, reState Sc child.checkpoint⟩ ∧
    ∃ S', sub ⟨reMsg O child.message, reState Sc child.checkpoint⟩ = (sub child).map (Except.map (reRes S')) ∧
      ∀ r, sub child = some (.ok r) → r.failed = false → view S' = g2

#assert_std_axioms OrigAt.right OrigAt.left OrigAt.frame steps_selfRd_agree selfRd_congr rdSame_of_reads keepOf_re
  callKeys_congr

theorem reCtx_recipient (O : State) (ctx : CallContext) : (reCtx O ctx).recipient = ctx.recipient := rfl
theorem reCtx_block (O : State) (ctx : CallContext) : (reCtx O ctx).block = ctx.block := rfl
theorem reCtx_isStatic (O : State) (ctx : CallContext) : (reCtx O ctx).isStatic = ctx.isStatic := rfl
theorem obsKey_reCtx (O : State) (ctx : CallContext) : obsKey (reCtx O ctx) = obsKey ctx := rfl
theorem callKeys_reCtx (O : State) (rules : ForkRules) (ctx : CallContext) :
    callKeys rules (reCtx O ctx) = callKeys rules ctx := rfl
theorem xferAcc_reMsg (O : State) (m : Message) (Wc We : AcctW) : xferAcc (reMsg O m) Wc We = xferAcc m Wc We := rfl
theorem xferOk_reMsg (O : State) (m : Message) (Wc We : AcctW) : XferOk (reMsg O m) Wc We = XferOk m Wc We := rfl
theorem reState_state (S : State) (e : Frame.State) : (reState S e).world.state = S := rfl
theorem strip_reState (S : State) (e : Frame.State) : strip (reState S e) = reState S (strip e) := rfl
theorem reState_machine (S : State) (e : Frame.State) : (reState S e).machine = e.machine := rfl

/-- **Two states on which a frame's accesses replay run it alike.** Unless Keccak-256 has a
collision, without state gas: let a shaped tree (`Tree.shaped`) be linked from the frame state `e`,
and let its accesses replay both on the view of `e`'s world and on the view of a state `S`, in an
original state `O` that holds the frame's original words at every slot they mention, with children
that run alike (`ChildRe`). Then from `e` with its world's state `S`, in the context whose original
state is `O`, the tree has the same accesses, is linked, and runs to the same result but for the
world's state of a finished or reverted frame. So the frame's accesses, links and result (its gas
left, refund, logs, output and ending) are the same on every state on which its published accesses
replay.

Who discharges the hypotheses: `hs1`, `hs2`, the block's read/write table on each state; `hO`, the
table's first reads (`Acc.net_first`: the original word of a slot the transaction mentions is its
net read); `hl`, the frame's links on one state; `hsh`, the receiver, evaluating `Tree.shaped` on
the tree it derives from the code; `hch`, the children's own statements, by induction over the call
tree. -/
theorem Tree.acc_re (hc : ¬ Collision) {subOk : Frame → Prop} {sub : Frame → Option (Except Fault Frame.Result)}
    {subAcc : Frame → List Acc} {wd : Words} {env : Env} (hsg : env.ctx.block.rules.stateGas = none) (O : State)
    (hch : ChildRe subOk sub subAcc env.ctx.block O) :
    ∀ (t : Tree) (cur : U256 → U256) (e : Frame.State) (S : State) (g1 g2 : Key → Val),
      t.shaped = true → t.Linked subOk sub wd env e →
      Acc.steps (view e.world.state) (t.acc subAcc sub wd env cur e) = some g1 →
      Acc.steps (view S) (t.acc subAcc sub wd env cur e) = some g2 →
      OrigAt O env.ctx.tx.originalState (t.acc subAcc sub wd env cur e) →
      t.acc subAcc sub wd { env with ctx := reCtx O env.ctx } cur (reState S e) = t.acc subAcc sub wd env cur e ∧
      t.Linked subOk sub wd { env with ctx := reCtx O env.ctx } (reState S e) ∧
      ∃ S', t.runWith sub { env with ctx := reCtx O env.ctx } (reState S e) = (t.runWith sub env e).re S' := by
  have hE : ∀ x : Expr, x.eval { env with ctx := reCtx O env.ctx } = x.eval env := Expr.eval_reCtx env O
  have hD : ∀ d : Data, d.bytes { env with ctx := reCtx O env.ctx } = d.bytes env := Data.bytes_reCtx env O
  have hZ : ∀ z : Size, z.eval { env with ctx := reCtx O env.ctx } = z.eval env := Size.eval_reCtx env O
  have hEf : Expr.eval { env with ctx := reCtx O env.ctx } = Expr.eval env := funext hE
  intro t
  induction t with
  | charge n k ih =>
    intro cur e S g1 g2 hsh hl hs1 hs2 hO
    simp only [Tree.shaped] at hsh
    simp only [Tree.acc, Tree.Linked, Tree.runWith] at hs1 hs2 hO hl ⊢
    rw [show (reState S e).machine.gasLeft = e.machine.gasLeft from rfl]
    by_cases hn : n ≤ e.machine.gasLeft
    · rw [if_pos hn] at hs1 hs2 hO
      simp only [if_pos hn]
      obtain ⟨h1, h2, h3⟩ := ih cur _ S g1 g2 hsh (hl hn) hs1 hs2 hO
      exact ⟨h1, fun _ => h2, h3⟩
    · simp only [if_neg hn]
      exact ⟨(by first | rfl | trivial), fun h => absurd h hn, ⟨S, rfl⟩⟩
  | grow n sz rs k ih =>
    intro cur e S g1 g2 hsh hl hs1 hs2 hO
    simp only [Tree.shaped] at hsh
    simp only [Tree.acc, Tree.Linked, Tree.runWith, hE, hZ] at hs1 hs2 hO hl ⊢
    rw [show (reState S e).machine.gasLeft = e.machine.gasLeft from rfl]
    by_cases hn : (n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))) ≤ e.machine.gasLeft
    · rw [if_pos hn] at hs1 hs2 hO
      simp only [if_pos hn]
      obtain ⟨h1, h2, h3⟩ := ih cur _ S g1 g2 hsh (hl hn) hs1 hs2 hO
      exact ⟨h1, fun _ => h2, h3⟩
    · simp only [if_neg hn]
      exact ⟨(by first | rfl | trivial), fun h => absurd h hn, ⟨S, rfl⟩⟩
  | sload key k ih =>
    intro cur e S g1 g2 hsh hl hs1 hs2 hO
    simp only [Tree.shaped] at hsh
    simp only [Tree.acc, Tree.Linked, Tree.runWith, hE, reCtx_recipient] at hs1 hs2 hO hl ⊢
    cases he : effStep env.ctx .sload [key.eval env] e with
    | error v =>
      rw [effStep_error_reState O S (by intro h; cases h) he]
      exact ⟨(by first | rfl | trivial), fun e' h => (by cases h), ⟨S, rfl⟩⟩
    | ok e' =>
      rw [he] at hs1 hs2 hO
      obtain ⟨hr1, hs1'⟩ := steps_rd hs1
      obtain ⟨hr2, hs2'⟩ := steps_rd hs2
      have hrd : RdSame S e.world.state (rdKey env.ctx .sload [key.eval env]) :=
        rdSame_of_view hc (fun x hx => by
          simp only [rdKey, Option.some.injEq] at hx; subst hx; rw [hr2, hr1])
      rw [effStep_reState O S (by intro h; cases h) hrd, he]
      dsimp only
      have hw := effStep_state he (by intro h; cases h)
      rw [← hw] at hs1'
      obtain ⟨h1, h2, h3⟩ := ih cur e' S g1 g2 hsh (hl e' he) hs1' hs2' hO.tail
      refine ⟨by rw [h1], fun e2 h => ?_, h3⟩
      cases h; exact h2
  | sstore key val k ih =>
    intro cur e S g1 g2 hsh hl hs1 hs2 hO
    simp only [Tree.shaped] at hsh
    simp only [Tree.acc, Tree.Linked, Tree.runWith, hE, reCtx_recipient, reState_state] at hs1 hs2 hO hl ⊢
    rw [steps_selfRd] at hs1
    obtain ⟨hag, hs2⟩ := steps_selfRd_agree _ _ hs2
    have hv := hag _ (List.mem_singleton_self _)
    have hcur : (S.get env.ctx.recipient).storage.get (key.eval env) =
        (e.world.state.get env.ctx.recipient).storage.get (key.eval env) := by
      simp only [view, Val.word.injEq] at hv; exact U256.toNat_inj _ _ hv
    have horig : (O.get env.ctx.recipient).storage.get (key.eval env) =
        (env.ctx.tx.originalState.get env.ctx.recipient).storage.get (key.eval env) :=
      hO _ _ (by simp [selfRd, Acc.firstIn, Acc.firstAt])
    have hO' := OrigAt.right hO
    rw [selfRd_congr _ hag, effStep_sstore_reState O S hcur horig]
    cases he : effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | error v => exact ⟨(by first | rfl | trivial), fun e2 h => (by cases h), ⟨S, rfl⟩⟩
    | ok e' =>
      rw [he] at hs1 hs2 hO'
      dsimp only
      rw [steps_wr, ← view_setStorageValue, ← effStep_sstore_state he] at hs1
      rw [steps_wr, ← view_setStorageValue] at hs2
      obtain ⟨h1, h2, h3⟩ := ih _ e' _ g1 g2 hsh (hl e' he) hs1 hs2 hO'.tail
      refine ⟨by rw [h1], fun e2 h => ?_, h3⟩
      cases h; exact h2
  | log topics data k ih =>
    intro cur e S g1 g2 hsh hl hs1 hs2 hO
    simp only [Tree.shaped] at hsh
    simp only [Tree.acc, Tree.Linked, Tree.runWith, hE, hD, reCtx_recipient, reCtx_isStatic] at hs1 hs2 hO hl ⊢
    cases hst : env.ctx.isStatic with
    | true => simp only [ite_true]; exact ⟨(by first | rfl | trivial), fun h => (by cases h), ⟨S, rfl⟩⟩
    | false =>
      simp only [hst, Bool.false_eq_true, ite_false] at hs1 hs2 hO ⊢
      obtain ⟨h1, h2, h3⟩ := ih cur _ S g1 g2 hsh (hl hst) hs1 hs2 hO
      exact ⟨h1, fun _ => h2, h3⟩
  | branch c nz z ihnz ihz =>
    intro cur e S g1 g2 hsh hl hs1 hs2 hO
    simp only [Tree.shaped, Bool.and_eq_true] at hsh
    simp only [Tree.acc, Tree.Linked, Tree.runWith, hE] at hs1 hs2 hO hl ⊢
    by_cases h0 : c.eval env = 0
    · simp only [if_pos h0] at hs1 hs2 hO hl ⊢; exact ihz cur e S g1 g2 hsh.2 hl hs1 hs2 hO
    · simp only [if_neg h0] at hs1 hs2 hO hl ⊢; exact ihnz cur e S g1 g2 hsh.1 hl hs1 hs2 hO
  | guard c d k ih =>
    intro cur e S g1 g2 hsh hl hs1 hs2 hO
    simp only [Tree.shaped] at hsh
    obtain ⟨hd, hl⟩ := hl
    simp only [Tree.acc, Tree.Linked, Tree.runWith, hE, if_pos hd] at hs1 hs2 hO ⊢
    obtain ⟨h1, h2, h3⟩ := ih cur e S g1 g2 hsh hl hs1 hs2 hO
    exact ⟨h1, ⟨hd, h2⟩, h3⟩
  | eff op args out k ih =>
    intro cur e S g1 g2 hsh hl hs1 hs2 hO
    simp only [Tree.shaped, Bool.and_eq_true] at hsh
    obtain ⟨hop, hl⟩ := hl
    simp only [Tree.acc, Tree.Linked, Tree.runWith, hE, obsKey_reCtx] at hs1 hs2 hO ⊢
    cases he : effRun env.ctx op (args.map (·.eval env)) e with
    | error v =>
      rw [effRun_error_reState O S hop he]
      exact ⟨(by first | rfl | trivial), ⟨hop, fun e2 outs h => (by cases h)⟩, ⟨S, rfl⟩⟩
    | ok p =>
      obtain ⟨e', outs⟩ := p
      rw [he] at hs1 hs2 hO
      dsimp only at hs1 hs2 hO
      have hw := effRun_state he hop
      have hrd : RdSame S e.world.state (rdKey env.ctx op (args.map (·.eval env))) := by
        apply rdSame_of_reads hc (by simpa using hsh.1)
        intro key i hk hi
        rw [hk, hi] at hs1 hs2
        obtain ⟨r1, _⟩ := steps_rd hs1
        obtain ⟨r2, _⟩ := steps_rd hs2
        rw [r2, ← r1]
      rw [effRun_reState O S hop hrd, he]
      dsimp only
      have hk1 : Acc.steps (view e'.world.state) (k.acc subAcc sub wd env cur e') = some g1 ∧
          Acc.steps (view S) (k.acc subAcc sub wd env cur e') = some g2 := by
        rw [hw]
        cases hkey : obsKey env.ctx op (args.map (·.eval env)) with
        | none => simp only [hkey, List.nil_append] at hs1 hs2; exact ⟨hs1, hs2⟩
        | some key =>
          rcases out with _ | ⟨i, _ | ⟨i', rest⟩⟩
          · simp only [hkey, List.nil_append] at hs1 hs2; exact ⟨hs1, hs2⟩
          · simp only [hkey, List.singleton_append] at hs1 hs2; exact ⟨(steps_rd hs1).2, (steps_rd hs2).2⟩
          · simp only [hkey, List.nil_append] at hs1 hs2; exact ⟨hs1, hs2⟩
      have hO' : OrigAt O env.ctx.tx.originalState (k.acc subAcc sub wd env cur e') := OrigAt.right hO
      obtain ⟨hlink, hlk⟩ := hl e' outs he
      obtain ⟨h1, h2, h3⟩ := ih cur e' S g1 g2 hsh.2 hlk hk1.1 hk1.2 hO'
      refine ⟨by rw [h1], ⟨hop, fun e2 outs2 h => ?_⟩, ?_⟩
      · cases h; exact ⟨hlink, h2⟩
      · obtain ⟨S', h3⟩ := h3
        refine ⟨S', ?_⟩
        by_cases ho : outs = out.map env.obs
        · simp only [if_pos ho]; exact h3
        · simp only [if_neg ho]; rfl
  | extcopy args msize j k ih =>
    intro cur e S g1 g2 hsh hl hs1 hs2 hO
    simp only [Tree.shaped] at hsh
    simp only [Tree.acc, Tree.Linked, Tree.runWith, hE, hEf, hZ, reState_state] at hs1 hs2 hO hl ⊢
    rw [steps_selfRd] at hs1
    obtain ⟨hag, hs2⟩ := steps_selfRd_agree _ _ hs2
    have hO' := OrigAt.right hO
    have hrd : RdSame S e.world.state (rdKey env.ctx .extcodecopy (args.map (·.eval env))) := by
      apply rdSame_of_view hc
      intro key hk
      cases hvs : args.map (·.eval env) with
      | nil => rw [hvs] at hk; simp [rdKey] at hk
      | cons a rest =>
        rw [hvs] at hk hag
        simp only [rdKey, Option.some.injEq] at hk
        subst hk
        exact hag _ (by simp [List.getD])
    rw [selfRd_congr _ hag, extcopy_reState O S hrd]
    cases he : PlainOp.stepCore 0 env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env) 0 []) .extcodecopy with
    | error p =>
      obtain ⟨hh, s⟩ := p
      exact ⟨(by first | rfl | trivial), fun s2 h => (by cases h), ⟨S, rfl⟩⟩
    | ok s =>
      rw [he] at hs1 hs2 hO'
      dsimp only [reStateX]
      have hw0 := stepCore_state he (by intro h; cases h)
      have hw : (strip s).world.state = e.world.state := hw0
      rw [← hw] at hs1
      obtain ⟨hcp, hk⟩ := hl s he
      obtain ⟨h1, h2, h3⟩ := ih cur (strip s) S g1 g2 hsh hk hs1 hs2 hO'
      simp only [strip_reState, reState_machine]
      refine ⟨by rw [h1], fun s2 h => ?_, ?_⟩
      · cases h; exact ⟨hcp, h2⟩
      · obtain ⟨S', h3⟩ := h3
        exact ⟨S', (if_pos hcp).trans (h3.trans (congrArg (Res.re S') (if_pos hcp).symm))⟩
  | call op args msize input i n k ih =>
    intro cur e S g1 g2 hsh hl hs1 hs2 hO
    simp only [Tree.shaped, Bool.and_eq_true, beq_iff_eq] at hsh
    obtain ⟨hop, hsh⟩ := hsh
    obtain ⟨hex, hl⟩ := hl
    have hpost := step_callPost hsg hop
      (bareCall e (args.map (fun x : Expr => x.eval env)) (msize.eval env) (callArg op (args.map (fun x : Expr => x.eval env)) 0) (input.bytes env))
    have hctx := @MessageOp.step_spawn_context env.ctx
      (bareCall e (args.map (fun x : Expr => x.eval env)) (msize.eval env) (callArg op (args.map (fun x : Expr => x.eval env)) 0) (input.bytes env)) op
    simp only [Tree.acc, Tree.Linked, Tree.runWith, hE, hD, hZ, callKeys_reCtx, reCtx_block, reState_state]
      at hs1 hs2 hO ⊢
    rw [steps_selfRd] at hs1
    obtain ⟨hag, hs2⟩ := steps_selfRd_agree _ _ hs2
    have hO' := OrigAt.right hO
    have hto : view S (.acct ((args.map (fun x : Expr => x.eval env)).getD 1 0).toAddress) =
        view e.world.state (.acct ((args.map (fun x : Expr => x.eval env)).getD 1 0).toAddress) :=
      hag _ (by unfold callKeys; exact List.mem_cons_self ..)
    have hn : (bareCall e (args.map (fun x : Expr => x.eval env)) (msize.eval env) (callArg op (args.map (fun x : Expr => x.eval env)) 0)
        (input.bytes env)).machine.stack.length = args.length := by
      simp [bareCall, Frame.State.withMachine]
    have hswap := step_swap hc hsg hop
      (bareCall e (args.map (fun x : Expr => x.eval env)) (msize.eval env) (callArg op (args.map (fun x : Expr => x.eval env)) 0) (input.bytes env))
      O S hn (fun x hx => hag x hx)
    rw [callKeys_congr hc _ _ _ _ hto, selfRd_congr _ hag,
      show bareCall (reState S e) (args.map (fun x : Expr => x.eval env)) (msize.eval env) (callArg op (args.map (fun x : Expr => x.eval env)) 0)
        (input.bytes env) = reState S (bareCall e (args.map (fun x : Expr => x.eval env)) (msize.eval env)
          (callArg op (args.map (fun x : Expr => x.eval env)) 0) (input.bytes env)) from rfl, hswap]
    generalize MessageOp.step env.ctx (bareCall e (args.map (fun x : Expr => x.eval env)) (msize.eval env)
      (callArg op (args.map (fun x : Expr => x.eval env)) 0) (input.bytes env)) op = o at hl hs1 hs2 hO' hpost hctx ⊢
    rcases o with (⟨_, s⟩ | s) | ⟨child, p⟩ <;> dsimp only [reStateOut] at hl hs1 hs2 hO' hpost ⊢
    · exact ⟨(by first | rfl | trivial), ⟨hex, trivial⟩, ⟨S, rfl⟩⟩
    · have hw : (strip s).world.state = e.world.state := congrArg World.state hpost
      obtain ⟨hloc, hk⟩ := hl
      rw [← hw] at hs1
      obtain ⟨h1, h2, h3⟩ := ih cur (strip s) S g1 g2 hsh hk hs1 hs2 hO'
      simp only [strip_reState, reState_machine]
      refine ⟨by rw [h1], ⟨hex, hloc, h2⟩, ?_⟩
      obtain ⟨S', h3⟩ := h3
      exact ⟨S', (if_pos hloc).trans (h3.trans (congrArg (Res.re S') (if_pos hloc).symm))⟩
    · obtain ⟨hcw, hkind⟩ := hpost
      obtain ⟨hsubOk, hxok, hres⟩ := hl
      obtain ⟨g1c, hc1, hr1⟩ := steps_frame hs1
      obtain ⟨g2c, hc2, hr2⟩ := steps_frame hs2
      have hcw' : child.checkpoint.world.state = e.world.state := congrArg World.state hcw
      rw [← hcw'] at hc1
      obtain ⟨hctxb, hctxt⟩ := hctx rfl
      have hOc : OrigAt O child.message.context.tx.originalState
          (xferAcc child.message (wd.caller i) (wd.callee i) ++ subAcc child) := by
        rw [hctxt]; exact OrigAt.frame hO'
      obtain ⟨hwld, hacc2, hok2, S', hsub2, hview2⟩ :=
        hch child S (wd.caller i) (wd.callee i) g1c g2c hkind hctxb hsubOk hxok hc1 hc2 hOc
      rw [xferAcc_reMsg, xferOk_reMsg, hacc2, hsub2, keepOf_re]
      have hOt := OrigAt.tail hO'
      cases hx : sub child with
      | none =>
        simp only [Option.map_none]
        exact ⟨(by first | rfl | trivial), ⟨hex, hok2, hxok, fun x h => (by cases h)⟩, ⟨S, rfl⟩⟩
      | some x =>
        obtain ⟨⟨r, rfl⟩, hafter⟩ := hres _ hx
        have hres2 := resumeCaller_re hsg child p O S S' r
        simp only [Option.map_some, Except.map]
        rw [hres2]
        rw [hx] at hr1 hr2 hOt
        dsimp only at hOt
        simp only [keepOf] at hr1 hr2
        cases hrc : resumeCaller env.ctx.block.rules child p (.ok r) with
        | error out =>
          obtain ⟨reason, st, rfl⟩ := resumeCaller_halted hsg hrc
          simp only [reResume]
          refine ⟨(by first | rfl | trivial), ⟨hex, hok2, hxok, fun x2 h2 => ?_⟩, ⟨S, rfl⟩⟩
          cases h2
          refine ⟨⟨_, rfl⟩, fun s h => ?_⟩
          rw [hres2, hrc] at h
          cases h
        | ok s =>
          rw [hrc] at hr1 hr2 hOt
          dsimp only at hr1 hr2 hOt
          obtain ⟨hloc, hk⟩ := hafter s hrc
          have hws := resumeCaller_world hsg hrc
          have hv1 : Acc.steps (view (strip s).world.state) (k.acc subAcc sub wd env cur (strip s)) = some g1 := by
            cases hfl : r.failed with
            | false =>
              obtain ⟨w, hw1, hw2⟩ := hwld r hx hfl
              simp only [hfl, Bool.not_false, ite_true] at hr1
              show Acc.steps (view s.world.state) _ = some g1
              rw [hws, hw1, Option.getD_some, hw2]; exact hr1
            | true =>
              simp only [hfl, Bool.not_true, Bool.false_eq_true, ite_false] at hr1
              show Acc.steps (view s.world.state) _ = some g1
              rw [hws, resWorld_failed hfl, Option.getD_none, hcw']; exact hr1
          have hv2 : Acc.steps (view (if r.failed = true then S else S')) (k.acc subAcc sub wd env cur (strip s)) =
              some g2 := by
            cases hfl : r.failed with
            | false =>
              simp only [hfl, Bool.not_false, ite_true] at hr2
              simp only [Bool.false_eq_true, ite_false]
              rw [hview2 r hx hfl]; exact hr2
            | true =>
              simp only [hfl, Bool.not_true, Bool.false_eq_true, ite_false] at hr2
              simp only [ite_true]; exact hr2
          obtain ⟨h1, h2, h3⟩ := ih cur (strip s) _ g1 g2 hsh hk hv1 hv2 hOt
          simp only [reResume, strip_reState, reState_machine]
          refine ⟨by rw [h1], ⟨hex, hok2, hxok, fun x2 h2' => ?_⟩, ?_⟩
          · cases h2'
            refine ⟨⟨_, rfl⟩, fun s2 hs2' => ?_⟩
            rw [hres2, hrc] at hs2'
            simp only [reResume, Except.ok.injEq] at hs2'
            subst hs2'
            simp only [strip_reState, reState_machine]
            exact ⟨hloc, h2⟩
          · obtain ⟨S'', h3⟩ := h3
            exact ⟨S'', (if_pos hloc).trans (h3.trans (congrArg (Res.re S'') (if_pos hloc).symm))⟩
  | ret d len =>
    intro cur e S g1 g2 _ _ _ _ _
    refine ⟨rfl, trivial, ⟨S, ?_⟩⟩
    simp only [Tree.runWith, hD]; rfl
  | revert d len =>
    intro cur e S g1 g2 _ _ _ _ _
    refine ⟨rfl, trivial, ⟨S, ?_⟩⟩
    simp only [Tree.runWith, hD]; rfl
  | stop =>
    intro cur e S g1 g2 _ _ _ _ _
    exact ⟨(by first | rfl | trivial), trivial, ⟨S, rfl⟩⟩
  | selfdestruct _ _ => intro _ _ _ _ _ _ hl; exact hl.elim
  | growR _ _ _ _ _ _ _ _ | logR _ _ _ _ _ _ | callR _ _ _ _ _ _ _ | retR _ _ _ | revertR _ _ _ =>
    intro _ _ _ _ _ hsh; simp [Tree.shaped] at hsh
  | invalid =>
    intro cur e S g1 g2 _ _ _ _ _
    exact ⟨(by first | rfl | trivial), trivial, ⟨S, rfl⟩⟩

#assert_std_axioms Tree.acc_re

/-! ## The original words a transaction's accesses mention -/

mutual
/-- **A key the accesses do not mention keeps its word.** -/
theorem Acc.steps_untouched (k : Key) : ∀ (L : List Acc) (f g : Key → Val),
    Acc.steps f L = some g → Acc.firstIn k L = none → g k = f k
  | [], f, g, hs, _ => by simp only [Acc.steps, Option.some.injEq] at hs; rw [hs]
  | e :: es, f, g, hs, hf => by
    simp only [Acc.firstIn] at hf
    cases hfe : Acc.firstAt k e with
    | some r => rw [hfe] at hf; cases hf
    | none =>
      rw [hfe] at hf
      dsimp only at hf
      cases e with
      | rd k' w =>
        obtain ⟨_, h2⟩ := steps_rd hs
        exact Acc.steps_untouched k es f g h2 hf
      | wr k' w =>
        have hk : k' ≠ k := by intro h; subst h; simp [Acc.firstAt] at hfe
        rw [steps_wr] at hs
        rw [Acc.steps_untouched k es _ g hs hf]
        simp only [setV, if_neg (Ne.symm hk)]
      | frame evs keep =>
        obtain ⟨g1, hs1, hs2⟩ := steps_frame hs
        have hfe' : Acc.firstIn k evs = none := hfe
        rw [Acc.steps_untouched k es _ g hs2 hf]
        cases keep
        · rfl
        · exact Acc.steps_untouched k evs f g1 hs1 hfe'
end

/-- **A key whose first access is a read reads the word of the view the accesses start from.** -/
theorem Acc.steps_firstIn (k : Key) (v : Val) : ∀ (L : List Acc) (f g : Key → Val),
    Acc.steps f L = some g → Acc.firstIn k L = some (some v) → f k = v
  | [], _, _, _, h => by cases h
  | e :: es, f, g, hs, hf => by
    simp only [Acc.firstIn] at hf
    cases e with
    | rd k' w =>
      obtain ⟨h1, h2⟩ := steps_rd hs
      by_cases hk : k' = k
      · subst hk
        simp only [Acc.firstAt, ite_true, Option.some.injEq] at hf
        rw [← hf]; exact h1
      · simp only [Acc.firstAt, if_neg hk] at hf
        exact Acc.steps_firstIn k v es f g h2 hf
    | wr k' w =>
      by_cases hk : k' = k
      · simp only [Acc.firstAt, if_pos hk] at hf; cases hf
      · simp only [Acc.firstAt, if_neg hk] at hf
        rw [steps_wr] at hs
        have h := Acc.steps_firstIn k v es _ g hs hf
        simpa only [setV, if_neg (Ne.symm hk)] using h
    | frame evs keep =>
      obtain ⟨g1, hs1, hs2⟩ := steps_frame hs
      cases hfe : Acc.firstIn k evs with
      | some r =>
        simp only [Acc.firstAt, hfe, Option.some.injEq] at hf
        subst hf
        exact Acc.steps_firstIn k v evs f g1 hs1 hfe
      | none =>
        simp only [Acc.firstAt, hfe] at hf
        have h := Acc.steps_firstIn k v es _ g hs2 hf
        cases keep
        · exact h
        · rw [← Acc.steps_untouched k evs f g1 hs1 hfe]; exact h

/-- **The original words a transaction's accesses mention agree between two states on which they
replay.** If a list of accesses reads every key before writing it (`Acc.ReadsFirst`, which a call
tree's accesses do: `KeyTree.acc_readsFirst`) and replays on the views of two states, the two hold
the same word at every slot it mentions; so two original states whose slots are those states'
satisfy `OrigAt`. -/
theorem origAt_of_replays {L : List Acc} {E1 E2 O1 O2 : State} {g1 g2 : Key → Val} (hrf : Acc.ReadsFirst L)
    (h1 : Acc.steps (view E1) L = some g1) (h2 : Acc.steps (view E2) L = some g2)
    (ho1 : ∀ a k, (O1.get a).storage.get k = (E1.get a).storage.get k)
    (ho2 : ∀ a k, (O2.get a).storage.get k = (E2.get a).storage.get k) : OrigAt O2 O1 L := by
  intro a k hk
  cases hf : Acc.firstIn (.slot a k) L with
  | none => exact absurd hf hk
  | some r =>
    cases r with
    | none => exact absurd hf (hrf _)
    | some v =>
      have e1 := Acc.steps_firstIn _ v L _ _ h1 hf
      have e2 := Acc.steps_firstIn _ v L _ _ h2 hf
      rw [ho1, ho2]
      have : view E2 (.slot a k) = view E1 (.slot a k) := by rw [e1, e2]
      simp only [view, Val.word.injEq] at this
      exact U256.toNat_inj _ _ this

#assert_std_axioms Acc.steps_untouched Acc.steps_firstIn origAt_of_replays

/-! ## A child's entry on another state -/

/-- **A value transfer's accesses replaying on two states' views pin the accounts it reads.** -/
theorem xferAcc_acctEq (hc : ¬ Collision) {m : Message} {Wc We : AcctW} {S S0 : State} {rest rest' : List Acc}
    {g g' : Key → Val} (h : Acc.steps (view S) (xferAcc m Wc We ++ rest) = some g)
    (h0 : Acc.steps (view S0) (xferAcc m Wc We ++ rest') = some g') :
    (m.transfersValue ∧ m.context.value ≠ 0 → AcctEq S S0 m.context.caller) ∧
      (m.transfersValue ∧ m.context.value ≠ 0 → AcctEq S S0 m.context.recipient) := by
  have key : m.transfersValue ∧ m.context.value ≠ 0 →
      view S (.acct m.context.caller) = view S0 (.acct m.context.caller) ∧
      view S (.acct m.context.recipient) = view S0 (.acct m.context.recipient) := by
    intro hx
    simp only [xferAcc, hx, ne_eq, not_false_eq_true, and_self, ↓reduceIte, List.cons_append, List.nil_append] at h h0
    obtain ⟨a1, h⟩ := steps_rd h
    obtain ⟨b1, h0⟩ := steps_rd h0
    rw [steps_wr] at h h0
    obtain ⟨a2, _⟩ := steps_rd h
    obtain ⟨b2, _⟩ := steps_rd h0
    refine ⟨by rw [a1, b1], ?_⟩
    by_cases hrc : m.context.recipient = m.context.caller
    · rw [hrc, a1, b1]
    · simp only [setV, if_neg (show Key.acct m.context.recipient ≠ Key.acct m.context.caller from
        fun h => hrc (Key.acct.inj h))] at a2 b2
      rw [a2, b2]
  exact ⟨fun hx => acctEq_of_view hc (key hx).1, fun hx => acctEq_of_view hc (key hx).2⟩

/-- **A call child that runs code is entered on another state as on its own.** For a call child
whose accesses (transfer, then its own) replay on the views of its checkpoint's world and of a
state `Sc`, with the transfer leaving neither account empty: if the child runs code (`enter` gives
`cr`), the child entered from `Sc` with original state `O` runs the same frame with the world's
state `xferSt` leaves on `Sc` and original state `O`, and the view of that state is the replay's
after the transfer. Who discharges the hypotheses: the read/write table (`hs`, `hs0`); the
frame's links (`hok`, `Tree.Linked`). -/
theorem enter_run_re (hc : ¬ Collision) {child : Frame} {cr : Frame.Running} (hk : child.message.kind = .call)
    (O Sc : State) {Wc We : AcctW} {rest rest' : List Acc} {g g0 : Key → Val} (hok : XferOk child.message Wc We)
    (hs : Acc.steps (view Sc) (xferAcc child.message Wc We ++ rest) = some g)
    (hs0 : Acc.steps (view child.checkpoint.world.state) (xferAcc child.message Wc We ++ rest') = some g0)
    (hen : enter child = .run cr) :
    enter ⟨reMsg O child.message, reState Sc child.checkpoint⟩ =
        .run ⟨cr.pc, reCtx O cr.context, reState (xferSt child.message Sc) cr.state⟩ ∧
      ∃ gx, Acc.steps (view Sc) (xferAcc child.message Wc We) = some gx ∧
        view (xferSt child.message Sc) = gx ∧ Acc.steps gx rest = some g := by
  obtain ⟨hcE, hrE⟩ := xferAcc_acctEq hc hs hs0
  have hpre : ∀ w a x, child.message.transfer child.checkpoint.world = .ok w →
      child.message.codeAddress = some a →
      (!child.message.disablePrecompiles && child.message.context.block.rules.isPrecompile a) = true →
      runPrecompile (Frame.entered child child.startState w) a = .ok x →
      SettleAgree child Sc (xferSt child.message Sc) x := by
    intro w a x ht hca hpc _
    exfalso
    unfold enter enterWith at hen
    simp only [Frame.enteredWorld, hk, ht, hca, hpc, ite_true] at hen
    cases hen
  refine ⟨by rw [enter_re hk O Sc hcE hrE hpre, hen]; rfl, ?_⟩
  rw [steps_append] at hs
  obtain ⟨gx, hgx, hrest⟩ := Option.bind_eq_some_iff.mp hs
  refine ⟨gx, hgx, ?_, hrest⟩
  have ht := enter_run_world hk hen
  have ht2 : child.message.transfer { child.checkpoint.world with state := Sc } =
      .ok { cr.state.world with state := xferSt child.message Sc } := by
    rw [transfer_reState _ _ Sc hcE hrE, ht]
  exact view_transfer hc hok ht2 hgx

#assert_std_axioms enter_re xferAcc_acctEq enter_run_re

end Dreggference.Evm.Sym
