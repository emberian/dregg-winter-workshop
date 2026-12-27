-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymWarm

/-!
# A frame's gas words from the replay of its accesses

`SymMeter.Tree.GasMatch` asks, at each node of a frame's run that reads a word the meter does not
compute, that the frame's gas words are the state's there: the warmth of a slot an `SLOAD` or
`SSTORE` reads and the current word an `SSTORE` prices against; the cold bit of an account an
observing instruction, `EXTCODECOPY` or a call reads; at a call, its account words, its entry failure
and its child's ending. The frame's accesses (`CallTreeAcc.Tree.acc`) record the first two as words
of the replay: every price that depends on warmth has a `touch` of its key with the warmth the gauge
or the gas words give, and every `SLOAD` and `SSTORE` reads the gauge's current word.

`Tree.acc_gas` is the walk that makes them consequences of the replay. Along the linked run of a
metered tree, if the frame's accesses replay on the view of its world (`Acc.steps`) and on the warm
view of its accessed sets (`Acc.wsteps`, from `SymWarm.warmOf`), then every warmth, current-word
and cold-bit clause of `GasMatch` holds: what is left is `Tree.GasRest`, the clauses the replay does
not record (the original word of a stored slot, a callee's emptiness and whether its code delegates,
a call's entry failure and its child's published ending). It also gives what `Tree.acc_view` gave
before it carried warmth (the observations, the children's endings, no fault, the view a finished
run leaves) and the warm view a finished run leaves.

A call tree (`KeyTree`): its accesses, its links (`KeyTree.Linked`, now with `GasRest` in place of
`GasMatch`), and `KeyTree.acc_view` / `keyTree_acc_run`, which take the warm replay of the
transaction's accesses from the root's accessed sets.
-/

namespace Dreggference.Evm.Sym
open Jaune Dreggference.Evm.BlockLog Dreggference.Evm.StateTrie
open Dreggference.Finality.History (Raw)
set_option autoImplicit false

/-! ## The warm replay, one access at a time -/

theorem wsteps_touch {w w' : Key → Bool} {k : Key} {b : Bool} {es : List Acc}
    (h : Acc.wsteps w (.touch k b :: es) = some w') : w k = b ∧ Acc.wsteps (setW w k) es = some w' := by
  simp only [Acc.wsteps, Acc.wstep] at h
  by_cases hk : w k = b
  · simp only [hk, ite_true, Option.bind_some] at h; exact ⟨hk, h⟩
  · simp [hk] at h

theorem wsteps_rd {w : Key → Bool} {k : Key} {v : Val} {es : List Acc} :
    Acc.wsteps w (.rd k v :: es) = Acc.wsteps w es := by
  simp [Acc.wsteps, Acc.wstep]

theorem wsteps_wr {w : Key → Bool} {k : Key} {v : Val} {es : List Acc} :
    Acc.wsteps w (.wr k v :: es) = Acc.wsteps w es := by
  simp [Acc.wsteps, Acc.wstep]

theorem wsteps_frame {w w' : Key → Bool} {evs : List Acc} {keep : Bool} {es : List Acc}
    (h : Acc.wsteps w (.frame evs keep :: es) = some w') :
    ∃ wc, Acc.wsteps w evs = some wc ∧ Acc.wsteps (if keep then wc else w) es = some w' := by
  simp only [Acc.wsteps, Acc.wstep] at h
  cases h1 : Acc.wsteps w evs with
  | none => simp [h1] at h
  | some wc => simp only [h1, Option.map_some, Option.bind_some] at h; exact ⟨wc, rfl, h⟩

theorem wsteps_selfRd (w : Key → Bool) (f : Key → Val) : ∀ (ks : List Key) (rest : List Acc),
    Acc.wsteps w (selfRd f ks ++ rest) = Acc.wsteps w rest
  | [], _ => rfl
  | k :: ks, rest => by
    simp only [selfRd, List.map_cons, List.cons_append]
    rw [wsteps_rd]
    exact wsteps_selfRd w f ks rest

theorem wsteps_rdList (w : Key → Bool) : ∀ (xs : List (Key × Val)) (rest : List Acc),
    Acc.wsteps w ((xs.map fun p => Acc.rd p.1 p.2) ++ rest) = Acc.wsteps w rest
  | [], _ => rfl
  | _ :: xs, rest => by
    simp only [List.map_cons, List.cons_append]
    rw [wsteps_rd]
    exact wsteps_rdList w xs rest

/-- A call's reads leave the warm view. -/
theorem wsteps_callReads (w : Key → Bool) {rules : ForkRules} {ctx : CallContext} {op : MessageOp}
    {vs : List U256} {wd : Words} {i : Nat} (rest : List Acc) :
    Acc.wsteps w (callReads rules ctx op vs wd i ++ rest) = Acc.wsteps w rest := by
  unfold callReads
  simp only [List.cons_append]
  rw [wsteps_rd]
  exact wsteps_rdList w _ rest

theorem wsteps_xferAcc (w : Key → Bool) (m : Message) (Wc We : AcctW) (rest : List Acc) :
    Acc.wsteps w (xferAcc m Wc We ++ rest) = Acc.wsteps w rest := by
  unfold xferAcc
  split
  · simp only [List.cons_append, List.nil_append]; rw [wsteps_rd, wsteps_wr, wsteps_rd, wsteps_wr]
  · rfl

theorem wsteps_nil {w w' : Key → Bool} (h : Acc.wsteps w [] = some w') : w' = w := by
  simp only [Acc.wsteps, Option.some.injEq] at h; exact h.symm

theorem warmOf_acct (u : Substate) (a : Address) : warmOf u (.acct a) = decide (a ∈ u.accessedAddresses) := rfl

/-- The warm view after a call instruction's touches: its code address, and the account its code
delegates to. -/
def callWarm (to : Address) (dl : Option Address) (w : Key → Bool) : Key → Bool :=
  match dl with
  | some d => setW (setW w (.acct to)) (.acct d)
  | none => setW w (.acct to)

theorem warmOf_callSub (rules : ForkRules) (st : State) (to : Address) (u : Substate) :
    warmOf (callSub rules st to u) = callWarm to (delegateOf rules st to) (warmOf u) := by
  unfold callSub callWarm delegateOf
  split <;> rename_i h <;> simp only [h] <;>
    simp only [warmOf_addAccessedAddress]

/-- **A call's touches replay**: the code address's warmth is the cold bit's negation, the
delegate's (when the gas words and the state both name one) the delegate cold bit's, and the warm
view goes on as `callWarm` says. -/
theorem wsteps_callTouch {env : Env} {vs : List U256} {i : Nat} {dl : Option Address} {w w' : Key → Bool}
    {es : List Acc} (hd : (env.gas.dcold i).isSome = dl.isSome)
    (h : Acc.wsteps w (callTouch env vs i dl ++ es) = some w') :
    w (.acct (vs.getD 1 0).toAddress) = !env.gas.cold i ∧
    (∀ c d, env.gas.dcold i = some c → dl = some d →
      setW w (.acct (vs.getD 1 0).toAddress) (.acct d) = !c) ∧
    Acc.wsteps (callWarm (vs.getD 1 0).toAddress dl w) es = some w' := by
  unfold callTouch at h
  simp only [List.cons_append] at h
  obtain ⟨h1, h2⟩ := wsteps_touch h
  refine ⟨h1, ?_, ?_⟩
  · intro c d hc hdl
    rw [hc, hdl] at h2
    simp only [List.cons_append, List.nil_append] at h2
    exact (wsteps_touch h2).1
  · unfold callWarm
    cases hc : env.gas.dcold i with
    | none =>
      rw [hc] at hd
      cases hdl : dl with
      | none => rw [hc] at h2; simpa using h2
      | some d => rw [hdl] at hd; cases hd
    | some c =>
      rw [hc] at hd
      cases hdl : dl with
      | none => rw [hdl] at hd; cases hd
      | some d =>
        rw [hc, hdl] at h2
        simp only [List.cons_append, List.nil_append] at h2
        exact (wsteps_touch h2).2

/-- **An observing instruction's touch replays**: the account `BALANCE`, `EXTCODESIZE` and
`EXTCODEHASH` read is warm as the cold bit's negation says, the slot of `SLOAD` as the gauge says,
and the warm view goes on as the instruction leaves Jaune's accessed sets (`effWarm`). -/
theorem wsteps_effTouch {env : Env} {G : Gauge} {op : PlainOp} {vs : List U256} {out : List Nat}
    {w w' : Key → Bool} {es : List Acc} (hsh : effMetered op vs.length out.length = true)
    (h : Acc.wsteps w (effTouch env G op vs out ++ es) = some w') :
    (∀ i, out = [i] → (op = .balance ∨ op = .extcodehash ∨ op = .extcodesize) →
      w (.acct (vs.headD 0).toAddress) = !env.gas.cold i) ∧
    (op = .sload → w (.slot env.ctx.recipient (vs.headD 0)) = G.warm (vs.headD 0)) ∧
    Acc.wsteps (effWarm env.ctx op vs w) es = some w' := by
  cases op <;> (try simp only [effMetered, reduceCtorEq] at hsh)
  all_goals rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> rcases out with _ | ⟨i, _ | ⟨j, out⟩⟩ <;>
    simp only [effMetered, List.length_nil, List.length_cons, Nat.reduceAdd, reduceCtorEq] at hsh
  all_goals (try simp at hsh)
  all_goals simp only [effTouch, effWarm, List.cons_append, List.nil_append] at h ⊢
  all_goals first
    | (obtain ⟨h1, h2⟩ := wsteps_touch h
       refine ⟨?_, ?_, h2⟩ <;> simp_all)
    | (refine ⟨?_, ?_, h⟩ <;> simp)

/-- The warm view of a frame state's accessed sets is kept by everything but its substate's
accessed sets. -/
theorem warmOf_addLog (e : Frame.State) (l : Log) : warmOf (e.addLog l).substate = warmOf e.substate := by
  funext x; cases x <;> rfl

#assert_std_axioms wsteps_touch wsteps_frame wsteps_selfRd wsteps_callReads wsteps_xferAcc warmOf_callSub wsteps_callTouch
  wsteps_effTouch warmOf_addLog

/-! ## What the replay does not record -/

/-- **The gas words the accesses' replay does not settle**, along the run of `t` from `e`, the gauge
`G` threaded as `Tree.acc` threads it: the original word of every slot an `SSTORE` writes
(`orig`, the slot's word before the transaction: its first read in the transaction, `Acc.net_first`,
which the block's table checks against the state before the transaction); at every call, its
entry failure and its child's published ending (`CallMatch` with `GasRest` as its continuation: a
call record's `cgas`, `cref` against the child's ending words). Everything else `Tree.GasMatch` asks
follows from the replay (`Tree.acc_gas`): the callee's emptiness and whether its code delegates from
the call's published account word and code (`CallTreeAcc.callReads`, `CallCode`). -/
def Tree.GasRest (sub : Nat → Frame → Option (Except Fault Frame.Result)) (env : Env) (orig : U256 → U256)
    (cend : Nat → Frame → Nat × Int) : Tree → Gauge → Frame.State → Prop
  | .charge n k, G, e =>
    n ≤ e.machine.gasLeft → k.GasRest sub env orig cend { G with gas := G.gas - n } (setGas e (e.machine.gasLeft - n))
  | .grow n sz rs k, G, e =>
    let c := n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
    c ≤ e.machine.gasLeft → k.GasRest sub env orig cend { G with gas := G.gas - c } (setGas e (e.machine.gasLeft - c))
  | .sload key k, G, e =>
    ∀ e', effStep env.ctx .sload [key.eval env] e = .ok e' →
      k.GasRest sub env orig cend ((G.sload (key.eval env)).getD G) e'
  | .sstore key val k, G, e =>
    (env.ctx.isStatic = false → orig (key.eval env) = origOf env.ctx e (key.eval env)) ∧
    ∀ e', effStep env.ctx .sstore [key.eval env, val.eval env] e = .ok e' →
      k.GasRest sub env orig cend ((G.sstore env.ctx.block.rules orig (key.eval env) (val.eval env)).getD G) e'
  | .log topics data k, G, e =>
    env.ctx.isStatic = false →
      k.GasRest sub env orig cend G (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), data.bytes env⟩)
  | .branch c nz z, G, e =>
    if c.eval env = 0 then z.GasRest sub env orig cend G e else nz.GasRest sub env orig cend G e
  | .guard _ _ k, G, e => k.GasRest sub env orig cend G e
  | .growR n w b len sz rs k, G, e =>
    let c := n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    c ≤ e.machine.gasLeft → k.GasRest sub env orig cend { G with gas := G.gas - c } (setGas e (e.machine.gasLeft - c))
  | .logR topics h x l k, G, e =>
    env.ctx.isStatic = false →
      k.GasRest sub env orig cend G (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), Mem.range env h x l⟩)
  | .eff op args out k, G, e =>
    ∀ e' outs, effRun env.ctx op (args.map (·.eval env)) e = .ok (e', outs) →
      k.GasRest sub env orig cend ((effMeter env.ctx.block.rules env op (args.map (·.eval env)) out G).getD G) e'
  | .extcopy args msize j k, G, e =>
    ∀ s, PlainOp.stepCore 0 env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env) 0 []) .extcodecopy = .ok s →
      k.GasRest sub env orig cend
        ((extMeter env.ctx.block.rules env (args.map (·.eval env)) (msize.eval env) j G).getD G) (strip s)
  | .call op args msize input i _ k, G, e =>
    CallMatch sub env cend i (fun s => k.GasRest sub env orig cend
        ((callMeter env.ctx.block.rules env op (args.map (fun x : Expr => x.eval env)) (msize.eval env) i G).getD G) s)
      (MessageOp.step env.ctx (bareCall e (args.map (fun x : Expr => x.eval env))
        (msize.eval env) (callArg op (args.map (fun x : Expr => x.eval env)) 0) (input.bytes env)) op)
  | .callR op args msize h i k, G, e =>
    CallMatch sub env cend i (fun s => k.GasRest sub env orig cend
        ((callMeter env.ctx.block.rules env op (args.map (fun x : Expr => x.eval env)) (msize.eval env) i G).getD G) s)
      (MessageOp.step env.ctx (bareCall e (args.map (fun x : Expr => x.eval env))
        (msize.eval env) (callArg op (args.map (fun x : Expr => x.eval env)) 0)
        ((List.range (callArg op (args.map (fun x : Expr => x.eval env)) 1)).map
          fun q => h.byte env (callArg op (args.map (fun x : Expr => x.eval env)) 0 + q))) op)
  | .ret _ _, _, _ | .revert _ _, _, _ | .stop, _, _ | .selfdestruct _ _, _, _ | .invalid, _, _ => True
  | .retR _ _ _, _, _ | .revertR _ _ _, _, _ => True

/-- **What a frame needs of its children, with warmth**: every linked call child whose transfer
leaves no account empty and whose accesses (transfer, then its own) replay on the view of its
checkpoint's world to `g` and on its checkpoint's warm view to `wc` is settled by `sub` to a result
whose gas left and refund are its published ending `cend`, and a settled success leaves the world
whose view is `g` and accessed sets whose warm view is `wc`. -/
def ChildOkW (Q : List Raw) (subOk : Nat → Frame → Prop) (sub : Nat → Frame → Option (Except Fault Frame.Result))
    (subAcc : Nat → Frame → List Acc) (subCodes : Nat → Frame → List Raw) (cend : Nat → Frame → Nat × Int)
    (block : BlockContext) : Prop :=
  ∀ (i : Nat) (child : Frame) (Wc We : AcctW) (g : Key → Val) (wc : Key → Bool), child.message.kind = .call →
    child.message.context.block = block → subOk i child → (∀ x ∈ subCodes i child, x ∈ Q) → XferOk child.message Wc We →
    Acc.steps (view child.checkpoint.world.state) (xferAcc child.message Wc We ++ subAcc i child) = some g →
    Acc.wsteps (warmOf child.checkpoint.substate) (xferAcc child.message Wc We ++ subAcc i child) = some wc →
    ∃ x, sub i child = some x ∧
      (∀ r, x = .ok r → r.gasLeft = (cend i child).1 ∧ refundOf r = (cend i child).2) ∧
      ∀ r, x = .ok r → r.failed = false →
        (∃ w, resWorld r = some w ∧ view w.state = g) ∧ ∃ u, resSub r = some u ∧ warmOf u = wc

/-! ## The codes a frame's run compares with words

A frame's proof reads an account's code only through its code hash; where its run needs the code
itself (a call's code address, `EXTCODESIZE`, `EXTCODEHASH`), the words publish the bytes, and the
walk uses that the published bytes and the code of the account in the world the instruction runs in
do not collide. `Tree.codes` lists those byte strings along the run: at each such instruction the
account's code in its world and the published code, and the children's lists. -/

/-- The codes a call's outcome contributes: the child's (`subCodes`) and the frame's after it
resumes (`go`), or the frame's after a call that settles at once. -/
def callCodes (subCodes : Nat → Frame → List Raw) (sub : Nat → Frame → Option (Except Fault Frame.Result))
    (rules : ForkRules) (i : Nat) (go : Frame.State → List Raw) : MessageOp.Outcome → List Raw
  | .done (.error _) => []
  | .done (.ok s) => go s
  | .spawn child p => subCodes i child ++
    match sub i child with
    | none => []
    | some x =>
      match resumeCaller rules child p x with
      | .error _ => []
      | .ok s => go s

/-- **The codes a frame's run compares with words**, along the run of `t` from `e` (as `Tree.acc`
walks it): at an observing instruction of an account's code, that account's code in the world the
instruction runs in and the published code (`Words.ocode`); at a call, the code address's code in
the caller's world and the published code (`Words.ccode`), and the child's (`subCodes`). -/
def Tree.codes (subCodes : Nat → Frame → List Raw) (sub : Nat → Frame → Option (Except Fault Frame.Result))
    (wd : Words) (env : Env) : Tree → Frame.State → List Raw
  | .charge n k, e =>
    if n ≤ e.machine.gasLeft then k.codes subCodes sub wd env (setGas e (e.machine.gasLeft - n)) else []
  | .grow n sz rs k, e =>
    if (n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))) ≤ e.machine.gasLeft then
      k.codes subCodes sub wd env
        (setGas e (e.machine.gasLeft - (n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2)))))
    else []
  | .growR n w b len sz rs k, e =>
    if (n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
        expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))) ≤ e.machine.gasLeft then
      k.codes subCodes sub wd env (setGas e (e.machine.gasLeft - (n + w * ceilDiv (len.eval env).toNat 32 +
        b * (len.eval env).toNat + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat)))))
    else []
  | .sload key k, e =>
    match effStep env.ctx .sload [key.eval env] e with
    | .ok e' => k.codes subCodes sub wd env e'
    | .error _ => []
  | .sstore key val k, e =>
    match effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | .ok e' => k.codes subCodes sub wd env e'
    | .error _ => []
  | .log topics data k, e =>
    if env.ctx.isStatic then []
    else k.codes subCodes sub wd env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), data.bytes env⟩)
  | .logR topics h x l k, e =>
    if env.ctx.isStatic then []
    else k.codes subCodes sub wd env (e.addLog ⟨env.ctx.recipient, topics.map (·.eval env), Mem.range env h x l⟩)
  | .branch c nz z, e =>
    if c.eval env = 0 then z.codes subCodes sub wd env e else nz.codes subCodes sub wd env e
  | .guard c d k, e => if decide (c.eval env ≠ 0) = d then k.codes subCodes sub wd env e else []
  | .eff op args out k, e =>
    match effRun env.ctx op (args.map (·.eval env)) e with
    | .error _ => []
    | .ok (e', _) =>
      (match obsKey env.ctx op (args.map (·.eval env)), out with
       | some (.acct a), [i] => [(e.world.state.get a).code.data.toList, (wd.ocode i).data.toList]
       | _, _ => []) ++
      k.codes subCodes sub wd env e'
  | .extcopy args msize _ k, e =>
    match PlainOp.stepCore 0 env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env) 0 []) .extcodecopy with
    | .error _ => []
    | .ok s => k.codes subCodes sub wd env (strip s)
  | .call op args msize input i _ k, e =>
    let vs := args.map (·.eval env)
    (e.world.state.get (vs.getD 1 0).toAddress).code.data.toList :: (wd.ccode i).data.toList ::
      callCodes subCodes sub env.ctx.block.rules i (fun s => k.codes subCodes sub wd env (strip s))
        (MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0) (input.bytes env)) op)
  | .callR op args msize h i k, e =>
    let vs := args.map (·.eval env)
    (e.world.state.get (vs.getD 1 0).toAddress).code.data.toList :: (wd.ccode i).data.toList ::
      callCodes subCodes sub env.ctx.block.rules i (fun s => k.codes subCodes sub wd env (strip s))
        (MessageOp.step env.ctx (bareCall e vs (msize.eval env) (callArg op vs 0)
          ((List.range (callArg op vs 1)).map fun q => h.byte env (callArg op vs 0 + q))) op)
  | _, _ => []

/-! ## The fused walk -/

theorem gaugeOf_cur_of_view {ctx : CallContext} {e : Frame.State} {k : U256} {c : U256}
    (h : view e.world.state (.slot ctx.recipient k) = .word c.toNat) : c = (gaugeOf ctx e).cur k := by
  simp only [view, Val.word.injEq] at h
  exact U256.toNat_inj _ _ h.symm

theorem resWarm_keep {cp : Substate} {r : Frame.Result} {wc : Key → Bool}
    (hmono : ∀ x, warmOf cp x = true → wc x = true)
    (hu : r.failed = false → ∃ u, resSub r = some u ∧ warmOf u = wc) :
    resWarm cp r = if !r.failed then wc else warmOf cp := by
  cases hf : r.failed with
  | false =>
    obtain ⟨u, hu, hwu⟩ := hu hf
    simp only [resWarm, hu, hwu, Bool.not_false, ite_true]
    funext x
    cases hx : warmOf cp x
    · rfl
    · rw [hmono x hx]; rfl
  | true =>
    have : resSub r = none := by cases r <;> first | rfl | cases hf
    simp only [resWarm, this, Bool.not_true, Bool.false_eq_true, ite_false]

/-- **One call node of `Tree.acc_gas`**, for a call of any input (`call`'s literal data, `callR`'s
memory range), its outcome `o` on the bare state `b` (the caller's world), the meter's gauge after it
`cm`, and the condition `cond` the state the caller resumes with is checked against (the status word
and return data). -/
theorem acc_gas_call {Q : List Raw} (nb : ¬ Clash Q) (h0 : ([] : Raw) ∈ Q)
    {subOk : Nat → Frame → Prop} {sub : Nat → Frame → Option (Except Fault Frame.Result)}
    {subAcc : Nat → Frame → List Acc} {subCodes : Nat → Frame → List Raw} {cend : Nat → Frame → Nat × Int}
    {wd : Words} {env : Env} {orig : U256 → U256}
    (hp : Priced env.ctx.block.rules) (hch : ChildOkW Q subOk sub subAcc subCodes cend env.ctx.block)
    {op : MessageOp} {vs : List U256} {i : Nat} {k : Tree} {G : Gauge} {cm : Option Gauge} {e b : Frame.State}
    {g : Key → Val} {w' : Key → Bool} {o : MessageOp.Outcome} {cond : Frame.State → Prop} [DecidablePred cond]
    (ih : ∀ (G : Gauge) (e : Frame.State) (g : Key → Val) (w' : Key → Bool),
      k.Linked subOk sub wd env e → Acc.steps (view e.world.state) (k.acc subAcc sub wd env orig G e) = some g →
      Acc.wsteps (warmOf e.substate) (k.acc subAcc sub wd env orig G e) = some w' →
      k.GasRest sub env orig cend G e → (∀ x ∈ k.codes subCodes sub wd env e, x ∈ Q) →
      k.GasMatch sub env orig cend G e ∧ k.Observed sub env e ∧ k.ChildEnds sub env cend e ∧
        k.runWith sub env e ≠ .fault ∧
        ∀ out s, k.runWith sub env e = .finished out s → view s.world.state = g ∧ warmOf s.substate = w')
    (hl : match (generalizing := false) o with
      | .done (.error _) => True
      | .done (.ok s) => cond s ∧ k.Linked subOk sub wd env (strip s)
      | .spawn child p => subOk i child ∧ XferOk child.message (wd.caller i) (wd.callee i) ∧
          ∀ x, sub i child = some x → (∃ r, x = .ok r) ∧
            ∀ s, resumeCaller env.ctx.block.rules child p x = .ok s → cond s ∧ k.Linked subOk sub wd env (strip s))
    (hs : Acc.steps (view e.world.state) (callTouch env vs i (delegateW env.ctx.block.rules wd i) ++
      (callReads env.ctx.block.rules env.ctx op vs wd i ++
      match (generalizing := false) o with
      | .done (.error _) => []
      | .done (.ok s) => k.acc subAcc sub wd env orig (cm.getD G) (strip s)
      | .spawn child p =>
        .frame (xferAcc child.message (wd.caller i) (wd.callee i) ++ subAcc i child) (keepOf (sub i child)) ::
          match sub i child with
          | none => []
          | some x =>
            match resumeCaller env.ctx.block.rules child p x with
            | .error _ => []
            | .ok s => k.acc subAcc sub wd env orig (cm.getD G) (strip s))) = some g)
    (hw : Acc.wsteps (warmOf e.substate) (callTouch env vs i (delegateW env.ctx.block.rules wd i) ++
      (callReads env.ctx.block.rules env.ctx op vs wd i ++
      match (generalizing := false) o with
      | .done (.error _) => []
      | .done (.ok s) => k.acc subAcc sub wd env orig (cm.getD G) (strip s)
      | .spawn child p =>
        .frame (xferAcc child.message (wd.caller i) (wd.callee i) ++ subAcc i child) (keepOf (sub i child)) ::
          match sub i child with
          | none => []
          | some x =>
            match resumeCaller env.ctx.block.rules child p x with
            | .error _ => []
            | .ok s => k.acc subAcc sub wd env orig (cm.getD G) (strip s))) = some w')
    (hcc : CallCode env wd i)
    (hr : CallMatch sub env cend i (fun s => k.GasRest sub env orig cend (cm.getD G) s) o)
    (hpost : CallPost b o) (hb : b.world = e.world)
    (hsubp : CallSubPost (callSub env.ctx.block.rules e.world.state (vs.getD 1 0).toAddress e.substate) o)
    (hctx : ∀ child p, o = .spawn child p → child.message.context.block = env.ctx.block)
    (hq : ∀ x ∈ (e.world.state.get (vs.getD 1 0).toAddress).code.data.toList :: (wd.ccode i).data.toList ::
      callCodes subCodes sub env.ctx.block.rules i (fun s => k.codes subCodes sub wd env (strip s)) o, x ∈ Q) :
    (CallWords env vs i e ∧
      CallMatch sub env cend i (fun s => ∀ G', cm = some G' → k.GasMatch sub env orig cend G' s) o) ∧
    (match (generalizing := false) o with
      | .done (.error _) => True
      | .done (.ok s) => cond s ∧ k.Observed sub env (strip s)
      | .spawn child p => ∃ x, sub i child = some x ∧
          ∀ s, resumeCaller env.ctx.block.rules child p x = .ok s → cond s ∧ k.Observed sub env (strip s)) ∧
    CallEnds sub env.ctx.block.rules cend i (k.ChildEnds sub env cend) o ∧
    (match (generalizing := false) o with
      | .done (.error (_, s)) => Res.halted (HaltView.of s)
      | .done (.ok s) => if cond s then k.runWith sub env (strip s) else .off
      | .spawn child p =>
        match sub i child with
        | none => .off
        | some x =>
          match resumeCaller env.ctx.block.rules child p x with
          | .error out => Res.of out
          | .ok s => if cond s then k.runWith sub env (strip s) else .off) ≠ .fault ∧
    ∀ out s, (match (generalizing := false) o with
      | .done (.error (_, s)) => Res.halted (HaltView.of s)
      | .done (.ok s) => if cond s then k.runWith sub env (strip s) else .off
      | .spawn child p =>
        match sub i child with
        | none => .off
        | some x =>
          match resumeCaller env.ctx.block.rules child p x with
          | .error out => Res.of out
          | .ok s => if cond s then k.runWith sub env (strip s) else .off) = .finished out s →
      view s.world.state = g ∧ warmOf s.substate = w' := by
  have hsg := hp.stateGas
  obtain ⟨hkc, hemp', hdel'⟩ := hcc
  rw [steps_callTouch] at hs
  obtain ⟨hcv, hs⟩ := steps_callReads hs
  have hW : acctW (e.world.state.get (vs.getD 1 0).toAddress) = wd.code i := by
    simp only [view, Val.acct.injEq] at hcv; exact hcv
  have hq1 := hq _ (List.mem_cons_self ..)
  have hq2 := hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hcode : (e.world.state.get (vs.getD 1 0).toAddress).code = wd.ccode i :=
    code_eq_of_kec ((congrArg AcctW.code hW).trans hkc.symm) (noPair nb hq1 hq2)
  have hdlw : delegateOf env.ctx.block.rules e.world.state (vs.getD 1 0).toAddress =
      delegateW env.ctx.block.rules wd i := by
    unfold delegateOf delegateW; rw [hcode]
  have hemp : env.gas.empty i = decide ((e.world.state.get (vs.getD 1 0).toAddress).isEmpty) := by
    rw [hemp', ← hW]
    exact decide_eq_decide.mpr (acctW_empty_iff (noPair nb hq1 h0)).symm
  have hdel : (env.gas.dcold i).isSome =
      (delegateOf env.ctx.block.rules e.world.state (vs.getD 1 0).toAddress).isSome := by
    rw [hdlw]; exact hdel'
  obtain ⟨hwt, hwd0, hw⟩ := wsteps_callTouch hdel' hw
  have hwd : ∀ c d, env.gas.dcold i = some c →
      delegateOf env.ctx.block.rules e.world.state (vs.getD 1 0).toAddress = some d →
      setW (warmOf e.substate) (.acct (vs.getD 1 0).toAddress) (.acct d) = !c :=
    fun c d h1 h2 => hwd0 c d h1 (hdlw.symm.trans h2)
  rw [← hdlw, wsteps_callReads] at hw
  have hcw : CallWords env vs i e := by
    refine ⟨?_, ?_, by rw [hemp, decide_eq_true_eq]⟩
    · rw [warmOf_acct] at hwt; rw [decide_not, hwt, Bool.not_not]
    · cases hdc : env.gas.dcold i with
      | none =>
        rw [hdc] at hdel
        unfold delegateOf at hdel
        split at hdel
        · rename_i hde
          simp only [hde, ite_true]
          simp only [Option.isSome_none] at hdel ⊢
          cases hg : getDelegatedCodeAddress (e.world.state.get (vs.getD 1 0).toAddress).code with
          | none => rfl
          | some _ => rw [hg] at hdel; simp at hdel
        · rename_i hde; simp only [hde, Bool.false_eq_true, ite_false]
      | some c =>
        rw [hdc] at hdel
        cases hdl : delegateOf env.ctx.block.rules e.world.state (vs.getD 1 0).toAddress with
        | none => rw [hdl] at hdel; cases hdel
        | some d =>
          have hwd' := hwd c d hdc hdl
          unfold delegateOf at hdl
          split at hdl
          · rename_i hde
            simp only [hde, ite_true, hdl, Option.map_some, Option.some.injEq]
            rw [← warmOf_addAccessedAddress, warmOf_acct] at hwd'
            simp only [Substate.addAccessedAddress] at hwd'
            cases c
            · simp at hwd' ⊢
              first
                | exact fun h => hwd'.resolve_left h
                | exact hwd'
                | exact fun h => hwd'.resolve_left (fun h' => h h'.symm)
            · simpa using hwd'
          · cases hdl
  have hwcs := hw
  rw [← warmOf_callSub] at hwcs
  rcases o with (⟨_, s⟩ | s) | ⟨child, p⟩ <;> dsimp only [CallEnds, CallMatch, CallSubPost, CallPost] at hl hs hwcs hpost hsubp hr ⊢
  · refine ⟨⟨hcw, trivial⟩, trivial, trivial, ?_, ?_⟩
    · intro h; cases h
    · intro _ _ h; cases h
  · obtain ⟨hloc, hk⟩ := hl
    obtain ⟨hf1, hf2, hr⟩ := hr
    have hws : (strip s).world.state = e.world.state := congrArg World.state (hpost.trans hb)
    rw [← hws] at hs
    have hwu : (strip s).substate = callSub env.ctx.block.rules e.world.state (vs.getD 1 0).toAddress e.substate := hsubp
    rw [← hwu] at hwcs
    obtain ⟨hm, ho, hce, hf, hv⟩ := ih _ _ g w' hk hs hwcs hr
      (fun x hx => hq x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
    refine ⟨⟨hcw, hf1, hf2, fun G' hG => by rw [hG] at hm; exact hm⟩, ⟨hloc, ho⟩, hce, ?_, ?_⟩ <;>
      simp only [if_pos hloc]
    · exact hf
    · exact hv
  · obtain ⟨hcw', hkind⟩ := hpost
    obtain ⟨hsubOk, hxok, hres⟩ := hl
    obtain ⟨hf1, hcg, hcr, hr⟩ := hr
    obtain ⟨g1, hs1, hs2⟩ := steps_frame hs
    obtain ⟨wc, hw1, hw2⟩ := wsteps_frame hwcs
    have hcwst : child.checkpoint.world.state = e.world.state := congrArg World.state (hcw'.trans hb)
    rw [← hcwst] at hs1
    have hw1m := hw1
    rw [wsteps_xferAcc] at hw1m
    rw [← hsubp] at hw1
    obtain ⟨x, hx, hgx, hwld⟩ := hch i child (wd.caller i) (wd.callee i) g1 wc hkind (hctx child p rfl) hsubOk
      (fun y hy => hq y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hy)))) hxok hs1 hw1
    obtain ⟨⟨r, rfl⟩, hafter⟩ := hres _ hx
    obtain ⟨hgl, hrf⟩ := hgx r rfl
    rw [hx] at hs2 hw2
    simp only [keepOf] at hs2 hw2
    cases hrc : resumeCaller env.ctx.block.rules child p (.ok r) with
    | error out =>
      obtain ⟨reason, st, rfl⟩ := resumeCaller_halted hsg hrc
      refine ⟨⟨hcw, hf1, hcg, hcr, fun x' hx' s h => ?_⟩, ⟨.ok r, hx, fun s h => (by rw [hrc] at h; cases h)⟩,
        fun x' hx' => (by
          rw [hx] at hx'; cases hx'
          exact ⟨⟨r, rfl, hgl, hrf⟩, fun s h => (by rw [hrc] at h; cases h)⟩), ?_, ?_⟩
      · rw [hx] at hx'; cases hx'; rw [hrc] at h; cases h
      all_goals simp only [hx, hrc, Res.of]
      · intro h; cases h
      · intro _ _ h; cases h
    | ok s' =>
      rw [hrc] at hs2 hw2
      obtain ⟨hloc, hk⟩ := hafter s' hrc
      have hws := resumeCaller_world hsg hrc
      have hww := resumeCaller_warm hsg hrc
      have hview : Acc.steps (view (strip s').world.state) (k.acc subAcc sub wd env orig (cm.getD G) (strip s')) =
          some g := by
        cases hfl : r.failed with
        | false =>
          obtain ⟨⟨wr, hwr1, hwr2⟩, _⟩ := hwld r rfl hfl
          simp only [hfl, Bool.not_false, ite_true] at hs2
          show Acc.steps (view s'.world.state) _ = some g
          rw [hws, hwr1, Option.getD_some, hwr2]
          simpa using hs2
        | true =>
          simp only [hfl, Bool.not_true, Bool.false_eq_true, ite_false] at hs2
          show Acc.steps (view s'.world.state) _ = some g
          rw [hws, resWorld_failed hfl, Option.getD_none, hcwst]
          simpa using hs2
      have hwarm : Acc.wsteps (warmOf (strip s').substate) (k.acc subAcc sub wd env orig (cm.getD G) (strip s')) =
          some w' := by
        show Acc.wsteps (warmOf s'.substate) _ = some w'
        rw [hww, resWarm_keep (by rw [hsubp]; exact Acc.wsteps_mono _ _ _ hw1m) (fun hf => (hwld r rfl hf).2), hsubp]
        exact hw2
      obtain ⟨hm, ho, hce, hf, hv⟩ := ih _ _ g w' hk hview hwarm (hr _ hx s' hrc)
        (fun y hy => hq y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (by simp only [hx, hrc]; exact hy)))))
      refine ⟨⟨hcw, hf1, hcg, hcr, fun x' hx' s h => ?_⟩,
        ⟨.ok r, hx, fun s h => (by rw [hrc] at h; cases h; exact ⟨hloc, ho⟩)⟩,
        fun x' hx' => (by
          rw [hx] at hx'; cases hx'
          exact ⟨⟨r, rfl, hgl, hrf⟩, fun s h => (by rw [hrc] at h; cases h; exact hce)⟩), ?_, ?_⟩
      · rw [hx] at hx'; cases hx'; rw [hrc] at h; cases h
        intro G' hG; rw [hG] at hm; exact hm
      all_goals simp only [hx, hrc, if_pos hloc]
      · exact hf
      · exact hv

/-- **A frame's accesses replaying on the view and on the warm view settle its gas words, its
observations, its children's endings and its world.** Unless two of the codes the run compares
with words collide (`Tree.codes`, among `Q`), under rules with EIP-2929 access and one gas dimension: along the linked run of a metered tree `t` from `e`, with
the gauge `G` threaded as the meter threads it, if the frame's accesses replay on the view of `e`'s
world to `g` and on the warm view of `e`'s accessed sets to `w'`, the residual gas words hold
(`Tree.GasRest`) and the children are settled as `ChildOkW` says, then the gas words are the run's
(`Tree.GasMatch`: every warmth, current-word and cold-bit clause from the replay), every observation
is the word Jaune's instruction returns (`Tree.Observed`), every child the run reaches ends as `cend`
says (`Tree.ChildEnds`), the run is not a fault, and where it finishes, the view of its world is `g`
and the warm view of its accessed sets is `w'`.

Who discharges the hypotheses: `hs`, `hw`, the block's read/write table (the frame's accesses as table
rows, words and warmth); `hl`, the frame-to-table links, the code table and the call records; `hr`,
the table's first reads (original words), the callee's account words and the call records; `hmt`,
the receiver evaluating `Tree.metered`; `hch`, the children's own statements (`KeyTree.acc_view`). -/
theorem Tree.acc_gas {Q : List Raw} (nb : ¬ Clash Q) (h0 : ([] : Raw) ∈ Q)
    {subOk : Nat → Frame → Prop} {sub : Nat → Frame → Option (Except Fault Frame.Result)}
    {subAcc : Nat → Frame → List Acc} {subCodes : Nat → Frame → List Raw} {cend : Nat → Frame → Nat × Int}
    {wd : Words} {env : Env} {orig : U256 → U256}
    (hp : Priced env.ctx.block.rules) (hch : ChildOkW Q subOk sub subAcc subCodes cend env.ctx.block) :
    ∀ (t : Tree) (G : Gauge) (e : Frame.State) (g : Key → Val) (w' : Key → Bool), t.metered = true →
      t.Linked subOk sub wd env e → Acc.steps (view e.world.state) (t.acc subAcc sub wd env orig G e) = some g →
      Acc.wsteps (warmOf e.substate) (t.acc subAcc sub wd env orig G e) = some w' →
      t.GasRest sub env orig cend G e → (∀ x ∈ t.codes subCodes sub wd env e, x ∈ Q) →
      t.GasMatch sub env orig cend G e ∧ t.Observed sub env e ∧ t.ChildEnds sub env cend e ∧
        t.runWith sub env e ≠ .fault ∧
        ∀ out s, t.runWith sub env e = .finished out s → view s.world.state = g ∧ warmOf s.substate = w' := by
  have hsg := hp.stateGas
  have hacc := hp.access
  intro t
  induction t with
  | charge n k ih =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered] at hmt
    simp only [Tree.acc] at hs hw
    simp only [Tree.codes] at hq
    by_cases hn : n ≤ e.machine.gasLeft
    · rw [if_pos hn] at hs hw hq
      obtain ⟨hm, ho, hce, hf, hv⟩ := ih _ _ g w' hmt (hl hn) hs hw (hr hn) hq
      refine ⟨fun _ => hm, fun _ => ho, fun _ => hce, ?_, ?_⟩ <;> simp only [Tree.runWith, if_pos hn]
      · exact hf
      · exact hv
    · refine ⟨fun h => absurd h hn, fun h => absurd h hn, fun h => absurd h hn, ?_, ?_⟩ <;>
        simp only [Tree.runWith, if_neg hn]
      · intro h; cases h
      · intro _ _ h; cases h
  | grow n sz rs k ih =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered] at hmt
    simp only [Tree.acc] at hs hw
    simp only [Tree.codes] at hq
    by_cases hn : (n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))) ≤ e.machine.gasLeft
    · rw [if_pos hn] at hs hw hq
      obtain ⟨hm, ho, hce, hf, hv⟩ := ih _ _ g w' hmt (hl hn) hs hw (hr hn) hq
      refine ⟨fun _ => hm, fun _ => ho, fun _ => hce, ?_, ?_⟩ <;> simp only [Tree.runWith, if_pos hn]
      · exact hf
      · exact hv
    · refine ⟨fun h => absurd h hn, fun h => absurd h hn, fun h => absurd h hn, ?_, ?_⟩ <;>
        simp only [Tree.runWith, if_neg hn]
      · intro h; cases h
      · intro _ _ h; cases h
  | growR n w b len sz rs k ih =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered] at hmt
    simp only [Tree.acc] at hs hw
    by_cases hn : (n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
        expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))) ≤ e.machine.gasLeft
    · simp only [Tree.codes] at hq
      rw [if_pos hn] at hs hw hq
      obtain ⟨hm, ho, hce, hf, hv⟩ := ih _ _ g w' hmt (hl hn) hs hw (hr hn) hq
      refine ⟨fun _ => hm, fun _ => ho, fun _ => hce, ?_, ?_⟩ <;> simp only [Tree.runWith, if_pos hn]
      · exact hf
      · exact hv
    · refine ⟨fun h => absurd h hn, fun h => absurd h hn, fun h => absurd h hn, ?_, ?_⟩ <;>
        simp only [Tree.runWith, if_neg hn]
      · intro h; cases h
      · intro _ _ h; cases h
  | sload key k ih =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered] at hmt
    simp only [Tree.acc] at hs hw
    rw [steps_touch] at hs
    obtain ⟨hwk, hw⟩ := wsteps_touch hw
    cases he : effStep env.ctx .sload [key.eval env] e with
    | error v =>
      refine ⟨⟨hwk.symm, fun e' h => by rw [he] at h; cases h⟩, fun e' h => (by rw [he] at h; cases h),
        fun e' h => (by rw [he] at h; cases h), ?_, ?_⟩ <;> simp only [Tree.runWith, he]
      · intro h; cases h
      · intro _ _ h; cases h
    | ok e' =>
      rw [he] at hs hw
      simp only [Tree.codes, he] at hq
      obtain ⟨_, hs'⟩ := steps_rd hs
      rw [← effStep_state he (by intro h; cases h)] at hs'
      rw [wsteps_rd, ← effStep_sload_warm hacc he] at hw
      obtain ⟨hm, ho, hce, hf, hv⟩ := ih _ e' g w' hmt (hl e' he) hs' hw (hr e' he) hq
      refine ⟨⟨hwk.symm, fun e'' h G' hG => ?_⟩, fun e'' h => (by rw [he] at h; cases h; exact ho),
        fun e'' h => (by rw [he] at h; cases h; exact hce), ?_, ?_⟩
      · rw [he] at h; cases h; rw [hG] at hm; exact hm
      all_goals simp only [Tree.runWith, he]
      · exact hf
      · exact hv
  | sstore key val k ih =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered] at hmt
    obtain ⟨hor, hr⟩ := hr
    simp only [Tree.acc] at hs hw
    rw [steps_touch] at hs
    obtain ⟨hwk, hw⟩ := wsteps_touch hw
    obtain ⟨hcur, hs⟩ := steps_rd hs
    rw [wsteps_rd] at hw
    have hcur' := gaugeOf_cur_of_view hcur
    cases he : effStep env.ctx .sstore [key.eval env, val.eval env] e with
    | error v =>
      refine ⟨fun hst => ⟨hwk.symm, hcur', hor hst, fun e' h => by rw [he] at h; cases h⟩,
        fun e' h => (by rw [he] at h; cases h), fun e' h => (by rw [he] at h; cases h), ?_, ?_⟩ <;>
        simp only [Tree.runWith, he]
      · intro h; cases h
      · intro _ _ h; cases h
    | ok e' =>
      rw [he, steps_wr, ← view_setStorageValue, ← effStep_sstore_state he] at hs
      rw [he, wsteps_wr, ← effStep_sstore_warm hp he] at hw
      simp only [Tree.codes, he] at hq
      obtain ⟨hm, ho, hce, hf, hv⟩ := ih _ e' g w' hmt (hl e' he) hs hw (hr e' he) hq
      refine ⟨fun hst => ⟨hwk.symm, hcur', hor hst, fun e'' h G' hG => ?_⟩,
        fun e'' h => (by rw [he] at h; cases h; exact ho), fun e'' h => (by rw [he] at h; cases h; exact hce), ?_, ?_⟩
      · rw [he] at h; cases h; rw [hG] at hm; exact hm
      all_goals simp only [Tree.runWith, he]
      · exact hf
      · exact hv
  | log topics data k ih =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered] at hmt
    simp only [Tree.acc] at hs hw
    cases hst : env.ctx.isStatic with
    | true =>
      refine ⟨fun h => (by rw [hst] at h; cases h), fun h => (by rw [hst] at h; cases h),
        fun h => (by rw [hst] at h; cases h), ?_, ?_⟩ <;> simp only [Tree.runWith, hst, ite_true]
      · intro h; cases h
      · intro _ _ h; cases h
    | false =>
      simp only [hst, Bool.false_eq_true, ite_false] at hs hw
      rw [← warmOf_addLog e ⟨env.ctx.recipient, topics.map (·.eval env), data.bytes env⟩] at hw
      simp only [Tree.codes, hst, Bool.false_eq_true, ite_false] at hq
      obtain ⟨hm, ho, hce, hf, hv⟩ := ih _ _ g w' hmt (hl hst) hs hw (hr hst) hq
      refine ⟨fun _ => hm, fun _ => ho, fun _ => hce, ?_, ?_⟩ <;> simp only [Tree.runWith, hst, Bool.false_eq_true, ite_false]
      · exact hf
      · exact hv
  | logR topics hm x l k ih =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered] at hmt
    simp only [Tree.acc] at hs hw
    cases hst : env.ctx.isStatic with
    | true =>
      refine ⟨fun h => (by rw [hst] at h; cases h), fun h => (by rw [hst] at h; cases h),
        fun h => (by rw [hst] at h; cases h), ?_, ?_⟩ <;> simp only [Tree.runWith, hst, ite_true]
      · intro h; cases h
      · intro _ _ h; cases h
    | false =>
      simp only [hst, Bool.false_eq_true, ite_false] at hs hw
      rw [← warmOf_addLog e ⟨env.ctx.recipient, topics.map (·.eval env), Mem.range env hm x l⟩] at hw
      simp only [Tree.codes, hst, Bool.false_eq_true, ite_false] at hq
      obtain ⟨hm', ho, hce, hf, hv⟩ := ih _ _ g w' hmt (hl hst) hs hw (hr hst) hq
      refine ⟨fun _ => hm', fun _ => ho, fun _ => hce, ?_, ?_⟩ <;> simp only [Tree.runWith, hst, Bool.false_eq_true, ite_false]
      · exact hf
      · exact hv
  | branch c nz z ihnz ihz =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered, Bool.and_eq_true] at hmt
    simp only [Tree.acc] at hs hw
    simp only [Tree.Linked] at hl
    simp only [Tree.GasRest] at hr
    simp only [Tree.codes] at hq
    simp only [Tree.GasMatch, Tree.Observed, Tree.ChildEnds, Tree.runWith]
    by_cases hz0 : c.eval env = 0
    · rw [if_pos hz0] at hs hw hl hr hq ⊢; rw [if_pos hz0, if_pos hz0, if_pos hz0]
      exact ihz G e g w' hmt.2 hl hs hw hr hq
    · rw [if_neg hz0] at hs hw hl hr hq ⊢; rw [if_neg hz0, if_neg hz0, if_neg hz0]
      exact ihnz G e g w' hmt.1 hl hs hw hr hq
  | guard c d k ih =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered] at hmt
    obtain ⟨hd, hl⟩ := hl
    simp only [Tree.acc, if_pos hd] at hs hw
    simp only [Tree.codes, if_pos hd] at hq
    obtain ⟨hm, ho, hce, hf, hv⟩ := ih _ e g w' hmt hl hs hw hr hq
    refine ⟨hm, ⟨hd, ho⟩, hce, ?_, ?_⟩ <;> simp only [Tree.runWith, if_pos hd]
    · exact hf
    · exact hv
  | eff op args out k ih =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered, Bool.and_eq_true] at hmt
    obtain ⟨hsh, hmt⟩ := hmt
    have hsh' : effMetered op (args.map (Expr.eval env)).length out.length = true := by
      rw [List.length_map]; exact hsh
    obtain ⟨hop, hl⟩ := hl
    simp only [Tree.acc] at hs hw
    rw [steps_effTouch] at hs
    obtain ⟨hcold, hsw, hw⟩ := wsteps_effTouch hsh' hw
    have hc1 : ∀ i, out = [i] → (op = .balance ∨ op = .extcodehash ∨ op = .extcodesize) →
        env.gas.cold i = decide (((args.map (Expr.eval env)).headD 0).toAddress ∉ e.substate.accessedAddresses) := by
      intro i hi ho
      have := hcold i hi ho
      rw [warmOf_acct] at this
      rw [decide_not, this, Bool.not_not]
    have hc2 : op = .sload → G.warm ((args.map (Expr.eval env)).headD 0) =
        (gaugeOf env.ctx e).warm ((args.map (Expr.eval env)).headD 0) := fun h => (hsw h).symm
    cases he : effRun env.ctx op (args.map (·.eval env)) e with
    | error v =>
      refine ⟨⟨hc1, hc2, fun e' outs h => by rw [he] at h; cases h⟩, fun e' outs h => (by rw [he] at h; cases h),
        fun e' outs h => (by rw [he] at h; cases h), ?_, ?_⟩ <;> simp only [Tree.runWith, he]
      · intro h; cases h
      · intro _ _ h; cases h
    | ok p =>
      obtain ⟨e', outs⟩ := p
      rw [he] at hs hw
      dsimp only at hs hw
      simp only [Tree.codes, he] at hq
      obtain ⟨hlink, hk⟩ := hl e' outs he
      have hwst := effRun_state he hop
      rw [← effRun_warm hacc hsh' he] at hw
      have hout : outs = out.map env.obs ∧
          Acc.steps (view e'.world.state) (k.acc subAcc sub wd env orig
            ((effMeter env.ctx.block.rules env op (args.map (·.eval env)) out G).getD G) e') = some g ∧
          Acc.wsteps (warmOf e'.substate) (k.acc subAcc sub wd env orig
            ((effMeter env.ctx.block.rules env op (args.map (·.eval env)) out G).getD G) e') = some w' := by
        rw [hwst]
        cases hkey : obsKey env.ctx op (args.map (·.eval env)) with
        | none =>
          simp only [hkey] at hlink hs hw
          exact ⟨hlink, by simpa using hs, by simpa using hw⟩
        | some key =>
          rcases out with _ | ⟨i, _ | ⟨i', rest⟩⟩
          · simp only [hkey] at hlink hs hw; exact ⟨hlink, by simpa using hs, by simpa using hw⟩
          · simp only [hkey, List.cons_append, List.nil_append] at hlink hs hw hq
            obtain ⟨hrd, hs'⟩ := steps_rd hs
            rw [wsteps_rd] at hw
            have hobs : ∀ a : Address, key = .acct a →
                ¬ Clash [(e.world.state.get a).code.data.toList, (wd.ocode i).data.toList, []] := by
              intro a ha cl
              subst ha
              exact nb (cl.mono fun x hx => by
                simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
                rcases hx with rfl | rfl | rfl
                · exact hq _ (List.mem_cons_self ..)
                · exact hq _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                · exact h0)
            exact ⟨by rw [effRun_obs hobs hkey hrd hlink he]; rfl, hs', hw⟩
          · simp only [hkey] at hlink hs hw; exact ⟨hlink, by simpa using hs, by simpa using hw⟩
      obtain ⟨hm, ho, hce, hf, hv⟩ := ih _ e' g w' hmt hk hout.2.1 hout.2.2 (hr e' outs he)
        (fun x hx => hq x (List.mem_append_right _ hx))
      refine ⟨⟨hc1, hc2, fun e'' outs' h G' hG => ?_⟩, fun e'' outs' h => (by rw [he] at h; cases h; exact ⟨hout.1, ho⟩),
        fun e'' outs' h => (by rw [he] at h; cases h; exact hce), ?_, ?_⟩
      · rw [he] at h; cases h; rw [hG] at hm; exact hm
      all_goals simp only [Tree.runWith, he, if_pos hout.1]
      · exact hf
      · exact hv
  | extcopy args msize j k ih =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered, Bool.and_eq_true, beq_iff_eq] at hmt
    obtain ⟨hlen, hmt⟩ := hmt
    simp only [Tree.acc, List.cons_append] at hs hw
    rw [steps_touch, steps_selfRd] at hs
    obtain ⟨hwk, hw⟩ := wsteps_touch hw
    rw [wsteps_selfRd] at hw
    simp only [Tree.Linked] at hl
    have hcj : env.gas.cold j = decide (((args.map (Expr.eval env)).getD 0 0).toAddress ∉ e.substate.accessedAddresses) := by
      rw [warmOf_acct] at hwk
      rw [decide_not, hwk, Bool.not_not]
    cases he : PlainOp.stepCore 0 env.ctx (bareCall e (args.map (·.eval env)) (msize.eval env) 0 []) .extcodecopy with
    | error p =>
      obtain ⟨_, s⟩ := p
      refine ⟨⟨hcj, fun s h => by rw [he] at h; cases h⟩, fun s h => (by rw [he] at h; cases h),
        fun s h => (by rw [he] at h; cases h), ?_, ?_⟩ <;> simp only [Tree.runWith, he]
      · intro h; cases h
      · intro _ _ h; cases h
    | ok s =>
      rw [he] at hs hw
      dsimp only at hs hw
      simp only [Tree.codes, he] at hq
      obtain ⟨hcp, hk⟩ := hl s he
      have hw0 := stepCore_state he (by intro h; cases h)
      have hws : (strip s).world.state = e.world.state := hw0
      rw [← hws] at hs
      rw [← extcopy_warm hacc (by rw [List.length_map]; exact hlen) he] at hw
      obtain ⟨hm, ho, hce, hf, hv⟩ := ih _ _ g w' hmt hk hs hw (hr s he) hq
      refine ⟨⟨hcj, fun s' h G' hG => ?_⟩, fun s' h => (by rw [he] at h; cases h; exact ⟨hcp, ho⟩),
        fun s' h => (by rw [he] at h; cases h; exact hce), ?_, ?_⟩
      · rw [he] at h; cases h; rw [hG] at hm; exact hm
      all_goals simp only [Tree.runWith, he, if_pos hcp]
      · exact hf
      · exact hv
  | call op args msize input i n k ih =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered, Bool.and_eq_true, beq_iff_eq] at hmt
    obtain ⟨hlen, hmt⟩ := hmt
    obtain ⟨⟨m, hm⟩, hcc, hl⟩ := hl
    simp only [Tree.acc, hm, List.append_assoc] at hs hw
    simp only [Tree.GasMatch, Tree.Observed, Tree.ChildEnds, Tree.runWith]
    simp only [Tree.codes] at hq
    exact acc_gas_call nb h0 hp hch (fun G e g w' => ih G e g w' hmt) hl hs hw hcc hr
      (step_callPost hsg hm _) rfl (step_callSub hp (n := args.length) hlen _ (by simp [bareCall, Frame.State.withMachine]))
      (fun _ _ h => (MessageOp.step_spawn_context h).1) hq
  | callR op args msize hm' i k ih =>
    intro G e g w' hmt hl hs hw hr hq
    simp only [Tree.metered, Bool.and_eq_true, beq_iff_eq] at hmt
    obtain ⟨hlen, hmt⟩ := hmt
    obtain ⟨⟨m, hm⟩, hcc, hl⟩ := hl
    simp only [Tree.acc, hm, List.append_assoc] at hs hw
    simp only [Tree.GasMatch, Tree.Observed, Tree.ChildEnds, Tree.runWith]
    simp only [Tree.codes] at hq
    exact acc_gas_call nb h0 hp hch (fun G e g w' => ih G e g w' hmt) hl hs hw hcc hr
      (step_callPost hsg hm _) rfl (step_callSub hp (n := args.length) hlen _ (by simp [bareCall, Frame.State.withMachine]))
      (fun _ _ h => (MessageOp.step_spawn_context h).1) hq
  | ret d len =>
    intro G e g w' _ hl hs hw _ _
    simp only [Tree.acc] at hs hw
    have h1 := steps_nil hs
    have h2 := wsteps_nil hw
    refine ⟨trivial, trivial, trivial, ?_, ?_⟩ <;> simp only [Tree.runWith]
    · intro h; cases h
    · intro _ _ h; cases h; exact ⟨h1.symm, h2.symm⟩
  | revert d len =>
    intro G e g w' _ hl hs hw _ _
    refine ⟨trivial, trivial, trivial, ?_, ?_⟩ <;> simp only [Tree.runWith]
    · intro h; cases h
    · intro _ _ h; cases h
  | stop =>
    intro G e g w' _ hl hs hw _ _
    simp only [Tree.acc] at hs hw
    have h1 := steps_nil hs
    have h2 := wsteps_nil hw
    refine ⟨trivial, trivial, trivial, ?_, ?_⟩ <;> simp only [Tree.runWith]
    · intro h; cases h
    · intro _ _ h; cases h; exact ⟨h1.symm, h2.symm⟩
  | selfdestruct _ _ => intro _ _ _ _ _ hl; exact hl.elim
  | invalid =>
    intro G e g w' _ hl hs hw _ _
    refine ⟨trivial, trivial, trivial, ?_, ?_⟩ <;> simp only [Tree.runWith]
    · intro h; cases h
    · intro _ _ h; cases h
  | retR hm x l =>
    intro G e g w' _ hl hs hw _ _
    simp only [Tree.acc] at hs hw
    have h1 := steps_nil hs
    have h2 := wsteps_nil hw
    refine ⟨trivial, trivial, trivial, ?_, ?_⟩ <;> simp only [Tree.runWith]
    · intro h; cases h
    · intro _ _ h; cases h; exact ⟨h1.symm, h2.symm⟩
  | revertR _ _ _ =>
    intro G e g w' _ hl hs hw _ _
    refine ⟨trivial, trivial, trivial, ?_, ?_⟩ <;> simp only [Tree.runWith]
    · intro h; cases h
    · intro _ _ h; cases h

#assert_std_axioms Tree.acc_gas

/-! ## A call tree's accesses -/

/-- A key tree's root statement. -/
noncomputable def KeyTree.stmt : KeyTree → Frame.Running → Option (Tree × Env)
  | .node k _ => k.stmt

/-- The index of the call that opens a key tree's root frame. -/
def KeyTree.call : KeyTree → Nat
  | .node k _ => k.call

theorem KeyTree.idx_toCall (T : KeyTree) : T.toCall.idx = T.call := by
  obtain ⟨k, kids⟩ := T; rfl

mutual
/-- **A transaction's accesses at frame granularity**: the root's statement's tree read along its
linked run, the accesses of the child of call `i` those of the child statement published for call
`i`. -/
noncomputable def KeyTree.acc : KeyTree → Frame.Running → Option (List Acc)
  | .node k kids, cr => (k.stmt cr).map fun (t, env) =>
      t.acc (fun i child => match enter child with
          | .done _ => []
          | .run cr' => (KeyTree.accAt kids i cr').getD [])
        (CallTree.sub (KeyTree.toCalls kids)) k.words env k.gw.orig k.gw.gauge0 (strip cr.state)
noncomputable def KeyTree.accAt : List KeyTree → Nat → Frame.Running → Option (List Acc)
  | [], _, _ => none
  | k :: ks, i, cr => if k.call = i then k.acc cr else KeyTree.accAt ks i cr
end

mutual
/-- **The codes a call tree's frames compare with words**: each frame's `Tree.codes` along its
linked run, a child's from the statement published for its call. -/
noncomputable def KeyTree.codes : KeyTree → Frame.Running → List Raw
  | .node k kids, cr => ((k.stmt cr).map fun (t, env) =>
      t.codes (fun i child => match enter child with
          | .done _ => []
          | .run cr' => KeyTree.codesAt kids i cr')
        (CallTree.sub (KeyTree.toCalls kids)) k.words env (strip cr.state)).getD []
noncomputable def KeyTree.codesAt : List KeyTree → Nat → Frame.Running → List Raw
  | [], _, _ => []
  | k :: ks, i, cr => if k.call = i then k.codes cr else KeyTree.codesAt ks i cr
end

/-- A key tree's root frame's published gas words. -/
def KeyTree.gw : KeyTree → FrameGas
  | .node k _ => k.gw

/-- The published ending of the first statement of the list published for call `i`, where it applies. -/
noncomputable def KeyTree.endAt : List KeyTree → Nat → Frame.Running → Option FrameEnd
  | [], _, _ => none
  | k :: ks, i, cr =>
    if k.call = i then (if (k.stmt cr).isSome then some k.gw.fend else none) else KeyTree.endAt ks i cr

/-- **The ending a frame's call records publish for a child**: for a child that settles at entry (a
precompile, an account without code, a call that fails at entry), Jaune's entry result's gas left
and refund; for one that runs code, the published ending (`FrameEnd.words`) of the child statement
published for its call `i`. -/
noncomputable def KeyTree.cend (kids : List KeyTree) (i : Nat) (child : Frame) : Nat × Int :=
  match enter child with
  | .done (.ok r) => (r.gasLeft, refundOf r)
  | .done (.error _) => (0, 0)
  | .run cr => ((KeyTree.endAt kids i cr).map FrameEnd.words).getD (0, 0)

mutual
/-- Every frame of the tree the run reaches is linked (`Tree.Linked`), the child of call `i` by the
child statement published for call `i`, its published gas words are its meter's (`FrameGas.Meters`),
and the gas words its accesses' replay does not settle are its run's (`Tree.GasRest`, with the
children's published endings `KeyTree.cend`). -/
def KeyTree.Linked : KeyTree → Frame.Running → Prop
  | .node k kids, cr => ∀ t env, k.stmt cr = some (t, env) →
      t.Linked (fun i child => match enter child with
          | .done _ => True
          | .run cr' => KeyTree.LinkedAt kids i cr')
        (CallTree.sub (KeyTree.toCalls kids)) k.words env (strip cr.state) ∧
      k.gw.Meters t env ∧
      t.GasRest (CallTree.sub (KeyTree.toCalls kids)) env k.gw.orig (KeyTree.cend kids) k.gw.gauge0
        (strip cr.state)
/-- The first statement of the list published for call `i` applies and is linked. -/
def KeyTree.LinkedAt : List KeyTree → Nat → Frame.Running → Prop
  | [], _, _ => False
  | k :: ks, i, cr => if k.call = i then k.stmt cr ≠ none ∧ k.Linked cr else KeyTree.LinkedAt ks i cr
end

/-! ### Replay of a frame's local checks

Walk the executed branch once, carrying the gauge beside Jaune's state.
The block tables still supply warmth and current storage. At a call the
receiver consults the selected child, including its published gas ending.
-/

def FrameGas.checkMeter (fg : FrameGas) (t : Tree) (env : Env) : Bool :=
  t.metered &&
    match fg.fend, t.meter env.ctx.block.rules fg.orig env fg.gauge0 with
    | .finished gl rf, some g => t.kind env == some true && g.gas == gl && g.refund == rf
    | .reverted gl, some g => t.kind env == some false && g.gas == gl
    | .halted, none => true
    | _, _ => false

theorem FrameGas.checkMeter_sound {fg : FrameGas} {t : Tree} {env : Env}
    (ok : fg.checkMeter t env = true) : fg.Meters t env := by
  simp only [checkMeter, Bool.and_eq_true] at ok
  refine ⟨ok.1, ?_⟩
  have h := ok.2
  cases he : fg.fend <;> cases hm : t.meter env.ctx.block.rules fg.orig env fg.gauge0 <;>
    simp [he, hm, and_assoc] at h ⊢ <;> exact h

/-- Check the block-table word against the instruction's observation,
recomputing the digest of the supplied bytecode on both code reads. -/
def obsB : PlainOp → Val → ByteArray → U256 → Bool
  | .balance, .acct w, _, o | .selfbalance, .acct w, _, o => decide (o = w.balance.toU256)
  | .extcodesize, .acct w, c, o => decide (kec c.data.toList = w.code ∧ o = c.size.toU256)
  | .extcodehash, .acct w, c, o =>
    decide (kec c.data.toList = w.code ∧ o = if w = emptyW then 0 else ByteArray.keccak 0 c.size c)
  | .sload, .word v, _, o => decide (o = v.toU256)
  | _, _, _, _ => false

theorem obsB_sound {op : PlainOp} {v : Val} {c : ByteArray} {o : U256}
    (ok : obsB op v c o = true) : ObsLink op v c o := by
  unfold obsB at ok
  split at ok <;> first | simpa only [ObsLink, decide_eq_true_eq] using ok | cases ok

private def checkOut (env : Env) (wd : Words) (op : PlainOp) (vs : List U256)
    (out : List Nat) (outs : List U256) : Bool :=
  match obsKey env.ctx op vs, out with
  | some _, [i] => obsB op (wd.obs i) (wd.ocode i) (env.obs i)
  | _, _ => decide (outs = out.map env.obs)

private theorem checkOut_sound {env : Env} {wd : Words} {op : PlainOp} {vs : List U256}
    {out : List Nat} {outs : List U256} (ok : checkOut env wd op vs out outs = true) :
    match (generalizing := false) obsKey env.ctx op vs, out with
    | some _, [i] => ObsLink op (wd.obs i) (wd.ocode i) (env.obs i)
    | _, _ => outs = out.map env.obs := by
  unfold checkOut at ok
  cases key : obsKey env.ctx op vs with
  | none => simp only [key, decide_eq_true_eq] at ok ⊢; exact ok
  | some k =>
    rcases out with _ | ⟨i, _ | ⟨j, js⟩⟩ <;> simp only [key, decide_eq_true_eq] at ok ⊢
    · exact ok
    · exact obsB_sound ok
    · exact ok

private def onOk {α ε : Type} (r : Except ε α) (k : α → Bool) : Bool :=
  match r with
  | .ok x => k x
  | .error _ => true

private theorem onOk_of {α ε : Type} {r : Except ε α} {k : α → Bool}
    (ok : onOk r k = true) {x : α} (eq : r = .ok x) : k x = true := by
  rw [eq] at ok
  exact ok

private def xferB (m : Message) (a b : AcctW) : Bool :=
  decide (m.transfersValue ∧ m.context.value ≠ 0 →
    { a with balance := (a.balance.toU256 - m.context.value).toNat } ≠ emptyW ∧
    { b with balance := (b.balance.toU256 + m.context.value).toNat } ≠ emptyW)

private theorem xferB_sound {m : Message} {a b : AcctW} (h : xferB m a b = true) : XferOk m a b := by
  simpa only [xferB, XferOk, decide_eq_true_eq] using h

section
variable (sub : Nat → Frame → Option (Except Fault Frame.Result)) (env : Env)
  (cend : Nat → Frame → Nat × Int)

/-- Child settlement supplies both the continuation state and the two
words used to price the call. An entry failure has no child refund. -/
def checkCall (childOK : Nat → Frame → Bool) (wd : Words) (i : Nat)
    (after : Frame.State → Bool) : MessageOp.Outcome → Bool
  | .done (.error _) => true
  | .done (.ok s) => env.gas.fail i && decide (env.gas.cref i = 0) && after s
  | .spawn child p =>
    childOK i child && xferB child.message (wd.caller i) (wd.callee i) &&
    decide (env.gas.fail i = false ∧ env.gas.cgas i = (cend i child).1 ∧ env.gas.cref i = (cend i child).2) &&
    match sub i child with
    | some (.ok r) => onOk (resumeCaller env.ctx.block.rules child p (.ok r)) after
    | _ => false

variable {sub env cend}

theorem checkCall_sound {childOK : Nat → Frame → Bool} {subOk : Nat → Frame → Prop}
    (children : ∀ i f, childOK i f = true → subOk i f)
    {wd : Words} {i : Nat} {after : Frame.State → Bool} {A B : Frame.State → Prop}
    (next : ∀ s, after s = true → A s ∧ B (strip s)) {out : MessageOp.Outcome}
    (ok : checkCall sub env cend childOK wd i after out = true) :
    (match (generalizing := false) out with
    | .done (.error _) => True
    | .done (.ok s) => A s
    | .spawn child p => subOk i child ∧ XferOk child.message (wd.caller i) (wd.callee i) ∧
        ∀ x, sub i child = some x → (∃ r, x = .ok r) ∧
          ∀ s, resumeCaller env.ctx.block.rules child p x = .ok s → A s) ∧
    CallMatch sub env cend i B out := by
  rcases out with (err | s) | ⟨child, p⟩
  · exact ⟨trivial, trivial⟩
  · simp only [checkCall, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨ha, hb⟩ := next s ok.2
    exact ⟨ha, ok.1.1, ok.1.2, hb⟩
  · simp only [checkCall, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hc, hx⟩, hf, hg, hr⟩, h⟩ := ok
    cases hs : sub i child with
    | none => rw [hs] at h; cases h
    | some x =>
      rw [hs] at h
      cases x with
      | error _ => cases h
      | ok r =>
        refine ⟨⟨children i child hc, xferB_sound hx, ?_⟩, hf, hg, hr, ?_⟩
        · intro x he
          simp only [hs, Option.some.injEq] at he
          subst x
          exact ⟨⟨_, rfl⟩, fun s e => (next s (onOk_of h e)).1⟩
        · intro x he
          simp only [hs, Option.some.injEq] at he
          subst x
          exact fun s e => (next s (onOk_of h e)).2
end

/-- Check the executed branch's links and residual gas words together.
The state transition of each successful operation is shared by both checks. -/
def Tree.checkLinks (childOK : Nat → Frame → Bool)
    (sub : Nat → Frame → Option (Except Fault Frame.Result)) (wd : Words) (env : Env)
    (orig : U256 → U256) (cend : Nat → Frame → Nat × Int) : Tree → Gauge → Frame.State → Bool
  | .charge n k, G, e =>
    if n ≤ e.machine.gasLeft then
      k.checkLinks childOK sub wd env orig cend { G with gas := G.gas - n } (setGas e (e.machine.gasLeft - n))
    else true
  | .grow n sz rs k, G, e =>
    let c := n + expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, r.2))
    if c ≤ e.machine.gasLeft then
      k.checkLinks childOK sub wd env orig cend { G with gas := G.gas - c } (setGas e (e.machine.gasLeft - c))
    else true
  | .growR n w b len sz rs k, G, e =>
    let c := n + w * ceilDiv (len.eval env).toNat 32 + b * (len.eval env).toNat +
      expCosts (sz.eval env) (rs.map fun r => ((r.1.eval env).toNat, (r.2.eval env).toNat))
    if c ≤ e.machine.gasLeft then
      k.checkLinks childOK sub wd env orig cend { G with gas := G.gas - c } (setGas e (e.machine.gasLeft - c))
    else true
  | .sload key k, G, e =>
    onOk (effStep env.ctx .sload [key.eval env] e) fun e' =>
      k.checkLinks childOK sub wd env orig cend ((G.sload (key.eval env)).getD G) e'
  | .sstore key val k, G, e =>
    decide (env.ctx.isStatic = false → orig (key.eval env) = origOf env.ctx e (key.eval env)) &&
    onOk (effStep env.ctx .sstore [key.eval env, val.eval env] e) fun e' =>
      k.checkLinks childOK sub wd env orig cend
        ((G.sstore env.ctx.block.rules orig (key.eval env) (val.eval env)).getD G) e'
  | .log ts d k, G, e =>
    if env.ctx.isStatic = false then
      k.checkLinks childOK sub wd env orig cend G (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), d.bytes env⟩)
    else true
  | .logR ts h x l k, G, e =>
    if env.ctx.isStatic = false then
      k.checkLinks childOK sub wd env orig cend G (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), Mem.range env h x l⟩)
    else true
  | .branch c nz z, G, e =>
    if c.eval env = 0 then z.checkLinks childOK sub wd env orig cend G e
    else nz.checkLinks childOK sub wd env orig cend G e
  | .guard c d k, G, e =>
    (decide (c.eval env ≠ 0) == d) && k.checkLinks childOK sub wd env orig cend G e
  | .eff op args out k, G, e =>
    let vs := args.map (·.eval env)
    decide (op ≠ .sstore) && onOk (effRun env.ctx op vs e) fun pair =>
      checkOut env wd op vs out pair.2 &&
        k.checkLinks childOK sub wd env orig cend
          ((effMeter env.ctx.block.rules env op vs out G).getD G) pair.1
  | .extcopy args sz j k, G, e =>
    let vs := args.map (·.eval env)
    onOk (PlainOp.stepCore 0 env.ctx (bareCall e vs (sz.eval env) 0 []) .extcodecopy) fun s =>
      decide (s.machine.memory.data.sliceD (vs.getD 1 0).toNat (vs.getD 3 0).toNat 0 = env.rd j ∧
        (env.rd j).length = (vs.getD 3 0).toNat) &&
      k.checkLinks childOK sub wd env orig cend
        ((extMeter env.ctx.block.rules env vs (sz.eval env) j G).getD G) (strip s)
  | .call op args sz input i n k, G, e =>
    let vs := args.map (·.eval env)
    let G' := (callMeter env.ctx.block.rules env op vs (sz.eval env) i G).getD G
    (callArity op).isSome && callCodeB env wd i &&
    checkCall sub env cend childOK wd i (fun s =>
      decide (s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W ∧
        min (callArg op vs 3) (env.rd i).length = n) &&
      k.checkLinks childOK sub wd env orig cend G' (strip s))
      (MessageOp.step env.ctx (bareCall e vs (sz.eval env) (callArg op vs 0) (input.bytes env)) op)
  | .callR op args sz h i k, G, e =>
    let vs := args.map (·.eval env)
    let G' := (callMeter env.ctx.block.rules env op vs (sz.eval env) i G).getD G
    (callArity op).isSome && callCodeB env wd i &&
    checkCall sub env cend childOK wd i (fun s =>
      decide (s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧ (env.rd i).length < W) &&
      k.checkLinks childOK sub wd env orig cend G' (strip s))
      (MessageOp.step env.ctx (bareCall e vs (sz.eval env) (callArg op vs 0)
        ((List.range (callArg op vs 1)).map fun q => h.byte env (callArg op vs 0 + q))) op)
  | .selfdestruct _ _, _, _ => false
  | .ret _ _, _, _ | .revert _ _, _, _ | .stop, _, _ | .invalid, _, _
  | .retR _ _ _, _, _ | .revertR _ _ _, _, _ => true

set_option maxHeartbeats 2400000 in
theorem Tree.checkLinks_sound {childOK : Nat → Frame → Bool} {subOk : Nat → Frame → Prop}
    (children : ∀ i f, childOK i f = true → subOk i f)
    {sub : Nat → Frame → Option (Except Fault Frame.Result)} {wd : Words} {env : Env}
    {orig : U256 → U256} {cend : Nat → Frame → Nat × Int}
    {t : Tree} {G : Gauge} {e : Frame.State} (ok : t.checkLinks childOK sub wd env orig cend G e = true) :
    t.Linked subOk sub wd env e ∧ t.GasRest sub env orig cend G e := by
  induction t generalizing G e with
  | charge _ _ ih | grow _ _ _ _ ih | growR _ _ _ _ _ _ _ ih
  | log _ _ _ ih | logR _ _ _ _ _ ih =>
    simp only [Tree.checkLinks] at ok
    simp only [Tree.Linked, Tree.GasRest]
    split at ok
    · exact ⟨fun _ => (ih ok).1, fun _ => (ih ok).2⟩
    · rename_i hn
      exact ⟨fun h => (hn h).elim, fun h => (hn h).elim⟩
  | sload _ _ ih =>
    simp only [Tree.checkLinks] at ok
    exact ⟨fun _ h => (ih (onOk_of ok h)).1, fun _ h => (ih (onOk_of ok h)).2⟩
  | sstore _ _ _ ih =>
    simp only [Tree.checkLinks, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨fun _ h => (ih (onOk_of ok.2 h)).1, ok.1, fun _ h => (ih (onOk_of ok.2 h)).2⟩
  | branch c nz z ihn ihz =>
    simp only [Tree.checkLinks] at ok
    simp only [Tree.Linked, Tree.GasRest]
    by_cases h : c.eval env = 0
    · simp only [ite_eq_left h] at ok ⊢; exact ihz ok
    · simp only [ite_eq_right h] at ok ⊢; exact ihn ok
  | guard _ _ _ ih =>
    simp only [Tree.checkLinks, Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨⟨ok.1, (ih ok.2).1⟩, (ih ok.2).2⟩
  | eff op args out k ih =>
    simp only [Tree.checkLinks, Bool.and_eq_true, decide_eq_true_eq] at ok
    simp only [Tree.Linked, Tree.GasRest]
    refine ⟨⟨ok.1, ?_⟩, ?_⟩
    · intro s outs hs
      have hp := Bool.and_eq_true_iff.mp (onOk_of ok.2 hs)
      exact ⟨checkOut_sound hp.1, (ih hp.2).1⟩
    · intro s outs hs
      exact (ih (Bool.and_eq_true_iff.mp (onOk_of ok.2 hs)).2).2
  | extcopy _ _ _ _ ih =>
    simp only [Tree.checkLinks] at ok
    simp only [Tree.Linked, Tree.GasRest]
    constructor
    · intro s hs
      have hp := Bool.and_eq_true_iff.mp (onOk_of ok hs)
      exact ⟨of_decide_eq_true hp.1, (ih hp.2).1⟩
    · intro s hs
      exact (ih (Bool.and_eq_true_iff.mp (onOk_of ok hs)).2).2
  | call op args sz _ i n k ih =>
    simp only [Tree.checkLinks, Bool.and_eq_true] at ok
    let vs := args.map (·.eval env)
    let G' := (callMeter env.ctx.block.rules env op vs (sz.eval env) i G).getD G
    have hcall := checkCall_sound
      (A := fun s => (s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧
          (env.rd i).length < W ∧
            min (callArg op vs 3) (env.rd i).length = n) ∧ k.Linked subOk sub wd env (strip s))
      (B := fun s => k.GasRest sub env orig cend G' s)
      children (by
        intro s hs
        obtain ⟨h, hk⟩ := Bool.and_eq_true_iff.mp hs
        exact ⟨⟨of_decide_eq_true h, (ih hk).1⟩, (ih hk).2⟩) ok.2
    exact ⟨⟨Option.isSome_iff_exists.mp ok.1.1, callCodeB_sound ok.1.2, hcall.1⟩, hcall.2⟩
  | callR op args sz _ i k ih =>
    simp only [Tree.checkLinks, Bool.and_eq_true] at ok
    let vs := args.map (·.eval env)
    let G' := (callMeter env.ctx.block.rules env op vs (sz.eval env) i G).getD G
    have hcall := checkCall_sound
      (A := fun s => (s.machine.stack = [env.obs i] ∧ s.machine.returnData = env.rd i ∧
          (env.rd i).length < W) ∧ k.Linked subOk sub wd env (strip s))
      (B := fun s => k.GasRest sub env orig cend G' s)
      children (by
        intro s hs
        obtain ⟨h, hk⟩ := Bool.and_eq_true_iff.mp hs
        exact ⟨⟨of_decide_eq_true h, (ih hk).1⟩, (ih hk).2⟩) ok.2
    exact ⟨⟨Option.isSome_iff_exists.mp ok.1.1, callCodeB_sound ok.1.2, hcall.1⟩, hcall.2⟩
  | selfdestruct _ _ => cases ok
  | ret _ _ | revert _ _ | stop | invalid | retR _ _ _ | revertR _ _ _ => exact ⟨trivial, trivial⟩

/-- The local check depends only on the frame selector, the call tree
and the first matching child's ending and check. The path reader constructs
all four functions from code and published data. -/
def checkFrame (k : KeyFrame) (stmt : Frame.Running → Option (Tree × Env))
    (calls : List CallTree) (lastAt : Nat → Frame.Running → Option FrameEnd)
    (checkAt : Nat → Frame.Running → Bool) (cr : Frame.Running) : Bool :=
  match stmt cr with
  | none => false
  | some (t, env) =>
    k.gw.checkMeter t env &&
      t.checkLinks (fun i child => match enter child with
        | .done _ => true
        | .run cr' => checkAt i cr')
        (CallTree.sub calls) k.words env k.gw.orig (fun i child =>
          match enter child with
          | .done (.ok r) => (r.gasLeft, refundOf r)
          | .done (.error _) => (0, 0)
          | .run c => ((lastAt i c).map FrameEnd.words).getD (0, 0))
        k.gw.gauge0 (strip cr.state)

mutual
/-- Resolve frames with the same statement selector as `KeyTree.acc`.
The selector itself is noncomputable (it includes the frame's memory-table
proposition). Once it returns a tree and environment the local checks are
computations on that frame, its children and the published words. -/
noncomputable def KeyTree.checkLinks : KeyTree → Frame.Running → Bool
  | .node k kids, cr =>
    checkFrame k k.stmt (KeyTree.toCalls kids) (KeyTree.endAt kids)
      (fun i c => KeyTree.checkAt kids i c) cr
noncomputable def KeyTree.checkAt : List KeyTree → Nat → Frame.Running → Bool
  | [], _, _ => false
  | k :: ks, i, cr => if k.call = i then k.checkLinks cr else KeyTree.checkAt ks i cr
end

mutual
theorem KeyTree.checkLinks_sound : ∀ (T : KeyTree) (cr : Frame.Running),
    T.checkLinks cr = true → T.stmt cr ≠ none ∧ T.Linked cr
  | .node k kids, cr, ok => by
    simp only [KeyTree.checkLinks, checkFrame] at ok
    cases he : k.stmt cr with
    | none => rw [he] at ok; cases ok
    | some pair =>
      obtain ⟨t, env⟩ := pair
      simp only [he, Bool.and_eq_true] at ok
      refine ⟨by simp only [KeyTree.stmt, he, ne_eq, reduceCtorEq, not_false_eq_true], ?_⟩
      intro t' env' ht
      rw [he, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      have children : ∀ (i : Nat) (child : Frame),
          (match enter child with | .done _ => true | .run c => KeyTree.checkAt kids i c) = true →
          (match enter child with | .done _ => True | .run c => KeyTree.LinkedAt kids i c) := by
        intro i child
        cases enter child with
        | done _ => exact fun _ => trivial
        | run c => exact KeyTree.checkAt_sound kids i c
      obtain ⟨hl, hg⟩ := Tree.checkLinks_sound children ok.2
      exact ⟨hl, FrameGas.checkMeter_sound ok.1, hg⟩
theorem KeyTree.checkAt_sound : ∀ (ks : List KeyTree) (i : Nat) (cr : Frame.Running),
    KeyTree.checkAt ks i cr = true → KeyTree.LinkedAt ks i cr
  | [], _, _, h => by cases h
  | k :: ks, i, cr, h => by
    simp only [KeyTree.checkAt] at h
    simp only [KeyTree.LinkedAt]
    split at h
    · rename_i hi; rw [ite_eq_left hi]; exact KeyTree.checkLinks_sound k cr h
    · rename_i hi; rw [ite_eq_right hi]; exact KeyTree.checkAt_sound ks i cr h
end

#assert_std_axioms Tree.checkLinks_sound KeyTree.checkLinks_sound KeyTree.checkAt_sound

theorem KeyTree.toCall_res (T : KeyTree) (cr : Frame.Running) :
    T.toCall.res cr = (T.stmt cr).map fun (t, env) =>
      t.runWith (CallTree.sub (match T with | .node _ kids => KeyTree.toCalls kids)) env (strip cr.state) := by
  obtain ⟨k, kids⟩ := T
  simp only [KeyTree.toCall, KeyTree.stmt]
  exact CallTree.res_node _ _ _ cr

theorem KeyTree.acc_isSome (T : KeyTree) (cr : Frame.Running) : (T.acc cr).isSome = (T.stmt cr).isSome := by
  obtain ⟨k, kids⟩ := T
  simp only [KeyTree.acc, KeyTree.stmt, Option.isSome_map]

theorem KeyTree.accAt_of_linked : ∀ (ks : List KeyTree) (i : Nat) (cr : Frame.Running),
    KeyTree.LinkedAt ks i cr → ∃ evs, KeyTree.accAt ks i cr = some evs
  | [], _, _, h => h.elim
  | k :: ks, i, cr, h => by
    simp only [KeyTree.LinkedAt] at h
    simp only [KeyTree.accAt]
    by_cases hi : k.call = i
    · rw [if_pos hi] at h ⊢
      obtain ⟨hs, _⟩ := h
      cases ha : k.acc cr with
      | some a => exact ⟨a, rfl⟩
      | none =>
        have := KeyTree.acc_isSome k cr
        rw [ha] at this
        cases hst : k.stmt cr with
        | none => exact absurd hst hs
        | some _ => rw [hst] at this; cases this
    · rw [if_neg hi] at h ⊢
      exact KeyTree.accAt_of_linked ks i cr h

mutual
/-- **A call tree's accesses replaying on the view and the warm view settle every frame.** Unless two
of the codes its frames compare with words collide (`KeyTree.codes`, among `Q`), under rules with
EIP-2929 access and one gas dimension: for a running
frame a key tree applies to, if the tree's frames are linked (with their gas rows and residual gas
words) and its accesses replay on the view of the frame's world to `g` and on the warm view of the
frame's accessed sets to `w'`, the call tree's result is neither `off` nor a fault, where it finishes
the view of its world is `g` and the warm view of its accessed sets is `w'`, and it ends as the
root's published ending says (`FrameEnd.Res`: finished, reverted or halted, with the published gas
left and refund). Every frame's gas words that a price reads of warmth, storage or cold accounts are
its run's (`Tree.acc_gas`), so its meter is its gas (`SymMeter.Tree.meter_runWith`). -/
theorem KeyTree.acc_view {Q : List Raw} (nb : ¬ Clash Q) (h0 : ([] : Raw) ∈ Q) :
    ∀ (T : KeyTree) (cr : Frame.Running) (evs : List Acc)
    (g : Key → Val) (w' : Key → Bool), Priced cr.context.block.rules → T.Linked cr → T.acc cr = some evs →
    Acc.steps (view cr.state.world.state) evs = some g → Acc.wsteps (warmOf cr.state.substate) evs = some w' →
    (∀ x ∈ T.codes cr, x ∈ Q) →
    ∃ r, T.toCall.res cr = some r ∧ r ≠ .off ∧ r ≠ .fault ∧
      (∀ out s, r = .finished out s → view s.world.state = g ∧ warmOf s.substate = w') ∧ T.gw.fend.Res r
  | .node k kids, cr, evs, g, w', hp, hl, ha, hs, hw, hTq => by
    simp only [KeyTree.acc] at ha
    obtain ⟨⟨t, env⟩, hst, hev⟩ := Option.map_eq_some_iff.mp ha
    subst hev
    have henv := keyFrame_env hst
    have hp' : Priced env.ctx.block.rules := by rw [henv]; exact hp
    have hsg' : env.ctx.block.rules.stateGas = none := hp'.stateGas
    obtain ⟨hlk, hM, hGR⟩ := hl t env hst
    have hch : ChildOkW Q (fun i child => match enter child with
          | .done _ => True
          | .run cr' => KeyTree.LinkedAt kids i cr')
        (CallTree.sub (KeyTree.toCalls kids))
        (fun i child => match enter child with
          | .done _ => []
          | .run cr' => (KeyTree.accAt kids i cr').getD [])
        (fun i child => match enter child with
          | .done _ => []
          | .run cr' => KeyTree.codesAt kids i cr')
        (KeyTree.cend kids) env.ctx.block := by
      intro i child Wc We g' wc' hk hblk hx hcq hok hs' hw'
      dsimp only at hs' hw' hx hcq
      rw [wsteps_xferAcc] at hw'
      cases hen : enter child with
      | done x =>
        rw [hen] at hs' hw'
        dsimp only at hs' hw'
        simp only [List.append_nil] at hs'
        have hwc := wsteps_nil hw'
        refine ⟨x, by simp only [CallTree.sub, hen], fun r hr => ?_, fun r hr hf => ⟨?_, ?_⟩⟩
        · subst hr; simp [KeyTree.cend, hen]
        · subst hr
          obtain ⟨w, ht, hw⟩ := enter_done_world hk hen hf
          exact ⟨w, hw, view_transfer hok ht hs'⟩
        · subst hr
          obtain ⟨u, hu, hwu⟩ := enter_done_warm hk hen hf
          exact ⟨u, hu, hwu.trans hwc.symm⟩
      | run cr' =>
        rw [hen] at hs' hw' hx
        dsimp only at hs' hw' hx
        obtain ⟨evs', hfa⟩ := KeyTree.accAt_of_linked kids i cr' hx
        rw [hfa, Option.getD_some, steps_append] at hs'
        rw [hfa, Option.getD_some, ← enter_run_warm hen] at hw'
        obtain ⟨g1, hs1, hs2⟩ := Option.bind_eq_some_iff.mp hs'
        have hv1 := view_transfer hok (enter_run_world hk hen) hs1
        have hpc : Priced cr'.context.block.rules := by
          rw [(enter_run hen).2.1, hblk]; exact hp'
        rw [← hv1] at hs2
        obtain ⟨r, hr, hoff, hfault, hfin, fe, hfe, hfr⟩ :=
          KeyTree.accAt_view nb h0 kids i cr' evs' g' wc' hpc hx hfa hs2 hw'
            (fun y hy => hcq y (by rw [hen]; exact hy))
        have hsub : ∀ x, Res.settled child r = some x → CallTree.sub (KeyTree.toCalls kids) i child = some x := by
          intro x hx'; simp only [CallTree.sub, hen, hr, Option.bind_some]; exact hx'
        have hgas : ∀ x, Res.settled child r = some x → ∀ res, x = .ok res →
            res.gasLeft = (KeyTree.cend kids i child).1 ∧ refundOf res = (KeyTree.cend kids i child).2 := by
          intro x hx' res hres
          obtain ⟨res', hres', h1, h2⟩ := FrameEnd.settled hk (by rw [hblk]; exact hsg') hfr hx'
          rw [hres] at hres'
          cases hres'
          simp only [KeyTree.cend, hen, hfe, Option.map_some, Option.getD_some]
          exact ⟨h1, h2⟩
        cases r with
        | finished out s =>
          obtain ⟨r0, u, hr0, _, hw0, hu, hwu⟩ := settle_finished_warm hk out s
          obtain ⟨hfv, hfw⟩ := hfin out s rfl
          refine ⟨.ok r0, hsub _ (by simp only [Res.settled, hr0]), hgas _ (by simp only [Res.settled, hr0]),
            fun r' hr' _ => ?_⟩
          cases hr'
          exact ⟨⟨s.world, hw0, hfv⟩, u, hu, hwu.trans hfw⟩
        | reverted out s =>
          refine ⟨_, hsub _ rfl, hgas _ rfl, fun r' hr' hf' => ?_⟩
          simp only [Jaune.settle, Except.ok.injEq] at hr'
          subst hr'; cases hf'
        | halted v =>
          refine ⟨_, hsub _ rfl, hgas _ rfl, fun r' hr' hf' => ?_⟩
          cases hr'; cases hf'
        | fault => exact absurd rfl hfault
        | off => exact absurd rfl hoff
    obtain ⟨hGM, ho, ends, hf, hv⟩ :=
      Tree.acc_gas nb h0 hp' hch t k.gw.gauge0 (strip cr.state) g w' hM.1 hlk hs hw hGR
        (fun y hy => hTq y (by simp only [KeyTree.codes, hst, Option.map_some, Option.getD_some]; exact hy))
    obtain ⟨hg0, hr0, _⟩ := KeyFrame.stmt_gauge hst
    -- every child the run reaches ends as published: the children's own statements, along the run
    have hmo := Tree.meter_runWith _ env hp' k.gw.orig (KeyTree.cend kids) t k.gw.gauge0 (strip cr.state) hM.1
      hg0.symm hr0.symm hGM ends
    have hoff := Tree.runWith_ne_off _ env t _ ho
    exact ⟨_, by rw [KeyTree.toCall_res]; simp only [KeyTree.stmt, hst, Option.map_some], hoff, hf, hv,
      FrameGas.res hsg' hM hmo hoff⟩
theorem KeyTree.accAt_view {Q : List Raw} (nb : ¬ Clash Q) (h0 : ([] : Raw) ∈ Q) :
    ∀ (ks : List KeyTree) (i : Nat) (cr : Frame.Running)
    (evs : List Acc) (g : Key → Val) (w' : Key → Bool), Priced cr.context.block.rules →
    KeyTree.LinkedAt ks i cr → KeyTree.accAt ks i cr = some evs →
    Acc.steps (view cr.state.world.state) evs = some g → Acc.wsteps (warmOf cr.state.substate) evs = some w' →
    (∀ x ∈ KeyTree.codesAt ks i cr, x ∈ Q) →
    ∃ r, CallTree.resAt (KeyTree.toCalls ks) i cr = some r ∧ r ≠ .off ∧ r ≠ .fault ∧
      (∀ out s, r = .finished out s → view s.world.state = g ∧ warmOf s.substate = w') ∧
      ∃ fe, KeyTree.endAt ks i cr = some fe ∧ fe.Res r
  | [], _, _, _, _, _, _, h, _, _, _, _ => h.elim
  | k :: ks, i, cr, evs, g, w', hp, hl, ha, hs, hw, hcq => by
    simp only [KeyTree.LinkedAt] at hl
    simp only [KeyTree.accAt] at ha
    simp only [KeyTree.codesAt] at hcq
    simp only [KeyTree.toCalls, CallTree.resAt, KeyTree.endAt]
    rw [KeyTree.idx_toCall]
    by_cases hi : k.call = i
    · rw [if_pos hi] at hl ha hcq ⊢
      rw [if_pos hi]
      obtain ⟨hst, hk⟩ := hl
      obtain ⟨r, hr, h1, h2, h3, h4⟩ := KeyTree.acc_view nb h0 k cr evs g w' hp hk ha hs hw hcq
      refine ⟨r, hr, h1, h2, h3, k.gw.fend, ?_, h4⟩
      cases hs' : k.stmt cr with
      | none => exact absurd hs' hst
      | some _ => simp only [Option.isSome_some, ite_true]
    · rw [if_neg hi] at hl ha hcq ⊢
      rw [if_neg hi]
      exact KeyTree.accAt_view nb h0 ks i cr evs g w' hp hl ha hs hw hcq
end

/-- **A transaction's root frame is its call tree's result, its world and accessed sets are the
replay of its accesses, and it ends as published.** Unless two of the codes its frames compare
with words collide (`KeyTree.codes`, among `Q`), under rules with EIP-2929 access and one gas dimension: for a call tree of accepted keys whose frames are linked
(with their gas rows and residual gas words), if its accesses (frame granularity, `KeyTree.acc`)
replay on the view of the root frame's world to `g` and on the warm view of its accessed sets to
`w'`, then Jaune's `Frame.run` of the root equals the call tree's result, where it finishes the view
of the world it leaves is `g` and the warm view of its accessed sets `w'`, and it finishes, reverts or
halts as the root's published ending says, with the published gas left and refund (`FrameEnd.Res`).

Who discharges the hypotheses: `hacc`, the verification of each frame's proof against its key;
`hl`, each frame's links (`Tree.Linked`: guards, the observed words' links to their table words and
the code table, the call records, a call tree without creations or `SELFDESTRUCT`), its gas rows
(`FrameGas.Meters`) and the gas words the replay does not settle (`Tree.GasRest`: original words, the
callees' account words, the call records' child endings); `ha`, `hs`, `hw`, the block's read/write
table, which checks the accesses the frames publish as memory over the view and the warmth over the
accessed sets (`Acc.net_iff` reduces the words to the transaction's net reads and surviving writes);
`hp`, the fork. -/
theorem keyTree_acc_run {Q : List Raw} (nb : ¬ Clash Q) (h0 : ([] : Raw) ∈ Q) (T : KeyTree) (hacc : T.Accepted)
    (cr : Frame.Running) {evs : List Acc} {g : Key → Val} {w' : Key → Bool} (hp : Priced cr.context.block.rules)
    (hl : T.Linked cr) (ha : T.acc cr = some evs) (hs : Acc.steps (view cr.state.world.state) evs = some g)
    (hw : Acc.wsteps (warmOf cr.state.substate) evs = some w') (hq : ∀ x ∈ T.codes cr, x ∈ Q) :
    ∃ r, T.toCall.res cr = some r ∧ Res.of (Frame.run cr) = r ∧
      (∀ out s, r = .finished out s → view s.world.state = g ∧ warmOf s.substate = w') ∧ T.gw.fend.Res r := by
  obtain ⟨r, hr, hoff, _, hv, hfe⟩ := KeyTree.acc_view nb h0 T cr evs g w' hp hl ha hs hw hq
  exact ⟨r, hr, (keyTree_sound T hacc cr r hr).eq hoff, hv, hfe⟩

#assert_std_axioms KeyTree.acc_view KeyTree.accAt_view keyTree_acc_run

mutual
/-- **A call tree's accesses read every key before they write it** (`Tree.acc_readsFirst` at
every frame). -/
theorem KeyTree.acc_readsFirst : ∀ (T : KeyTree) (cr : Frame.Running) (evs : List Acc),
    T.acc cr = some evs → Acc.ReadsFirst evs
  | .node k kids, cr, evs, h => by
    simp only [KeyTree.acc] at h
    obtain ⟨⟨t, env⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
    refine Tree.acc_readsFirst (fun i child => ?_) t _ _
    cases enter child with
    | done _ => exact Acc.ReadsFirst.nil
    | run cr' =>
      show Acc.ReadsFirst ((KeyTree.accAt kids i cr').getD [])
      cases hf : KeyTree.accAt kids i cr' with
      | none => exact Acc.ReadsFirst.nil
      | some a => exact KeyTree.accAt_readsFirst kids i cr' a hf
theorem KeyTree.accAt_readsFirst : ∀ (ks : List KeyTree) (i : Nat) (cr : Frame.Running) (evs : List Acc),
    KeyTree.accAt ks i cr = some evs → Acc.ReadsFirst evs
  | [], _, _, _, h => by cases h
  | k :: ks, i, cr, evs, h => by
    simp only [KeyTree.accAt] at h
    split at h
    · exact KeyTree.acc_readsFirst k cr evs h
    · exact KeyTree.accAt_readsFirst ks i cr evs h
end

#assert_std_axioms KeyTree.acc_readsFirst

end Dreggference.Evm.Sym
