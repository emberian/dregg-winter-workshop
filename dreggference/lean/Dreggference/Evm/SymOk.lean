-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymSucceeds

/-!
# What has to hold along a traced path for it to succeed

`Tree.ok Q` walks a linear tree on the accounts and a lower bound of the gas, and asks for what the
run needs: `Tree.ok_run` says that then the tree runs to its end, for observations that extend the
given ones, and `runs_of_trace` that the code it was traced from `Runs`.
-/

namespace Dreggference.Evm.Sym
open Jaune
set_option autoImplicit false

/-- The environment with observation `i` set. -/
def Env.withObs (env : Env) (i : Nat) (v : U256) : Env := { env with obs := fun j => if j = i then v else env.obs j }

/-- The words a tree reads were observed before: every expression of a node reads observations below
the next free index `m`. -/
def Tree.ordered : Nat → Tree → Bool
  | m, .charge _ k => k.ordered m
  | m, .sload key k => key.obsBelow m && k.ordered m
  | m, .sstore key v k => key.obsBelow m && v.obsBelow m && k.ordered m
  | m, .log ts d k => ts.all (·.obsBelow m) && d.obsBelow m && k.ordered m
  | m, .branch c a b => c.obsBelow m && a.ordered m && b.ordered m
  | m, .guard c d k =>
    match letOf m c d with
    | some (n, x) => x.obsBelow n && k.ordered (n + 1)
    | none => c.obsBelow m && k.ordered m
  | m, .eff _ args [i] k => decide (m ≤ i) && args.all (·.obsBelow m) && k.ordered (i + 1)
  | m, .call _ args (.lit _) input i _ k => decide (m ≤ i) && args.all (·.obsBelow m) && input.obsBelow m && k.ordered (i + 1)
  | m, .ret d _ => d.obsBelow m
  | _, .invalid => true
  | _, _ => false

/-- What has to hold for the path to succeed from the accounts `st`, the return data `r` (where it is
known) and at least `g` gas, with `m` the next free observation. `Q` is asked of the accounts, the gas
and the output at its end. -/
def Tree.ok (Q : State → Nat → Bytes → Prop) : Tree → Nat → Env → Option Bytes → State → Nat → Prop
  | .charge n k, m, env, r, st, g => n ≤ g ∧ k.ok Q m env r st (g - n)
  | .sload _ k, m, env, _, st, g => 2100 ≤ g ∧ k.ok Q m env none st (g - 2100)
  | .sstore key v k, m, env, _, st, g => env.ctx.isStatic = false ∧ 22100 ≤ g ∧
      k.ok Q m env none (st.setStorageValue env.ctx.recipient (key.eval env) (v.eval env)) (g - 22100)
  | .log _ _ k, m, env, _, st, g => env.ctx.isStatic = false ∧ k.ok Q m env none st g
  | .branch c a b, m, env, r, st, g => (c.eval env = 0 → b.ok Q m env r st g) ∧ (c.eval env ≠ 0 → a.ok Q m env r st g)
  | .guard c d k, m, env, r, st, g =>
    match letOf m c d with
    | some (n, x) => k.ok Q (n + 1) (env.withObs n (x.eval env)) r st g
    | none => decide (c.eval env ≠ 0) = d ∧ k.ok Q m env r st g
  | .eff op args out k, _, env, r, st, g =>
    match op, args, out with
    | .gas, [], [i] => 2 ≤ g ∧ ∀ v : U256, g - 2 ≤ v.toNat → k.ok Q (i + 1) (env.withObs i v) r st (g - 2)
    | .returndatasize, [], [i] => 2 ≤ g ∧ ∃ bs, r = some bs ∧ k.ok Q (i + 1) (env.withObs i (Nat.toU256 bs.length)) r st (g - 2)
    | .sload, [key], [i] => 2100 ≤ g ∧
        k.ok Q (i + 1) (env.withObs i ((st.get env.ctx.recipient).storage.get (key.eval env))) none st (g - 2100)
    | _, _, _ => False
  | .call op args ms input i n k, _, env, _, st, g =>
    match args.map (·.eval env) with
    | [a0, a1, a2, a3, a4, a5] =>
      let ext := expCosts (ms.eval env) [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)]
      let code := (st.get a1.toAddress).code
      (op = .staticcall ∨ op = .delegatecall) ∧ env.ctx.depthLeft ≠ 0 ∧ getDelegatedCodeAddress code = none ∧
      ¬ env.ctx.block.rules.isPrecompile a1.toAddress ∧ (input.bytes env).length = a3.toNat ∧
      a2.toNat + a3.toNat ≤ ms.eval env ∧ (env.rd i).length < W ∧ min a5.toNat (env.rd i).length = n ∧
      ∃ need used st', Runs (childCtx env.ctx op a1.toAddress code (input.bytes env)) st need used (env.rd i) st' ∧
        need ≤ a0.toNat ∧ 2600 + ext ≤ g ∧ need ≤ except64th (g - (2600 + ext)) ∧
        k.ok Q (i + 1) (env.withObs i 1) (some (env.rd i)) st' (g - (2600 + ext) - used)
    | _ => False
  | .ret d len, _, env, _, st, g => Q st g ((d.bytes env).take len)
  | _, _, _, _, _, _ => False

theorem except64th_mono {a b : Nat} (h : a ≤ b) : except64th a ≤ except64th b := by unfold except64th; omega

theorem grant_ge {G ext acc need : Nat} {req : Nat} (hacc : acc ≤ 2600) (hg : 2600 + ext ≤ G) (hr : need ≤ req)
    (hn : need ≤ except64th (G - (2600 + ext))) :
    let cs := MessageCall.gasCostAndChildGas 0 req G ext acc
    need ≤ cs.2 ∧ cs.1 = cs.2 + acc ∧ cs.1 + ext ≤ G := by
  simp only [MessageCall.gasCostAndChildGas, ite_true, Nat.add_zero]
  rw [ite_eq_right (show ¬ G < acc + ext by omega)]
  have h1 := except64th_mono (show G - (2600 + ext) ≤ G - ext - acc by omega)
  have h2 : except64th (G - ext - acc) ≤ G - ext - acc := by unfold except64th; omega
  refine ⟨Nat.le_min.2 ⟨hr, Nat.le_trans hn h1⟩, rfl, ?_⟩
  have := Nat.min_le_right req (except64th (G - ext - acc))
  simp only
  omega

theorem call_ok {env : Env} (hu : Usual env.ctx.block.rules) {op : MessageOp} (hop : op = .staticcall ∨ op = .delegatecall)
    (a0 a1 a2 a3 a4 a5 : U256) (e : Frame.State) (msize : Nat) (input : Bytes) {need used : Nat} {out : Bytes} {st' : State}
    (hd : env.ctx.depthLeft ≠ 0)
    (hdl : getDelegatedCodeAddress (e.world.state.get a1.toAddress).code = none)
    (hpre : ¬ env.ctx.block.rules.isPrecompile a1.toAddress) (hin : input.length = a3.toNat) (hroom : a2.toNat + a3.toNat ≤ msize)
    (hrun : Runs (childCtx env.ctx op a1.toAddress (e.world.state.get a1.toAddress).code input) e.world.state need used out st')
    (hreq : need ≤ a0.toNat) (hlt : e.machine.gasLeft < 2 ^ 64)
    (hg : 2600 + expCosts msize [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)] ≤ e.machine.gasLeft)
    (hn : need ≤ except64th (e.machine.gasLeft - (2600 + expCosts msize [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)]))) :
    ∃ child p s, MessageOp.step env.ctx (bareCall e [a0, a1, a2, a3, a4, a5] msize a2.toNat input) op = .spawn child p ∧
      resumeCaller env.ctx.block.rules child p (settled child) = .ok s ∧ s.machine.stack = [1] ∧
      s.machine.returnData = out ∧ s.world.state = st' ∧ s.machine.gasLeft ≤ e.machine.gasLeft ∧
      e.machine.gasLeft ≤ s.machine.gasLeft + (2600 + expCosts msize [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)]) + used := by
  have hacc : accPrice env.ctx.block.rules e a1.toAddress ≤ 2600 := by
    unfold accPrice; split
    · decide
    · exact hu.cold
  obtain ⟨h1, h2, h3⟩ := grant_ge hacc hg hreq hn
  obtain ⟨cp, hs, hw, hst, hgl⟩ := spawn_of hu.toPriced hd op hop a0 a1 a2 a3 a4 a5 e msize a2.toNat input hdl h3
  have hsl : (callMem msize a2.toNat input).data.sliceD a2.toNat a3.toNat 0 = input := by
    rw [← hin]; exact sliceD_callMem _ _ _ (by rw [hin]; exact hroom)
  rw [hsl] at hs
  have hc := childMessage_context env.ctx op (MessageCall.gasCostAndChildGas 0 a0.toNat e.machine.gasLeft
      (expCosts msize [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)]) (accPrice env.ctx.block.rules e a1.toAddress)).2
    a1.toAddress (e.world.state.get a1.toAddress).code input
  have hgas : ∀ G, (childMessage env.ctx op G a1.toAddress (e.world.state.get a1.toAddress).code input).gas = G := by
    intro G; rcases hop with rfl | rfl <;> rfl
  obtain ⟨s, hr, hs1, hs2, hs3, hs5, hs4⟩ := resumed (rules := env.ctx.block.rules) hu.stateGas
    ⟨childMessage env.ctx op (MessageCall.gasCostAndChildGas 0 a0.toNat e.machine.gasLeft
      (expCosts msize [(a2.toNat, a3.toNat), (a4.toNat, a5.toNat)]) (accPrice env.ctx.block.rules e a1.toAddress)).2
      a1.toAddress (e.world.state.get a1.toAddress).code input, cp⟩ a4.toNat a5.toNat (a := a1.toAddress)
    (by rcases hop with rfl | rfl <;> rfl) (by rcases hop with rfl | rfl <;> rfl)
    (by rcases hop with rfl | rfl <;> exact hpre)
    (by intro w; rcases hop with rfl | rfl <;> simp [childMessage, callMessage, Message.transfer]) hst
    (by simp only [hc, hw]; exact hrun) (by simp only [hgas]; exact h1)
    (by simp only [hgas]; omega)
  simp only [hgas, hgl] at hs4 hs5
  exact ⟨_, _, s, hs, hr, hs1, hs2, hs3, by omega, by omega⟩

theorem obsBelow_args {args : List Expr} {m : Nat} {F : Env} {ob : Nat → U256} (hob : ∀ j, j < m → ob j = F.obs j)
    (h : args.all (·.obsBelow m) = true) :
    args.map (fun x : Expr => x.eval { F with obs := ob }) = args.map (fun x : Expr => x.eval F) :=
  List.map_congr_left fun x hx => Expr.eval_obs hob x (List.all_eq_true.1 h x hx)

/-- **A path whose conditions hold runs to its end.** For some observations that agree with the given
ones below `m`, the tree finishes with an output, accounts and gas for which `Q` holds. -/
theorem Tree.ok_run {Q : State → Nat → Bytes → Prop} (t : Tree) :
    ∀ (m : Nat) (env : Env) (r : Option Bytes) (st : State) (g : Nat) (e : Frame.State), Usual env.ctx.block.rules →
      t.ordered m = true → t.ok Q m env r st g → (∀ bs, r = some bs → e.machine.returnData = bs) →
      e.world.state = st → g ≤ e.machine.gasLeft → e.machine.gasLeft < 2 ^ 64 →
      ∃ ob e' out g', (∀ j, j < m → ob j = env.obs j) ∧ t.run { env with obs := ob } e = .finished out e' ∧
        Q e'.world.state g' out ∧ e'.machine.gasLeft ≤ e.machine.gasLeft ∧ g' ≤ e'.machine.gasLeft := by
  induction t with
  | charge n k ih =>
    intro m env r st g e hu ho h hr hst hg hlt
    obtain ⟨hn, h⟩ := h
    obtain ⟨ob, e', out, g', h1, h2, h3, h4, h5⟩ := ih m env r st (g - n) (setGas e (e.machine.gasLeft - n)) hu ho h hr hst
      (by show g - n ≤ e.machine.gasLeft - n; omega) (by show e.machine.gasLeft - n < _; omega)
    refine ⟨ob, e', out, g', h1, ?_, h3, Nat.le_trans h4 (Nat.sub_le _ _), h5⟩
    simp only [Tree.run]
    rw [ite_eq_left (by omega)]; exact h2
  | sload key k ih =>
    intro m env r st g e hu ho h hr hst hg hlt
    simp only [Tree.ordered, Bool.and_eq_true] at ho
    obtain ⟨hn, h⟩ := h
    obtain ⟨e1, hs, hw, hle, hge, _⟩ := effRun_sload hu.toPriced (key.eval env) e (by omega)
    obtain ⟨ob, e', out, g', h1, h2, h3, h4, h5⟩ := ih m env none st (g - 2100) e1 hu ho.2 h (by simp) (hw.trans hst)
      (by omega) (by omega)
    refine ⟨ob, e', out, g', h1, ?_, h3, Nat.le_trans h4 hle, h5⟩
    simp only [Tree.run]
    rw [Expr.eval_obs h1 key ho.1, effStep_of_run hs]; exact h2
  | sstore key v k ih =>
    intro m env r st g e hu ho h hr hst hg hlt
    simp only [Tree.ordered, Bool.and_eq_true] at ho
    obtain ⟨hstat, hn, h⟩ := h
    obtain ⟨e1, hs, hw, hle, hge⟩ := effStep_sstore hu hstat (key.eval env) (v.eval env) e (by omega)
    obtain ⟨ob, e', out, g', h1, h2, h3, h4, h5⟩ := ih m env none _ (g - 22100) e1 hu ho.2 h (by simp)
      (by rw [hw, hst]) (by omega) (by omega)
    refine ⟨ob, e', out, g', h1, ?_, h3, Nat.le_trans h4 hle, h5⟩
    simp only [Tree.run]
    rw [Expr.eval_obs h1 key ho.1.1, Expr.eval_obs h1 v ho.1.2, hs]; exact h2
  | log ts d k ih =>
    intro m env r st g e hu ho h hr hst hg hlt
    simp only [Tree.ordered, Bool.and_eq_true] at ho
    obtain ⟨hstat, h⟩ := h
    obtain ⟨ob, e', out, g', h1, h2, h3, h4, h5⟩ := ih m env none st g
      (e.addLog ⟨env.ctx.recipient, ts.map (·.eval env), d.bytes env⟩) hu ho.2 h (by simp) hst hg hlt
    refine ⟨ob, e', out, g', h1, ?_, h3, h4, h5⟩
    simp only [Tree.run]
    rw [obsBelow_args h1 ho.1.1, Data.bytes_obs h1 d ho.1.2, hstat]
    exact h2
  | branch c a b iha ihb =>
    intro m env r st g e hu ho h hr hst hg hlt
    simp only [Tree.ordered, Bool.and_eq_true] at ho
    by_cases hc : c.eval env = 0
    · obtain ⟨ob, e', out, g', h1, h2, h3⟩ := ihb m env r st g e hu ho.2 (h.1 hc) hr hst hg hlt
      refine ⟨ob, e', out, g', h1, ?_, h3⟩
      simp only [Tree.run]
      rw [Expr.eval_obs h1 c ho.1.1, ite_eq_left hc]; exact h2
    · obtain ⟨ob, e', out, g', h1, h2, h3⟩ := iha m env r st g e hu ho.1.2 (h.2 hc) hr hst hg hlt
      refine ⟨ob, e', out, g', h1, ?_, h3⟩
      simp only [Tree.run]
      rw [Expr.eval_obs h1 c ho.1.1, ite_eq_right hc]; exact h2
  | guard c d k ih =>
    intro m env r st g e hu ho h hr hst hg hlt
    simp only [Tree.ordered, Tree.ok] at ho h
    cases hl : letOf m c d with
    | none =>
      simp only [hl, Bool.and_eq_true] at ho h
      obtain ⟨ob, e', out, g', h1, h2, h3⟩ := ih m env r st g e hu ho.2 h.2 hr hst hg hlt
      refine ⟨ob, e', out, g', h1, ?_, h3⟩
      simp only [Tree.run]
      rw [Expr.eval_obs h1 c ho.1, ite_eq_left h.1]; exact h2
    | some p =>
      obtain ⟨n, x⟩ := p
      simp only [hl, Bool.and_eq_true] at ho h
      obtain ⟨hmn, rfl, rfl⟩ := letOf_spec hl
      obtain ⟨ob, e', out, g', h1, h2, h3⟩ := ih (n + 1) (env.withObs n (x.eval env)) r st g e hu ho.2 h hr hst hg hlt
      have hb : ∀ j, j < n → ob j = env.obs j := fun j hj => by
        rw [h1 j (by omega)]; simp only [Env.withObs]; rw [ite_eq_right (by omega)]
      refine ⟨ob, e', out, g', fun j hj => hb j (by omega), ?_, h3⟩
      have hx : (Expr.op2 .eq (.obs n) x).eval { env with obs := ob } = U256.eqCheck (x.eval env) (x.eval env) := by
        simp only [Expr.eval, Op2.fn]
        rw [Expr.eval_obs hb x ho.1, show ob n = x.eval env by rw [h1 n (by omega)]; simp [Env.withObs]]
      simp only [Tree.run]
      rw [hx, ite_eq_left (eqCheck_self _)]
      exact h2
  | eff op args o k ih =>
    intro m env r st g e hu ho h hr hst hg hlt
    simp only [Tree.ok] at h
    split at h
    · rename_i i
      simp only [Tree.ordered, Bool.and_eq_true, decide_eq_true_eq] at ho
      obtain ⟨hn, h⟩ := h
      obtain ⟨e1, hs, hw, hge, hrd⟩ := effRun_gas (ctx := env.ctx) e (by omega)
      have hv : (Nat.toU256 (e.machine.gasLeft - 2)).toNat = e.machine.gasLeft - 2 :=
        U256.toNat_toU256_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans hlt (by decide)))
      obtain ⟨ob, e', out, g', h1, h2, h3, h4, h5⟩ := ih (i + 1) (env.withObs i (Nat.toU256 (e.machine.gasLeft - 2))) r st
        (g - 2) e1 hu ho.2 (h (Nat.toU256 (e.machine.gasLeft - 2)) (by rw [hv]; omega))
        (fun bs hb => by rw [hrd]; exact hr bs hb) (hw.trans hst) (by omega) (by omega)
      have hb : ∀ j, j < i → ob j = env.obs j := fun j hj => by
        rw [h1 j (by omega)]; simp only [Env.withObs]; rw [ite_eq_right (by omega)]
      refine ⟨ob, e', out, g', fun j hj => hb j (by omega), ?_, h3, by omega, h5⟩
      simp only [Tree.run, List.map_nil, List.map_cons]
      rw [hs]
      simp only
      rw [ite_eq_left (by rw [h1 i (by omega)]; simp [Env.withObs])]
      exact h2
    · rename_i i
      simp only [Tree.ordered, Bool.and_eq_true, decide_eq_true_eq] at ho
      obtain ⟨hn, bs, hb0, h⟩ := h
      obtain ⟨e1, hs, hw, hge, hrd⟩ := effRun_returndatasize (ctx := env.ctx) e (by omega)
      rw [hr bs hb0] at hs
      obtain ⟨ob, e', out, g', h1, h2, h3, h4, h5⟩ := ih (i + 1) (env.withObs i (Nat.toU256 bs.length)) r st (g - 2) e1 hu ho.2 h
        (fun bs hb => by rw [hrd]; exact hr bs hb) (hw.trans hst) (by omega) (by omega)
      have hb : ∀ j, j < i → ob j = env.obs j := fun j hj => by
        rw [h1 j (by omega)]; simp only [Env.withObs]; rw [ite_eq_right (by omega)]
      refine ⟨ob, e', out, g', fun j hj => hb j (by omega), ?_, h3, by omega, h5⟩
      simp only [Tree.run, List.map_nil, List.map_cons]
      rw [hs]
      simp only
      rw [ite_eq_left (by rw [h1 i (by omega)]; simp [Env.withObs])]
      exact h2
    · rename_i key i
      simp only [Tree.ordered, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, and_true] at ho
      obtain ⟨hn, h⟩ := h
      obtain ⟨e1, hs, hw, hle, hge, _⟩ := effRun_sload hu.toPriced (key.eval env) e (by omega)
      rw [hst] at hs
      obtain ⟨ob, e', out, g', h1, h2, h3, h4, h5⟩ := ih (i + 1)
        (env.withObs i ((st.get env.ctx.recipient).storage.get (key.eval env))) none st (g - 2100) e1 hu ho.2 h (by simp)
        (hw.trans hst) (by omega) (by omega)
      have hb : ∀ j, j < i → ob j = env.obs j := fun j hj => by
        rw [h1 j (by omega)]; simp only [Env.withObs]; rw [ite_eq_right (by omega)]
      refine ⟨ob, e', out, g', fun j hj => hb j (by omega), ?_, h3, by omega, h5⟩
      simp only [Tree.run, List.map_nil, List.map_cons]
      rw [Expr.eval_obs (F := env) (fun j hj => hb j (by omega)) key ho.1.2, hs]
      simp only
      rw [ite_eq_left (by rw [h1 i (by omega)]; simp [Env.withObs])]
      exact h2
    · exact h.elim
  | call op args ms input i n k ih =>
    intro m env r st g e hu ho h hr hst hg hlt
    cases ms with
    | lit M =>
      simp only [Tree.ordered, Bool.and_eq_true, decide_eq_true_eq] at ho
      obtain ⟨⟨⟨hmi, hargs⟩, hinp⟩, ho⟩ := ho
      simp only [Tree.ok] at h
      split at h
      · rename_i a0 a1 a2 a3 a4 a5 hvs
        obtain ⟨hop, hd, hdl, hpre, hin, hroom, hrl, hrn, need, used, st', hrun, hreq, hge, hgn, h⟩ := h
        subst hst
        obtain ⟨child, p, s, hs, hres, hs1, hs2, hs3, hs5, hs4⟩ := call_ok hu hop a0 a1 a2 a3 a4 a5 e _ _ hd hdl hpre hin hroom
          hrun hreq hlt (by omega) (Nat.le_trans hgn (except64th_mono (by omega)))
        obtain ⟨ob, e', out, g', h1, h2, h3, h4, h5⟩ := ih (i + 1) (env.withObs i 1) (some (env.rd i)) st' _ (strip s) hu ho h
          (by simp only [Option.some.injEq]; rintro _ rfl; exact hs2) hs3
          (by show _ ≤ s.machine.gasLeft; omega) (by show s.machine.gasLeft < _; omega)
        have hb : ∀ j, j < i → ob j = env.obs j := fun j hj => by
          rw [h1 j (by omega)]; simp only [Env.withObs]; rw [ite_eq_right (by omega)]
        refine ⟨ob, e', out, g', fun j hj => hb j (by omega), ?_, h3, Nat.le_trans h4 hs5, h5⟩
        have hbm : ∀ j, j < m → ob j = env.obs j := fun j hj => hb j (by omega)
        have hop3 : callArg op [a0, a1, a2, a3, a4, a5] 0 = a2.toNat ∧ callArg op [a0, a1, a2, a3, a4, a5] 3 = a5.toNat := by
          rcases hop with rfl | rfl <;> exact ⟨rfl, rfl⟩
        simp only [Tree.run]
        rw [obsBelow_args hbm hargs, hvs, Data.bytes_obs hbm input hinp, hop3.1, hop3.2]
        simp only [Size.eval] at hs ⊢
        rw [hs]
        simp only
        rw [hres]
        simp only
        rw [ite_eq_left ⟨by rw [hs1, h1 i (by omega)]; simp [Env.withObs], hs2, hrl, hrn⟩]
        exact h2
      · exact h.elim
    | _ => simp only [Tree.ordered] at ho; cases ho
  | ret d len =>
    intro m env r st g e hu ho h hr hst hg hlt
    refine ⟨env.obs, e, _, g, fun _ _ => rfl, rfl, ?_, Nat.le_refl _, hg⟩
    rw [hst]; exact h
  | _ => intro m env r st g e hu ho h; exact (show False from h).elim

/-- The environment a frame that starts on the accounts `st` is read in, its calls returning `rd`. -/
def startEnv (ctx : CallContext) (st : State) (rd : Nat → Bytes) : Env :=
  { ctx, store := fun k => (st.get ctx.recipient).storage.get k, rd }

/-- **From a traced path to the code's run.** Code whose trace is `t` finishes from the accounts `st`
with at least `need` gas, with output `out` and accounts `st'`, when what `t` asks for holds with any
such gas. -/
theorem runs_of_trace {cfg : Cfg} {getOp : Nat → Option Op} {jumpOk : Nat → Bool} {ev : Steps} {fuel : Nat} {t : Tree}
    (ht : trace cfg getOp jumpOk ev fuel .entry = .ok t) (ho : t.ordered 0 = true) {ctx : CallContext}
    (hc : Reads ctx.code getOp jumpOk) (hcfg : cfg.Holds ctx) (hu : Usual ctx.block.rules) {st st' : State}
    (rd : Nat → Bytes) {need used : Nat} {out : Bytes}
    (hok : ∀ g, need ≤ g → t.ok (fun st1 g1 o => st1 = st' ∧ o = out ∧ g ≤ g1 + used) 0 (startEnv ctx st rd) none st g) :
    Runs ctx st need used out st' := by
  rw [runs_def]
  intro s hs hm hst hn hlt
  obtain ⟨ob, e', o, g', _, hrun, ⟨h1, h2, h3⟩, h4, h5⟩ := t.ok_run 0 (startEnv ctx st rd) none st s.machine.gasLeft (strip s) hu ho
    (hok _ hn) (by simp) hst (Nat.le_refl _) hlt
  subst h2
  have hag := trace_cont (env := { startEnv ctx st rd with obs := ob }) hcfg hc ev fuel .entry t ht s
    (match_entry _ s hs hm (by subst hst; rfl))
  rw [hrun] at hag
  exact ⟨e', hag.eq (by simp), h1, h4, by have : (strip s).machine.gasLeft = s.machine.gasLeft := rfl; omega⟩

#assert_std_axioms call_ok Tree.ok_run runs_of_trace

end Dreggference.Evm.Sym
