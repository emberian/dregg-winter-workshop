-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Wp

/-!
# `wp` is sound for the compiled statement

`Cmd.sound` and `Cmd.run_sound` of `Dreggference.Evm.Wp`: memory lemmas, one lemma per
instruction that `EvmStraight` does not cover (`SLOAD`, `SSTORE`, `LOG`, `RETURN`, the calls), then
expressions, then statements.
-/

namespace Dreggference.Evm.Wp
open Jaune Dreggference.Evm Dreggference.Evm.EvmDsl Dreggference.Evm.Straight
open Dreggference.Evm.ViewCall Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3WideTimes (word word_length toNat_word rd_upd_word rd_upd_apart)
open Dreggference.Evm.P3WideRead (hp hq cond_st branch_st)
open Dreggference.Evm.Tactics (EvmHoare IsRevertOrHalt hoare_seq hoare_weaken hoare_skip hoare_halt)
set_option autoImplicit false

/-! ## Memory -/

/-- `l` written word by word at `b`. -/
def put (F : Nat → UInt8) : Nat → List Nat → Nat → UInt8
  | _, [] => F
  | b, x :: l => put (upd F b (word x)) (b + 32) l

theorem put_apart : ∀ (l : List Nat) (F : Nat → UInt8) (b : Nat) {k : Nat},
    (k < b ∨ b + 32 * l.length ≤ k) → put F b l k = F k
  | [], _, _, _, _ => rfl
  | x :: l, F, b, k, h => by
    simp only [List.length_cons] at h
    rw [put, put_apart l _ _ (by omega), upd_apart _ _ _ (by rw [word_length]; omega)]

theorem abi_length (l : List Nat) : (abi l).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [abi, List.flatMap_cons, List.length_append, word_length, List.length_cons] at ih ⊢; omega

theorem rd_put : ∀ (l : List Nat) (F : Nat → UInt8) (b : Nat), rd (put F b l) b (32 * l.length) = abi l
  | [], _, _ => rfl
  | x :: l, F, b => by
    rw [List.length_cons, show 32 * (l.length + 1) = 32 + 32 * l.length by omega, rd_split, put, rd_put l]
    rw [rd_congr (F := upd F b (word x)) fun k h1 h2 => put_apart l _ _ (by omega), rd_upd_word]
    rfl

theorem rd_take (F : Nat → UInt8) (b : Nat) {m n : Nat} (h : m ≤ n) : rd F b m = (rd F b n).take m := by
  simp only [rd, ← List.map_take, List.take_range, Nat.min_eq_left h]

theorem val_put (F : Nat → UInt8) (l : List Nat) {b a : Nat} (h : a + 32 ≤ b) : val (put F b l) a = val F a :=
  val_congr fun k _ hk => put_apart l F b (.inl (by omega))

/-- The state's words are the first 48 words of memory. -/
def Vars (F : Nat → UInt8) (v : Fin 48 → Nat) : Prop := ∀ i : Fin 48, val F (32 * i.val) = v i

theorem Vars.lt {F : Nat → UInt8} {v : Fin 48 → Nat} (h : Vars F v) (i : Fin 48) : v i < 2 ^ 256 :=
  h i ▸ val_lt F _

theorem Vars.congr {F G : Nat → UInt8} {v : Fin 48 → Nat} (h : Vars F v) (e : ∀ k, k < 0x600 → G k = F k) : Vars G v :=
  fun i => by rw [← h i]; exact val_congr fun k _ hk => e k (by omega)

theorem Vars.put {F : Nat → UInt8} {v : Fin 48 → Nat} (h : Vars F v) {b : Nat} (hb : 0x600 ≤ b) (l : List Nat) :
    Vars (put F b l) v := h.congr fun k hk => put_apart l F b (.inl (by omega))

theorem Vars.upd {F : Nat → UInt8} {v : Fin 48 → Nat} (h : Vars F v) {b : Nat} (hb : 0x600 ≤ b) (bs : List UInt8) :
    Vars (upd F b bs) v := h.congr fun k hk => upd_apart F b bs (.inl (by omega))

theorem Vars.set {F : Nat → UInt8} {σ : St} (h : Vars F σ.v) (i : Fin 48) {x : Nat} (hx : x < 2 ^ 256) :
    Vars (ViewCall.upd F (32 * i.val) (word x)) (σ.set i x).v := fun j => by
  by_cases e : j = i
  · subst e; simp [val_word F _ hx]
  · have : j.val ≠ i.val := fun q => e (Fin.ext q)
    simp only [St.set_v, e, ite_false]
    rw [val_upd_apart _ _ (word_length x) (by omega), h j]

/-- A frame state that represents `σ`, with `st` on the local stack. -/
def Rel (σ : St) (st : List Nat) (s : Frame.State) : Prop := ∃ F, Vars F σ.v ∧ Line σ.w F st s

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat} {R : Except Fault Frame.Exit → Prop}

theorem relOf {σ : St} {st : List Nat} {Q : Frame.State → Prop} {c : EvmStmt}
    (h : ∀ F, Vars F σ.v → EvmHoare fns ctx rank hidden (Line σ.w F st) Q R c) :
    EvmHoare fns ctx rank hidden (Rel σ st) Q R c := fun s ⟨F, hv, hs⟩ => h F hv s hs

/-! ## Straight runs -/

theorem mod_small {n : Nat} (h : n < 2 ^ 256) : n % 2 ^ 256 = n := Nat.mod_eq_of_lt h

theorem putAt_run (cd : Bytes) (F : Nat → UInt8) {a : Nat} (ha : a < 2 ^ 256) (x : Nat) (st : List Nat) :
    prun cd (putAt a) (F, x :: st) = some (ViewCall.upd F a (word x), st) := by
  simp only [putAt, prun, prun_pushNat, Option.bind_some, mod_small ha]; rfl

theorem storeArgs_run (cd : Bytes) (st : List Nat) : ∀ (l : List Nat) (F : Nat → UInt8) (b : Nat),
    b + 32 * l.length < 2 ^ 256 → prun cd (storeArgs b l.length) (F, l ++ st) = some (put F b l, st)
  | [], _, _, _ => rfl
  | x :: l, F, b, h => by
    simp only [List.length_cons] at h
    simp only [List.length_cons, storeArgs, prun, List.cons_append]
    rw [putAt_run _ _ (by omega), Option.bind_some, storeArgs_run cd st l _ _ (by omega)]; rfl

/-! ## `SLOAD`, `SELFBALANCE`, context words, `SSTORE`, `LOG`, `RETURN` -/

variable {w : World} {F : Nat → UInt8}

theorem eq_toU256 (x : U256) : Nat.toU256 x.toNat = x := (Sym.eq_toU256_toNat x).symm

theorem line_sload (hR : HaltOk R) (a : Nat) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (a :: st)) (Line w F (slot ctx w a :: st)) R (opS 0x54) :=
  hoare_plainH hR (op := .sload) (by decide) fun s hs s' hst => by
    obtain ⟨x, rest, hl, hx, hr⟩ := map_cons1 hs.2.2
    obtain ⟨e, k⟩ := sload_post hst (by rw [Straight.pad_stack, hl]; rfl)
    have := line_post hs k (_ :: rest) (by rw [e]; rfl)
    simp only [List.map_cons, hr] at this
    rw [show (padHiddenStack hidden s).world = w from hs.1, ← eq_toU256 x, hx] at this
    exact this

theorem line_ctx (hR : HaltOk R) {b : UInt8} {op : PlainOp} {row : WordRow}
    (hdec : primOpToNextOp (.coreOp b) = some (.plain op)) (hf : PlainOp.family op = .word row)
    (h0 : row.arity = 0) {v : Nat}
    (hv : ∀ args m rd g, ∃ f, row.result = some f ∧ (f args ⟨⟨0, ctx⟩, m, rd, g⟩).toNat = v) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w F (v :: st)) R (.prim (.coreOp b)) :=
  hoare_plainH hR hdec fun s hs s' hst => by
    obtain ⟨args, rest, hst', hout, hmem, hw⟩ := word_post hf hst
    obtain ⟨f, e, hfv⟩ := hv args _ _ _
    rw [e] at hout
    have : Words.toList row.arity args = [] := by
      obtain ⟨arity, _, _, _⟩ := row
      simp only at h0; subst h0; rfl
    rw [this, List.nil_append, Straight.pad_stack] at hst'
    have := line_post hs ⟨hw, by rw [hmem]⟩ (_ :: s.machine.stack) (by rw [hout, ← hst']; rfl)
    rw [List.map_cons, hs.2.2, hfv] at this
    exact this

theorem line_balance (hR : HaltOk R) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w F (Env.ev ctx w .balance :: st)) R (opS 0x47) :=
  hoare_plainH hR (op := .selfbalance) (by decide) fun s hs s' h => by
    unfold PlainOp.stepCore at h
    simp only [PlainOp.family, Family.step, Frame.State.liftRead] at h
    split at h
    · cases h
    · rename_i m t hm
      cases h
      obtain ⟨_, key, m₁, hp, _, _, _, hdone⟩ := ReadRow.step_ok hm
      simp only [ReadTarget.pop, Except.ok.injEq] at hp
      obtain ⟨-, rfl⟩ := hp
      obtain ⟨_, _, rfl⟩ := hdone
      have kp := Frame.State.applyReadTouch_keeps ctx.block.rules t
      suffices q : Line w F (((Jaune.State.get w.state ctx.recipient).balance :: s.machine.stack).map U256.toNat) _ from by
        rw [List.map_cons, hs.2.2] at q; exact q
      refine line_post (h := hidden) hs ⟨?_, ?_⟩ _ ?_
      · rw [(kp _).2.1]; rfl
      · rw [(kp _).1]; rfl
      · rw [(kp _).1, ← hs.1]; rfl

theorem line_sstore (hR : HaltOk R) (a x : Nat) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (a :: x :: st))
      (fun t => ctx.isStatic = false ∧ Line (write ctx w a x) F st t) R (opS 0x55) :=
  hoare_plainH hR (op := .sstore) (by decide) fun s hs s' h => by
    obtain ⟨xa, xx, rest, hl, ha, hx, hr⟩ := map_cons2 hs.2.2
    unfold PlainOp.stepCore at h
    simp only [PlainOp.family, Family.step, Frame.State.liftStore] at h
    split at h
    · cases h
    · rename_i m t hm
      cases h
      obtain ⟨key, nv, rest', hst, hstk, -, -, hout, hmem, -, -, ht⟩ := SstoreRow.step_ok hm
      rw [Straight.pad_stack, hl] at hstk
      injection hstk with e1 e2
      injection e2 with e2 e3
      subst e1; subst e2; subst e3
      have touch : ∀ (σ : Frame.State) (rs : Option U256) (wk : Option U256) (nr : Option Int),
          (σ.applyStoreTouch ctx.block.rules ctx.recipient ⟨rs, wk, nr, true, some (.storage xa xx)⟩).machine = σ.machine ∧
          (σ.applyStoreTouch ctx.block.rules ctx.recipient ⟨rs, wk, nr, true, some (.storage xa xx)⟩).world =
            { σ.world with state := σ.world.state.setStorageValue ctx.recipient xa xx
                           storageWrites := σ.world.storageWrites.insert (ctx.recipient, xa) } := by
        intro σ rs wk nr
        cases rs <;> cases wk <;> cases nr <;> refine ⟨?_, ?_⟩ <;>
          simp only [Frame.State.applyStoreTouch, Frame.State.recordAccountRead, Frame.State.recordStorageRead,
            Frame.State.withTrail, ite_true] <;> (repeat' split) <;> rfl
      rw [ht]
      refine ⟨hst, ?_, ?_, ?_⟩
      · show (stripHiddenStack hidden _).world = _
        rw [(strip_keep hidden _).1, (touch _ _ _ _).2]
        simp only [write, ← ha, ← hx, eq_toU256, ← hs.1]; rfl
      · rw [(strip_keep hidden _).2, (touch _ _ _ _).1]
        show mb m.memory = F
        rw [hmem]; exact hs.2.1
      · rw [strip_stack hidden _ rest (by rw [(touch _ _ _ _).1]; exact hout), hr]

theorem log_dec : ∀ k : Fin 5, primOpToNextOp (.coreOp (UInt8.ofNat (0xa0 + k.val))) = some (.plain (.log k)) := by
  decide +kernel

theorem line_log (hR : HaltOk R) (a n : Nat) (ts st : List Nat) (ht : ts.length ≤ 4) :
    EvmHoare fns ctx rank hidden (Line w F (a :: n :: (ts ++ st))) (Line w F st) R
      (opS (UInt8.ofNat (0xa0 + ts.length))) :=
  hoare_plainH hR (op := .log ⟨ts.length, by omega⟩) (log_dec ⟨ts.length, by omega⟩) fun s hs s' h => by
    obtain ⟨xa, xn, rest, hl, -, -, hr⟩ := map_cons2 hs.2.2
    unfold PlainOp.stepCore at h
    simp only [PlainOp.family, Family.step] at h
    rw [Frame.State.liftLog_eq] at h
    split at h
    · cases h
    · rename_i m lg hm
      cases h
      obtain ⟨-, o, z, tp, r, hstk, htp, -, -, rfl⟩ := LogRow.step_ok hm
      rw [Straight.pad_stack, hl] at hstk
      injection hstk with _ e2
      injection e2 with _ e3
      obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hr
      have hlen : l1.length = tp.length := by rw [htp, ← List.length_map (f := U256.toNat), h1]
      change (l1 ++ l2) ++ List.replicate hidden 0 = tp ++ r at e3
      rw [List.append_assoc] at e3
      obtain ⟨rfl, rfl⟩ := List.append_inj e3 hlen
      suffices q : Line w F (l2.map U256.toNat) _ from by rwa [h2] at q
      refine line_post (h := hidden) hs ⟨?_, ?_⟩ _ ?_ <;> rfl

theorem popNat {s : Frame.State} {x : U256} {r : List U256} (h : s.machine.stack = x :: r) :
    ∃ t, s.popToNat = .ok (x.toNat, t) ∧ t.machine.stack = r ∧ t.machine.memory = s.machine.memory ∧ t.world = s.world :=
  ⟨s.withMachine { s.machine with stack := r }, by
    simp only [Frame.State.popToNat, Frame.State.liftMachineValue, Machine.popToNat, Machine.pop, h], rfl, rfl, rfl⟩

theorem return_out {a n : Nat} {st : List Nat} {s : Frame.State} (hs : Line w F (a :: n :: st) s) :
    (∃ r t, evalHaltOp hidden .returnOp ctx s = .ok (.halted r t)) ∨
      ∃ t, evalHaltOp hidden .returnOp ctx s = .ok (.finished (rd F a n) t) ∧ t.world = w := by
  obtain ⟨xa, xn, rest, hl, ha, hn, hr⟩ := map_cons2 hs.2.2
  have hp : (padHiddenStack hidden s).machine.stack = xa :: xn :: (rest ++ List.replicate hidden 0) := by
    rw [Straight.pad_stack, hl]; rfl
  obtain ⟨s1, e1, st1, m1, w1⟩ := popNat hp
  obtain ⟨s2, e2, st2, m2, w2⟩ := popNat st1
  dsimp only [evalHaltOp, Jaune.HaltOp.step, Jaune.Frame.Exit.catchHalt, bind, Except.bind, pure, Except.pure]
  rw [e1]
  dsimp only
  rw [e2]
  dsimp only
  cases hc : s2.chargeGas (s2.memoryExpansionCost [(xa.toNat, xn.toNat)]) with
  | error e => obtain ⟨r, t⟩ := e; exact .inl ⟨_, _, rfl⟩
  | ok v =>
    obtain ⟨-, hvm, hvw⟩ := P3AirInvoke.charge_ok hc
    refine .inr ⟨(v.readMemory xa.toNat xn.toNat).2, ?_, hvw.trans (w2.trans (w1.trans hs.1))⟩
    have : (v.readMemory xa.toNat xn.toNat).1 = rd F a n := by
      show (v.machine.memory.read xa.toNat xn.toNat).1 = _
      rw [read_rd, hvm, m2, m1, ha, hn]
      exact congrArg (fun G => rd G a n) hs.2.1
    rw [← this]

/-! ## Message calls -/

/-- The words at the reply window. -/
def window (G : Nat → UInt8) (a n : Nat) : List Nat := (List.range n).map fun i => val G (a + 32 * i)

theorem window_succ (G : Nat → UInt8) (a n : Nat) : window G a (n + 1) = val G a :: window G (a + 32) n := by
  rw [window, List.range_succ_eq_map, List.map_cons, List.map_map]
  exact congrArg (List.cons (val G a)) <| List.map_congr_left fun i _ => congrArg (val G) (show a + 32 * (i + 1) = a + 32 + 32 * i by omega)

theorem mb_extends (m : Memory) (l : List (Nat × Nat)) : mb (m.extends l) = mb m := rfl

theorem msg_dec (st : Bool) : primOpToNextOp (.coreOp (if st then 0xfa else 0xf1)) =
    some (.message (if st then .staticcall else .call)) := by
  have h0 : primOpToNextOp (.coreOp 0xf1) = some (.message .call) := by decide
  have h1 : primOpToNextOp (.coreOp 0xfa) = some (.message .staticcall) := by decide
  cases st
  · simpa only [Bool.false_eq_true, ite_false] using h0
  · simpa only [ite_true] using h1

theorem msg_effects {st : Bool} {s t : Frame.State} {g to v ii isz oo osz : U256} {rest : List U256}
    (hs : s.machine.stack = g :: to :: ((if st then [] else [v]) ++ ii :: isz :: oo :: osz :: rest))
    (h : runNextOpJaune ctx s (.message (if st then .staticcall else .call)) = .cont t) :
    (∃ f, t.machine.stack = f :: rest) ∧ ∃ bytes : Bytes, bytes.length ≤ osz.toNat ∧
      mb t.machine.memory = upd (mb s.machine.memory) oo.toNat bytes := by
  cases st
  · obtain ⟨h1, b, hb, hm⟩ := NextOp.call_run_effects (pre := s) (post := t) hs (P3OrdinaryFetch.run_of_cont h)
    exact ⟨h1, b, hb, by rw [show t.machine.memory = _ from hm, mb_write', mb_extends]⟩
  · obtain ⟨h1, b, hb, hm⟩ := NextOp.staticcall_run_effects (pre := s) (post := t) hs (P3OrdinaryFetch.run_of_cont h)
    exact ⟨h1, b, hb, by rw [show t.machine.memory = _ from hm, mb_write', mb_extends]⟩

/-- Decode the successful status and return window of a single Jaune step.
The stack tail can include the hidden return addresses of the enclosing call. -/
theorem ran_of_message {st : Bool} {s t : Frame.State} {g f : U256} {to v n : Nat}
    {rest : List U256} {input : Bytes}
    (hs : s.machine.stack = g :: Nat.toU256 to :: ((if st then [] else [Nat.toU256 v]) ++
      Nat.toU256 0x1000 :: Nat.toU256 input.length :: Nat.toU256 0xc00 :: Nat.toU256 (32 * n) :: rest))
    (hin : rd (mb s.machine.memory) 0x1000 input.length = input)
    (step : runNextOpJaune ctx s (.message (if st then .staticcall else .call)) = .cont t)
    (hf : t.machine.stack = f :: rest) (ok : f.toNat ≠ 0)
    (len : 32 * n ≤ (Nat.toU256 t.machine.returnData.length).toNat) :
    Ran ctx st s.world t.world to v input (window (mb t.machine.memory) 0xc00 n) := by
  have wl : (window (mb t.machine.memory) 0xc00 n).length = n := by simp [window]
  refine ⟨s, t, g, rest, rest, rfl, ?_, hin, step,
    ⟨f, fun h => ok (by rw [h]; rfl), hf⟩, rfl, ?_, ?_⟩
  · rwa [wl]
  · rwa [wl]
  · rw [wl]; rfl

/-- A call and the length of its reply: memory changes in the reply window only, and a nonzero
status with a long enough reply is a completed call (`Ran`). -/
theorem line_msg (hR : HaltOk R) (hE : ∀ e, R (.error e)) (st : Bool) (g to v isz n : Nat) (stk : List Nat) :
    EvmHoare fns ctx rank hidden
      (Line w F (g :: to :: ((if st then [] else [v]) ++ 0x1000 :: isz :: 0xc00 :: 32 * n :: stk)))
      (fun t => ∃ w' bytes f r, bytes.length ≤ 32 * n ∧ Line w' (upd F 0xc00 bytes) (r :: f :: stk) t ∧
        (f ≠ 0 → 32 * n ≤ r → ∀ input : Bytes, input.length = isz → rd F 0x1000 isz = input →
          Ran ctx st w w' to v input (window (upd F 0xc00 bytes) 0xc00 n))) R
      (.seq (opS (if st then 0xfa else 0xf1)) (opS 0x3d)) := by
  refine hoare_seq (M := fun t' => ∃ s t, Line w F (g :: to :: ((if st then [] else [v]) ++ 0x1000 :: isz :: 0xc00 :: 32 * n :: stk)) s ∧
    runNextOpJaune ctx (padHiddenStack hidden s) (.message (if st then .staticcall else .call)) = .cont t ∧
    t' = stripHiddenStack hidden t) ?_ ?_
  · intro s hs
    simp only [opS, evalStmt, evalPrimOp, msg_dec]
    cases h : runNextOpJaune ctx (padHiddenStack hidden s) (.message (if st then .staticcall else .call)) with
    | halt out => exact P3OrdinaryFetch.halt_of_message hR hE h
    | cont t => exact ⟨s, t, hs, h, rfl⟩
  · refine hoare_plainH hR (op := .returndatasize) (by decide) fun t0 ⟨s, t, hs, h, e⟩ t' hst => ?_
    subst e
    -- the operands
    have hstk : ∃ xg xt xv xi xn xo xz rest, (padHiddenStack hidden s).machine.stack =
        xg :: xt :: ((if st then [] else [xv]) ++ xi :: xn :: xo :: xz :: (rest ++ List.replicate hidden 0)) ∧
        xt = Nat.toU256 to ∧ xv = Nat.toU256 v ∧ xi = Nat.toU256 0x1000 ∧ xn = Nat.toU256 isz ∧
        xo = Nat.toU256 0xc00 ∧ xz = Nat.toU256 (32 * n) ∧ xo.toNat = 0xc00 ∧ xz.toNat = 32 * n ∧
        rest.map U256.toNat = stk := by
      cases st
      · obtain ⟨a, b, c, r1, h1, h2, h3, h4, h5⟩ := map_cons3 hs.2.2
        obtain ⟨d, e, f, r2, rfl, h7, h8, h9, h10⟩ := map_cons3 h5
        obtain ⟨i, r3, rfl, h12, h13⟩ := map_cons1 h10
        refine ⟨a, b, c, d, e, f, i, r3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h9, h12, h13⟩
        · rw [Straight.pad_stack, h1]; rfl
        all_goals first
          | rw [← h3, eq_toU256] | rw [← h4, eq_toU256] | rw [← h7, eq_toU256] | rw [← h8, eq_toU256]
          | rw [← h9, eq_toU256] | rw [← h12, eq_toU256]
      · obtain ⟨a, b, d, r1, h1, h2, h3, h7, h5⟩ := map_cons3 hs.2.2
        obtain ⟨e, f, i, r2, rfl, h8, h9, h12, h13⟩ := map_cons3 h5
        refine ⟨a, b, Nat.toU256 v, d, e, f, i, r2, ?_, ?_, rfl, ?_, ?_, ?_, ?_, h9, h12, h13⟩
        · rw [Straight.pad_stack, h1]; rfl
        all_goals first
          | rw [← h3, eq_toU256] | rw [← h7, eq_toU256] | rw [← h8, eq_toU256]
          | rw [← h9, eq_toU256] | rw [← h12, eq_toU256]
    obtain ⟨xg, xt, xv, xi, xn, xo, xz, rest, hstk, et, ev, ei, en, eo, ez, eon, ezn, hrest⟩ := hstk
    obtain ⟨⟨f, hf⟩, bytes, hlen, hmem⟩ := msg_effects hstk h
    rw [ezn] at hlen
    rw [eon, show mb (padHiddenStack hidden s).machine.memory = F from hs.2.1] at hmem
    -- the reply's length
    obtain ⟨args, r', h1, h2, h3, h4⟩ := word_post rfl hst
    simp only [WordRow.context, Words.toList, List.nil_append] at h1 h2
    have base : Line t.world (upd F 0xc00 bytes) (f.toNat :: stk) (stripHiddenStack hidden t) :=
      ⟨rfl, hmem, by rw [strip_stack hidden t (f :: rest) hf, List.map_cons, hrest]⟩
    have top := line_post base ⟨h4, by rw [h3]⟩ (_ :: (f :: rest)) (by
      rw [h2, ← h1, Straight.pad_stack, strip_stack hidden t (f :: rest) hf]; rfl)
    simp only [List.map_cons, hrest] at top
    refine ⟨t.world, bytes, f.toNat, _, hlen, top, fun hf0 hr input hi hin => ?_⟩
    rw [← hmem, ← show (padHiddenStack hidden s).world = w from hs.1]
    refine ran_of_message (g := xg) (rest := rest ++ List.replicate hidden 0) ?_ ?_ h hf hf0 hr
    · rw [hstk, hi, et, ei, en, eo, ez]
      cases st
      · rw [ev]
      · rfl
    · rw [hi, show mb (padHiddenStack hidden s).machine.memory = F from hs.2.1]; exact hin

#assert_std_axioms line_msg return_out line_log line_sstore

end Dreggference.Evm.Wp
