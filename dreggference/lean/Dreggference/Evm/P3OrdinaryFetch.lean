-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3OrdinaryFront
import Jaune.MessageCall.StaticcallEffects

/-!
# The fetch of the ordinary tape

`P3NativeOrdinary.fetch addr size digest` copies `size` bytes of the book contract's reply to
memory `0x30000` by `STATICCALL`, stores the status word, requires a nonzero status and a reply
of `size` bytes, and requires that the Keccak-256 of the `size` bytes at `0x30000` is `digest`.

`fetch_spec` states what a receiver may rely on, whatever the code at `addr`: from an empty
stack, `fetch` either halts exceptionally or reverts, or continues on an empty stack with
memory whose `size` bytes from `0x30000` have Keccak-256 equal to `digest`. The call is
Jaune's `STATICCALL` as `runNextOpJaune` runs it (`MessageOp.step`, `enter`, `Frame.run`,
`settle`, `resume`); `NextOp.staticcall_run_effects` gives its stack effect on every fork.

The step lemmas: `run_of_cont` (a completed message instruction of the DSL evaluator is a
`NextOp.Run`), `line_staticcall`, `line_context` (`CALLVALUE`, `CALLDATASIZE`,
`RETURNDATASIZE`, `GAS`), `line_keccak`, and `need_some` (a `need` that continues saw a nonzero
word).
-/

namespace Dreggference.Evm.P3OrdinaryFetch
open Jaune Dreggference.Evm Dreggference.Evm.Straight
open Dreggference.Evm.ViewCall (HaltOk rd upd Keep word_post keccak_post read_rd)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken IsRevertOrHalt revertErr_halts)
open Dreggference.Evm.P3OrdinaryRun (hoare_ex)
set_option autoImplicit false

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop}

/-! ## The call -/

theorem resumeCaller_ok {rules : ForkRules} {child : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {t : Frame.State}
    (h : resumeCaller rules child p res = .ok t) :
    ∃ r, res = .ok r ∧ resume rules p child.checkpoint r = .ok (.ok t) := by
  cases res with
  | error f => cases h
  | ok r =>
    refine ⟨r, rfl, ?_⟩
    simp only [resumeCaller] at h
    split at h
    · cases h
    · cases h
    · rename_i e; cases h; exact e

theorem resumeCaller_err {rules : ForkRules} {child : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {out : Except Fault Frame.Exit}
    (h : resumeCaller rules child p res = .error out) :
    (∃ f, out = .error f) ∨ ∃ reason t, out = .ok (.halted reason t) := by
  cases res with
  | error f => cases h; exact .inl ⟨f, rfl⟩
  | ok r =>
    simp only [resumeCaller] at h
    split at h
    · cases h; exact .inl ⟨_, rfl⟩
    · cases h; exact .inr ⟨_, _, rfl⟩
    · cases h

/-- A message instruction that the DSL evaluator completes is a run of it: either it finished in
place, or a child frame returned a result and the caller resumed. -/
theorem run_of_cont {s t : Frame.State} {x : MessageOp}
    (h : runNextOpJaune ctx s (.message x) = .cont t) : NextOp.Run ctx s (.message x) t := by
  unfold runNextOpJaune at h
  cases hs : NextOp.step ⟨0, ctx, s⟩ (.message x) with
  | exit e => rw [hs] at h; cases h
  | next pc t' => rw [hs] at h; cases h; exact ⟨0, pc, .inl hs⟩
  | spawn child pending pc =>
    rw [hs] at h
    simp only at h
    split at h
    · cases h
    · rename_i t' hr
      cases h
      obtain ⟨r, hres, hresume⟩ := resumeCaller_ok hr
      refine ⟨0, pc, .inr ⟨child, pending, r, hs, ?_, hresume⟩⟩
      cases he : enter child with
      | done result =>
        rw [he] at hres
        cases hres
        exact .done he
      | run cr =>
        rw [he] at hres
        simp only [bind, Except.bind] at hres
        split at hres
        · cases hres
        · rename_i e he'
          unfold Frame.run at he'
          split at he'
          · rename_i x hx
            subst he'
            exact .run he hx hres
          · cases he'

/-- A message instruction that the DSL evaluator stops on halts exceptionally or faults. -/
theorem halt_of_message (hR : HaltOk R) (hE : ∀ e, R (.error e)) {s : Frame.State} {x : MessageOp}
    {out : Except Fault Frame.Exit} (h : runNextOpJaune ctx s (.message x) = .halt out) : R out := by
  unfold runNextOpJaune at h
  cases hs : NextOp.step ⟨0, ctx, s⟩ (.message x) with
  | exit e =>
    rw [hs] at h
    cases h
    simp only [NextOp.step] at hs
    cases ho : MessageOp.step ctx s x with
    | done r =>
      rw [ho] at hs
      cases r with
      | error p => obtain ⟨reason, t⟩ := p; cases hs; exact hR _ _
      | ok t => cases hs
    | spawn c p => rw [ho] at hs; cases hs
  | next pc t' => rw [hs] at h; cases h
  | spawn child pending pc =>
    rw [hs] at h
    simp only at h
    split at h
    · rename_i o hr
      cases h
      rcases resumeCaller_err hr with ⟨f, rfl⟩ | ⟨reason, t, rfl⟩
      · exact hE f
      · exact hR _ _
    · cases h

/-- `STATICCALL` consumes its six operands and pushes one status word; world and memory may
change. -/
theorem line_staticcall (hR : HaltOk R) (hE : ∀ e, R (.error e)) {w : World} {F : Nat → UInt8}
    (g a i n o z : Nat) :
    EvmHoare fns ctx rank hidden (Line w F [g, a, i, n, o, z])
      (fun t => ∃ w' F' f, Line w' F' [f] t) R (.prim (.coreOp 0xfa)) := by
  intro s hs
  have hdec : primOpToNextOp (.coreOp 0xfa) = some (.message .staticcall) := by decide
  obtain ⟨x1, x2, x3, r1, hl1, -, -, -, hr1⟩ := map_cons3 hs.2.2
  obtain ⟨x4, x5, x6, r2, hl2, -, -, -, hr2⟩ := map_cons3 hr1
  have hr2' : r2 = [] := List.map_eq_nil_iff.mp hr2
  subst hr2'
  subst hl2
  simp only [evalStmt, evalPrimOp, hdec]
  cases h : runNextOpJaune ctx (padHiddenStack hidden s) (.message .staticcall) with
  | halt out => exact halt_of_message hR hE h
  | cont t =>
    simp only
    have hpre : (padHiddenStack hidden s).stack =
        x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: List.replicate hidden 0 := by
      show (padHiddenStack hidden s).machine.stack = _
      rw [pad_stack, hl1]; rfl
    obtain ⟨⟨flag, hf⟩, -⟩ := NextOp.staticcall_run_effects hpre (run_of_cont h)
    refine ⟨t.world, mb t.machine.memory, flag.toNat, rfl, rfl, ?_⟩
    rw [strip_stack hidden t [flag] hf]
    rfl

/-! ## Words read from the context -/

/-- An instruction that pushes a word read from the context keeps world and memory. -/
theorem line_context (hR : HaltOk R) {b : UInt8} {op : PlainOp} {read : Word.View → U256}
    {cost : Nat} (hdec : primOpToNextOp (.coreOp b) = some (.plain op))
    (hf : PlainOp.family op = .word (WordRow.context cost read)) {w : World} {F : Nat → UInt8}
    (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (fun t => ∃ v, Line w F (v :: st) t) R
      (.prim (.coreOp b)) :=
  hoare_plainH hR hdec fun s hs s' hst => by
    obtain ⟨x, rest', hst', hout, hmem, hw⟩ := word_post hf hst
    simp only [WordRow.context, Words.toList, List.nil_append] at hst' hout
    rw [← hst', pad_stack] at hout
    have := line_post hs ⟨hw, by rw [hmem]⟩ (read _ :: s.machine.stack) (by rw [hout]; rfl)
    exact ⟨_, by simpa [hs.2.2] using this⟩

theorem line_callvalue (hR : HaltOk R) {w : World} {F : Nat → UInt8} (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (fun t => ∃ v, Line w F (v :: st) t) R
      EvmDsl.eCallvalue :=
  line_context hR (b := 0x34) (op := .callvalue) (by decide) rfl st

theorem line_calldatasize (hR : HaltOk R) {w : World} {F : Nat → UInt8} (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (fun t => ∃ v, Line w F (v :: st) t) R
      EvmDsl.eCalldataSize :=
  line_context hR (b := 0x36) (op := .calldatasize) (by decide) rfl st

theorem line_returndatasize (hR : HaltOk R) {w : World} {F : Nat → UInt8} (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (fun t => ∃ v, Line w F (v :: st) t) R
      EvmDsl.eReturndataSize :=
  line_context hR (b := 0x3d) (op := .returndatasize) (by decide) rfl st

theorem line_gas (hR : HaltOk R) {w : World} {F : Nat → UInt8} (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (fun t => ∃ v, Line w F (v :: st) t) R EvmDsl.eGas :=
  line_context hR (b := 0x5a) (op := .gas) (by decide) rfl st

/-- `KECCAK256` pushes the hash of the bytes it reads and keeps world and memory. -/
theorem line_keccak (hR : HaltOk R) {w : World} {F : Nat → UInt8} (a n : Nat) (r : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (a :: n :: r))
      (Line w F ((Bytes.keccak (rd F a n)).toNat :: r)) R (.prim (.coreOp 0x20)) :=
  hoare_plainH hR (op := .keccak256) (by decide) fun s hs s' hst => by
    obtain ⟨x, y, rest, hl, hx, hy, hr⟩ := map_cons2 hs.2.2
    obtain ⟨e, k⟩ := keccak_post hst (by rw [pad_stack, hl]; rfl)
    have := line_post hs k (_ :: rest) (by rw [e]; rfl)
    simp only [List.map_cons, hr] at this
    rwa [read_rd, hx, hy, show mb (padHiddenStack hidden s).machine.memory = F from hs.2.1] at this

/-! ## Existential words and `need` -/

/-- A `need` that continues saw a nonzero word. -/
theorem need_some (hR : HaltOk R) (hRev : ∀ o, IsRevertOrHalt o → R o) {w : World}
    {F : Nat → UInt8} {P : Nat → Prop} {x : EvmStmt}
    (hx : EvmHoare fns ctx rank hidden (Line w F []) (fun t => ∃ v, P v ∧ Line w F [v] t) R x) :
    EvmHoare fns ctx rank hidden (Line w F []) (fun t => ∃ v, P v ∧ v ≠ 0 ∧ Line w F [] t) R
      (P3NativeOrdinary.need x) := by
  have sQ : Stable (fun t => ∃ v, P v ∧ v ≠ 0 ∧ Line w F [] t) :=
    fun s t ⟨v, hp, hv, hs⟩ k e => ⟨v, hp, hv, line_stable w F [] s t hs k e⟩
  refine hoare_seq (M := Branch (fun t => ∃ v, P v ∧ v ≠ 0 ∧ Line w F [] t) (fun _ => True))
    (hoare_weaken (fun _ h => h) (fun t ⟨v, hp, ht⟩ => ?_) (fun _ h => h) hx)
    (hoare_if hR sQ (Tactics.hoare_skip fun _ h => h)
      (hoare_weaken (P := fun _ => True) (fun _ _ => trivial) (fun _ h => h.elim) hRev
        (revertErr_halts fns ctx rank hidden _)))
  exact P3OrdinaryRun.branch_of_line (Ib := fun t => ∃ v, P v ∧ v ≠ 0 ∧ Line w F [] t)
    (Q := fun _ => True) (fun hc u hu => ⟨v, hp, hc, hu⟩) (fun _ _ _ => trivial) ht

/-- A `need` that continues. -/
theorem need_any (hR : HaltOk R) (hRev : ∀ o, IsRevertOrHalt o → R o) {w : World}
    {F : Nat → UInt8} {x : EvmStmt}
    (hx : EvmHoare fns ctx rank hidden (Line w F []) (fun t => ∃ v, Line w F [v] t) R x) :
    EvmHoare fns ctx rank hidden (Line w F []) (Line w F []) R (P3NativeOrdinary.need x) :=
  hoare_weaken (fun _ h => h) (fun _ ⟨_, _, _, h⟩ => h) (fun _ h => h)
    (need_some (P := fun _ => True) hR hRev
      (hoare_weaken (fun _ h => h) (fun _ ⟨v, h⟩ => ⟨v, trivial, h⟩) (fun _ h => h) hx))

/-- A word expression built from a pushed constant, a context word and an `op` of two words. -/
theorem line_bin_ctx (hR : HaltOk R) {w : World} {F : Nat → UInt8} {op : UInt8} {k : Nat}
    {e : EvmStmt}
    (he : ∀ st, EvmHoare fns ctx rank hidden (Line w F st) (fun t => ∃ v, Line w F (v :: st) t) R e)
    (hop : ∀ a c st, ∃ v, pcore ctx.calldata op.toNat F (a :: c :: st) = some (F, v :: st))
    (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (fun t => ∃ v, Line w F (v :: st) t) R
      (EvmDsl.binOp op e (EvmDsl.pushNat k)) := by
  show EvmHoare _ _ _ _ _ _ _ (.seq (EvmDsl.pushNat k) (.seq e (.prim (.coreOp op))))
  refine hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata k F st)) (hoare_seq (he _) ?_)
  refine hoare_ex fun v => ?_
  obtain ⟨u, hu⟩ := hop v (k % 2 ^ 256) st
  exact hoare_weaken (fun _ h => h) (fun t h => ⟨u, h⟩) (fun _ h => h)
    (prun_sound hR (.prim (.coreOp op)) (σ := (F, u :: st)) hu)

/-! ## The fetch -/

theorem pcore_bin (cd : Bytes) (F : Nat → UInt8) (op : UInt8) (hop : op = 0x14 ∨ op = 0x16)
    (a c : Nat) (st : List Nat) : ∃ v, pcore cd op.toNat F (a :: c :: st) = some (F, v :: st) := by
  rcases hop with rfl | rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- `fetch_spec` from a state whose world, memory bytes and stack are known. -/
theorem fetch_line (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hRev : ∀ o, IsRevertOrHalt o → R o)
    (addr size digest : Nat) {w : World} {F : Nat → UInt8} :
    EvmHoare fns ctx rank hidden (Line w F [])
      (fun s => s.machine.stack = [] ∧
        (Bytes.keccak (rd (mb s.machine.memory) 0x30000 (size % 2 ^ 256))).toNat = digest % 2 ^ 256)
      R (P3NativeOrdinary.fetch addr size digest) := by
  show EvmHoare _ _ _ _ _ _ _ (.seq (EvmDsl.pushNat size) (.seq (EvmDsl.pushNat 0x30000)
    (.seq (EvmDsl.pushNat 0) (.seq (EvmDsl.pushNat 0) (.seq (EvmDsl.pushNat addr) (.seq EvmDsl.eGas
    (.seq (.prim (.coreOp 0xfa)) (.seq (EvmDsl.pushNat 0x400) (.seq (.prim (.coreOp 0x52))
    (.seq (P3NativeOrdinary.need (EvmDsl.eAnd (EvmDsl.eMload (EvmDsl.pushNat 0x400))
      (EvmDsl.eEq EvmDsl.eReturndataSize (EvmDsl.pushNat size))))
    (P3NativeOrdinary.need (EvmDsl.eEq (EvmDsl.eKeccakMem (EvmDsl.pushNat 0x30000)
      (EvmDsl.pushNat size)) (EvmDsl.pushNat digest)))))))))))))
  refine hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata size F []))
    (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata 0x30000 F _))
    (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata 0 F _))
    (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata 0 F _))
    (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata addr F _))
    (hoare_seq (line_gas hR _) (hoare_seq (hoare_ex fun g => line_staticcall hR hE g _ _ _ _ _)
    (hoare_ex fun w1 => hoare_ex fun F1 => hoare_ex fun f => ?_)))))))
  refine hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata 0x400 F1 _))
    (hoare_seq (prun_sound hR (.prim (.coreOp 0x52)) (σ := (upd F1 0x400 (Nat.toU256 f).toBytes, []))
      rfl) ?_)
  refine hoare_seq (need_any hR hRev ?_) ?_
  · -- `eAnd (ld pos) (eEq eReturndataSize (c size))`
    show EvmHoare _ _ _ _ _ _ _ (.seq (EvmDsl.binOp 0x14 EvmDsl.eReturndataSize (EvmDsl.pushNat size))
      (.seq (EvmDsl.eMload (EvmDsl.pushNat 0x400)) (.prim (.coreOp 0x16))))
    refine hoare_seq (line_bin_ctx hR (fun st => line_returndatasize hR st)
      (fun a c st => pcore_bin ctx.calldata _ 0x14 (.inl rfl) a c st) []) (hoare_ex fun v => ?_)
    refine hoare_seq (prun_sound hR _ (σ := (upd F1 0x400 (Nat.toU256 f).toBytes,
      [P3OrdinaryRun.val (upd F1 0x400 (Nat.toU256 f).toBytes) (0x400 % 2 ^ 256), v])) ?_) ?_
    · simp only [EvmDsl.eMload, EvmDsl.unOp, prun, prun_pushNat, Option.bind_some]; rfl
    · exact hoare_weaken (fun _ h => h) (fun t h => ⟨_, h⟩) (fun _ h => h)
        (prun_sound hR (.prim (.coreOp 0x16)) (σ := (upd F1 0x400 (Nat.toU256 f).toBytes,
          [P3OrdinaryRun.val (upd F1 0x400 (Nat.toU256 f).toBytes) (0x400 % 2 ^ 256) &&& v])) rfl)
  · -- the digest check
    have e3 : (0x30000 : Nat) % 2 ^ 256 = 0x30000 := by decide
    refine hoare_weaken (fun _ h => h) (fun t ⟨v, hv, hv0, ht⟩ => ⟨List.map_eq_nil_iff.mp ht.2.2, ?_⟩) (fun _ h => h)
      (need_some (P := fun v => v = if (Bytes.keccak (rd (upd F1 0x400 (Nat.toU256 f).toBytes)
        0x30000 (size % 2 ^ 256))).toNat = digest % 2 ^ 256 then 1 else 0) hR hRev ?keccak)
    case keccak =>
      show EvmHoare _ _ _ _ _ _ _ (.seq (EvmDsl.pushNat digest) (.seq (.seq (EvmDsl.pushNat size)
        (.seq (EvmDsl.pushNat 0x30000) (.prim (.coreOp 0x20)))) (.prim (.coreOp 0x14))))
      refine hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata digest _ []))
        (hoare_seq (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata size _ _))
          (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata 0x30000 _ _))
            (line_keccak hR _ _ _))) ?_)
      rw [e3]
      exact hoare_weaken (fun _ h => h) (fun t h => ⟨_, rfl, h⟩) (fun _ h => h)
        (prun_sound hR (.prim (.coreOp 0x14)) (σ := (upd F1 0x400 (Nat.toU256 f).toBytes,
          [if (Bytes.keccak (rd (upd F1 0x400 (Nat.toU256 f).toBytes) 0x30000 (size % 2 ^ 256))).toNat =
            digest % 2 ^ 256 then 1 else 0])) rfl)
    rw [ht.2.1]
    subst hv
    split at hv0
    · assumption
    · exact absurd rfl hv0

/-- **The fetch**, whatever the code at `addr`: from an empty stack, `fetch addr size digest`
either halts exceptionally or reverts, or continues on an empty stack with memory whose `size`
bytes from `0x30000` have Keccak-256 equal to `digest` (as words). -/
theorem fetch_spec (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hRev : ∀ o, IsRevertOrHalt o → R o)
    (addr size digest : Nat) :
    EvmHoare fns ctx rank hidden (fun s => s.machine.stack = [])
      (fun s => s.machine.stack = [] ∧
        (Bytes.keccak (rd (mb s.machine.memory) 0x30000 (size % 2 ^ 256))).toNat = digest % 2 ^ 256)
      R (P3NativeOrdinary.fetch addr size digest) :=
  fun s hs => fetch_line hR hE hRev addr size digest (w := s.world) (F := mb s.machine.memory) s
    ⟨rfl, rfl, by rw [hs]; rfl⟩

#assert_std_axioms fetch_spec line_staticcall need_some

end Dreggference.Evm.P3OrdinaryFetch
