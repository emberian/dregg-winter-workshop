-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.VaultViewCall
import Dreggference.Evm.SymWord
import Dreggference.Evm.ChainGuard

/-!
# Straight-line EvmDsl code as a function of naturals

`prun cd stmt (F, st)` runs a statement made of `seq`, `skip` and the primitive
operations below over a byte memory `F` and a stack of naturals. `prun_sound`
states that `evalStmt` of the same statement, at every hidden stack depth and
from every frame state whose world is `w`, whose memory bytes are `F` and whose
local stack reads `st`, either halts exceptionally or continues with world `w`,
memory bytes `F'` and stack `st'`, where `prun` returned `(F', st')`. The
operations are the pushes, `DUP`, `SWAP`, `POP`, `ADD`, `MUL`, `SUB`, `DIV`,
`MOD`, `ADDMOD`, `MULMOD`, `LT`, `GT`, `EQ`, `ISZERO`, `AND`, `OR`, `XOR`, `SHL`,
`SHR`, `KECCAK256`, `CALLDATALOAD`, `CALLDATASIZE`, `CALLDATACOPY`, `MLOAD`,
`MSTORE`, `MSTORE8` and `MCOPY`; any other statement makes `prun` return `none`.
`CALLVALUE` reads the context rather than the call data, so it is not in `prun`;
`line_callvalue_eq` gives its exact word. Since `prun` is a
plain recursive function, a run over symbolic words reduces by unfolding, so a
fixed straight-line routine gets its exact word-level meaning by `rfl`.

`hoare_callFn` carries a statement about a subroutine body (run on an empty
local stack, as `evalStmt` runs it) to the `callFn` that calls it: the caller's
stack comes back as it was.
-/

namespace Dreggference.Evm.Straight
open Jaune Dreggference.Evm Dreggference.Evm.ViewCall
open Dreggference.Evm.Tactics (EvmHoare)
set_option autoImplicit false

/-- World, every memory byte, and the local stack read as naturals. -/
def Line (w : World) (F : Nat → UInt8) (st : List Nat) (s : Frame.State) : Prop :=
  s.world = w ∧ mb s.machine.memory = F ∧ s.machine.stack.map U256.toNat = st

/-! ## Hidden stack words -/

theorem pad_stack (h : Nat) (s : Frame.State) :
    (padHiddenStack h s).machine.stack = s.machine.stack ++ List.replicate h 0 := rfl

theorem pad_keep (h : Nat) (s : Frame.State) : Keep s (padHiddenStack h s) := ⟨rfl, rfl⟩

theorem strip_stack (h : Nat) (s : Frame.State) (l : List U256)
    (hs : s.machine.stack = l ++ List.replicate h 0) :
    (stripHiddenStack h s).machine.stack = l := by
  unfold stripHiddenStack
  rw [setStateStack_stack, hs, List.length_append, List.length_replicate, Nat.add_sub_cancel,
    List.take_left]

theorem strip_keep (h : Nat) (s : Frame.State) : Keep s (stripHiddenStack h s) := ⟨rfl, rfl⟩

/-- A step that kept world and memory and left `l` above the hidden words. -/
theorem line_post {w : World} {F : Nat → UInt8} {st : List Nat} {h : Nat} {s s' : Frame.State}
    (hs : Line w F st s) (k : Keep (padHiddenStack h s) s') (l : List U256)
    (e : s'.machine.stack = l ++ List.replicate h 0) :
    Line w F (l.map U256.toNat) (stripHiddenStack h s') :=
  ⟨(k.trans (strip_keep h s')).1.trans hs.1, (k.trans (strip_keep h s')).2.trans hs.2.1,
    by rw [strip_stack h s' l e]⟩

theorem stack_of_line {w : World} {F : Nat → UInt8} {st : List Nat} {s : Frame.State}
    (hs : Line w F st s) : s.machine.stack.map U256.toNat = st := hs.2.2

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop}

theorem hoare_plainH {P Q : Frame.State → Prop} (hR : HaltOk R)
    {b : UInt8} {op : PlainOp} (hdec : primOpToNextOp (.coreOp b) = some (.plain op))
    (h : ∀ s, P s → ∀ s', PlainOp.stepCore 0 ctx (padHiddenStack hidden s) op = .ok s' →
      Q (stripHiddenStack hidden s')) :
    EvmHoare fns ctx rank hidden P Q R (.prim (.coreOp b)) := by
  intro s hs
  simp only [evalStmt, evalPrimOp, hdec, runNextOpJaune, NextOp.step, PlainOp.step]
  cases hst : PlainOp.stepCore 0 ctx (padHiddenStack hidden s) op with
  | error e => obtain ⟨r, t⟩ := e; simp only [Step.ofHalt]; exact hR r t
  | ok s' => simp only [Step.ofHalt]; exact h s hs s' hst

theorem hoare_pushH {P Q : Frame.State → Prop} (hR : HaltOk R)
    {bs : List UInt8} (h1 : 1 ≤ bs.length) (h32 : bs.length ≤ 32)
    (h : ∀ s, P s → ∀ s', s'.machine.stack = Bytes.toU256 bs :: (padHiddenStack hidden s).machine.stack →
      Keep (padHiddenStack hidden s) s' → Q (stripHiddenStack hidden s')) :
    EvmHoare fns ctx rank hidden P Q R (.prim (.pushBytes bs)) := by
  intro s hs
  have hdec : primOpToNextOp (.pushBytes bs) = some (.push bs h32) := by
    simp [primOpToNextOp, h1, h32]
  simp only [evalStmt, evalPrimOp, hdec, runNextOpJaune, NextOp.step, Family.step,
    Frame.State.liftMachine]
  cases hm : (NextOp.pushRow bs).step ctx.block.rules.opcodes ⟨0, ctx⟩
      (padHiddenStack hidden s).machine with
  | error e => obtain ⟨r, m⟩ := e; simp only [Step.ofHalt]; exact hR _ _
  | ok m =>
    simp only [Step.ofHalt]
    obtain ⟨_, args, rest, hst, _, hout, hmem, _⟩ := WordRow.step_ok hm
    simp only [NextOp.pushRow, Words.toList, List.nil_append] at hst hout
    refine h s hs _ ?_ ⟨rfl, ?_⟩
    · show m.stack = _
      rw [hout, hst]
    · show mb m.memory = mb (padHiddenStack hidden s).machine.memory
      rw [hmem]

theorem hoare_push0H {P Q : Frame.State → Prop} (hR : HaltOk R)
    (h : ∀ s, P s → ∀ s', s'.machine.stack = 0 :: (padHiddenStack hidden s).machine.stack →
      Keep (padHiddenStack hidden s) s' → Q (stripHiddenStack hidden s')) :
    EvmHoare fns ctx rank hidden P Q R (.prim (.coreOp 0x5f)) := by
  intro s hs
  have hdec : primOpToNextOp (.coreOp 0x5f) = some (.push [] (by decide)) := rfl
  simp only [evalStmt, evalPrimOp, hdec, runNextOpJaune, NextOp.step, Family.step,
    Frame.State.liftMachine]
  cases hm : (NextOp.pushRow []).step ctx.block.rules.opcodes ⟨0, ctx⟩
      (padHiddenStack hidden s).machine with
  | error e => obtain ⟨r, m⟩ := e; simp only [Step.ofHalt]; exact hR _ _
  | ok m =>
    simp only [Step.ofHalt]
    obtain ⟨_, args, rest, hst, _, hout, hmem, _⟩ := WordRow.step_ok hm
    simp only [NextOp.pushRow, Words.toList, List.nil_append] at hst hout
    refine h s hs _ ?_ ⟨rfl, ?_⟩
    · show m.stack = _
      rw [hout, hst]; rfl
    · show mb m.memory = mb (padHiddenStack hidden s).machine.memory
      rw [hmem]

/-! ## Shuffles -/

theorem shuffle_ok {s s' : Frame.State} {op : PlainOp} {row : ShuffleRow}
    (hf : PlainOp.family op = .shuffle row) (h : PlainOp.stepCore 0 ctx s op = .ok s') :
    ∃ sh stack, row.shuffle = some sh ∧ sh.apply s.machine.stack = some stack ∧
      s'.machine.stack = stack ∧ Keep s s' := by
  unfold PlainOp.stepCore at h
  rw [hf] at h
  simp only [Family.step, Frame.State.liftMachine] at h
  split at h
  · cases h
  · rename_i m hm
    cases h
    obtain ⟨_, _, sh, stack, hsh, hap, _, rfl⟩ := ShuffleRow.step_ok hm
    exact ⟨sh, stack, hsh, hap, rfl, rfl, rfl⟩

theorem getElem?_append_rep (l : List U256) (h k : Nat) (hk : k < l.length) :
    (l ++ List.replicate h 0)[k]? = l[k]? := by
  rw [List.getElem?_append_left hk]

theorem swap_append (l pad : List U256) (k : Nat) (hk : k + 1 < l.length) :
    List.swap (l ++ pad) k = (List.swap l k).map (· ++ pad) := by
  match l, hk with
  | x :: xs, hk =>
    simp only [List.cons_append, List.swap]
    have hk' : k < xs.length := by simp at hk; omega
    rw [List.getElem?_append_left hk', List.getElem?_eq_getElem hk']
    simp [List.set_append_left _ _ hk']

theorem map_cons1 {l : List U256} {a : Nat} {r : List Nat} (h : l.map U256.toNat = a :: r) :
    ∃ x rest, l = x :: rest ∧ x.toNat = a ∧ rest.map U256.toNat = r := by
  match l, h with
  | x :: rest, h => injection h with h1 h2; exact ⟨x, rest, rfl, h1, h2⟩

theorem map_cons2 {l : List U256} {a b : Nat} {r : List Nat} (h : l.map U256.toNat = a :: b :: r) :
    ∃ x y rest, l = x :: y :: rest ∧ x.toNat = a ∧ y.toNat = b ∧ rest.map U256.toNat = r := by
  match l, h with
  | x :: y :: rest, h =>
    injection h with h1 h2; injection h2 with h2 h3; exact ⟨x, y, rest, rfl, h1, h2, h3⟩

theorem map_cons3 {l : List U256} {a b c : Nat} {r : List Nat}
    (h : l.map U256.toNat = a :: b :: c :: r) :
    ∃ x y z rest, l = x :: y :: z :: rest ∧ x.toNat = a ∧ y.toNat = b ∧ z.toNat = c ∧
      rest.map U256.toNat = r := by
  match l, h with
  | x :: y :: z :: rest, h =>
    injection h with h1 h2; injection h2 with h2 h3; injection h3 with h3 h4
    exact ⟨x, y, z, rest, rfl, h1, h2, h3, h4⟩

variable {w : World} {F : Nat → UInt8}

/-- A word operation of arity two whose result is `f` of the two popped words. -/
theorem line_binary (hR : HaltOk R) {b : UInt8} {op : PlainOp} (hdec : primOpToNextOp (.coreOp b) = some (.plain op))
    {av : OpcodeRules → Bool} {f : U256 → U256 → U256} {cost : Nat}
    (hf : PlainOp.family op = .word { WordRow.binary f cost with available := av })
    {g : Nat → Nat → Nat} (hg : ∀ x y : U256, (f x y).toNat = g x.toNat y.toNat)
    (a c : Nat) (r : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (a :: c :: r)) (Line w F (g a c :: r)) R (.prim (.coreOp b)) :=
  hoare_plainH hR hdec fun s hs s' hst => by
    obtain ⟨x, y, rest, hl, hx, hy, hr⟩ := map_cons2 hs.2.2
    obtain ⟨⟨x', y'⟩, rest', hst', hout, hmem, hw⟩ := word_post hf hst
    simp only [WordRow.binary, Words.toList] at hst' hout
    rw [pad_stack, hl] at hst'
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst'
    obtain ⟨rfl, rfl, rfl⟩ := hst'
    have := line_post hs ⟨hw, by rw [hmem]⟩ (f x y :: rest) hout
    simpa [hg, hx, hy, hr] using this

theorem line_ternary (hR : HaltOk R) {b : UInt8} {op : PlainOp}
    (hdec : primOpToNextOp (.coreOp b) = some (.plain op))
    {f : U256 → U256 → U256 → U256} {cost : Nat}
    (hf : PlainOp.family op = .word (WordRow.ternary f cost))
    {g : Nat → Nat → Nat → Nat} (hg : ∀ x y z : U256, (f x y z).toNat = g x.toNat y.toNat z.toNat)
    (a c d : Nat) (r : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (a :: c :: d :: r)) (Line w F (g a c d :: r)) R
      (.prim (.coreOp b)) :=
  hoare_plainH hR hdec fun s hs s' hst => by
    obtain ⟨x, y, z, rest, hl, hx, hy, hz, hr⟩ := map_cons3 hs.2.2
    obtain ⟨⟨x', y', z'⟩, rest', hst', hout, hmem, hw⟩ := word_post hf hst
    simp only [WordRow.ternary, Words.toList] at hst' hout
    rw [pad_stack, hl] at hst'
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hst'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hst'
    have := line_post hs ⟨hw, by rw [hmem]⟩ (f x y z :: rest) hout
    simpa [hg, hx, hy, hz, hr] using this

theorem line_unary (hR : HaltOk R) {b : UInt8} {op : PlainOp}
    (hdec : primOpToNextOp (.coreOp b) = some (.plain op))
    {res : U256 → Word.View → U256} {cost : Nat}
    (hf : PlainOp.family op = .word { arity := 1, cost := fun _ => cost, result := some res })
    {g : Nat → Nat} (hg : ∀ (x : U256) (pc : Nat) (ms : Nat) (rd : Bytes) (gl : Nat),
      (res x ⟨⟨pc, ctx⟩, ms, rd, gl⟩).toNat = g x.toNat)
    (a : Nat) (r : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (a :: r)) (Line w F (g a :: r)) R (.prim (.coreOp b)) :=
  hoare_plainH hR hdec fun s hs s' hst => by
    obtain ⟨x, rest, hl, hx, hr⟩ := map_cons1 hs.2.2
    obtain ⟨x', rest', hst', hout, hmem, hw⟩ := word_post hf hst
    simp only [Words.toList] at hst' hout
    rw [pad_stack, hl] at hst'
    simp only [List.cons_append] at hst'
    have e : x :: (rest ++ List.replicate hidden 0) = (x' : U256) :: rest' := hst'
    injection e with e1 e2
    subst e1; subst e2
    have := line_post hs ⟨hw, by rw [hmem]⟩ (res x _ :: rest) hout
    simpa [hg, hx, hr] using this

theorem line_pop (hR : HaltOk R) (a : Nat) (r : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (a :: r)) (Line w F r) R (.prim (.coreOp 0x50)) :=
  hoare_plainH hR (op := .pop) (by decide) fun s hs s' hst => by
    obtain ⟨x, rest, hl, hx, hr⟩ := map_cons1 hs.2.2
    obtain ⟨x', rest', hst', hout, hmem, hw⟩ := word_post rfl hst
    simp only [Words.toList] at hst' hout
    rw [pad_stack, hl] at hst'
    simp only [List.cons_append] at hst'
    have e : x :: (rest ++ List.replicate hidden 0) = (x' : U256) :: rest' := hst'
    injection e with e1 e2
    subst e1; subst e2
    have := line_post hs ⟨hw, by rw [hmem]⟩ rest hout
    simpa [hr] using this

theorem line_mload (hR : HaltOk R) (a : Nat) (r : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (a :: r))
      (Line w F (Bytes.toNat (rd F a 32) :: r)) R (.prim (.coreOp 0x51)) :=
  hoare_plainH hR (op := .mload) (by decide) fun s hs s' hst => by
    obtain ⟨x, rest, hl, hx, hr⟩ := map_cons1 hs.2.2
    obtain ⟨e, k⟩ := mload_post hst (by rw [pad_stack, hl]; rfl)
    have := line_post hs k (_ :: rest) (by rw [e]; rfl)
    simp only [List.map_cons, hr] at this
    rwa [read_rd, Sym.Bytes.toU256_toNat _ (by simp [rd]), hx,
      show mb (padHiddenStack hidden s).machine.memory = F from hs.2.1] at this

theorem line_mstore (hR : HaltOk R) (a v : Nat) (r : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (a :: v :: r))
      (Line w (upd F a (Nat.toU256 v).toBytes) r) R (.prim (.coreOp 0x52)) :=
  hoare_plainH hR (op := .mstore) (by decide) fun s hs s' hst => by
    obtain ⟨x, y, rest, hl, hx, hy, hr⟩ := map_cons2 hs.2.2
    obtain ⟨e, hw, hm⟩ := mstore_post hst (by rw [pad_stack, hl]; rfl)
    refine ⟨hw.trans hs.1, ?_, ?_⟩
    · show mb s'.machine.memory = _
      rw [hm, mb_write', show mb (padHiddenStack hidden s).machine.memory = F from hs.2.1, hx, ← hy,
        ← Sym.eq_toU256_toNat]
    · rw [strip_stack hidden s' rest e, hr]

theorem line_push (hR : HaltOk R) {bs : List UInt8} (h1 : 1 ≤ bs.length) (h32 : bs.length ≤ 32)
    (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w F (Bytes.toNat bs :: st)) R
      (.prim (.pushBytes bs)) :=
  hoare_pushH hR h1 h32 fun s hs s' e k => by
    have := line_post hs k (Bytes.toU256 bs :: s.machine.stack) (by rw [e, pad_stack]; rfl)
    simpa [Sym.Bytes.toU256_toNat bs h32, hs.2.2] using this

theorem line_push0 (hR : HaltOk R) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w F (0 :: st)) R (.prim (.coreOp 0x5f)) :=
  hoare_push0H hR fun s hs s' e k => by
    have := line_post hs k (0 :: s.machine.stack) (by rw [e, pad_stack]; rfl)
    simpa [hs.2.2, U256.toNat_zero] using this

theorem line_dup (hR : HaltOk R) {b : UInt8} {k : Fin 16}
    (hdec : primOpToNextOp (.coreOp b) = some (.plain (.dup k)))
    {st : List Nat} {v : Nat} (hv : st[k.val]? = some v) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w F (v :: st)) R (.prim (.coreOp b)) :=
  hoare_plainH hR hdec fun s hs s' hst => by
    obtain ⟨sh, stack, hsh, hap, e, kp⟩ := shuffle_ok rfl hst
    simp only [Option.some.injEq] at hsh
    subst hsh
    have hl := hs.2.2
    have hk : k.val < s.machine.stack.length := by
      have := (List.getElem?_eq_some_iff.mp hv).1
      rw [← hl, List.length_map] at this; exact this
    simp only [Shuffle.apply, pad_stack, getElem?_append_rep _ _ _ hk,
      List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at hap
    have := line_post hs kp (s.machine.stack[k.val] :: s.machine.stack) (by rw [e, ← hap]; rfl)
    have hv' : (s.machine.stack[k.val]).toNat = v := by
      rw [← hl, List.getElem?_map, List.getElem?_eq_getElem hk] at hv
      simpa using hv
    simpa [hv', hl] using this

theorem swap_map {α β : Type} (f : α → β) (l : List α) (k : Nat) :
    List.swap (l.map f) k = (List.swap l k).map (List.map f) := by
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [List.map_cons, List.swap, List.getElem?_map]
    cases xs[k]? <;> simp [List.map_set]

theorem line_swap (hR : HaltOk R) {b : UInt8} {k : Fin 16}
    (hdec : primOpToNextOp (.coreOp b) = some (.plain (.swap k)))
    {st st' : List Nat} (hv : List.swap st k.val = some st') :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w F st') R (.prim (.coreOp b)) :=
  hoare_plainH hR hdec fun s hs s' hst => by
    obtain ⟨sh, stack, hsh, hap, e, kp⟩ := shuffle_ok rfl hst
    simp only [Option.some.injEq] at hsh
    subst hsh
    have hl := hs.2.2
    rw [← hl, swap_map] at hv
    obtain ⟨l', hl', hm⟩ := Option.map_eq_some_iff.mp hv
    have hk : k.val + 1 < s.machine.stack.length := by
      match hs' : s.machine.stack, hl' with
      | x :: xs, hl' =>
        simp only [List.swap] at hl'
        cases hx : xs[k.val]? with
        | none => rw [hx] at hl'; cases hl'
        | some y => have := (List.getElem?_eq_some_iff.mp hx).1; simp; omega
    simp only [Shuffle.apply, pad_stack, swap_append _ _ _ hk, hl', Option.map_some,
      Option.some.injEq] at hap
    have := line_post hs kp l' (by rw [e, ← hap])
    rwa [hm] at this

/-! ## The interpreter -/

/-- Memory bytes and a stack of naturals. -/
abbrev PS := (Nat → UInt8) × List Nat

/-- One primitive with opcode `n` (`n = b.toNat`), over call data `cd`. -/
def pcore (cd : Bytes) (n : Nat) (F : Nat → UInt8) (st : List Nat) : Option PS :=
  if 0x80 ≤ n ∧ n < 0x90 then (st[n - 0x80]?).map fun v => (F, v :: st)
  else if 0x90 ≤ n ∧ n < 0xa0 then (List.swap st (n - 0x90)).map fun st' => (F, st')
  else match n, st with
  | 0x5f, r => some (F, 0 :: r)
  | 0x01, a :: c :: r => some (F, (a + c) % 2 ^ 256 :: r)
  | 0x02, a :: c :: r => some (F, (a * c) % 2 ^ 256 :: r)
  | 0x03, a :: c :: r => some (F, (2 ^ 256 + a - c) % 2 ^ 256 :: r)
  | 0x04, a :: c :: r => some (F, a / c :: r)
  | 0x06, a :: c :: r => some (F, (if c = 0 then 0 else a % c) :: r)
  | 0x08, a :: c :: m :: r => some (F, (if m = 0 then 0 else (a + c) % m) :: r)
  | 0x09, a :: c :: m :: r => some (F, (if m = 0 then 0 else a * c % m) :: r)
  | 0x10, a :: c :: r => some (F, (if a < c then 1 else 0) :: r)
  | 0x11, a :: c :: r => some (F, (if c < a then 1 else 0) :: r)
  | 0x14, a :: c :: r => some (F, (if a = c then 1 else 0) :: r)
  | 0x15, a :: r => some (F, (if a = 0 then 1 else 0) :: r)
  | 0x16, a :: c :: r => some (F, (a &&& c) :: r)
  | 0x17, a :: c :: r => some (F, (a ||| c) :: r)
  | 0x18, a :: c :: r => some (F, (a ^^^ c) :: r)
  | 0x1b, a :: c :: r => some (F, (c <<< a) % 2 ^ 256 :: r)
  | 0x1c, a :: c :: r => some (F, (c >>> a) :: r)
  | 0x20, a :: c :: r => some (F, (Bytes.keccak (rd F a c)).toNat :: r)
  | 0x35, a :: r => some (F, Bytes.toNat (cd.sliceD a 32 0) :: r)
  | 0x36, r => some (F, cd.length % 2 ^ 256 :: r)
  | 0x37, d :: o :: n :: r => some (upd F d (cd.sliceD o n 0), r)
  | 0x50, _ :: r => some (F, r)
  | 0x51, a :: r => some (F, Bytes.toNat (rd F a 32) :: r)
  | 0x52, a :: v :: r => some (upd F a (Nat.toU256 v).toBytes, r)
  | 0x53, a :: v :: r => some (upd F a [UInt8.ofNat v], r)
  | 0x5e, d :: o :: n :: r => some (upd F d (rd F o n), r)
  | _, _ => none

def pstep (cd : Bytes) : PrimOp → PS → Option PS
  | .pushBytes bs, (F, st) =>
    if 1 ≤ bs.length ∧ bs.length ≤ 32 then some (F, Bytes.toNat bs :: st) else none
  | .coreOp b, (F, st) => pcore cd b.toNat F st

/-- Straight-line statements; anything else is `none`. -/
def prun (cd : Bytes) : EvmStmt → PS → Option PS
  | .skip, σ => some σ
  | .prim p, σ => pstep cd p σ
  | .seq a b, σ => (prun cd a σ).bind (prun cd b)
  | _, _ => none

theorem dup_dec : ∀ k : Fin 16,
    primOpToNextOp (.coreOp (UInt8.ofNat (0x80 + k.val))) = some (.plain (.dup k)) := by
  decide +kernel

theorem swap_dec : ∀ k : Fin 16,
    primOpToNextOp (.coreOp (UInt8.ofNat (0x90 + k.val))) = some (.plain (.swap k)) := by
  decide +kernel

theorem u8_eq {b : UInt8} {n : Nat} (h : b.toNat = n) : b = UInt8.ofNat n := by
  rw [← h]; exact (UInt8.ofNat_toNat).symm

theorem ltCheck_toNat (x y : U256) :
    (U256.ltCheck x y).toNat = if x.toNat < y.toNat then 1 else 0 := by
  unfold U256.ltCheck
  by_cases h : x < y
  · rw [ite_eq_left h, ite_eq_left (U256.lt_iff_toNat_lt_toNat.mp h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun e => h (U256.lt_iff_toNat_lt_toNat.mpr e))]; rfl

theorem gtCheck_toNat (x y : U256) :
    (U256.gtCheck x y).toNat = if y.toNat < x.toNat then 1 else 0 := by
  unfold U256.gtCheck
  by_cases h : y < x
  · rw [ite_eq_left h, ite_eq_left (U256.lt_iff_toNat_lt_toNat.mp h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun e => h (U256.lt_iff_toNat_lt_toNat.mpr e))]; rfl

theorem eqCheck_toNat (x y : U256) :
    (U256.eqCheck x y).toNat = if x.toNat = y.toNat then 1 else 0 := by
  unfold U256.eqCheck
  by_cases h : x = y
  · rw [ite_eq_left h, ite_eq_left (congrArg U256.toNat h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun e => h (U256.toNat_inj _ _ e))]; rfl

theorem mulmod_toNat (x y z : U256) :
    (U256.mulmod x y z).toNat = if z.toNat = 0 then 0 else x.toNat * y.toNat % z.toNat := by
  by_cases h : z = 0
  · subst h; rw [U256.mulmod, ite_eq_left rfl]; rfl
  · rw [U256.toNat_mulmod h, ite_eq_right (U256.toNat_ne_zero h)]

theorem div_toNat (x y : U256) : (x / y).toNat = x.toNat / y.toNat := by
  by_cases hy : y = 0
  · subst hy
    show (U256.divMod x 0).fst.toNat = _
    rw [U256.divMod, ite_eq_left rfl, U256.toNat_zero, Nat.div_zero]
  · exact U256.toNat_div hy

theorem mod_toNat (x y : U256) :
    (x % y).toNat = if y.toNat = 0 then 0 else x.toNat % y.toNat := by
  by_cases hy : y = 0
  · subst hy
    show (U256.divMod x 0).snd.toNat = _
    rw [U256.divMod, ite_eq_left rfl, U256.toNat_zero, ite_eq_left rfl]
  · rw [U256.toNat_mod hy, ite_eq_right (U256.toNat_ne_zero hy)]

theorem addmod_toNat (x y z : U256) :
    (U256.addmod x y z).toNat = if z.toNat = 0 then 0 else (x.toNat + y.toNat) % z.toNat := by
  by_cases h : z = 0
  · subst h; rw [U256.addmod, ite_eq_left rfl]; rfl
  · rw [U256.toNat_addmod h, ite_eq_right (U256.toNat_ne_zero h)]

/-- The byte `MSTORE8` writes is the word's low byte. -/
theorem mstore8_byte (y : U256) : (y : U128 × U128).2.2.toUInt8 = UInt8.ofNat y.toNat := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8]
  show _ = ((Prod.fst (y : U128 × U128)).toNat <<< 128 ||| U128.toNat (Prod.snd (y : U128 × U128))) % 2 ^ 8
  unfold U128.toNat
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : i < 8
  · simp [h, show ¬ (128 ≤ i) by omega, show ¬ (64 ≤ i) by omega]
  · simp [h]

/-- A word read from the context (`CALLVALUE`, `CALLDATASIZE`, ...): it pushes `n` and keeps world
and memory. -/
theorem line_context_eq (hR : HaltOk R) {b : UInt8} {op : PlainOp} {read : Word.View → U256}
    {cost : Nat} (hdec : primOpToNextOp (.coreOp b) = some (.plain op))
    (hf : PlainOp.family op = .word (WordRow.context cost read)) {n : Nat}
    (hn : ∀ (pc ms : Nat) (rd : Bytes) (gl : Nat), (read ⟨⟨pc, ctx⟩, ms, rd, gl⟩).toNat = n)
    (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w F (n :: st)) R (.prim (.coreOp b)) :=
  hoare_plainH hR hdec fun s hs s' hst => by
    obtain ⟨x, rest', hst', hout, hmem, hw⟩ := word_post hf hst
    simp only [WordRow.context, Words.toList, List.nil_append] at hst' hout
    rw [← hst', pad_stack] at hout
    have := line_post hs ⟨hw, by rw [hmem]⟩ (read _ :: s.machine.stack) (by rw [hout]; rfl)
    simpa [hs.2.2, hn] using this

/-- `CALLVALUE` pushes the call's value. -/
theorem line_callvalue_eq (hR : HaltOk R) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w F (ctx.value.toNat :: st)) R
      (.prim (.coreOp 0x34)) :=
  line_context_eq hR (op := .callvalue) (by decide) rfl (fun _ _ _ _ => rfl) st

/-- `CALLDATASIZE` pushes the length of the call data. -/
theorem line_calldatasize_eq (hR : HaltOk R) (st : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w F (ctx.calldata.length % 2 ^ 256 :: st)) R
      (.prim (.coreOp 0x36)) :=
  line_context_eq hR (op := .calldatasize) (by decide) rfl
    (fun _ _ _ _ => by rw [U256.toNat_toU256]; rfl) st

/-- `MSTORE8` writes the low byte of `v` at `a` and keeps the world. -/
theorem line_mstore8 (hR : HaltOk R) (a v : Nat) (r : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (a :: v :: r)) (Line w (upd F a [UInt8.ofNat v]) r) R
      (.prim (.coreOp 0x53)) :=
  hoare_plainH hR (op := .mstore8) (by decide) fun s0 hs s' hst => by
    obtain ⟨x, y, rest, hl, hx, hy, hr⟩ := map_cons2 hs.2.2
    obtain ⟨m', hm, rfl⟩ := mem_ok rfl hst
    obtain ⟨_, ⟨a, b⟩, rest', pushed, hstk, _, happ, hout, _, _⟩ := MemoryRow.step_ok hm
    have e : x :: y :: (rest ++ List.replicate hidden 0) = (a : U256) :: (b : U256) :: rest' := by
      rw [← List.cons_append, ← List.cons_append, ← hl]; exact hstk
    injection e with e1 e2
    injection e2 with e2 e3
    subst e1; subst e2; subst e3
    simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
    obtain ⟨hmem, hp⟩ := happ
    subst hp
    refine ⟨hs.1, ?_, ?_⟩
    · show mb m'.memory = _
      rw [← hmem, mb_write', show mb (padHiddenStack hidden s0).machine.memory = F from hs.2.1, hx,
        mstore8_byte, hy]
    · rw [strip_stack hidden _ rest (by show m'.stack = _; rw [hout]; rfl), hr]

/-- `KECCAK256` pushes the hash of the bytes it reads and keeps world and memory. -/
theorem line_keccak256 (hR : HaltOk R) (a n : Nat) (r : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (a :: n :: r))
      (Line w F ((Bytes.keccak (rd F a n)).toNat :: r)) R (.prim (.coreOp 0x20)) :=
  hoare_plainH hR (op := .keccak256) (by decide) fun s hs s' hst => by
    obtain ⟨x, y, rest, hl, hx, hy, hr⟩ := map_cons2 hs.2.2
    obtain ⟨e, k⟩ := keccak_post hst (by rw [pad_stack, hl]; rfl)
    have := line_post hs k (_ :: rest) (by rw [e]; rfl)
    simp only [List.map_cons, hr] at this
    rwa [read_rd, hx, hy, show mb (padHiddenStack hidden s).machine.memory = F from hs.2.1] at this

/-- `MCOPY` copies `n` bytes from `o` to `d` and keeps the world. -/
theorem line_memcopy (hR : HaltOk R) (d o n : Nat) (r : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (d :: o :: n :: r)) (Line w (upd F d (rd F o n)) r) R
      (.prim (.coreOp 0x5e)) :=
  hoare_plainH hR (op := .mcopy) (by decide) fun s0 hs s' hst => by
    obtain ⟨x, y, z, rest, hl, hx, hy, hz, hr⟩ := map_cons3 hs.2.2
    obtain ⟨m', hm, rfl⟩ := mem_ok rfl hst
    obtain ⟨_, ⟨a, b, c⟩, rest', pushed, hstk, _, happ, hout, _, _⟩ := MemoryRow.step_ok hm
    have e : x :: y :: z :: (rest ++ List.replicate hidden 0) =
        (a : U256) :: (b : U256) :: (c : U256) :: rest' := by
      rw [← List.cons_append, ← List.cons_append, ← List.cons_append, ← hl]; exact hstk
    injection e with e1 e2
    injection e2 with e2 e3
    injection e3 with e3 e4
    subst e1; subst e2; subst e3; subst e4
    simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
    obtain ⟨hmem, hp⟩ := happ
    subst hp
    refine ⟨hs.1, ?_, ?_⟩
    · show mb m'.memory = _
      have e : ∀ (m : Memory) (i n : Nat), (m.read i n).2 = m.extend i n := fun _ _ _ => rfl
      rw [← hmem, mb_write', e, Dreggference.Evm.mb_extend, read_rd,
        show mb (padHiddenStack hidden s0).machine.memory = F from hs.2.1, hx, hy, hz]
    · rw [strip_stack hidden _ rest (by show m'.stack = _; rw [hout]; rfl), hr]

/-- `CALLDATACOPY` copies `n` call-data bytes from `o` (zero past the end) to `d` and keeps the
world. -/
theorem line_cdcopy (hR : HaltOk R) (d o n : Nat) (r : List Nat) :
    EvmHoare fns ctx rank hidden (Line w F (d :: o :: n :: r))
      (Line w (upd F d (ctx.calldata.sliceD o n 0)) r) R (.prim (.coreOp 0x37)) :=
  hoare_plainH hR (op := .calldatacopy) (by decide) fun s0 hs s' hst => by
    obtain ⟨x, y, z, rest, hl, hx, hy, hz, hr⟩ := map_cons3 hs.2.2
    obtain ⟨m', hm, rfl⟩ := mem_ok rfl hst
    obtain ⟨_, ⟨a, b, c⟩, rest', pushed, hstk, _, happ, hout, _, _⟩ := MemoryRow.step_ok hm
    have e : x :: y :: z :: (rest ++ List.replicate hidden 0) =
        (a : U256) :: (b : U256) :: (c : U256) :: rest' := by
      rw [← List.cons_append, ← List.cons_append, ← List.cons_append, ← hl]; exact hstk
    injection e with e1 e2
    injection e2 with e2 e3
    injection e3 with e3 e4
    subst e1; subst e2; subst e3; subst e4
    simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
    obtain ⟨hmem, hp⟩ := happ
    subst hp
    refine ⟨hs.1, ?_, ?_⟩
    · show mb m'.memory = _
      rw [← hmem, mb_write', show mb (padHiddenStack hidden s0).machine.memory = F from hs.2.1, hx, hy, hz]
    · rw [strip_stack hidden _ rest (by show m'.stack = _; rw [hout]; rfl), hr]

theorem pcore_sound (hR : HaltOk R) (b : UInt8) {F : Nat → UInt8} {st : List Nat} {σ : PS}
    (h : pcore ctx.calldata b.toNat F st = some σ) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w σ.1 σ.2) R (.prim (.coreOp b)) := by
  unfold pcore at h
  split at h
  · rename_i hn
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    have hk : b.toNat - 0x80 < 16 := by omega
    have hb : b = UInt8.ofNat (0x80 + (⟨b.toNat - 0x80, hk⟩ : Fin 16).val) :=
      u8_eq (show b.toNat = 0x80 + (b.toNat - 0x80) by omega)
    have hd := dup_dec ⟨b.toNat - 0x80, hk⟩
    rw [← hb] at hd
    exact line_dup hR hd hv
  · split at h
    · rename_i _ hn
      obtain ⟨st', hv, rfl⟩ := Option.map_eq_some_iff.mp h
      have hk : b.toNat - 0x90 < 16 := by omega
      have hb : b = UInt8.ofNat (0x90 + (⟨b.toNat - 0x90, hk⟩ : Fin 16).val) :=
        u8_eq (show b.toNat = 0x90 + (b.toNat - 0x90) by omega)
      have hd := swap_dec ⟨b.toNat - 0x90, hk⟩
      rw [← hb] at hd
      exact line_swap hR hd hv
    · split at h
      all_goals first | (cases h; done) | skip
      all_goals (rename_i hb; cases h; obtain rfl := u8_eq hb)
      · exact line_push0 hR _
      · exact line_binary hR (b := UInt8.ofNat 0x01) (op := .add) (by decide) rfl
          (g := fun a c => (a + c) % 2 ^ 256) (fun x y => by rw [U256.toNat_add]; rfl) _ _ _
      · exact line_binary hR (b := UInt8.ofNat 0x02) (op := .mul) (by decide) rfl
          (g := fun a c => (a * c) % 2 ^ 256) (fun x y => by rw [U256.toNat_mul]; rfl) _ _ _
      · exact line_binary hR (b := UInt8.ofNat 0x03) (op := .sub) (by decide) rfl
          (g := fun a c => (2 ^ 256 + a - c) % 2 ^ 256) (fun x y => by rw [U256.toNat_sub]; rfl) _ _ _
      · exact line_binary hR (b := UInt8.ofNat 0x04) (op := .div) (by decide) rfl
          (g := fun a c => a / c) (fun x y => div_toNat x y) _ _ _
      · exact line_binary hR (b := UInt8.ofNat 0x06) (op := .mod) (by decide) rfl
          (g := fun a c => if c = 0 then 0 else a % c) (fun x y => mod_toNat x y) _ _ _
      · exact line_ternary hR (b := UInt8.ofNat 0x08) (op := .addmod) (by decide) rfl
          (g := fun a c m => if m = 0 then 0 else (a + c) % m) (fun x y z => addmod_toNat x y z) _ _ _ _
      · exact line_ternary hR (b := UInt8.ofNat 0x09) (op := .mulmod) (by decide) rfl
          (g := fun a c m => if m = 0 then 0 else a * c % m) (fun x y z => mulmod_toNat x y z) _ _ _ _
      · exact line_binary hR (b := UInt8.ofNat 0x10) (op := .lt) (by decide) rfl
          (g := fun a c => if a < c then 1 else 0) (fun x y => ltCheck_toNat x y) _ _ _
      · exact line_binary hR (b := UInt8.ofNat 0x11) (op := .gt) (by decide) rfl
          (g := fun a c => if c < a then 1 else 0) (fun x y => gtCheck_toNat x y) _ _ _
      · exact line_binary hR (b := UInt8.ofNat 0x14) (op := .eq) (by decide) rfl
          (g := fun a c => if a = c then 1 else 0) (fun x y => eqCheck_toNat x y) _ _ _
      · exact line_unary hR (b := UInt8.ofNat 0x15) (op := .iszero) (by decide) rfl
          (g := fun a => if a = 0 then 1 else 0) (fun x _ _ _ _ => by rw [eqCheck_toNat]; rfl) _ _
      · exact line_binary hR (b := UInt8.ofNat 0x16) (op := .and) (by decide) rfl
          (g := fun a c => a &&& c) (fun x y => U256.toNat_and x y) _ _ _
      · exact line_binary hR (b := UInt8.ofNat 0x17) (op := .or) (by decide) rfl
          (g := fun a c => a ||| c) (fun x y => U256.toNat_or x y) _ _ _
      · exact line_binary hR (b := UInt8.ofNat 0x18) (op := .xor) (by decide) rfl
          (g := fun a c => a ^^^ c) (fun x y => U256.toNat_xor x y) _ _ _
      · exact line_binary hR (b := UInt8.ofNat 0x1b) (op := .shl) (by decide) rfl
          (g := fun a c => (c <<< a) % 2 ^ 256) (fun x y => U256.toNat_shiftLeft y x.toNat) _ _ _
      · exact line_binary hR (b := UInt8.ofNat 0x1c) (op := .shr) (by decide) rfl
          (g := fun a c => c >>> a) (fun x y => U256.toNat_shiftRight y x.toNat) _ _ _
      · exact line_keccak256 hR _ _ _
      · exact line_unary hR (b := UInt8.ofNat 0x35) (op := .calldataload) (by decide) rfl
          (g := fun a => Bytes.toNat (ctx.calldata.sliceD a 32 0))
          (fun x _ _ _ _ => Sym.Bytes.toU256_toNat _ (by simp [List.sliceD])) _ _
      · exact line_calldatasize_eq hR _
      · exact line_cdcopy hR _ _ _ _
      · exact line_pop hR _ _
      · exact line_mload hR _ _
      · exact line_mstore hR _ _ _
      · exact line_mstore8 hR _ _ _
      · exact line_memcopy hR _ _ _ _

theorem pstep_sound (hR : HaltOk R) (p : PrimOp) {F : Nat → UInt8} {st : List Nat} {σ : PS}
    (h : pstep ctx.calldata p (F, st) = some σ) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w σ.1 σ.2) R (.prim p) := by
  cases p with
  | coreOp b => exact pcore_sound hR b h
  | pushBytes bs =>
    simp only [pstep] at h
    split at h
    · rename_i hb
      cases h
      exact line_push hR hb.1 hb.2 st
    · cases h

/-- **Soundness of the interpreter**: what `prun` computes is what `evalStmt` does, unless
it halts. -/
theorem prun_sound (hR : HaltOk R) : ∀ (stmt : EvmStmt) {F : Nat → UInt8} {st : List Nat}
    {σ : PS}, prun ctx.calldata stmt (F, st) = some σ →
    EvmHoare fns ctx rank hidden (Line w F st) (Line w σ.1 σ.2) R stmt
  | .skip, _, _, _, h => by
    cases h; exact Tactics.hoare_skip (fun _ hs => hs)
  | .prim p, _, _, _, h => pstep_sound hR p h
  | .seq a c, _, _, _, h => by
    simp only [prun] at h
    obtain ⟨⟨F₁, st₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact Tactics.hoare_seq (prun_sound hR a h1) (prun_sound hR c h2)
  | .halt _, _, _, _, h => by cases h
  | .ifNz _ _, _, _, _, h => by cases h
  | .whileNz _ _, _, _, _, h => by cases h
  | .callFn _, _, _, _, h => by cases h

/-! ## Subroutine calls -/

theorem set_keep (s : Frame.State) (l : List U256) : Keep s (setStateStack s l) := ⟨rfl, rfl⟩

/-- A call: the body, run on an empty local stack below which the caller's words are hidden,
goes from `F` to some memory `G` with `Pg G`; the caller's stack comes back unchanged. -/
theorem hoare_callFn_ex (hR : HaltOk R) {idx : Nat} {fn : EvmFn} (hidx : idx < rank)
    (hfn : fns[idx]? = some fn) {F : Nat → UInt8} {Pg : (Nat → UInt8) → Prop} {st : List Nat}
    (hbody : ∀ h, EvmHoare fns ctx idx h (Line w F [])
      (fun t => ∃ G, Pg G ∧ Line w G [] t) R fn.body) :
    EvmHoare fns ctx rank hidden (Line w F st) (fun t => ∃ G, Pg G ∧ Line w G st t) R
      (.callFn idx) := by
  intro s hs
  obtain ⟨r, rfl⟩ : ∃ r, rank = r + 1 := ⟨rank - 1, by omega⟩
  simp only [evalStmt, show idx < r + 1 from hidx, ↓reduceIte, hfn]
  cases h1 : stepGluePush2 (padHiddenStack hidden s) 0 with
  | error e => obtain ⟨a, t, rfl⟩ := glue_push2_err h1; exact hR a t
  | ok s1 =>
    obtain ⟨_, k1⟩ := glue_push2_ok h1
    simp only
    cases h2 : stepGluePush2 s1 0 with
    | error e => obtain ⟨a, t, rfl⟩ := glue_push2_err h2; exact hR a t
    | ok s2 =>
      obtain ⟨_, k2⟩ := glue_push2_ok h2
      simp only
      cases h3 : stepGlueJump s2 with
      | error e => obtain ⟨a, t, rfl⟩ := glue_jump_err h3; exact hR a t
      | ok s3 =>
        obtain ⟨_, _, k3⟩ := glue_jump_ok h3
        simp only
        cases h4 : stepGlueJumpdest s3 with
        | error e => obtain ⟨a, t, rfl⟩ := glue_jumpdest_err h4; exact hR a t
        | ok s4 =>
          obtain ⟨_, k4⟩ := glue_jumpdest_ok h4
          simp only
          have k := (pad_keep hidden s).trans (k1.trans (k2.trans (k3.trans (k4.trans
            (set_keep s4 [])))))
          have pre : Line w F [] (setStateStack s4 []) :=
            ⟨k.1.trans hs.1, k.2.trans hs.2.1, rfl⟩
          have spec := hbody (hidden + 1 + s.machine.stack.length) _ pre
          cases hev : evalStmt fns ctx idx fn.body (hidden + 1 + s.machine.stack.length)
              (setStateStack s4 []) with
          | halt out => rw [hev] at spec; exact spec
          | cont sRet =>
            rw [hev] at spec
            simp only
            cases h5 : stepGlueJump (padHiddenStack (hidden + 1 + s.machine.stack.length) sRet) with
            | error e => obtain ⟨a, t, rfl⟩ := glue_jump_err h5; exact hR a t
            | ok s5 =>
              obtain ⟨_, _, k5⟩ := glue_jump_ok h5
              simp only
              cases h6 : stepGlueJumpdest s5 with
              | error e => obtain ⟨a, t, rfl⟩ := glue_jumpdest_err h6; exact hR a t
              | ok s6 =>
                obtain ⟨_, k6⟩ := glue_jumpdest_ok h6
                have k' := (pad_keep _ sRet).trans (k5.trans (k6.trans (set_keep s6 s.machine.stack)))
                obtain ⟨G, hg, hl⟩ := spec
                exact ⟨G, hg, k'.1.trans hl.1, k'.2.trans hl.2.1, hs.2.2⟩

/-- A call whose body goes from `F` to `F'`. -/
theorem hoare_callFn (hR : HaltOk R) {idx : Nat} {fn : EvmFn} (hidx : idx < rank)
    (hfn : fns[idx]? = some fn) {F F' : Nat → UInt8} {st : List Nat}
    (hbody : ∀ h, EvmHoare fns ctx idx h (Line w F []) (Line w F' []) R fn.body) :
    EvmHoare fns ctx rank hidden (Line w F st) (Line w F' st) R (.callFn idx) :=
  Tactics.hoare_weaken (fun _ h => h) (fun _ ⟨_, hg, hl⟩ => hg ▸ hl) (fun _ h => h)
    (hoare_callFn_ex (Pg := fun G => G = F') hR hidx hfn fun h =>
      Tactics.hoare_weaken (fun _ h => h) (fun _ ht => ⟨F', rfl, ht⟩) (fun _ h => h) (hbody h))

/-! ## Loops -/

/-- A predicate that reads a state only through its world, memory bytes and stack. -/
def Stable (I : Frame.State → Prop) : Prop :=
  ∀ s t, I s → Keep s t → t.machine.stack = s.machine.stack → I t

theorem line_stable (w : World) (F : Nat → UInt8) (st : List Nat) : Stable (Line w F st) :=
  fun _ _ h k e => ⟨k.1.trans h.1, k.2.trans h.2.1, by rw [e]; exact h.2.2⟩

/-- What a loop condition leaves: a word `c` on the stack above the loop's own words, with the
body's precondition when `c ≠ 0` and the exit condition when `c = 0`. -/
def Branch (Ib Q : Frame.State → Prop) (s : Frame.State) : Prop :=
  ∃ c rest, s.machine.stack = c :: rest ∧ ∀ t, Keep s t → t.machine.stack = rest →
    (c ≠ 0 → Ib t) ∧ (c = 0 → Q t)

theorem keep_pad_strip {h : Nat} {s t : Frame.State} {l : List U256} (k : Keep (padHiddenStack h s) t)
    (e : t.machine.stack = l ++ List.replicate h 0) :
    Keep s (stripHiddenStack h t) ∧ (stripHiddenStack h t).machine.stack = l :=
  ⟨(pad_keep h s).trans (k.trans (strip_keep h t)), strip_stack h t l e⟩

/-- **Loop rule** (partial correctness): an invariant `I` that the condition turns into
`Branch Ib Q` and the body takes from `Ib` back to `I` gives `Q` at exit. Running out of the
fuel `evalStmt` gives a loop is an internal fault, which `R` must allow. -/
theorem hoare_while (hR : HaltOk R) (hE : ∀ e, R (.error e)) {I Ib Q : Frame.State → Prop}
    (sI : Stable I) {cond body : EvmStmt}
    (hc : EvmHoare fns ctx rank hidden I (Branch Ib Q) R cond)
    (hb : EvmHoare fns ctx rank hidden Ib I R body) :
    EvmHoare fns ctx rank hidden I Q R (.whileNz cond body) := by
  intro s0 hs0
  simp only [evalStmt]
  generalize s0.machine.gasMeasure + 1 = fuel
  induction fuel generalizing s0 with
  | zero => exact hE _
  | succ fuel ih =>
    simp only [evalWhileLoop]
    cases h1 : stepGlueJumpdest (padHiddenStack hidden s0) with
    | error e => obtain ⟨a, t, rfl⟩ := glue_jumpdest_err h1; exact hR a t
    | ok sJd =>
      obtain ⟨e1, k1⟩ := glue_jumpdest_ok h1
      obtain ⟨k1', e1'⟩ := keep_pad_strip k1 (l := s0.machine.stack) (by rw [e1, pad_stack])
      simp only
      have spec := hc _ (sI _ _ hs0 k1' e1')
      cases hev : evalStmt fns ctx rank cond hidden (stripHiddenStack hidden sJd) with
      | halt out => rw [hev] at spec; exact spec
      | cont sC =>
        rw [hev] at spec
        obtain ⟨c, rest, hst, hbr⟩ := spec
        simp only
        cases h2 : stepGlueIszero ctx (padHiddenStack hidden sC) with
        | error e => obtain ⟨a, t, rfl⟩ := glue_iszero_err h2; exact hR a t
        | ok sIz =>
          obtain ⟨e2, k2⟩ := glue_iszero_ok h2 (by rw [pad_stack, hst]; rfl)
          simp only
          cases h3 : stepGluePush2 sIz 0 with
          | error e => obtain ⟨a, t, rfl⟩ := glue_push2_err h3; exact hR a t
          | ok sP2 =>
            obtain ⟨e3, k3⟩ := glue_push2_ok h3
            simp only
            cases h4 : stepGlueJumpi sP2 with
            | error e => obtain ⟨a, t, rfl⟩ := glue_jumpi_err h4; exact hR a t
            | ok p =>
              obtain ⟨iz, sJi⟩ := p
              obtain ⟨d, r4, e4, f4, k4⟩ := glue_jumpi_ok h4
              rw [e3, e2] at e4
              injection e4 with _ e4
              injection e4 with ec e4
              have kc := k2.trans (k3.trans k4)
              obtain ⟨kJ, eJ⟩ := keep_pad_strip kc (l := rest) (by rw [f4, ← e4]; rfl)
              have br := hbr _ kJ eJ
              simp only
              by_cases hz : iz = 0
              · simp only [hz, ↓reduceIte]
                have hc0 : c ≠ 0 := by
                  intro e; rw [e, hz] at ec; exact absurd ec (by decide)
                have spec2 := hb _ (br.1 hc0)
                cases hev2 : evalStmt fns ctx rank body hidden (stripHiddenStack hidden sJi) with
                | halt out => rw [hev2] at spec2; exact spec2
                | cont sA =>
                  rw [hev2] at spec2
                  simp only
                  cases h5 : stepGluePush2 (padHiddenStack hidden sA) 0 with
                  | error e => obtain ⟨a, t, rfl⟩ := glue_push2_err h5; exact hR a t
                  | ok sB =>
                    obtain ⟨e5, k5⟩ := glue_push2_ok h5
                    simp only
                    cases h6 : stepGlueJump sB with
                    | error e => obtain ⟨a, t, rfl⟩ := glue_jump_err h6; exact hR a t
                    | ok sB' =>
                      obtain ⟨d6, e6, k6⟩ := glue_jump_ok h6
                      rw [e5, pad_stack] at e6
                      injection e6 with _ e6
                      obtain ⟨k', e'⟩ := keep_pad_strip (k5.trans k6) (l := sA.machine.stack) e6.symm
                      exact ih _ (sI _ _ spec2 k' e')
              · simp only [hz, ↓reduceIte]
                have hc0 : c = 0 := Classical.byContradiction fun hne => by
                  apply hz; rw [← ec]; simp [U256.eqCheck, hne]
                cases h5 : stepGlueJumpdest sJi with
                | error e => obtain ⟨a, t, rfl⟩ := glue_jumpdest_err h5; exact hR a t
                | ok sX =>
                  obtain ⟨e5, k5⟩ := glue_jumpdest_ok h5
                  obtain ⟨kX, eX⟩ := keep_pad_strip (kc.trans k5) (l := rest) (by rw [e5, f4, ← e4]; rfl)
                  exact (hbr _ kX eX).2 hc0

/-! ## Pushing a constant -/

theorem toNat_go (acc : Nat) (bs : Bytes) :
    Bytes.toNat.go acc bs = acc * 256 ^ bs.length + Bytes.toNat.go 0 bs := by
  induction bs generalizing acc with
  | nil => simp [Bytes.toNat.go]
  | cons b bs ih =>
    show Bytes.toNat.go (acc * 256 + b.toNat) bs =
      acc * 256 ^ (bs.length + 1) + Bytes.toNat.go (0 * 256 + b.toNat) bs
    rw [ih (acc * 256 + b.toNat), ih (0 * 256 + b.toNat), Nat.zero_mul, Nat.zero_add, Nat.pow_succ,
      Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ bs.length)]

theorem toNat_cons' (b : UInt8) (bs : Bytes) :
    Bytes.toNat (b :: bs) = b.toNat * 256 ^ bs.length + Bytes.toNat bs := by
  show Bytes.toNat.go (0 * 256 + b.toNat) bs = _
  rw [toNat_go, Nat.zero_mul, Nat.zero_add]; rfl

theorem toNat_natToBytesBE_go : ∀ (k v : Nat) (acc : List UInt8),
    Bytes.toNat (natToBytesBE.go k v acc) = v % 256 ^ k * 256 ^ acc.length + Bytes.toNat acc
  | 0, v, acc => by simp [natToBytesBE.go, Nat.mod_one]
  | k + 1, v, acc => by
    rw [natToBytesBE.go, toNat_natToBytesBE_go k, toNat_cons', List.length_cons,
      UInt8.toNat_ofNat', Nat.pow_succ 256 acc.length]
    have e : v % 256 ^ (k + 1) = v % 256 + 256 * (v / 256 % 256 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
    rw [e, show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_mod, Nat.add_mul,
      Nat.mul_comm (256 ^ acc.length) 256, ← Nat.mul_assoc, Nat.mul_comm (v / 256 % 256 ^ k) 256]
    omega

theorem byteWidth_lt : ∀ (fuel n : Nat), n < 256 ^ (fuel + 1) → n < 256 ^ EvmDsl.pushWord.byteWidth fuel n
  | 0, n, h => by simpa [EvmDsl.pushWord.byteWidth] using h
  | fuel + 1, n, h => by
    unfold EvmDsl.pushWord.byteWidth
    split
    · simpa using ‹n < 256›
    · have : n / 256 < 256 ^ (fuel + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]; exact h
      have ih := byteWidth_lt fuel (n / 256) this
      rw [Nat.add_comm, Nat.pow_succ]
      omega

/-- `pushNat k` pushes `k mod 2^256`. -/
theorem prun_pushNat (cd : Bytes) (k : Nat) (F : Nat → UInt8) (st : List Nat) :
    prun cd (EvmDsl.pushNat k) (F, st) = some (F, k % 2 ^ 256 :: st) := by
  unfold EvmDsl.pushNat EvmDsl.pushWord
  have hv : (BitVec.ofNat 256 k).toNat = k % 2 ^ 256 := BitVec.toNat_ofNat _ _
  split
  · rename_i h
    have : k % 2 ^ 256 = 0 := by
      rw [← hv]; have := beq_iff_eq.mp h; rw [this]; rfl
    rw [this]; rfl
  · rename_i h
    rw [hv]
    have hne : k % 2 ^ 256 ≠ 0 := by
      intro e; apply h; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [hv, e]; rfl
    have hb := ChainGuard.byteWidth_pos 32 (k % 2 ^ 256)
    have hlt : k % 2 ^ 256 < 256 ^ Nat.min 32 (EvmDsl.pushWord.byteWidth 32 (k % 2 ^ 256)) := by
      rw [show Nat.min 32 (EvmDsl.pushWord.byteWidth 32 (k % 2 ^ 256)) =
        min 32 (EvmDsl.pushWord.byteWidth 32 (k % 2 ^ 256)) from rfl]
      rcases Nat.le_total (EvmDsl.pushWord.byteWidth 32 (k % 2 ^ 256)) 32 with hle | hle
      · rw [Nat.min_eq_right hle]
        exact byteWidth_lt 32 _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
      · rw [Nat.min_eq_left hle]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    simp only [prun, pstep, natToBytesBE, ChainGuard.natToBytesBE_go_length, List.length_nil,
      Nat.add_zero]
    have hm1 : 1 ≤ Nat.min 32 (EvmDsl.pushWord.byteWidth 32 (k % 2 ^ 256)) := by
      rw [show Nat.min 32 (EvmDsl.pushWord.byteWidth 32 (k % 2 ^ 256)) =
        min 32 (EvmDsl.pushWord.byteWidth 32 (k % 2 ^ 256)) from rfl]
      exact Nat.le_min.mpr ⟨by decide, hb⟩
    rw [ite_eq_left ⟨hm1, Nat.min_le_left _ _⟩, toNat_natToBytesBE_go, Nat.mod_eq_of_lt hlt]
    simp [Bytes.toNat, Bytes.toNat.go]

/-- **Branch rule**: a word on top of the stack selects `t` (nonzero) or `e` (zero). -/
theorem hoare_if (hR : HaltOk R) {Pt Pe Q : Frame.State → Prop} (sQ : Stable Q) {t e : EvmStmt}
    (ht : EvmHoare fns ctx rank hidden Pt Q R t) (he : EvmHoare fns ctx rank hidden Pe Q R e) :
    EvmHoare fns ctx rank hidden (Branch Pt Pe) Q R (.ifNz t e) := by
  intro s hs
  obtain ⟨c, rest, hst, hbr⟩ := hs
  simp only [evalStmt]
  cases h1 : stepGlueIszero ctx (padHiddenStack hidden s) with
  | error x => obtain ⟨a, u, rfl⟩ := glue_iszero_err h1; exact hR a u
  | ok sIz =>
    obtain ⟨e1, k1⟩ := glue_iszero_ok h1 (by rw [pad_stack, hst]; rfl)
    simp only
    cases h2 : stepGluePush2 sIz 0 with
    | error x => obtain ⟨a, u, rfl⟩ := glue_push2_err h2; exact hR a u
    | ok sP2 =>
      obtain ⟨e2, k2⟩ := glue_push2_ok h2
      simp only
      cases h3 : stepGlueJumpi sP2 with
      | error x => obtain ⟨a, u, rfl⟩ := glue_jumpi_err h3; exact hR a u
      | ok p =>
        obtain ⟨iz, sJi⟩ := p
        obtain ⟨d, r3, e3, f3, k3⟩ := glue_jumpi_ok h3
        rw [e2, e1] at e3
        injection e3 with _ e3
        injection e3 with ec e3
        have kc := k1.trans (k2.trans k3)
        simp only
        by_cases hz : iz = 0
        · simp only [hz, ↓reduceIte]
          have hc0 : c ≠ 0 := by
            intro e; rw [e, hz] at ec; exact absurd ec (by decide)
          obtain ⟨kJ, eJ⟩ := keep_pad_strip kc (l := rest) (by rw [f3, ← e3]; rfl)
          have spec := ht _ ((hbr _ kJ eJ).1 hc0)
          cases hev : evalStmt fns ctx rank t hidden (stripHiddenStack hidden sJi) with
          | halt out => rw [hev] at spec; exact spec
          | cont sT =>
            rw [hev] at spec
            simp only
            cases h4 : stepGluePush2 (padHiddenStack hidden sT) 0 with
            | error x => obtain ⟨a, u, rfl⟩ := glue_push2_err h4; exact hR a u
            | ok s4 =>
              obtain ⟨e4, k4⟩ := glue_push2_ok h4
              simp only
              cases h5 : stepGlueJump s4 with
              | error x => obtain ⟨a, u, rfl⟩ := glue_jump_err h5; exact hR a u
              | ok s5 =>
                obtain ⟨d5, e5, k5⟩ := glue_jump_ok h5
                simp only
                cases h6 : stepGlueJumpdest s5 with
                | error x => obtain ⟨a, u, rfl⟩ := glue_jumpdest_err h6; exact hR a u
                | ok s6 =>
                  obtain ⟨e6, k6⟩ := glue_jumpdest_ok h6
                  rw [e4, pad_stack] at e5
                  injection e5 with _ e5
                  obtain ⟨k', e'⟩ := keep_pad_strip (k4.trans (k5.trans k6)) (l := sT.machine.stack)
                    (by rw [e6, ← e5])
                  exact sQ _ _ spec k' e'
        · simp only [hz, ↓reduceIte]
          have hc0 : c = 0 := Classical.byContradiction fun hne => by
            apply hz; rw [← ec]; simp [U256.eqCheck, hne]
          cases h4 : stepGlueJumpdest sJi with
          | error x => obtain ⟨a, u, rfl⟩ := glue_jumpdest_err h4; exact hR a u
          | ok s4 =>
            obtain ⟨e4, k4⟩ := glue_jumpdest_ok h4
            obtain ⟨kJ, eJ⟩ := keep_pad_strip (kc.trans k4) (l := rest) (by rw [e4, f3, ← e3]; rfl)
            have spec := he _ ((hbr _ kJ eJ).2 hc0)
            simp only
            cases hev : evalStmt fns ctx rank e hidden (stripHiddenStack hidden s4) with
            | halt out => rw [hev] at spec; exact spec
            | cont sE =>
              rw [hev] at spec
              simp only
              cases h5 : stepGlueJumpdest (padHiddenStack hidden sE) with
              | error x => obtain ⟨a, u, rfl⟩ := glue_jumpdest_err h5; exact hR a u
              | ok s5 =>
                obtain ⟨e5, k5⟩ := glue_jumpdest_ok h5
                obtain ⟨k', e'⟩ := keep_pad_strip k5 (l := sE.machine.stack) (by rw [e5, pad_stack])
                exact sQ _ _ spec k' e'

#assert_std_axioms prun_sound line_callvalue_eq line_calldatasize_eq line_mstore8 hoare_callFn_ex hoare_callFn hoare_while hoare_if prun_pushNat

end Dreggference.Evm.Straight
