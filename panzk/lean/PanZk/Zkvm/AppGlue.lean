import PanZk.Zkvm.Events
import PanZk.Zkvm.GatesXorAnd
import PanZk.Zkvm.Sha256XorAnd

/-! # `PanZk.Zkvm.AppGlue` — Ergonomic Pancake app-glue (`pub`/`sec`, `@witness`, typed FFI)

Pancake is the programmable application logic and glue around verified coprocessors and zero-copy
parsers — not a re-implementation of SHA or AEAD in Pancake loops. This module provides a Lean-
verified surface AST over `PanZk.Zkvm.Step`:

* **`pub` / `sec` declarations (`Qual`, `VarDecl`, `SliceDecl`):** declare public vs. secret
  registers and zero-copy memory slices.
* **Angelic `@witness` fill blocks (`GlueStmt.witness dstVar guard`):** `dstVar` is a prover-filled
  non-deterministic input register immediately constrained by a Pancake `assertZero guard` check
  (accumulated via bitwise OR into `resultVar`). `angelic_witness_sound` proves that any accepting
  externalized run with `resultVar = 0` and `ok = 1` implies the existence of an angelic witness
  assignment `w_angelic : Nat → Word` satisfying every asserted predicate (`assertZero`, `assertEq`,
  `assertLt`, and `witness` guards) and every typed coprocessor call.
* **Typed coprocessor FFI (`CoprocKind`: `@sha256`, `@blake3`, `@chacha20_poly1305`, `@dfa`):**
  1-line FFI calls on shared memory slices (`GlueStmt.ffi kind inCells outCells`) with Lean-checked
  call IDs, word counts, and XOR-AND wire-offset geometry matching `crates/panzk-xorand`.
* **Negative falsifier (`unguarded_angelic_witness_allows_forged_value`):** shows that omitting
  the `assert` guard on a `@witness` register admits an accepting run for any forged witness value. -/

namespace PanZk.Zkvm.AppGlue

open PanZk.Pancake PanZk.Compile PanZk.Zkvm

set_option autoImplicit false

/-! ## 1. `pub` / `sec` declarations and typed coprocessor FFI geometry -/

/-- Visibility qualifier for registers and zero-copy memory slices. -/
inductive Qual where
  | pub
  | sec
  deriving DecidableEq, Repr

/-- Register declaration (`pub` or `sec`). -/
structure VarDecl where
  idx : Nat
  qual : Qual
  name : String
  deriving Repr

/-- Contiguous zero-copy memory slice declaration (`baseCell .. baseCell + words - 1`). -/
structure SliceDecl where
  baseCell : Nat
  words : Nat
  qual : Qual
  name : String
  deriving Repr

/-- Cell indices covered by a zero-copy slice declaration. -/
def SliceDecl.cells (s : SliceDecl) : List Nat :=
  (List.range s.words).map (s.baseCell + ·)

/-- Typed coprocessor FFI targets matching `crates/panzk-xorand` and `PanZk.Passkey.DfaXorAnd`. -/
inductive CoprocKind where
  /-- SHA-256 over `inBytes` bytes -> 32-byte digest (`4` words). -/
  | sha256 (inBytes : Nat)
  /-- BLAKE3 over `inBytes` bytes (`inBytes ≤ 1024` single chunk) -> 32-byte digest (`4` words). -/
  | blake3 (inBytes : Nat)
  /-- RFC 8439 ChaCha20-Poly1305 AEAD (`key || nonce || aad || pt -> ct || tag`). -/
  | chacha20Poly1305 (aadBytes ptBytes : Nat)
  /-- Finite automaton over `len` bytes padded with `pad` zero symbols -> `1`-word accept flag. -/
  | dfa (len pad : Nat)
  deriving DecidableEq, Repr

/-- Canonical coprocessor call ID dispatched by `Step.call`. -/
def CoprocKind.callId : CoprocKind → Nat
  | .sha256 _ => 0
  | .blake3 _ => 1
  | .chacha20Poly1305 _ _ => 2
  | .dfa _ _ => 3

/-- Number of 64-bit memory cells read by a typed FFI call. -/
def CoprocKind.inWords : CoprocKind → Nat
  | .sha256 n => (n + 7) / 8
  | .blake3 n => (n + 7) / 8
  | .chacha20Poly1305 aad pt => 4 + 2 + (aad + 7) / 8 + (pt + 7) / 8
  | .dfa len _ => (len + 7) / 8

/-- Number of 64-bit memory cells written by a typed FFI call. -/
def CoprocKind.outWords : CoprocKind → Nat
  | .sha256 _ => 4
  | .blake3 _ => 4
  | .chacha20Poly1305 _ pt => (pt + 7) / 8 + 2
  | .dfa _ _ => 1

/-- XOR-AND input wire count per primary compression/cipher block (matches `crates/panzk-xorand`). -/
def CoprocKind.inBitsPerBlock : CoprocKind → Nat
  | .sha256 _ => 768
  | .blake3 _ => 896
  | .chacha20Poly1305 _ _ => 896
  | .dfa len _ => 8 * len

/-- XOR-AND output wire count per primary block (matches `crates/panzk-xorand`). -/
def CoprocKind.outBitsPerBlock : CoprocKind → Nat
  | .sha256 _ => 256
  | .blake3 _ => 512
  | .chacha20Poly1305 _ _ => 512
  | .dfa _ _ => 1

/-- Number of primary blocks invoked by the coprocessor call. -/
def CoprocKind.blocks : CoprocKind → Nat
  | .sha256 n => (n + 9 + 63) / 64
  | .blake3 n => if n = 0 then 1 else (n + 63) / 64
  | .chacha20Poly1305 _ pt => 1 + (pt + 63) / 64
  | .dfa _ _ => 1

/-- Number of Poly1305 `mod (2^130 - 5)` steps for `chacha20Poly1305` (`0` for other kinds). -/
def CoprocKind.polySteps : CoprocKind → Nat
  | .chacha20Poly1305 aad pt => (aad + 15) / 16 + (pt + 15) / 16 + 1
  | _ => 0

/-- Exact input-bit wire offset of block `b`, local bit `k` inside a coprocessor's wire segment. -/
def CoprocKind.blockInWire (kind : CoprocKind) (segBase b k : Nat) : Nat :=
  segBase + b * kind.inBitsPerBlock + k

/-- Exact bit offset of byte `d`, bit `j` (`j < 8`) in SHA-256's big-endian 32-bit word layout
(`PanZk.Zkvm.Sha256XorAnd.shaCircuit`: `H_in` at `0..256`, block word `t` at `256 + 32 t`). -/
def sha256MsgWireOffset (d j : Nat) : Nat :=
  let b := d % 64
  let t := b / 4
  let byteInWord := 3 - b % 4
  256 + 32 * t + 8 * byteInWord + j

/-- Exact bit offset of byte `d`, bit `j` (`j < 8`) in BLAKE3's little-endian 32-bit word layout
(`crates/panzk-xorand/src/blake3.rs`: `cv` at `0..256`, block at `256..768`). -/
def blake3MsgWireOffset (d j : Nat) : Nat :=
  256 + 8 * (d % 64) + j

/-- Exact bit offset of plaintext byte `d`, bit `j` (`j < 8`) in a ChaCha20 circuit's layout
(`key` `0..256`, `ctr` `256..288`, `nonce` `288..384`, `pt` `384..896`). -/
def chacha20PtWireOffset (d j : Nat) : Nat :=
  384 + 8 * (d % 64) + j

theorem sha256MsgWireOffset_lt (d j : Nat) (hj : j < 8) : sha256MsgWireOffset d j < 768 := by
  dsimp only [sha256MsgWireOffset]; omega

theorem blake3MsgWireOffset_lt (d j : Nat) (hj : j < 8) : blake3MsgWireOffset d j < 768 := by
  unfold blake3MsgWireOffset; omega

theorem chacha20PtWireOffset_lt (d j : Nat) (hj : j < 8) : chacha20PtWireOffset d j < 896 := by
  unfold chacha20PtWireOffset; omega

/-! ## 2. Surface AST (`GlueStmt`, `GlueProgram`) and verified lowering to `Step` -/

/-- Surface statements of an ergonomic Pancake app-glue program. -/
inductive GlueStmt where
  /-- Memory-free Pancake statement. -/
  | pure (s : FStmt)
  /-- Zero-copy load of memory cell `cell` (`base + 8 * cell`) into register `dstVar`. -/
  | load (dstVar cell : Nat)
  /-- Store expression `val` into memory cell `cell` (`base + 8 * cell`). -/
  | store (cell : Nat) (val : FExp)
  /-- Assert `err = 0` by accumulating `resultVar := resultVar | err`. -/
  | assertZero (err : FExp)
  /-- Assert `a = b` (`assertZero (a ^ b)`). -/
  | assertEq (a b : FExp)
  /-- Assert unsigned `a < b` (`assertZero ((a <u b) ^ 1)`). -/
  | assertLt (a b : FExp)
  /-- Angelic `@witness`: prover supplies `dstVar` as an unconstrained input register, guarded
  immediately by `assertZero guard` (`resultVar := resultVar | guard`). -/
  | witness (dstVar : Nat) (guard : FExp)
  /-- 1-line typed coprocessor FFI call over shared memory slices (`inCells -> outCells`). -/
  | ffi (kind : CoprocKind) (inCells outCells : List Nat)
  deriving Repr

/-- An app-glue program with explicit `pub`/`sec` declarations, angelic witness registers,
and request/response register allocation pools. -/
structure GlueProgram where
  baseVar : Nat
  resultVar : Nat
  decls : List VarDecl
  slices : List SliceDecl
  witnessVars : List Nat
  firstReq : Nat
  firstResp : Nat
  nvars : Nat
  ncells : Nat
  body : List GlueStmt
  deriving Repr

/-- Address expression `var baseVar + 8 * cell`. -/
def cellAddrExpr (baseVar cell : Nat) : FExp :=
  if cell = 0 then .var baseVar
  else .op .Add (.var baseVar) (.const (BitVec.ofNat 64 (8 * cell)))

/-- Assign request variables `q, q+1, ...` to the byte addresses of `cells`. -/
def assignCellAddrs (baseVar q : Nat) : List Nat → List FStmt
  | [] => []
  | c :: cs => .assign q (cellAddrExpr baseVar c) :: assignCellAddrs baseVar (q + 1) cs

/-- Accumulate an error expression into `resVar` via bitwise OR. -/
def accOr (resVar : Nat) (err : FExp) : FStmt :=
  .assign resVar (.op .Or (.var resVar) err)

/-- Number of request registers consumed by one `GlueStmt`. -/
def GlueStmt.reqCount : GlueStmt → Nat
  | .pure _ | .assertZero _ | .assertEq _ _ | .assertLt _ _ | .witness _ _ => 0
  | .load _ _ => 1
  | .store _ _ => 2
  | .ffi _ ins outs => ins.length + outs.length

/-- Number of response registers consumed by one `GlueStmt`. -/
def GlueStmt.respCount : GlueStmt → Nat
  | .load _ _ => 1
  | _ => 0

/-- Lower one `GlueStmt` to a `PanZk.Zkvm.Step`, using request pool `q` and response pool `r`. -/
def GlueStmt.lowerOne (baseVar resVar q r : Nat) : GlueStmt → Step
  | .pure s => .pure s
  | .load x c => .load x q r (cellAddrExpr baseVar c)
  | .store c v => .store q (q + 1) (cellAddrExpr baseVar c) v
  | .assertZero e => .pure (accOr resVar e)
  | .assertEq a b => .pure (accOr resVar (.op .Xor a b))
  | .assertLt a b => .pure (accOr resVar (.op .Xor (.cmp .Lower a b) (.const 1)))
  | .witness _ g => .pure (accOr resVar g)
  | .ffi kind ins outs =>
    .call kind.callId (seqAll (assignCellAddrs baseVar q (ins ++ outs)))
      ((List.range ins.length).map (q + ·))
      ((List.range outs.length).map (q + ins.length + ·))

/-- Lower a list of `GlueStmt`s to `List Step`. -/
def lowerStmts (baseVar resVar : Nat) : List GlueStmt → Nat → Nat → List Step
  | [], _, _ => []
  | st :: rest, q, r =>
    st.lowerOne baseVar resVar q r :: lowerStmts baseVar resVar rest (q + st.reqCount) (r + st.respCount)

/-- Lower a full `GlueProgram` to `List Step`. -/
def GlueProgram.lower (P : GlueProgram) : List Step :=
  lowerStmts P.baseVar P.resultVar P.body P.firstReq P.firstResp

/-- Externalized memory-free Pancake statement of a `GlueProgram`. -/
def GlueProgram.externalize (P : GlueProgram) : FStmt :=
  Zkvm.externalize P.lower

/-- Build the `Layout` for a `GlueProgram` at a given `base` address. -/
def GlueProgram.layout (P : GlueProgram) (base : Word) : Layout :=
  { nvars := P.nvars, ncells := P.ncells, base := base }

/-! ## 3. Well-formedness and non-clobbering invariants -/

theorem memFreeE_cellAddrExpr (baseVar c : Nat) : MemFreeE (cellAddrExpr baseVar c) := by
  unfold cellAddrExpr; split <;> simp [MemFreeE]

theorem memFree_seqAll_glue : ∀ l : List FStmt, (∀ s ∈ l, MemFree s) → MemFree (seqAll l)
  | [], _ => trivial
  | s :: l, h => ⟨h s List.mem_cons_self, memFree_seqAll_glue l fun t ht => h t (List.mem_cons_of_mem s ht)⟩

theorem memFree_assignCellAddrs (baseVar : Nat) :
    ∀ (q : Nat) (cs : List Nat), ∀ s ∈ assignCellAddrs baseVar q cs, MemFree s
  | _, [], _, h => by simp [assignCellAddrs] at h
  | q, c :: cs, s, h => by
    simp only [assignCellAddrs, List.mem_cons] at h
    rcases h with rfl | h
    · exact memFreeE_cellAddrExpr baseVar c
    · exact memFree_assignCellAddrs baseVar (q + 1) cs s h

/-- Statement `s` never writes to variable `v`. -/
def NoWrite (v : Nat) : FStmt → Prop
  | .skip => True
  | .assign i _ => i ≠ v
  | .store _ _ => True
  | .seq a b => NoWrite v a ∧ NoWrite v b
  | .ite _ t e => NoWrite v t ∧ NoWrite v e
  | .while _ _ b => NoWrite v b

theorem mexec_noWrite_var (L : Layout) (v : Nat) :
    ∀ (s : FStmt), NoWrite v s → ∀ (en : Bool) (st : MSt),
      (mexec L s en st).vars.getD v 0 = st.vars.getD v 0
  | .skip, _, _, _ => rfl
  | .assign i _, hne, en, st => by
    simp only [mexec]
    split
    · exact getD_set_ne 0 st.vars i v _ hne
    · rfl
  | .store _ _, _, _, _ => rfl
  | .seq a b, h, en, st => by
    simp only [mexec]
    rw [mexec_noWrite_var L v b h.2 en _, mexec_noWrite_var L v a h.1 en st]
  | .ite _ t e, h, en, st => by
    simp only [mexec]
    rw [mexec_noWrite_var L v e h.2 _ _, mexec_noWrite_var L v t h.1 _ _]
  | .while n c b, h, en, st => by
    simp only [mexec]
    suffices hloop : ∀ k en' st', (mloop L c (mexec L b) k en' st').vars.getD v 0 = st'.vars.getD v 0 from
      hloop n en st
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro en' st'
      rw [mloop_succ, ih, mexec_noWrite_var L v b h]
      rfl

theorem noWrite_seqAll (v : Nat) : ∀ l : List FStmt, (∀ s ∈ l, NoWrite v s) → NoWrite v (seqAll l)
  | [], _ => trivial
  | s :: l, h => ⟨h s List.mem_cons_self, noWrite_seqAll v l fun t ht => h t (List.mem_cons_of_mem s ht)⟩

theorem noWrite_assignCellAddrs (baseVar v : Nat) :
    ∀ (q : Nat) (cs : List Nat), v < q → ∀ s ∈ assignCellAddrs baseVar q cs, NoWrite v s
  | _, [], _, _, h => by simp [assignCellAddrs] at h
  | q, c :: cs, hvq, s, h => by
    simp only [assignCellAddrs, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [NoWrite]; omega
    · exact noWrite_assignCellAddrs baseVar v (q + 1) cs (by omega) s h

/-- Every variable referenced by `e` is strictly below `bound` (disjoint from compiler request/response pools). -/
def varsBelow (bound : Nat) : FExp → Prop
  | .const _ => True
  | .var i => i < bound
  | .load a => varsBelow bound a
  | .op _ a b | .mul a b | .cmp _ a b => varsBelow bound a ∧ varsBelow bound b
  | .shift _ a _ => varsBelow bound a

theorem eval_varsBelow_set (L : Layout) (bound q : Nat) (hq : bound ≤ q) (val : Word) (ok' : Bool)
    (s : MSt) : ∀ e : FExp, MemFreeE e → varsBelow bound e →
      e.eval L { s with vars := s.vars.set q val, ok := ok' } = e.eval L s
  | .const _, _, _ => rfl
  | .var i, _, hi => by
    simp only [varsBelow] at hi
    simp only [FExp.eval]
    rw [getD_set_ne 0 s.vars q i val (by omega)]
  | .load _, hm, _ => hm.elim
  | .op _ a b, hm, hb => by
    simp only [FExp.eval, eval_varsBelow_set L bound q hq val ok' s a hm.1 hb.1,
      eval_varsBelow_set L bound q hq val ok' s b hm.2 hb.2]
  | .mul a b, hm, hb => by
    simp only [FExp.eval, eval_varsBelow_set L bound q hq val ok' s a hm.1 hb.1,
      eval_varsBelow_set L bound q hq val ok' s b hm.2 hb.2]
  | .cmp _ a b, hm, hb => by
    simp only [FExp.eval, eval_varsBelow_set L bound q hq val ok' s a hm.1 hb.1,
      eval_varsBelow_set L bound q hq val ok' s b hm.2 hb.2]
  | .shift _ a _, hm, hb => by
    simp only [FExp.eval, eval_varsBelow_set L bound q hq val ok' s a hm hb]

/-- Well-formedness of one `GlueStmt` relative to `(resVar, q0)`:
- every expression is memory-free;
- `load` destinations and `pure` statements do not clobber `resVar` or request registers `≥ q0`;
- `store` values read only variables `< q0`;
- every `ffi` call matches its `CoprocKind`'s exact `inWords` and `outWords`! -/
def GlueStmt.WF (resVar q0 : Nat) : GlueStmt → Prop
  | .pure s => MemFree s ∧ NoWrite resVar s
  | .load x _ => x ≠ resVar ∧ x < q0
  | .store _ v => MemFreeE v ∧ varsBelow q0 v
  | .assertZero e => MemFreeE e
  | .assertEq a b => MemFreeE a ∧ MemFreeE b
  | .assertLt a b => MemFreeE a ∧ MemFreeE b
  | .witness _ g => MemFreeE g
  | .ffi kind ins outs => ins.length = kind.inWords ∧ outs.length = kind.outWords

/-- Well-formedness of a `GlueProgram`: disjoint request/response pools below `nvars` and above
`baseVar` and `resultVar`, with every statement well-formed. -/
def GlueProgram.WF (P : GlueProgram) : Prop :=
  P.baseVar < P.firstReq ∧
  P.resultVar < P.firstReq ∧
  P.firstReq + (P.body.map GlueStmt.reqCount).sum ≤ P.firstResp ∧
  P.firstResp + (P.body.map GlueStmt.respCount).sum ≤ P.nvars ∧
  ∀ st ∈ P.body, st.WF P.resultVar P.firstReq

/-- The expression scan rejects loads. A store also reserves the
request registers by bounding every variable in its value. -/
def scanExpr (limit : Option Nat) : FExp → Bool
  | .const _ => true
  | .var i => match limit with | none => true | some n => decide (i < n)
  | .load _ => false
  | .op _ a b | .mul a b | .cmp _ a b => scanExpr limit a && scanExpr limit b
  | .shift _ a _ => scanExpr limit a

theorem scanExpr_free (e : FExp) : scanExpr none e = true ↔ MemFreeE e := by
  induction e <;> simp [scanExpr, MemFreeE, *]

theorem scanExpr_store (n : Nat) (e : FExp) :
    scanExpr (some n) e = true ↔ MemFreeE e ∧ varsBelow n e := by
  induction e <;> simp [scanExpr, MemFreeE, varsBelow, *, and_assoc, and_left_comm, and_comm]

def scanPure (res : Nat) : FStmt → Bool
  | .skip => true
  | .assign i e => decide (i ≠ res) && scanExpr none e
  | .store _ _ => false
  | .seq a b => scanPure res a && scanPure res b
  | .ite c a b => scanExpr none c && scanPure res a && scanPure res b
  | .while _ c b => scanExpr none c && scanPure res b

theorem scanPure_iff (res : Nat) (s : FStmt) :
    scanPure res s = true ↔ MemFree s ∧ NoWrite res s := by
  induction s <;> simp [scanPure, scanExpr_free, MemFree, NoWrite, *, and_assoc, and_left_comm, and_comm]

def GlueStmt.check (res q : Nat) : GlueStmt → Bool
  | .pure s => scanPure res s
  | .load i _ => decide (i ≠ res ∧ i < q)
  | .store _ v => scanExpr (some q) v
  | .assertZero e | .witness _ e => scanExpr none e
  | .assertEq a b | .assertLt a b => scanExpr none a && scanExpr none b
  | .ffi kind ins outs => ins.length == kind.inWords && outs.length == kind.outWords

theorem GlueStmt.checked {s : GlueStmt} {res q : Nat} (ok : s.check res q = true) :
    s.WF res q := by
  cases s <;> simpa [GlueStmt.check, GlueStmt.WF, scanExpr_free, scanExpr_store, scanPure_iff] using ok

def GlueProgram.check (P : GlueProgram) : Bool :=
  decide (P.baseVar < P.firstReq ∧ P.resultVar < P.firstReq ∧
    P.firstReq + (P.body.map GlueStmt.reqCount).sum ≤ P.firstResp ∧
    P.firstResp + (P.body.map GlueStmt.respCount).sum ≤ P.nvars) &&
  P.body.all (GlueStmt.check P.resultVar P.firstReq)

theorem GlueProgram.checked {P : GlueProgram} (h : P.check = true) : P.WF := by
  rw [GlueProgram.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨base, result, req, resp⟩, body⟩ := h
  exact ⟨base, result, req, resp, fun s hs => GlueStmt.checked (body s hs)⟩

theorem lowerStmts_wf (baseVar resVar q0 : Nat) :
    ∀ (stmts : List GlueStmt) (q r : Nat),
      (∀ st ∈ stmts, st.WF resVar q0) → q0 ≤ q →
      q + (stmts.map GlueStmt.reqCount).sum ≤ r →
      ∀ s ∈ lowerStmts baseVar resVar stmts q r, s.WF
  | [], _, _, _, _, _, _, h => by simp [lowerStmts] at h
  | st :: rest, q, r, hwf, hq, hr, s, hs => by
    simp only [lowerStmts, List.mem_cons] at hs
    have hst := hwf st List.mem_cons_self
    rcases hs with rfl | hs
    · cases st with
      | pure p => exact hst.1
      | load x c =>
        simp only [GlueStmt.lowerOne, Step.WF]
        refine ⟨memFreeE_cellAddrExpr baseVar c, ?_, ?_⟩
        · have := hst.2; omega
        · simp only [List.map_cons, List.sum_cons, GlueStmt.reqCount] at hr; omega
      | store c v => exact ⟨memFreeE_cellAddrExpr baseVar c, hst.1⟩
      | assertZero e => exact ⟨trivial, hst⟩
      | assertEq a b => exact ⟨trivial, hst.1, hst.2⟩
      | assertLt a b => exact ⟨trivial, ⟨hst.1, hst.2⟩, trivial⟩
      | witness _ g => exact ⟨trivial, hst⟩
      | ffi kind ins outs => exact memFree_seqAll_glue _ (memFree_assignCellAddrs baseVar q _)
    · refine lowerStmts_wf baseVar resVar q0 rest (q + st.reqCount) (r + st.respCount)
        (fun t ht => hwf t (List.mem_cons_of_mem st ht)) (by omega) ?_ s hs
      simp only [List.map_cons, List.sum_cons] at hr
      cases st <;> simp [GlueStmt.reqCount, GlueStmt.respCount] at hr ⊢ <;> omega

/-- **Lowering well-formedness:** every lowered step of a well-formed `GlueProgram` is a valid
`PanZk.Zkvm.Step` (`Step.WF`), so `PanZk.Zkvm.run_sound` applies directly. -/
theorem glue_lower_wf (P : GlueProgram) (hP : P.WF) : ∀ s ∈ P.lower, s.WF :=
  lowerStmts_wf P.baseVar P.resultVar P.firstReq P.body P.firstReq P.firstResp
    hP.2.2.2.2 (Nat.le_refl _) hP.2.2.1

/-! ## 4. BitVec word lemmas for `assertZero`, `assertEq`, `assertLt` -/

theorem word_or_eq_zero {a b : Word} : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i
    · have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or] at this
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at this ⊢
    · have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or] at this
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at this ⊢
  · rintro ⟨rfl, rfl⟩; simp

theorem word_xor_eq_zero {a b : Word} : (a ^^^ b) = 0 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i
    have := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_xor] at this
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at this ⊢
  · rintro rfl; simp

theorem cmp_lower_xor_one_eq_zero {a b : Word} :
    (boolWord (wordCmp .Lower a b) ^^^ (1 : Word)) = 0 ↔ a.toNat < b.toNat := by
  unfold boolWord wordCmp
  by_cases h : a.toNat < b.toNat <;> simp [h]

/-! ## 5. Soundness of angelic `@witness`, assertions, and typed FFI (`angelic_witness_sound`) -/

/-- Exact predicate checked by one `GlueStmt` at its source execution state `s` (and next state `s'`). -/
def GlueStmt.HoldsAt (H : Nat → List Word → List Word) (L : Layout) (baseVar : Nat) :
    GlueStmt → MSt → MSt → Prop
  | .pure _, _, _ => True
  | .load x c, s, s' =>
    let r := selLoad s.mem L.base (cellAddrExpr baseVar c |>.eval L s).1
    r.2 = true ∧ s'.vars.getD x 0 = r.1
  | .store c v, s, s' =>
    let a := (cellAddrExpr baseVar c |>.eval L s).1
    (selLoad s.mem L.base a).2 = true ∧ s'.mem = selStore true s.mem L.base a (v.eval L s).1
  | .assertZero e, s, _ => (e.eval L s).1 = 0 ∧ (e.eval L s).2 = true
  | .assertEq a b, s, _ => (a.eval L s).1 = (b.eval L s).1 ∧ (a.eval L s).2 = true ∧ (b.eval L s).2 = true
  | .assertLt a b, s, _ => (a.eval L s).1.toNat < (b.eval L s).1.toNat ∧ (a.eval L s).2 = true ∧ (b.eval L s).2 = true
  | .witness _ g, s, _ => (g.eval L s).1 = 0 ∧ (g.eval L s).2 = true
  | .ffi kind ins outs, s, s' =>
    let inAddrs := ins.map fun c => (cellAddrExpr baseVar c |>.eval L s).1
    let outAddrs := outs.map fun c => (cellAddrExpr baseVar c |>.eval L s).1
    let res := callMem (H kind.callId) L.base s.mem inAddrs outAddrs
    res.2 = true ∧ s'.mem = res.1

/-- Inductive predicate: every `GlueStmt` in `stmts` holds at its exact step during source execution
starting from `s`. -/
def AllHold (H : Nat → List Word → List Word) (L : Layout) (baseVar resVar : Nat) :
    List GlueStmt → Nat → Nat → MSt → Prop
  | [], _, _, _ => True
  | st :: rest, q, r, s =>
    let s' := (st.lowerOne baseVar resVar q r).exec H L s
    st.HoldsAt H L baseVar s s' ∧
    AllHold H L baseVar resVar rest (q + st.reqCount) (r + st.respCount) s'

private theorem mexec_ok_imp (L : Layout) : ∀ (p : FStmt) (en : Bool) (s : MSt),
    (mexec L p en s).ok = true → s.ok = true
  | .skip, _, _, h => h
  | .assign _ _, _, _, h => by simp only [mexec, Bool.and_eq_true] at h; exact h.1
  | .store _ _, _, _, h => by simp only [mexec, Bool.and_eq_true] at h; exact h.1
  | .seq a b, _, _, h => mexec_ok_imp L a _ _ (mexec_ok_imp L b _ _ h)
  | .ite _ t e, _, _, h => by
    have h1 := mexec_ok_imp L e _ _ h
    have h2 := mexec_ok_imp L t _ _ h1
    simp only [Bool.and_eq_true] at h2; exact h2.1
  | .while n c b, en, s, h => by
    suffices hl : ∀ k en' st', (mloop L c (mexec L b) k en' st').ok = true → st'.ok = true from hl n en s h
    intro k
    induction k with
    | zero => intro _ _ hk; simp only [mloop, Bool.and_eq_true] at hk; exact hk.1
    | succ k ih =>
      intro en' st' hk
      have h1 := ih _ _ hk
      have h2 := mexec_ok_imp L b _ _ h1
      simp only [Bool.and_eq_true] at h2; exact h2.1.1

theorem mexec_vars_length (L : Layout) : ∀ (p : FStmt) (en : Bool) (s : MSt),
    (mexec L p en s).vars.length = s.vars.length
  | .skip, _, _ => rfl
  | .assign _ _, en, _ => by cases en <;> simp [mexec]
  | .store _ _, _, _ => rfl
  | .seq a b, en, s => by simp only [mexec, mexec_vars_length L b, mexec_vars_length L a]
  | .ite _ t e, _, _ => by simp only [mexec, mexec_vars_length L e, mexec_vars_length L t]
  | .while n c b, en, s => by
    simp only [mexec]
    suffices hl : ∀ k en' st', (mloop L c (mexec L b) k en' st').vars.length = st'.vars.length from
      hl n en s
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih => intro en' st'; rw [mloop_succ, ih, mexec_vars_length L b]; rfl

private theorem step_exec_ok_imp (H : Nat → List Word → List Word) (L : Layout) (st : Step) (s : MSt)
    (h : (st.exec H L s).ok = true) : s.ok = true := by
  cases st with
  | call f pre qin qout =>
    simp only [Step.exec, Bool.and_eq_true] at h
    exact mexec_ok_imp L pre true s h.1
  | pure p => exact mexec_ok_imp L p true s h
  | load x q r a => exact mexec_ok_imp L _ true s h
  | store q qv a v => exact mexec_ok_imp L _ true s h

private theorem execAll_ok_imp (H : Nat → List Word → List Word) (L : Layout) :
    ∀ (steps : List Step) (s : MSt), (execAll H L steps s).ok = true → s.ok = true
  | [], _, h => h
  | st :: rest, s, h => step_exec_ok_imp H L st s (execAll_ok_imp H L rest _ h)

private theorem getD_set_self_lt {α : Type} (d : α) (l : List α) (i : Nat) (v : α) (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

private theorem eval_cellAddrExpr_congr (L : Layout) (baseVar c : Nat) (s s' : MSt)
    (hb : s'.vars.getD baseVar 0 = s.vars.getD baseVar 0) :
    (cellAddrExpr baseVar c).eval L s' = (cellAddrExpr baseVar c).eval L s := by
  unfold cellAddrExpr
  split <;> simp only [FExp.eval, hb]

private theorem exec_assignCellAddrs_mem (L : Layout) (baseVar : Nat) :
    ∀ (q : Nat) (cs : List Nat) (s : MSt),
      (mexec L (seqAll (assignCellAddrs baseVar q cs)) true s).mem = s.mem
  | _, [], _ => rfl
  | q, c :: cs, s => by
    simp only [assignCellAddrs, seqAll, mexec]
    exact exec_assignCellAddrs_mem L baseVar (q + 1) cs _

private theorem exec_assignCellAddrs_getD (L : Layout) (baseVar : Nat) :
    ∀ (q : Nat) (cs : List Nat) (s : MSt) (i : Nat),
      baseVar < q → q + cs.length ≤ s.vars.length → (hi : i < cs.length) →
      (mexec L (seqAll (assignCellAddrs baseVar q cs)) true s).vars.getD (q + i) 0 =
        ((cellAddrExpr baseVar (cs[i]'hi)).eval L s).1
  | _, [], _, _, _, _, hi => by simp at hi
  | q, c :: cs, s, i, hbq, hlen, hi => by
    simp only [assignCellAddrs, seqAll, mexec, Bool.not_true, Bool.false_or, ite_true]
    let s' : MSt := { s with
      vars := s.vars.set q ((cellAddrExpr baseVar c).eval L s).1
      ok := s.ok && ((cellAddrExpr baseVar c).eval L s).2 }
    have hbEq : s'.vars.getD baseVar 0 = s.vars.getD baseVar 0 :=
      getD_set_ne 0 s.vars q baseVar _ (by omega)
    cases i with
    | zero =>
      have hnw : NoWrite q (seqAll (assignCellAddrs baseVar (q + 1) cs)) :=
        noWrite_seqAll q _ (noWrite_assignCellAddrs baseVar q (q + 1) cs (by omega))
      show (mexec L (seqAll (assignCellAddrs baseVar (q + 1) cs)) true s').vars.getD q 0 =
        ((cellAddrExpr baseVar c).eval L s).1
      rw [mexec_noWrite_var L q _ hnw true s']
      exact getD_set_self_lt 0 s.vars q _ (by simp only [List.length_cons] at hlen; omega)
    | succ i =>
      have hlen' : (q + 1) + cs.length ≤ s'.vars.length := by
        simp only [s', List.length_set]
        simp only [List.length_cons] at hlen; omega
      have hih := exec_assignCellAddrs_getD L baseVar (q + 1) cs s' i (by omega) hlen'
        (by simp only [List.length_cons] at hi; omega)
      rw [show q + (i + 1) = (q + 1) + i by omega, hih, eval_cellAddrExpr_congr L baseVar _ s s' hbEq]
      rfl

private theorem readVars_assignCellAddrs (L : Layout) (baseVar q : Nat) (ins outs : List Nat) (s : MSt)
    (hbq : baseVar < q) (hlen : q + ins.length + outs.length ≤ s.vars.length) :
    let s1 := mexec L (seqAll (assignCellAddrs baseVar q (ins ++ outs))) true s
    readVars s1 ((List.range ins.length).map (q + ·)) =
        ins.map (fun c => ((cellAddrExpr baseVar c).eval L s).1) ∧
    readVars s1 ((List.range outs.length).map (q + ins.length + ·)) =
        outs.map (fun c => ((cellAddrExpr baseVar c).eval L s).1) := by
  have htot : q + (ins ++ outs).length ≤ s.vars.length := by simp only [List.length_append]; omega
  constructor
  · apply List.ext_getElem (by simp [readVars])
    intro i h1 h2
    have hi : i < ins.length := by simpa [readVars] using h1
    simp only [readVars, List.getElem_map, List.getElem_range]
    have hg := exec_assignCellAddrs_getD L baseVar q (ins ++ outs) s i hbq htot
      (by simp only [List.length_append]; omega)
    rw [hg, List.getElem_append_left hi]
  · apply List.ext_getElem (by simp [readVars])
    intro i h1 h2
    have hi : i < outs.length := by simpa [readVars] using h1
    simp only [readVars, List.getElem_map, List.getElem_range]
    have hg := exec_assignCellAddrs_getD L baseVar q (ins ++ outs) s (ins.length + i) hbq htot
      (by simp only [List.length_append]; omega)
    rw [show q + ins.length + i = q + (ins.length + i) by omega, hg]
    have hidx : (ins ++ outs)[ins.length + i]'(by simp only [List.length_append]; omega) = outs[i]'hi := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    rw [hidx]

private theorem accOr_res_zero (L : Layout) (resVar : Nat) (e : FExp) (s : MSt)
    (hresLt : resVar < s.vars.length)
    (hok : (mexec L (accOr resVar e) true s).ok = true)
    (hres : (mexec L (accOr resVar e) true s).vars.getD resVar 0 = 0) :
    s.vars.getD resVar 0 = 0 ∧ (e.eval L s).1 = 0 ∧ (e.eval L s).2 = true := by
  simp only [accOr, mexec, FExp.eval, binopW, Bool.true_and, Bool.not_true, Bool.false_or, ite_true,
    Bool.and_eq_true] at hok hres
  rw [getD_set_self_lt 0 s.vars resVar _ hresLt] at hres
  obtain ⟨h0, he0⟩ := word_or_eq_zero.mp hres
  exact ⟨h0, he0, hok.2⟩

private theorem lowerStmts_res_zero (H : Nat → List Word → List Word) (L : Layout)
    (baseVar resVar q0 : Nat) (hbaseQ0 : baseVar < q0) (hresQ0 : resVar < q0) :
    ∀ (stmts : List GlueStmt) (q r : Nat) (s : MSt),
      (∀ st ∈ stmts, st.WF resVar q0) → q0 ≤ q →
      q + (stmts.map GlueStmt.reqCount).sum ≤ r →
      r + (stmts.map GlueStmt.respCount).sum ≤ s.vars.length →
      (execAll H L (lowerStmts baseVar resVar stmts q r) s).ok = true →
      (execAll H L (lowerStmts baseVar resVar stmts q r) s).vars.getD resVar 0 = 0 →
      s.vars.getD resVar 0 = 0 ∧
      AllHold H L baseVar resVar stmts q r s
  | [], _, _, _, _, _, _, _, _, hres => ⟨hres, trivial⟩
  | st :: rest, q, r, s, hwf, hq, hr, hrlen, hok, hres => by
    have hstWf := hwf st List.mem_cons_self
    let step := st.lowerOne baseVar resVar q r
    let s1 := step.exec H L s
    have hok1 : s1.ok = true := execAll_ok_imp H L _ s1 hok
    have hlen1 : s1.vars.length = s.vars.length := by
      cases st with
      | pure p => exact mexec_vars_length L p true s
      | load _ _ => exact mexec_vars_length L _ true s
      | store _ _ => exact mexec_vars_length L _ true s
      | assertZero _ | assertEq _ _ | assertLt _ _ | witness _ _ => exact mexec_vars_length L _ true s
      | ffi _ _ _ => exact mexec_vars_length L _ true s
    have hresLt : resVar < s.vars.length := by omega
    have hrRest : q + st.reqCount + (rest.map GlueStmt.reqCount).sum ≤ r + st.respCount := by
      simp only [List.map_cons, List.sum_cons] at hr
      cases st <;> simp [GlueStmt.reqCount, GlueStmt.respCount] at hr ⊢ <;> omega
    have hrlenRest : r + st.respCount + (rest.map GlueStmt.respCount).sum ≤ s1.vars.length := by
      rw [hlen1]; simp only [List.map_cons, List.sum_cons] at hrlen; omega
    have hnext := lowerStmts_res_zero H L baseVar resVar q0 hbaseQ0 hresQ0 rest
      (q + st.reqCount) (r + st.respCount) s1
      (fun t ht => hwf t (List.mem_cons_of_mem st ht)) (by omega) hrRest hrlenRest hok hres
    obtain ⟨hres1, hallRest⟩ := hnext
    cases st with
    | pure p =>
      have hnv : s1.vars.getD resVar 0 = s.vars.getD resVar 0 :=
        mexec_noWrite_var L resVar p hstWf.2 true s
      exact ⟨hnv.symm.trans hres1, trivial, hallRest⟩
    | load x c =>
      have hqLt : q < s.vars.length := by
        simp only [List.map_cons, List.sum_cons, GlueStmt.reqCount] at hr; omega
      have hrLt : r < s.vars.length := by
        simp only [List.map_cons, List.sum_cons, GlueStmt.respCount] at hrlen; omega
      have hxLt : x < s.vars.length := by have := hstWf.2; omega
      have hqNeRes : q ≠ resVar := by omega
      have hrNeRes : r ≠ resVar := by simp only [List.map_cons, List.sum_cons, GlueStmt.reqCount] at hr; omega
      have hxNeRes : x ≠ resVar := hstWf.1
      have hresPrev : s.vars.getD resVar 0 = 0 := by
        simp only [s1, step, GlueStmt.lowerOne, Step.exec, Step.src, mexec,
          Bool.not_true, Bool.false_or, ite_true] at hres1
        rw [getD_set_ne 0 _ x resVar _ hxNeRes, getD_set_ne 0 _ r resVar _ hrNeRes,
          getD_set_ne 0 _ q resVar _ hqNeRes] at hres1
        exact hres1
      have hloadOk : (selLoad s.mem L.base ((cellAddrExpr baseVar c).eval L s).1).2 = true := by
        simp only [s1, step, GlueStmt.lowerOne, Step.exec, Step.src, mexec, FExp.eval,
          Bool.true_and, Bool.not_true, Bool.false_or, ite_true, Bool.and_true, Bool.and_eq_true] at hok1
        rw [getD_set_self_lt 0 s.vars q _ hqLt] at hok1
        exact hok1.2
      have hloadVal : s1.vars.getD x 0 = (selLoad s.mem L.base ((cellAddrExpr baseVar c).eval L s).1).1 := by
        simp only [s1, step, GlueStmt.lowerOne, Step.exec, Step.src, mexec, FExp.eval,
          Bool.true_and, Bool.not_true, Bool.false_or, ite_true]
        rw [getD_set_self_lt 0 _ x _ (by simp [hxLt]),
          getD_set_self_lt 0 _ r _ (by simp [hrLt]),
          getD_set_self_lt 0 s.vars q _ hqLt]
      exact ⟨hresPrev, ⟨hloadOk, hloadVal⟩, hallRest⟩
    | store c v =>
      have hqLt : q < s.vars.length := by
        simp only [List.map_cons, List.sum_cons, GlueStmt.reqCount] at hr; omega
      have hq1Lt : q + 1 < s.vars.length := by
        simp only [List.map_cons, List.sum_cons, GlueStmt.reqCount] at hr; omega
      have hresPrev : s.vars.getD resVar 0 = 0 := by
        simp only [s1, step, GlueStmt.lowerOne, Step.exec, Step.src, mexec,
          Bool.not_true, Bool.false_or, ite_true] at hres1
        rw [getD_set_ne 0 _ (q + 1) resVar _ (by omega), getD_set_ne 0 _ q resVar _ (by omega)] at hres1
        exact hres1
      have hstoreOk : (selLoad s.mem L.base ((cellAddrExpr baseVar c).eval L s).1).2 = true := by
        simp only [s1, step, GlueStmt.lowerOne, Step.exec, Step.src, mexec, FExp.eval,
          Bool.true_and, Bool.not_true, Bool.false_or, ite_true, Bool.and_true, Bool.and_eq_true] at hok1
        rw [getD_set_ne 0 _ (q + 1) q _ (by omega), getD_set_self_lt 0 s.vars q _ hqLt] at hok1
        exact hok1.2
      let sq : MSt :=
        { s with
          vars := s.vars.set q ((cellAddrExpr baseVar c).eval L s).1
          ok := s.ok && ((cellAddrExpr baseVar c).eval L s).2 }
      have hstoreMem : s1.mem = selStore true s.mem L.base ((cellAddrExpr baseVar c).eval L s).1
          (v.eval L sq).1 := by
        simp only [s1, step, GlueStmt.lowerOne, Step.exec, Step.src, mexec, FExp.eval,
          Bool.true_and, Bool.not_true, Bool.false_or, ite_true]
        rw [getD_set_ne 0 _ (q + 1) q _ (by omega), getD_set_self_lt 0 s.vars q _ hqLt,
          getD_set_self_lt 0 _ (q + 1) _ (by simp [hq1Lt])]
      have hvEq : (v.eval L sq).1 = (v.eval L s).1 :=
        congrArg Prod.fst (eval_varsBelow_set L q0 q hq _ _ s v hstWf.1 hstWf.2)
      rw [hvEq] at hstoreMem
      exact ⟨hresPrev, ⟨hstoreOk, hstoreMem⟩, hallRest⟩
    | assertZero e =>
      obtain ⟨h0, he0, heok⟩ := accOr_res_zero L resVar e s hresLt hok1 hres1
      exact ⟨h0, ⟨he0, heok⟩, hallRest⟩
    | assertEq a b =>
      obtain ⟨h0, he0, heok⟩ := accOr_res_zero L resVar (.op .Xor a b) s hresLt hok1 hres1
      simp only [FExp.eval, binopW, Bool.and_eq_true] at he0 heok
      exact ⟨h0, ⟨word_xor_eq_zero.mp he0, heok.1, heok.2⟩, hallRest⟩
    | assertLt a b =>
      obtain ⟨h0, he0, heok⟩ := accOr_res_zero L resVar (.op .Xor (.cmp .Lower a b) (.const 1)) s hresLt hok1 hres1
      simp only [FExp.eval, binopW, Bool.and_eq_true, Bool.and_true] at he0 heok
      exact ⟨h0, ⟨cmp_lower_xor_one_eq_zero.mp he0, heok.1, heok.2⟩, hallRest⟩
    | witness _ g =>
      obtain ⟨h0, hg0, hgok⟩ := accOr_res_zero L resVar g s hresLt hok1 hres1
      exact ⟨h0, ⟨hg0, hgok⟩, hallRest⟩
    | ffi kind ins outs =>
      have hnw : NoWrite resVar (seqAll (assignCellAddrs baseVar q (ins ++ outs))) :=
        noWrite_seqAll resVar _ (noWrite_assignCellAddrs baseVar resVar q _ (by omega))
      have hresPrev : s.vars.getD resVar 0 = 0 := by
        simp only [s1, step, GlueStmt.lowerOne, Step.exec] at hres1
        rw [mexec_noWrite_var L resVar _ hnw true s] at hres1
        exact hres1
      have hlenQ : q + ins.length + outs.length ≤ s.vars.length := by
        simp only [List.map_cons, List.sum_cons, GlueStmt.reqCount] at hr; omega
      obtain ⟨hrIn, hrOut⟩ := readVars_assignCellAddrs L baseVar q ins outs s (by omega) hlenQ
      have hmemPre := exec_assignCellAddrs_mem L baseVar q (ins ++ outs) s
      simp only [s1, step, GlueStmt.lowerOne, Step.exec, Bool.and_eq_true] at hok1
      refine ⟨hresPrev, ?_, hallRest⟩
      simp only [GlueStmt.HoldsAt, GlueStmt.lowerOne, Step.exec]
      rw [hmemPre, hrIn, hrOut] at hok1 ⊢
      exact ⟨hok1.2, rfl⟩

/-- **Angelic `@witness` & typed FFI soundness (`angelic_witness_sound`).**
If the handlers accept every load, store, and typed coprocessor FFI call of an externalized
`GlueProgram` run (`run H (P.layout base) P.lower sIn (mem, true)`), and the externalized run
terminates normally with `ok = true` and `resultVar = 0`, then there exists an angelic witness
assignment `w_angelic : Nat → Word` (matching `sIn.vars` on `P.witnessVars`) such that:
1. the source program `execAll H (P.layout base) P.lower (setMem sIn mem)` terminates normally
   with `ok = true`, `resultVar = 0`, and the handlers' final memory;
2. every `assertZero`, `assertEq`, `assertLt`, angelic `@witness` guard, `load`, `store`, and typed
   `ffi` call in `P.body` holds at its exact execution step (`AllHold`)! -/
theorem angelic_witness_sound (H : Nat → List Word → List Word) (P : GlueProgram) (hP : P.WF)
    (base : Word) (sIn : MSt) (mem : List Word)
    (hlen : sIn.vars.length = P.nvars)
    (hrun : (run H (P.layout base) P.lower sIn (mem, true)).2.2 = true)
    (hokOut : (mexec (extLayout (P.layout base)) P.externalize true sIn).ok = true)
    (hresOut : (mexec (extLayout (P.layout base)) P.externalize true sIn).vars.getD P.resultVar 0 = 0) :
    ∃ w_angelic : Nat → Word,
      (∀ v ∈ P.witnessVars, w_angelic v = sIn.vars.getD v 0) ∧
      (execAll H (P.layout base) P.lower (setMem sIn mem)).ok = true ∧
      (execAll H (P.layout base) P.lower (setMem sIn mem)).vars.getD P.resultVar 0 = 0 ∧
      (execAll H (P.layout base) P.lower (setMem sIn mem)).mem =
        (run H (P.layout base) P.lower sIn (mem, true)).2.1 ∧
      AllHold H (P.layout base) P.baseVar P.resultVar P.body P.firstReq P.firstResp (setMem sIn mem) := by
  let L := P.layout base
  have hsound := run_sound H L P.lower (glue_lower_wf P hP) sIn mem hrun
  rw [run_ext] at hsound
  have hExt : seqAll (P.lower.map Step.ext) = P.externalize := rfl
  rw [hExt] at hsound
  have hokExec : (execAll H L P.lower (setMem sIn mem)).ok = true := by
    rw [hsound, setMem_ok]; exact hokOut
  have hresExec : (execAll H L P.lower (setMem sIn mem)).vars.getD P.resultVar 0 = 0 := by
    rw [hsound, setMem_vars]; exact hresOut
  have hmemExec : (execAll H L P.lower (setMem sIn mem)).mem =
      (run H L P.lower sIn (mem, true)).2.1 := by
    rw [hsound, setMem_mem]
  have hall := (lowerStmts_res_zero H L P.baseVar P.resultVar P.firstReq hP.1 hP.2.1
    P.body P.firstReq P.firstResp (setMem sIn mem) hP.2.2.2.2 (Nat.le_refl _) hP.2.2.1
    (by simp [hlen, hP.2.2.2.1]) hokExec hresExec).2
  exact ⟨fun v => sIn.vars.getD v 0, fun _ _ => rfl, hokExec, hresExec, hmemExec, hall⟩

/-! ## 6. Positive check & negative falsifier for `@witness` guards -/

/-- Minimal 1-register `@witness` program with a configurable `guard` expression on register `2`. -/
def witnessTestProg (guard : FExp) : GlueProgram where
  baseVar := 0
  resultVar := 1
  decls := [⟨0, .pub, "base"⟩, ⟨1, .pub, "result"⟩, ⟨2, .sec, "w_angelic"⟩]
  slices := []
  witnessVars := [2]
  firstReq := 3
  firstResp := 3
  nvars := 3
  ncells := 0
  body := [.witness 2 guard]

/-- Positive check: guarding `@witness 2` with `var 2 ^ 42` forces the extracted angelic witness
value to equal `42`. -/
theorem guarded_angelic_witness_forces_exact_value (H : Nat → List Word → List Word)
    (sIn : MSt) (hlen : sIn.vars.length = 3)
    (hrun : (run H ((witnessTestProg (.op .Xor (.var 2) (.const 42))).layout 0)
      (witnessTestProg (.op .Xor (.var 2) (.const 42))).lower sIn ([], true)).2.2 = true)
    (hokOut : (mexec (extLayout ((witnessTestProg (.op .Xor (.var 2) (.const 42))).layout 0))
      (witnessTestProg (.op .Xor (.var 2) (.const 42))).externalize true sIn).ok = true)
    (hresOut : (mexec (extLayout ((witnessTestProg (.op .Xor (.var 2) (.const 42))).layout 0))
      (witnessTestProg (.op .Xor (.var 2) (.const 42))).externalize true sIn).vars.getD 1 0 = 0) :
    ∃ w_angelic : Nat → Word, w_angelic 2 = 42 := by
  have hwf : (witnessTestProg (.op .Xor (.var 2) (.const 42))).WF :=
    GlueProgram.checked (by decide)
  obtain ⟨w, hw, _, _, _, hall⟩ := angelic_witness_sound H _ hwf 0 sIn [] hlen hrun hokOut hresOut
  have hg : ((FExp.op .Xor (.var 2) (.const 42)).eval ((witnessTestProg _).layout 0) (setMem sIn [])).1 = 0 :=
    hall.1.1
  simp only [FExp.eval, binopW, setMem_vars] at hg
  refine ⟨w, ?_⟩
  rw [hw 2 (by simp [witnessTestProg])]
  exact word_xor_eq_zero.mp hg

/-- **Negative falsifier:** omitting the `assert` guard (`guard = .const 0`) on an angelic
`@witness` register admits an accepting run with `ok = true` and `result = 0` for ANY forged
witness value `forged` (e.g. `0xDEADBEEF`), proving that the guard constraint is load-bearing. -/
theorem unguarded_angelic_witness_allows_forged_value (H : Nat → List Word → List Word)
    (forged : Word) :
    let P := witnessTestProg (.const 0)
    let sIn : MSt := { vars := [0, 0, forged], mem := [], clock := 0, ok := true }
    (run H (P.layout 0) P.lower sIn ([], true)).2.2 = true ∧
    (mexec (extLayout (P.layout 0)) P.externalize true sIn).ok = true ∧
    (mexec (extLayout (P.layout 0)) P.externalize true sIn).vars.getD P.resultVar 0 = 0 ∧
    sIn.vars.getD 2 0 = forged := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp [witnessTestProg, GlueProgram.externalize, GlueProgram.lower, lowerStmts, GlueStmt.lowerOne,
    externalize, seqAll, Step.ext, accOr, mexec, FExp.eval, binopW]

end PanZk.Zkvm.AppGlue
