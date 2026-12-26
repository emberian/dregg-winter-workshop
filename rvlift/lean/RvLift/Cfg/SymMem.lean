-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.ByteMem

/-!
# `RvLift.Cfg.SymMem` — Symbolic `(base_reg + const_off)` Intra-Superblock Store Forwarding

Eliminates `MemTwist` port traffic for intra-superblock stack and struct accesses (`sd [sp + 24]`
followed by `ld [sp + 24]`, or narrow sub-word forwarding `sd [sp + 24]` followed by `lwu [sp + 28]`)
**even when `sp` is a dynamic runtime input wire**, and flushes dirty `SLog` entries to `ByteMem`
before potentially-aliasing stores and at superblock exit so inter-superblock memory is 100%
canonical in `MemTwist`:

1. **Symbolic Addresses (`SymAddr`)**:
   - `.const addr`: compile-time 64-bit constant address.
   - `.based baseWire off`: runtime wire `w baseWire` plus 64-bit constant offset `off`.
   - `.dyn addrWire`: arbitrary runtime wire `w addrWire`.
   - Two `.based b off₁` and `.based b off₀` sharing the same base wire `b` have exact constant
     64-bit modular difference `(w b + off₁) - (w b + off₀) = off₁ - off₀` for *every* runtime
     value `w b` (`SymAddr.relOffset?_sound`).

2. **Intra-Superblock Store-to-Load Forwarding & Dead-Store Elimination**:
   - `symForwardLoad`: forwards `.hit r off` directly in wires (`op.ext (val r.val >>> (8 * off))`)
     with **zero** `MemTwist` ports whenever the newest potentially-overlapping store shares the
     base wire and covers all loaded bytes; returns `.bypass` when all live `SLog` stores are
     statically disjoint; returns `.mustFlush` on any dynamic/partial alias (`symMem_forward_eq`).
   - `symPushOverwrite`: drops older `SLog` records statically overwritten by a newer same-base
     store (`symMem_drop_overwritten_eq`), saving `MemTwist` writes for dead stack spills.

3. **Canonical Flush to `ByteMem` (`symMem_flush_sound`)**:
   - `SLogFlush`: flushes `SLog` oldest-first into aligned 8-byte `ByteMem` `PW` operations,
     emptying `SLog` to `[]` so `portMem` equals `symStoreMem` across all `2^64` bytes under
     `PortValid e`.
   - `#tooth tooth_cross_base_unflushed_forward_unsound`: proves that treating distinct base wires
     (`b₁ ≠ b₀`, e.g. `a0` pointing into `sp`'s stack frame) as disjoint returns stale data.
-/

namespace RvLift.Cfg

open RvLift RvLift.Isa RvLift.Isa.Mem RvLift.Arx

set_option autoImplicit false

/-! ## 1. Symbolic Addresses & Modular Base Cancellation -/

/-- Symbolic 64-bit byte address inside a lifted superblock. -/
inductive SymAddr where
  | const (addr : Word)
  | based (baseWire : Nat) (off : Word)
  | dyn (addrWire : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Runtime 64-bit address of `SymAddr` under wire assignment `w : Nat → Word`. -/
def SymAddr.eval (w : Nat → Word) : SymAddr → Word
  | .const a => a
  | .based b off => w b + off
  | .dyn a => w a

/-- Normalize `(.based b off)` + extra constant displacement `imm` into a single `SymAddr`. -/
def SymAddr.addConst (a : SymAddr) (imm : Word) : SymAddr :=
  match a with
  | .const c => .const (c + imm)
  | .based b off => .based b (off + imm)
  | .dyn wIdx => if imm == 0#64 then .dyn wIdx else .based wIdx imm

theorem SymAddr.eval_addConst (w : Nat → Word) (a : SymAddr) (imm : Word) :
    (a.addConst imm).eval w = a.eval w + imm := by
  cases a with
  | const c => rfl
  | based b off =>
    simp only [SymAddr.addConst, SymAddr.eval, BitVec.add_assoc]
  | dyn wIdx =>
    simp only [SymAddr.addConst]
    by_cases h0 : imm == 0#64
    · have himm : imm = 0#64 := by simpa using h0
      subst himm
      simp [SymAddr.eval]
    · simp [h0, SymAddr.eval]

/-- Compile-time constant difference `a₁ - a₀` when `a₁` and `a₀` share the same base wire
(or are both compile-time constants); `none` when their difference depends on runtime wires. -/
def SymAddr.relOffset? : SymAddr → SymAddr → Option Word
  | .const c₁, .const c₀ => some (c₁ - c₀)
  | .based b₁ off₁, .based b₀ off₀ => if b₁ == b₀ then some (off₁ - off₀) else none
  | _, _ => none

theorem add_off_sub_cancel (x off₁ off₀ : Word) :
    (x + off₁) - (x + off₀) = off₁ - off₀ := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  have h1 := off₁.isLt
  have h0 := off₀.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  omega

/-- **Exact Base-Wire Cancellation (`SymAddr.relOffset?_sound`)**:
Whenever `relOffset? a₁ a₀ = some δ`, `a₁.eval w - a₀.eval w = δ` and `a₀.eval w - a₁.eval w = -δ`
hold for *every* runtime wire assignment `w : Nat → Word` (including across 64-bit wraparound!). -/
theorem SymAddr.relOffset?_sound {a₁ a₀ : SymAddr} {δ : Word}
    (h : SymAddr.relOffset? a₁ a₀ = some δ) (w : Nat → Word) :
    a₁.eval w - a₀.eval w = δ ∧ a₀.eval w - a₁.eval w = -δ := by
  have hmain : a₁.eval w - a₀.eval w = δ := by
    cases a₁ <;> cases a₀ <;> simp [SymAddr.relOffset?] at h
    · exact h
    · obtain ⟨rfl, rfl⟩ := h
      exact add_off_sub_cancel _ _ _
  refine ⟨hmain, ?_⟩
  rw [← hmain, BitVec.neg_sub, BitVec.sub_eq_add_neg, BitVec.add_comm]

/-! ## 2. Symbolic Store Records (`SRec`) & Static Aliasing Predicates -/

/-- One symbolic store record in a superblock's local store buffer `SLog`. -/
structure SRec (α : Type) where
  addr  : SymAddr
  width : SWidth
  val   : α
  deriving DecidableEq, Repr

section SLog

variable {α : Type}

/-- Concretize a symbolic store record under runtime wire assignment `w`. -/
def SRec.toRec (w : Nat → Word) (r : SRec α) : RvLift.Arx.Rec α :=
  ⟨r.addr.eval w, r.width, r.val⟩

/-- Concrete byte memory after applying every store in `log` in chronological order over `M`. -/
def symStoreMem (M : Mem) (w : Nat → Word) (val : α → Word) (log : List (SRec α)) : Mem :=
  log.foldl (fun m r => r.width.store m (r.addr.eval w) (val r.val)) M

theorem symStoreMem_eq_storeMem (M : Mem) (w : Nat → Word) (val : α → Word) (log : List (SRec α)) :
    symStoreMem M w val log = storeMem M val (log.map (SRec.toRec w)) := by
  unfold symStoreMem storeMem
  induction log generalizing M with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.foldl_cons, SRec.toRec]
    exact ih _

theorem symStoreMem_append (M : Mem) (w : Nat → Word) (val : α → Word) (l₁ l₂ : List (SRec α)) :
    symStoreMem M w val (l₁ ++ l₂) = symStoreMem (symStoreMem M w val l₁) w val l₂ := by
  simp [symStoreMem, List.foldl_append]

/-- Definite containment: `r` statically covers all `n` bytes starting at `a`, returning the
compile-time byte offset `(a - r.addr).toNat ∈ {0, ..., r.width.bytes - n}`. -/
def SRec.containsOffset? (r : SRec α) (a : SymAddr) (n : Nat) : Option Nat :=
  match SymAddr.relOffset? a r.addr with
  | some δ => if δ.toNat + n ≤ r.width.bytes then some δ.toNat else none
  | none => none

/-- Boolean predicate that every byte of `r₁` is statically overwritten by `r₂`. -/
def SRec.within (r₁ r₂ : SRec α) : Bool :=
  (r₂.containsOffset? r₁.addr r₁.width.bytes).isSome

/-- Definite disjointness: the `n` bytes at `a` and `r`'s stored bytes share zero addresses at
any runtime valuation `w`. -/
def SRec.disjointFrom (r : SRec α) (a : SymAddr) (n : Nat) : Bool :=
  match SymAddr.relOffset? a r.addr with
  | some δ => decide (r.width.bytes ≤ δ.toNat) && decide (n ≤ (-δ).toNat)
  | none => false

/-- Conservative overlap check (`true` unless `r` and `(a, n)` are provably disjoint). -/
def SRec.mayOverlap (r : SRec α) (a : SymAddr) (n : Nat) : Bool :=
  !r.disjointFrom a n

theorem SRec.containsOffset?_spec {r : SRec α} {a : SymAddr} {n off : Nat}
    (h : r.containsOffset? a n = some off) (hn : 1 ≤ n) (w : Nat → Word) :
    (a.eval w - r.addr.eval w).toNat = off ∧
    off + n ≤ r.width.bytes ∧
    (r.toRec w).overlaps (a.eval w) n = true := by
  unfold SRec.containsOffset? at h
  cases hrel : SymAddr.relOffset? a r.addr with
  | none => rw [hrel] at h; cases h
  | some δ =>
    rw [hrel] at h
    dsimp only at h
    split at h
    · rename_i hle
      injection h with hEq
      subst hEq
      obtain ⟨hd1, _⟩ := SymAddr.relOffset?_sound hrel w
      refine ⟨by rw [hd1], hle, ?_⟩
      simp only [RvLift.Arx.Rec.overlaps, SRec.toRec, hd1, Bool.or_eq_true, decide_eq_true_eq]
      left; omega
    · cases h

theorem SRec.within_toRec {r₁ r₂ : SRec α} (h : r₁.within r₂ = true) (w : Nat → Word) :
    (r₁.toRec w).within (r₂.toRec w) = true := by
  unfold SRec.within at h
  obtain ⟨off, hoff⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨hd, hle, _⟩ := r₂.containsOffset?_spec hoff (RvLift.Arx.bytes_pos r₁.width) w
  simp only [RvLift.Arx.Rec.within, SRec.toRec, decide_eq_true_eq, hd]
  exact hle

theorem SRec.mayOverlap_false_toRec {r : SRec α} {a : SymAddr} {n : Nat}
    (h : r.mayOverlap a n = false) (w : Nat → Word) :
    (r.toRec w).overlaps (a.eval w) n = false := by
  unfold SRec.mayOverlap SRec.disjointFrom at h
  simp only [Bool.not_eq_false'] at h
  cases hrel : SymAddr.relOffset? a r.addr with
  | none => rw [hrel] at h; cases h
  | some δ =>
    rw [hrel] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd1, hd2⟩ := SymAddr.relOffset?_sound hrel w
    simp only [RvLift.Arx.Rec.overlaps, SRec.toRec, hd1, hd2, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    omega

/-! ## 3. Intra-Superblock Store Forwarding & Dead-Store Elimination -/

/-- Outcome of resolving a symbolic load `(op, addr)` against local `SLog`. -/
inductive SymForwardResult (α : Type) where
  /-- Exact wire-level hit in record `r` at constant byte shift `off` (`0` `MemTwist` ports!). -/
  | hit (r : SRec α) (off : Nat)
  /-- Provably disjoint from all `SLog` entries: read directly from canonical `ByteMem` without flushing `SLog`. -/
  | bypass
  /-- Potential dynamic or partial alias: flush `SLog` to `ByteMem` first, then load from `ByteMem`. -/
  | mustFlush
  deriving DecidableEq, Repr

/-- Resolve a load `(op : LOp)` at `addr : SymAddr` against `log : List (SRec α)`. -/
def symForwardLoad (log : List (SRec α)) (op : LOp) (addr : SymAddr) : SymForwardResult α :=
  let bytes := op.width.bytes
  match log.reverse.find? (·.mayOverlap addr bytes) with
  | none => .bypass
  | some r =>
    match r.containsOffset? addr bytes with
    | some off => .hit r off
    | none => .mustFlush

private theorem find?_map_overlaps_none {log : List (SRec α)} {addr : SymAddr} {n : Nat}
    (h : log.reverse.find? (·.mayOverlap addr n) = none) (w : Nat → Word) :
    (log.map (SRec.toRec w)).reverse.find? (·.overlaps (addr.eval w) n) = none := by
  rw [← List.map_reverse, List.find?_map]
  simp only [Option.map_eq_none_iff, List.find?_eq_none] at h ⊢
  intro r hr hcomp
  have hm := h r hr
  cases hmay : r.mayOverlap addr n
  · have hov := SRec.mayOverlap_false_toRec hmay w
    simp [Function.comp, hov] at hcomp
  · exact hm hmay

private theorem find?_overlaps_of_first_mayOverlap :
    ∀ (revLog : List (SRec α)) (addr : SymAddr) (n : Nat) (r : SRec α) (w : Nat → Word),
      revLog.find? (·.mayOverlap addr n) = some r →
      (r.toRec w).overlaps (addr.eval w) n = true →
      (revLog.map (SRec.toRec w)).find? (·.overlaps (addr.eval w) n) = some (r.toRec w)
  | [], _, _, _, _, h, _ => by simp at h
  | x :: xs, addr, n, r, w, h, hov => by
    cases hmay : x.mayOverlap addr n with
    | false =>
      rw [List.find?_cons_of_neg (by simp [hmay])] at h
      have hxov := SRec.mayOverlap_false_toRec hmay w
      simp only [List.map_cons]
      rw [List.find?_cons_of_neg (by simp [hxov])]
      exact find?_overlaps_of_first_mayOverlap xs addr n r w h hov
    | true =>
      rw [List.find?_cons_of_pos (by exact hmay)] at h
      injection h with hEq
      subst hEq
      simp only [List.map_cons]
      rw [List.find?_cons_of_pos (by exact hov)]

/-- **Symbolic `(base_reg + const_off)` Store-to-Load Forwarding Soundness (`symMem_forward_eq`)**:
For *every* runtime wire assignment `w : Nat → Word` (including dynamic stack pointers `sp`!),
any value map `val : α → Word`, and any canonical base memory `M : Mem`:
1. If `symForwardLoad log op addr = .hit r off`, then loading `op` at `addr.eval w` from
   `symStoreMem M w val log` equals `op.ext (val r.val >>> (8 * off))` directly in wires!
2. If `symForwardLoad log op addr = .bypass`, then loading `op` at `addr.eval w` from
   `symStoreMem M w val log` equals `op.load M (addr.eval w)` with zero flush required! -/
theorem symMem_forward_eq (M : Mem) (w : Nat → Word) (val : α → Word)
    (log : List (SRec α)) (op : LOp) (addr : SymAddr) :
    (∀ r off, symForwardLoad log op addr = .hit r off →
      op.load (symStoreMem M w val log) (addr.eval w) = op.ext (val r.val >>> (8 * off))) ∧
    (symForwardLoad log op addr = .bypass →
      op.load (symStoreMem M w val log) (addr.eval w) = op.load M (addr.eval w)) := by
  rw [symStoreMem_eq_storeMem]
  constructor
  · intro r off hhit
    unfold symForwardLoad at hhit
    dsimp only at hhit
    cases hf : log.reverse.find? (·.mayOverlap addr op.width.bytes) with
    | none => rw [hf] at hhit; cases hhit
    | some r₀ =>
      simp only [hf] at hhit
      cases hc : r₀.containsOffset? addr op.width.bytes with
      | none => rw [hc] at hhit; cases hhit
      | some off₀ =>
        simp only [hc] at hhit
        injection hhit with hrEq hoffEq
        subst hrEq hoffEq
        obtain ⟨hd, hle, hov⟩ := r₀.containsOffset?_spec hc (RvLift.Arx.bytes_pos op.width) w
        have hfind : (log.map (SRec.toRec w)).reverse.find?
            (·.overlaps (addr.eval w) op.width.bytes) = some (r₀.toRec w) := by
          rw [← List.map_reverse]
          exact find?_overlaps_of_first_mayOverlap log.reverse addr op.width.bytes r₀ w hf hov
        have hload := RvLift.Arx.load_storeMem_some op M val (log.map (SRec.toRec w))
          (addr.eval w) (r₀.toRec w) hfind (by simpa [SRec.toRec, hd] using hle)
        simpa [SRec.toRec, hd] using hload
  · intro hbyp
    unfold symForwardLoad at hbyp
    dsimp only at hbyp
    cases hf : log.reverse.find? (·.mayOverlap addr op.width.bytes) with
    | none =>
      exact RvLift.Arx.load_storeMem_none op M val (log.map (SRec.toRec w)) (addr.eval w)
        (find?_map_overlaps_none hf w)
    | some r₀ =>
      simp only [hf] at hbyp
      split at hbyp <;> contradiction

/-- Whether `newAddr` has a known compile-time offset from every record currently in `log`. -/
def allKnownOffsets (log : List (SRec α)) (newAddr : SymAddr) : Bool :=
  log.all fun r => (SymAddr.relOffset? newAddr r.addr).isSome

/-- Append `r` to `log` while pruning any older records statically overwritten by `r`. -/
def symPushOverwrite (log : List (SRec α)) (r : SRec α) : List (SRec α) :=
  log.filter (fun r' => !r'.within r) ++ [r]

/-- **Dead-Store Elimination Soundness (`symMem_drop_overwritten_eq`)**:
Pruning older symbolic stores covered by `r` (`symPushOverwrite log r`) produces the exact same
byte memory as `log ++ [r]` for *every* runtime wire assignment `w`! -/
theorem symMem_drop_overwritten_eq (M : Mem) (w : Nat → Word) (val : α → Word)
    (log : List (SRec α)) (r : SRec α) :
    symStoreMem M w val (symPushOverwrite log r) = symStoreMem M w val (log ++ [r]) := by
  rw [symStoreMem_eq_storeMem, symStoreMem_eq_storeMem]
  funext x
  rw [RvLift.Arx.storeMem_apply, RvLift.Arx.storeMem_apply]
  simp only [symPushOverwrite, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.find?_cons]
  cases hc : (r.toRec w).covers x with
  | true => rfl
  | false =>
    dsimp only
    rw [← List.map_reverse, ← List.map_reverse, ← List.filter_reverse,
      List.find?_map, List.find?_map, RvLift.Arx.find?_filter_of log.reverse]
    intro y _ hy
    simp only [Bool.not_eq_false'] at hy
    change (y.toRec w).covers x = false
    cases hyc : (y.toRec w).covers x
    · rfl
    · have := RvLift.Arx.covers_within (SRec.within_toRec hy w) hyc
      rw [hc] at this
      contradiction

/-! ## 4. Canonical Flush of `SLog` to `ByteMem` `MemTwist` Operations -/

/-- Witnessed flush of a symbolic `SLog` oldest-first into aligned 8-byte `ByteMem` `PW` ops
(either 1 `PW` when statically/provably inside one 8-byte cell, or 2 `PW`s via `byteStoreOps`). -/
inductive SLogFlush (w : Nat → Word) (val : α → Word) : List (SRec α) → List PW → Prop where
  | nil : SLogFlush w val [] []
  | cons1 (r : SRec α) (rest : List (SRec α)) (rd₀ : Word) (restOps : List PW)
      (hfit : byteOff (r.addr.eval w) + r.width.bytes ≤ 8)
      (hrest : SLogFlush w val rest restOps) :
      SLogFlush w val (r :: rest)
        (byteStoreOp1 (r.addr.eval w) r.width (val r.val) rd₀ :: restOps)
  | cons2 (r : SRec α) (rest : List (SRec α)) (rd₀ rd₁ : Word) (restOps : List PW)
      (hrest : SLogFlush w val rest restOps) :
      SLogFlush w val (r :: rest)
        (byteStoreOps (r.addr.eval w) r.width (val r.val) rd₀ rd₁ ++ restOps)

/-- Construct the honest `SLogFlush` trace from any initial byte memory `M`. -/
def buildSLogFlushOps (M : Mem) (w : Nat → Word) (val : α → Word) : List (SRec α) → List PW
  | [] => []
  | r :: rest =>
    let a := r.addr.eval w
    let v := val r.val
    let base₀ := alignBase a
    let off := byteOff a
    let rd₀ := M.read64 base₀
    let wr₀ := mergeLo rd₀ v off r.width.bytes
    let M₁ := M.write64 base₀ wr₀
    let base₁ := highBase base₀ off r.width.bytes
    let rd₁ := M₁.read64 base₁
    let ops₀ := byteStoreOps a r.width v rd₀ rd₁
    ops₀ ++ buildSLogFlushOps (r.width.store M a v) w val rest

theorem buildSLogFlushOps_is_flush (M : Mem) (w : Nat → Word) (val : α → Word) :
    ∀ (log : List (SRec α)), SLogFlush w val log (buildSLogFlushOps M w val log)
  | [] => .nil
  | r :: rest => .cons2 r rest _ _ _ (buildSLogFlushOps_is_flush _ w val rest)

private theorem portRun_byteStoreOp1 {e : Elf} {M : Mem} {addr val rd₀ : Word} {width : SWidth}
    {restOps : List PW}
    (hfit : byteOff addr + width.bytes ≤ 8)
    (hrun : PortRun e.portKey M (byteStoreOp1 addr width val rd₀ :: restOps)) :
    e.portKey (alignBase addr) = true ∧
    portMem M [byteStoreOp1 addr width val rd₀] = width.store M addr val ∧
    PortRun e.portKey (width.store M addr val) restOps := by
  dsimp only [byteStoreOp1, PortRun] at hrun
  obtain ⟨hok₀, _, hrd₀, htail⟩ := hrun
  have hstr : straddles (byteOff addr) width.bytes = false := by
    simp only [straddles, decide_eq_false_iff_not]; omega
  have hmem := byteStore_mem_eq M addr width val
  dsimp only at hmem
  have hbase₁ : highBase (alignBase addr) (byteOff addr) width.bytes = alignBase addr := by
    simp [highBase, hstr]
  rw [hbase₁, read64_write64, mergeHi_not_straddles _ _ hstr, write64_idem] at hmem
  have hpm : portMem M [byteStoreOp1 addr width val rd₀] = width.store M addr val := by
    simpa only [byteStoreOp1, portMem, List.foldl_cons, List.foldl_nil, hrd₀] using hmem
  have htail' : PortRun e.portKey (width.store M addr val) restOps := by
    have heq : M.write64 (alignBase addr) (mergeLo rd₀ val (byteOff addr) width.bytes) =
        width.store M addr val := by
      simpa only [hrd₀] using hmem
    rwa [← heq]
  exact ⟨hok₀, hpm, htail'⟩

private theorem portRun_byteStoreOps {e : Elf} {M : Mem} {addr val rd₀ rd₁ : Word} {width : SWidth}
    {restOps : List PW}
    (hrun : PortRun e.portKey M (byteStoreOps addr width val rd₀ rd₁ ++ restOps)) :
    e.portKey (alignBase addr) = true ∧
    e.portKey (highBase (alignBase addr) (byteOff addr) width.bytes) = true ∧
    portMem M (byteStoreOps addr width val rd₀ rd₁) = width.store M addr val ∧
    PortRun e.portKey (width.store M addr val) restOps := by
  obtain ⟨hhead, htail⟩ := PortRun.append.1 hrun
  dsimp only [byteStoreOps, PortRun] at hhead
  obtain ⟨hok₀, _, hrd₀, hok₁, _, hrd₁, _⟩ := hhead
  have hpm : portMem M (byteStoreOps addr width val rd₀ rd₁) = width.store M addr val := by
    simp only [byteStoreOps, portMem, List.foldl_cons, List.foldl_nil, hrd₀, hrd₁]
    exact byteStore_mem_eq M addr width val
  rw [hpm] at htail
  exact ⟨hok₀, hok₁, hpm, htail⟩

private theorem flush_portRun_eq {e : Elf} {w : Nat → Word} {val : α → Word} :
    ∀ {log : List (SRec α)} {flushOps : List PW} (M : Mem),
      SLogFlush w val log flushOps →
      PortRun e.portKey M flushOps →
      portMem M flushOps = symStoreMem M w val log ∧
      (∀ o ∈ flushOps, e.portKey o.key = true)
  | [], _, M, .nil, _ => ⟨rfl, fun _ h => nomatch h⟩
  | r :: rest, _, M, .cons1 _ _ rd₀ restOps hfit hrest, hrun => by
    obtain ⟨hok₀, hpm₀, htail⟩ := portRun_byteStoreOp1 hfit hrun
    obtain ⟨ihMem, ihKeys⟩ := flush_portRun_eq (r.width.store M (r.addr.eval w) (val r.val)) hrest htail
    refine ⟨?_, ?_⟩
    · change portMem M ([byteStoreOp1 (r.addr.eval w) r.width (val r.val) rd₀] ++ restOps) = _
      rw [portMem_append, hpm₀, ihMem]
      rfl
    · intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · exact hok₀
      · exact ihKeys o ho
  | r :: rest, _, M, .cons2 _ _ rd₀ rd₁ restOps hrest, hrun => by
    obtain ⟨hok₀, hok₁, hpm₀, htail⟩ := portRun_byteStoreOps hrun
    obtain ⟨ihMem, ihKeys⟩ := flush_portRun_eq (r.width.store M (r.addr.eval w) (val r.val)) hrest htail
    refine ⟨?_, ?_⟩
    · rw [portMem_append, hpm₀, ihMem]
      rfl
    · intro o ho
      rcases List.mem_append.1 ho with ho | ho
      · simp only [byteStoreOps, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · exact hok₀
        · exact hok₁
      · exact ihKeys o ho

/-- **Symbolic `SLog` Flush Soundness under `PortValid` (`symMem_flush_sound`)**:
Flushing a local superblock `SLog` into `flushOps` (`SLogFlush w val log flushOps`) under
`PortValid e (pre ++ flushOps)` (`MemTwist`) updates canonical `MemTwist` memory
`portMem e.imageByte pre` to `symStoreMem (portMem e.imageByte pre) w val log` across all `2^64`
byte addresses and guarantees every flushed cell key satisfies `e.portKey = true`! -/
theorem symMem_flush_sound {e : Elf} {pre flushOps : List PW}
    {w : Nat → Word} {val : α → Word} {log : List (SRec α)}
    (hflush : SLogFlush w val log flushOps)
    (hvalid : PortValid e (pre ++ flushOps)) :
    let M := portMem e.imageByte pre
    portMem e.imageByte (pre ++ flushOps) = symStoreMem M w val log ∧
    (∀ o ∈ flushOps, e.portKey o.key = true) := by
  have hrun := (PortRun.append.1 (RvLift.Arx.portRun_of_valid hvalid)).2
  obtain ⟨hmem, hkeys⟩ := flush_portRun_eq (portMem e.imageByte pre) hflush hrun
  rw [portMem_append, hmem]
  exact ⟨rfl, hkeys⟩

/-- **Completeness of Honest `SLog` Flush (`buildSLogFlushOps_portRun`)**:
Whenever every touched cell of `log` is a valid writable `e.portKey`, `buildSLogFlushOps` produces
a valid `PortRun e.portKey` trace starting from `M`. -/
theorem buildSLogFlushOps_portRun (e : Elf) (w : Nat → Word) (val : α → Word) :
    ∀ (log : List (SRec α)) (M : Mem),
      (∀ r ∈ log,
        let a := r.addr.eval w
        e.portKey (alignBase a) = true ∧
        e.portKey (highBase (alignBase a) (byteOff a) r.width.bytes) = true) →
      PortRun e.portKey M (buildSLogFlushOps M w val log)
  | [], _, _ => trivial
  | r :: rest, M, hkeys => by
    obtain ⟨hk₀, hk₁⟩ := hkeys r List.mem_cons_self
    have hal₀ : alignBase (r.addr.eval w) &&& 7#64 = 0#64 := alignBase_aligned _
    have hal₁ : highBase (alignBase (r.addr.eval w)) (byteOff (r.addr.eval w)) r.width.bytes &&& 7#64 = 0#64 :=
      highBase_aligned hal₀ _ _
    simp only [buildSLogFlushOps]
    rw [PortRun.append]
    refine ⟨⟨hk₀, hal₀, rfl, hk₁, hal₁, rfl, trivial⟩, ?_⟩
    have hpm : portMem M (byteStoreOps (r.addr.eval w) r.width (val r.val)
        (M.read64 (alignBase (r.addr.eval w)))
        ((M.write64 (alignBase (r.addr.eval w))
          (mergeLo (M.read64 (alignBase (r.addr.eval w))) (val r.val)
            (byteOff (r.addr.eval w)) r.width.bytes)).read64
          (highBase (alignBase (r.addr.eval w)) (byteOff (r.addr.eval w)) r.width.bytes))) =
        r.width.store M (r.addr.eval w) (val r.val) := by
      simp only [byteStoreOps, portMem, List.foldl_cons, List.foldl_nil]
      exact byteStore_mem_eq M (r.addr.eval w) r.width (val r.val)
    rw [hpm]
    exact buildSLogFlushOps_portRun e w val rest _ (fun r' hr' => hkeys r' (List.mem_cons_of_mem _ hr'))

/-- A stack spill followed by a reload, for every value of the entry sp wire. -/
theorem reload_sp24 (M : Mem) (w : Nat → Word) (v : Word) :
    let a := SymAddr.based 2 24
    let r : SRec Word := ⟨a, .sd, v⟩
    symForwardLoad [r] .ld a = .hit r 0 ∧
    LOp.ld.load (symStoreMem M w id [r]) (w 2 + 24) = v := by
  intro a r
  exact ⟨rfl, (symMem_forward_eq M w id [r] .ld a).1 r 0 rfl⟩

end SLog

/-! ## 5. `#tooth` Refuter -/

/-- **`#tooth` (`tooth_cross_base_unflushed_forward_unsound`)**:
Suppose wire `0` (`sp = 0x7FF00000`) stores `0x1111` at `[sp + 24]`, and then wire `1`
(`a0 = 0x7FF00018`, dynamically pointing to `[sp + 24]`!) stores `0x2222` at `[a0 + 0]`.
`symForwardLoad` rightly returns `.mustFlush` for `ld [sp + 24]`, because blindly forwarding
from the `[sp + 24]` entry returns `0x1111` while real byte memory holds `0x2222`! -/
#tooth tooth_cross_base_unflushed_forward_unsound :
    let w : Nat → Word := fun i => if i = 0 then 0x7FF00000#64 else 0x7FF00018#64
    let val : Word → Word := id
    let rSp : SRec Word := ⟨.based 0 24#64, .sd, 0x1111#64⟩
    let rA0 : SRec Word := ⟨.based 1 0#64, .sd, 0x2222#64⟩
    let log : List (SRec Word) := [rSp, rA0]
    let M0 : Mem := fun _ => 0#8
    symForwardLoad log .ld (.based 0 24#64) = .mustFlush ∧
    rSp.val ≠ LOp.ld.load (symStoreMem M0 w val log) ((SymAddr.based 0 24#64).eval w) := by
  refine ⟨rfl, ?_⟩
  show (0x1111#64 : Word) ≠
    ((SWidth.sd.store (SWidth.sd.store (fun _ => 0#8) (0x7FF00000#64 + 24#64) 0x1111#64)
      (0x7FF00018#64 + 0#64) 0x2222#64).read64 (0x7FF00000#64 + 24#64))
  have hEq : (0x7FF00018#64 + 0#64 : Word) = 0x7FF00000#64 + 24#64 := by decide
  rw [hEq, SWidth.store, read64_write64]
  decide

#assert_std_axioms
  SymAddr.eval_addConst
  SymAddr.relOffset?_sound
  symMem_forward_eq
  symMem_drop_overwritten_eq
  symMem_flush_sound
  reload_sp24
  buildSLogFlushOps_portRun
  tooth_cross_base_unflushed_forward_unsound

end RvLift.Cfg
