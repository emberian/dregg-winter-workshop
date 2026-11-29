import Dsig.Emit.Relations

/-! # WOTS+C and Merkle Keccak boundary wiring

The `kin`/`kout` tables use the same packed layout as `symphony_tick`: row `2048 * p + i`
is bit `i` of the input/output state of permutation `p`. Digest copies use bits `0..127` of a
source output and select their destination with `(copy_src, copy_slot)`. Sponge continuation rows
use the same state-bit numbering and an explicit XOR relation. No 64-bit word is reduced modulo
`Fp61`: every digest and root constraint below is bit-exact.

The Keccak permutation relation itself is discharged by the emitted `keccak24` GKR obligation.
`Sat` proves the data flow between its input/output boundary columns. -/

namespace Dsig.Emit

open Dsig.Piop
open Dsig.Ir

set_option autoImplicit false

def wiringKinTable (logRows : Nat) : EmitTable :=
  { name := "kin"
    logRows := logRows
    columns := [
      .committed "bit", .committed "block", .committed "prev",
      .pubCol "is_const", .pubCol "const", .pubCol "copy", .pubCol "copy_src",
      .pubCol "copy_slot", .pubCol "sponge", .pubCol "id", .pubCol "slot"
    ] }

def wiringKoutTable (logRows : Nat) : EmitTable :=
  { name := "kout"
    logRows := logRows
    columns := [
      .committed "bit", .pubCol "digest", .pubCol "id", .pubCol "slot",
      .pubCol "next", .pubCol "next_id", .pubCol "is_root", .pubCol "root"
    ] }

def digestPushTerm : EmitLinMemTerm :=
  { op := "push", table := "kout", multiplicity := .col "digest",
    tuple := [.col "id", .col "slot", .col "bit"] }

def digestPopTerm : EmitLinMemTerm :=
  { op := "pop", table := "kin", multiplicity := .col "copy",
    tuple := [.col "copy_src", .col "copy_slot", .col "block"] }

def spongePushTerm : EmitLinMemTerm :=
  { op := "push", table := "kout", multiplicity := .col "next",
    tuple := [.col "next_id", .col "slot", .col "bit"] }

def spongePopTerm : EmitLinMemTerm :=
  { op := "pop", table := "kin", multiplicity := .col "sponge",
    tuple := [.col "id", .col "slot", .col "prev"] }

def digestCopyBus : EmitLinMemBus :=
  { name := "digest_copy", terms := [digestPushTerm, digestPopTerm] }

def spongeCopyBus : EmitLinMemBus :=
  { name := "sponge_copy", terms := [spongePushTerm, spongePopTerm] }

/-- Compile the bit-level WOTS+C chain, leaf-sponge, and Merkle-parent wiring relation.
    Public call-graph columns determine which WOTS chain steps, leaf blocks, and left/right Merkle
    parents are connected. The final Merkle row is pinned by `is_root` and `root`. -/
def compileWotsMerkleWiringDescriptor (logRows : Nat) : CanonicalDescriptor :=
  { tables := [wiringKinTable logRows, wiringKoutTable logRows]
    polyGates := [
      { name := "block_const"
        table := "kin"
        expr := .mul [.col "is_const", .sub (.col "block") (.col "const")] },
      { name := "root_bit"
        table := "kout"
        expr := .mul [.col "is_root", .sub (.col "bit") (.col "root")] },
      { name := "first_block"
        table := "kin"
        expr := .mul [.sub (.const 1) (.col "sponge"), .sub (.col "bit") (.col "block")] },
      { name := "sponge_xor"
        table := "kin"
        expr := .mul [.col "sponge",
          .sub (.col "bit")
            (.sub (.add [.col "prev", .col "block"])
              (.mul [.const 2, .col "prev", .col "block"]))] },
      mkBoolGate "kin_bit_bool" "kin" "bit",
      mkBoolGate "kin_block_bool" "kin" "block",
      mkBoolGate "kin_prev_bool" "kin" "prev",
      mkBoolGate "kin_is_const_bool" "kin" "is_const",
      mkBoolGate "kin_const_bool" "kin" "const",
      mkBoolGate "kin_copy_bool" "kin" "copy",
      mkBoolGate "kin_sponge_bool" "kin" "sponge",
      mkBoolGate "kout_bit_bool" "kout" "bit",
      mkBoolGate "kout_digest_bool" "kout" "digest",
      mkBoolGate "kout_next_bool" "kout" "next",
      mkBoolGate "kout_is_root_bool" "kout" "is_root",
      mkBoolGate "kout_root_bool" "kout" "root"
    ]
    logupPulls := []
    linmemBuses := [digestCopyBus, spongeCopyBus]
    beforeBounds := []
    keccakCalls := [
      { name := "permute24"
        variant := "keccak24"
        input := ("kin", "bit")
        midpoint := none
        output := ("kout", "bit") }
    ] }

/-- One packed table holds up to 128 permutations, exactly the padded size of one XMSS
    verification (82 active permutations). -/
def wotsMerkleWiringDescriptor : CanonicalDescriptor :=
  compileWotsMerkleWiringDescriptor 18

def wotsMerkleEmittedDescriptors : List (String × CanonicalDescriptor) :=
  [("wots_merkle_wiring", wotsMerkleWiringDescriptor)]

/-- Each digest destination key occurs on at most one row. This rules out multiset cancellation
    between two different destinations of the same source digest bit. -/
def DigestDestinationUnique (logRows : Nat) (pub : TableAssignment) : Prop :=
  ∀ r₀ r₁ : Nat, r₀ < 1 <<< logRows → r₁ < 1 <<< logRows →
    pub "kin" "copy" r₀ = Fp61.ofNat 1 → pub "kin" "copy" r₁ = Fp61.ofNat 1 →
    pub "kin" "copy_src" r₀ = pub "kin" "copy_src" r₁ →
    pub "kin" "copy_slot" r₀ = pub "kin" "copy_slot" r₁ → r₀ = r₁

/-- Each sponge destination `(id, slot)` occurs on at most one row. -/
def SpongeDestinationUnique (logRows : Nat) (pub : TableAssignment) : Prop :=
  ∀ r₀ r₁ : Nat, r₀ < 1 <<< logRows → r₁ < 1 <<< logRows →
    pub "kin" "sponge" r₀ = Fp61.ofNat 1 → pub "kin" "sponge" r₁ = Fp61.ofNat 1 →
    pub "kin" "id" r₀ = pub "kin" "id" r₁ →
    pub "kin" "slot" r₀ = pub "kin" "slot" r₁ → r₀ = r₁

/-- Every selected WOTS+C or Merkle digest copy is bit-equal to its named source output. -/
def DigestCopiesCorrect (logRows : Nat) (pub wit : TableAssignment) : Prop :=
  ∀ dst src : Nat, dst < 1 <<< logRows → src < 1 <<< logRows →
    pub "kin" "copy" dst = Fp61.ofNat 1 →
    pub "kout" "digest" src = Fp61.ofNat 1 →
    pub "kin" "copy_src" dst = pub "kout" "id" src →
    pub "kin" "copy_slot" dst = pub "kout" "slot" src →
    wit "kin" "block" dst = wit "kout" "bit" src

/-- Every continuation block's previous-state bit is the preceding permutation's output bit. -/
def SpongeCopiesCorrect (logRows : Nat) (pub wit : TableAssignment) : Prop :=
  ∀ dst src : Nat, dst < 1 <<< logRows → src < 1 <<< logRows →
    pub "kin" "sponge" dst = Fp61.ofNat 1 →
    pub "kout" "next" src = Fp61.ofNat 1 →
    pub "kin" "id" dst = pub "kout" "next_id" src →
    pub "kin" "slot" dst = pub "kout" "slot" src →
    wit "kin" "prev" dst = wit "kout" "bit" src

/-- Public constants, sponge chaining, and the public Merkle root hold on every selected row. -/
def BoundaryBitsCorrect (logRows : Nat) (pub wit : TableAssignment) : Prop :=
  (∀ r < 1 <<< logRows, pub "kin" "is_const" r = Fp61.ofNat 1 →
    wit "kin" "block" r = pub "kin" "const" r) ∧
  (∀ r < 1 <<< logRows, pub "kout" "is_root" r = Fp61.ofNat 1 →
    wit "kout" "bit" r = pub "kout" "root" r) ∧
  (∀ r < 1 <<< logRows, pub "kin" "sponge" r = Fp61.ofNat 0 →
    wit "kin" "bit" r = wit "kin" "block" r) ∧
  (∀ r < 1 <<< logRows, pub "kin" "sponge" r = Fp61.ofNat 1 →
    wit "kin" "bit" r =
      CommRingOps.sub
        (CommRingOps.add (wit "kin" "prev" r) (wit "kin" "block" r))
        (CommRingOps.mul (Fp61.ofNat 2)
          (CommRingOps.mul (wit "kin" "prev" r) (wit "kin" "block" r))))

private theorem wiring_gate_zero {logRows : Nat} {pub wit : TableAssignment}
    (hSat : Sat (compileWotsMerkleWiringDescriptor logRows) pub wit)
    (g : EmitPolyGate) (hg : g ∈ (compileWotsMerkleWiringDescriptor logRows).polyGates)
    (t : EmitTable) (ht : (compileWotsMerkleWiringDescriptor logRows).tables.find?
      (fun t => t.name == g.table) = some t)
    (r : Nat) (hr : r < 1 <<< t.logRows) :
    evalEmitExpr (evalEmitColAt (d := compileWotsMerkleWiringDescriptor logRows) pub wit t r)
      g.expr = Fp61.ofNat 0 := by
  have hAll := hSat.1 g hg
  unfold polyGateSat at hAll
  rw [ht] at hAll
  exact beq_iff_eq.mp (List.all_eq_true.mp hAll r (List.mem_range.mpr hr))

private theorem mem_of_mem_count_left {pushes pops : List (List Fp61)}
    (hCnt : ∀ tup, pushes.count tup = pops.count tup) {tup : List Fp61}
    (h : tup ∈ pushes) : tup ∈ pops :=
  List.count_pos_iff.mp (by rw [← hCnt tup]; exact List.count_pos_iff.mpr h)

private theorem digest_copies_correct (logRows : Nat) (pub wit : TableAssignment)
    (hUnique : DigestDestinationUnique logRows pub)
    (hSat : Sat (compileWotsMerkleWiringDescriptor logRows) pub wit) :
    DigestCopiesCorrect logRows pub wit := by
  intro dst src hDst hSrc hCopy hDigest hId hSlot
  have hBus : linmemBusSat (compileWotsMerkleWiringDescriptor logRows) pub wit digestCopyBus = true :=
    hSat.2.2.1 digestCopyBus (by simp [compileWotsMerkleWiringDescriptor])
  obtain ⟨pushes, pops, hPush, hPop, hCnt, _⟩ := linmemBusSat_sound_counts hBus
  let sourceTuple := [pub "kout" "id" src, pub "kout" "slot" src, wit "kout" "bit" src]
  have hInPush : sourceTuple ∈ pushes := by
    rw [treeAut_mem_collect "push" _ _ hPush]
    exact ⟨digestPushTerm, by simp [digestCopyBus], rfl, wiringKoutTable logRows, rfl,
      src, hSrc, hDigest, rfl⟩
  have hInPop := mem_of_mem_count_left hCnt hInPush
  rw [treeAut_mem_collect "pop" _ _ hPop] at hInPop
  obtain ⟨term, hTerm, hOp, t, hFind, other, hOther, hActive, hTuple⟩ := hInPop
  simp [digestCopyBus] at hTerm
  rcases hTerm with rfl | rfl
  · simp [digestPushTerm] at hOp
  change some (wiringKinTable logRows) = some t at hFind
  cases hFind
  change pub "kin" "copy" other = Fp61.ofNat 1 at hActive
  change [pub "kin" "copy_src" other, pub "kin" "copy_slot" other,
    wit "kin" "block" other] = sourceTuple at hTuple
  dsimp [sourceTuple] at hTuple
  simp only [List.cons.injEq, and_true] at hTuple
  have hEq : other = dst := by
    exact hUnique other dst hOther hDst hActive hCopy (hTuple.1.trans hId.symm)
      (hTuple.2.1.trans hSlot.symm)
  subst other
  exact hTuple.2.2

private theorem sponge_copies_correct (logRows : Nat) (pub wit : TableAssignment)
    (hUnique : SpongeDestinationUnique logRows pub)
    (hSat : Sat (compileWotsMerkleWiringDescriptor logRows) pub wit) :
    SpongeCopiesCorrect logRows pub wit := by
  intro dst src hDst hSrc hSponge hNext hId hSlot
  have hBus : linmemBusSat (compileWotsMerkleWiringDescriptor logRows) pub wit spongeCopyBus = true :=
    hSat.2.2.1 spongeCopyBus (by simp [compileWotsMerkleWiringDescriptor])
  obtain ⟨pushes, pops, hPush, hPop, hCnt, _⟩ := linmemBusSat_sound_counts hBus
  let sourceTuple := [pub "kout" "next_id" src, pub "kout" "slot" src, wit "kout" "bit" src]
  have hInPush : sourceTuple ∈ pushes := by
    rw [treeAut_mem_collect "push" _ _ hPush]
    exact ⟨spongePushTerm, by simp [spongeCopyBus], rfl, wiringKoutTable logRows, rfl,
      src, hSrc, hNext, rfl⟩
  have hInPop := mem_of_mem_count_left hCnt hInPush
  rw [treeAut_mem_collect "pop" _ _ hPop] at hInPop
  obtain ⟨term, hTerm, hOp, t, hFind, other, hOther, hActive, hTuple⟩ := hInPop
  simp [spongeCopyBus] at hTerm
  rcases hTerm with rfl | rfl
  · simp [spongePushTerm] at hOp
  change some (wiringKinTable logRows) = some t at hFind
  cases hFind
  change pub "kin" "sponge" other = Fp61.ofNat 1 at hActive
  change [pub "kin" "id" other, pub "kin" "slot" other,
    wit "kin" "prev" other] = sourceTuple at hTuple
  dsimp [sourceTuple] at hTuple
  simp only [List.cons.injEq, and_true] at hTuple
  have hEq : other = dst := by
    exact hUnique other dst hOther hDst hActive hSponge (hTuple.1.trans hId.symm)
      (hTuple.2.1.trans hSlot.symm)
  subst other
  exact hTuple.2.2

/-- Soundness of the emitted WOTS+C/Merkle wiring: satisfying assignments have exact digest
    copies, exact sponge chaining, public constants, and the requested public-key root bits. -/
theorem compileWotsMerkleWiringDescriptor_sound (logRows : Nat) (pub wit : TableAssignment)
    (hDigestUnique : DigestDestinationUnique logRows pub)
    (hSpongeUnique : SpongeDestinationUnique logRows pub)
    (hSat : Sat (compileWotsMerkleWiringDescriptor logRows) pub wit) :
    DigestCopiesCorrect logRows pub wit ∧ SpongeCopiesCorrect logRows pub wit ∧
      BoundaryBitsCorrect logRows pub wit := by
  have hOne : Fp61.ofNat 1 = CommRingOps.one := by apply Fp61.ext; decide
  have hZeroFp : Fp61.ofNat 0 = CommRingOps.zero := by apply Fp61.ext; decide
  refine ⟨digest_copies_correct logRows pub wit hDigestUnique hSat,
    sponge_copies_correct logRows pub wit hSpongeUnique hSat, ?_, ?_, ?_, ?_⟩
  · intro r hr hActive
    have h0 := wiring_gate_zero hSat
      { name := "block_const", table := "kin",
        expr := .mul [.col "is_const", .sub (.col "block") (.col "const")] }
      (by simp [compileWotsMerkleWiringDescriptor]) (wiringKinTable logRows) rfl r hr
    change CommRingOps.mul (pub "kin" "is_const" r)
      (CommRingOps.mul (CommRingOps.sub (wit "kin" "block" r) (pub "kin" "const" r))
        CommRingOps.one) = Fp61.ofNat 0 at h0
    rw [hActive] at h0
    have hZero : CommRingOps.sub (wit "kin" "block" r) (pub "kin" "const" r) = Fp61.ofNat 0 := by
      simpa only [hOne, LawfulCommRing.one_mul, LawfulCommRing.mul_one] using h0
    exact LawfulCommRing.eq_of_sub_eq_zero hZero
  · intro r hr hActive
    have h0 := wiring_gate_zero hSat
      { name := "root_bit", table := "kout",
        expr := .mul [.col "is_root", .sub (.col "bit") (.col "root")] }
      (by simp [compileWotsMerkleWiringDescriptor]) (wiringKoutTable logRows) rfl r hr
    change CommRingOps.mul (pub "kout" "is_root" r)
      (CommRingOps.mul (CommRingOps.sub (wit "kout" "bit" r) (pub "kout" "root" r))
        CommRingOps.one) = Fp61.ofNat 0 at h0
    rw [hActive] at h0
    have hZero : CommRingOps.sub (wit "kout" "bit" r) (pub "kout" "root" r) = Fp61.ofNat 0 := by
      simpa only [hOne, LawfulCommRing.one_mul, LawfulCommRing.mul_one] using h0
    exact LawfulCommRing.eq_of_sub_eq_zero hZero
  · intro r hr hInactive
    have h0 := wiring_gate_zero hSat
      { name := "first_block", table := "kin",
        expr := .mul [.sub (.const 1) (.col "sponge"), .sub (.col "bit") (.col "block")] }
      (by simp [compileWotsMerkleWiringDescriptor]) (wiringKinTable logRows) rfl r hr
    change CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (pub "kin" "sponge" r))
      (CommRingOps.mul (CommRingOps.sub (wit "kin" "bit" r) (wit "kin" "block" r))
        CommRingOps.one) = Fp61.ofNat 0 at h0
    rw [hInactive] at h0
    have hZero : CommRingOps.sub (wit "kin" "bit" r) (wit "kin" "block" r) = Fp61.ofNat 0 := by
      simpa only [hOne, hZeroFp, LawfulCommRing.sub_zero, LawfulCommRing.one_mul,
        LawfulCommRing.mul_one] using h0
    exact LawfulCommRing.eq_of_sub_eq_zero hZero
  · intro r hr hActive
    have h0 := wiring_gate_zero hSat
      { name := "sponge_xor", table := "kin",
        expr := .mul [.col "sponge",
          .sub (.col "bit")
            (.sub (.add [.col "prev", .col "block"])
              (.mul [.const 2, .col "prev", .col "block"]))] }
      (by simp [compileWotsMerkleWiringDescriptor]) (wiringKinTable logRows) rfl r hr
    change CommRingOps.mul (pub "kin" "sponge" r)
      (CommRingOps.mul (CommRingOps.sub (wit "kin" "bit" r)
        (CommRingOps.sub
          (CommRingOps.add (wit "kin" "prev" r)
            (CommRingOps.add (wit "kin" "block" r) CommRingOps.zero))
          (CommRingOps.mul (Fp61.ofNat 2)
            (CommRingOps.mul (wit "kin" "prev" r)
              (CommRingOps.mul (wit "kin" "block" r) CommRingOps.one)))))
        CommRingOps.one) = Fp61.ofNat 0 at h0
    rw [hActive] at h0
    have hZero' : CommRingOps.sub (wit "kin" "bit" r)
        (CommRingOps.sub
          (CommRingOps.add (wit "kin" "prev" r)
            (CommRingOps.add (wit "kin" "block" r) CommRingOps.zero))
          (CommRingOps.mul (Fp61.ofNat 2)
            (CommRingOps.mul (wit "kin" "prev" r)
              (CommRingOps.mul (wit "kin" "block" r) CommRingOps.one)))) = Fp61.ofNat 0 := by
      simpa only [hOne, LawfulCommRing.one_mul, LawfulCommRing.mul_one] using h0
    have hZero : CommRingOps.sub (wit "kin" "bit" r)
        (CommRingOps.sub (CommRingOps.add (wit "kin" "prev" r) (wit "kin" "block" r))
          (CommRingOps.mul (Fp61.ofNat 2)
            (CommRingOps.mul (wit "kin" "prev" r) (wit "kin" "block" r)))) = Fp61.ofNat 0 := by
      simpa only [LawfulCommRing.add_zero, LawfulCommRing.mul_one] using hZero'
    exact LawfulCommRing.eq_of_sub_eq_zero hZero

theorem wotsMerkleWiringDescriptor_valid :
    (validateDescriptor wotsMerkleWiringDescriptor).isOk = true ∧
      Dcbor.WF (encodeDescriptor wotsMerkleWiringDescriptor) := by
  decide

theorem wotsMerkleWiringDescriptor_roundtrip :
    decodeDescriptorBytes (encodeDescriptorBytes wotsMerkleWiringDescriptor) =
      some wotsMerkleWiringDescriptor :=
  decodeDescriptorBytes_encodeDescriptorBytes _ wotsMerkleWiringDescriptor_valid.2

/-- A one-bit chain break is forced by a public source root bit `0` and destination constant `1`.
    Removing `digest_copy` accepts precisely this forged boundary assignment. -/
def chainBreakPub : TableAssignment := fun tbl col r =>
  if tbl == "kout" && r == 0 && col == "digest" then Fp61.ofNat 1
  else if tbl == "kout" && r == 0 && col == "is_root" then Fp61.ofNat 1
  else if tbl == "kin" && r == 1 && (col == "copy" || col == "is_const" || col == "const") then
    Fp61.ofNat 1
  else Fp61.ofNat 0

def chainBreakWit : TableAssignment := fun tbl col r =>
  if tbl == "kin" && r == 1 && (col == "bit" || col == "block") then Fp61.ofNat 1
  else Fp61.ofNat 0

def mutantNoDigestCopyDescriptor : CanonicalDescriptor :=
  { (compileWotsMerkleWiringDescriptor 1) with linmemBuses := [] }

#tooth tooth_wots_merkle_chain_break_rejected :
    descriptorSat mutantNoDigestCopyDescriptor chainBreakPub chainBreakWit = true ∧
    descriptorSat (compileWotsMerkleWiringDescriptor 1) chainBreakPub chainBreakWit = false := by
  decide

/-! ## The row relation a boundary-table verifier eliminates to

A verifier that proves only the Keccak boundary bits (`kin.bit`, `kout.bit`) eliminates `block`
and `prev`: on an active bus row they equal the pushed output bit, elsewhere they are free. The
theorems below state, for boolean public and committed values, exactly which rows the gates of
one table admit; the eliminated equation of a row is their projection. They hold for every
`logRows`, which sizes the tables only. -/

/-- The descriptor's gates and buses do not depend on `logRows`: it sizes the tables only. -/
theorem compileWotsMerkleWiringDescriptor_eq_resize (logRows : Nat) :
    compileWotsMerkleWiringDescriptor logRows =
      { wotsMerkleWiringDescriptor with
          tables := [wiringKinTable logRows, wiringKoutTable logRows] } := rfl

/-- The gates of table `table` vanish on one row whose columns read `env`. -/
def rowGatesHold (d : CanonicalDescriptor) (table : String) (env : String → Fp61) : Bool :=
  (d.polyGates.filter (fun g => g.table == table)).all fun g =>
    evalEmitExpr env g.expr == Fp61.ofNat 0

private def bitFp (b : Bool) : Fp61 := if b then Fp61.ofNat 1 else Fp61.ofNat 0

/-- One input row with boolean values (key columns read `0`: no gate reads them). -/
def kinRowEnv (isConst cnst copy sponge bit block prev : Bool) : String → Fp61 := fun n =>
  if n == "is_const" then bitFp isConst else if n == "const" then bitFp cnst
  else if n == "copy" then bitFp copy else if n == "sponge" then bitFp sponge
  else if n == "bit" then bitFp bit else if n == "block" then bitFp block
  else if n == "prev" then bitFp prev else Fp61.ofNat 0

/-- One output row with boolean values. -/
def koutRowEnv (digest next isRoot root bit : Bool) : String → Fp61 := fun n =>
  if n == "digest" then bitFp digest else if n == "next" then bitFp next
  else if n == "is_root" then bitFp isRoot else if n == "root" then bitFp root
  else if n == "bit" then bitFp bit else Fp61.ofNat 0

/-- The input-row relation: a constant block byte is the constant, a first block is the state,
    a continuation block XORs into the previous output. `copy` selects no gate: it only pops
    `block` from `digest_copy`. -/
theorem wiringKinRow_iff (isConst cnst copy sponge bit block prev : Bool) :
    rowGatesHold wotsMerkleWiringDescriptor "kin" (kinRowEnv isConst cnst copy sponge bit block prev) = true ↔
      ((isConst = true → block = cnst) ∧ (sponge = false → bit = block) ∧
        (sponge = true → bit = (prev != block))) := by
  revert isConst cnst copy sponge bit block prev
  decide

/-- The output-row relation: an expected digest bit is the public bit, every other row is free. -/
theorem wiringKoutRow_iff (digest next isRoot root bit : Bool) :
    rowGatesHold wotsMerkleWiringDescriptor "kout" (koutRowEnv digest next isRoot root bit) = true ↔
      (isRoot = true → bit = root) := by
  revert digest next isRoot root bit
  decide

/-! ## Mutants for the verifier's teeth

Each drops one gate or bus of the pinned descriptor. The Rust wiring verifier reads its
equations from whichever descriptor it loads, so with a mutant it accepts the forgery the
dropped piece rules out (`dsig-agg` wiring tests); the `#tooth`s show the same forgeries here. -/

private def dropGate (d : CanonicalDescriptor) (n : String) : CanonicalDescriptor :=
  { d with polyGates := d.polyGates.filter (fun g => g.name != n) }

def wotsMerkleWiringMutants : List (String × CanonicalDescriptor) :=
  [("wots_merkle_wiring_tooth_no_digest_copy",
      { wotsMerkleWiringDescriptor with linmemBuses := [spongeCopyBus] }),
   ("wots_merkle_wiring_tooth_no_sponge_copy",
      { wotsMerkleWiringDescriptor with linmemBuses := [digestCopyBus] }),
   ("wots_merkle_wiring_tooth_no_root_bit", dropGate wotsMerkleWiringDescriptor "root_bit"),
   ("wots_merkle_wiring_tooth_no_sponge_xor", dropGate wotsMerkleWiringDescriptor "sponge_xor"),
   ("wots_merkle_wiring_tooth_no_block_bool", dropGate wotsMerkleWiringDescriptor "kin_block_bool")]

theorem wotsMerkleWiringMutants_valid :
    wotsMerkleWiringMutants.all (fun (_, d) =>
      (validateDescriptor d).isOk && decide (Dcbor.WF (encodeDescriptor d))) = true := by
  decide

/-- A forged root bit: the output bit is `0`, the public root bit `1`. -/
def forgedRootPub : TableAssignment := fun tbl col r =>
  if tbl == "kout" && r == 0 && (col == "is_root" || col == "root") then Fp61.ofNat 1
  else Fp61.ofNat 0

#tooth tooth_wots_merkle_forged_root_rejected :
    descriptorSat (dropGate (compileWotsMerkleWiringDescriptor 1) "root_bit") forgedRootPub
        (fun _ _ _ => Fp61.ofNat 0) = true ∧
    descriptorSat (compileWotsMerkleWiringDescriptor 1) forgedRootPub
        (fun _ _ _ => Fp61.ofNat 0) = false := by
  decide

/-- A continuation row whose input bit `1` is not `prev xor block = 0`; `prev` is popped from a
    matching `next` push of output bit `0`. -/
def forgedSpongePub : TableAssignment := fun tbl col r =>
  if tbl == "kin" && r == 0 && col == "sponge" then Fp61.ofNat 1
  else if tbl == "kout" && r == 0 && col == "next" then Fp61.ofNat 1
  else Fp61.ofNat 0

def forgedSpongeWit : TableAssignment := fun tbl col r =>
  if tbl == "kin" && r == 0 && col == "bit" then Fp61.ofNat 1 else Fp61.ofNat 0

#tooth tooth_wots_merkle_forged_continuation_rejected :
    descriptorSat (dropGate (compileWotsMerkleWiringDescriptor 1) "sponge_xor") forgedSpongePub
        forgedSpongeWit = true ∧
    descriptorSat (compileWotsMerkleWiringDescriptor 1) forgedSpongePub forgedSpongeWit = false := by
  decide

/-- The same continuation row with `prev = 1`: it satisfies the gates, but `sponge_copy` pops
    `prev = 1` against the pushed output bit `0`. -/
def unlinkedSpongeWit : TableAssignment := fun tbl col r =>
  if tbl == "kin" && r == 0 && (col == "bit" || col == "prev") then Fp61.ofNat 1 else Fp61.ofNat 0

#tooth tooth_wots_merkle_unlinked_continuation_rejected :
    descriptorSat { compileWotsMerkleWiringDescriptor 1 with linmemBuses := [digestCopyBus] }
        forgedSpongePub unlinkedSpongeWit = true ∧
    descriptorSat (compileWotsMerkleWiringDescriptor 1) forgedSpongePub unlinkedSpongeWit = false := by
  decide

set_option linter.unusedSimpArgs false
/-! ## Completeness of the eliminated equations -/

/-- `x` is `0` or `1`. -/
def IsBit (x : Fp61) : Prop := x = Fp61.ofNat 0 ∨ x = Fp61.ofNat 1

instance (x : Fp61) : Decidable (IsBit x) := by unfold IsBit; infer_instance

/-- `1` on a public flag column. -/
def pubFlag (pub : TableAssignment) (tbl col : String) (r : Nat) : Bool :=
  pub tbl col r == Fp61.ofNat 1

def bitOf (b : Bool) : Fp61 := if b then Fp61.ofNat 1 else Fp61.ofNat 0

/-- Every flag and bit column of both tables holds `0` or `1` on every row. -/
def WiringPubBits (logRows : Nat) (pub : TableAssignment) : Prop :=
  ∀ r, r < 1 <<< logRows →
    IsBit (pub "kin" "is_const" r) ∧ IsBit (pub "kin" "const" r) ∧ IsBit (pub "kin" "copy" r) ∧
    IsBit (pub "kin" "sponge" r) ∧ IsBit (pub "kout" "digest" r) ∧ IsBit (pub "kout" "next" r) ∧
    IsBit (pub "kout" "is_root" r) ∧ IsBit (pub "kout" "root" r)

/-- The equations a verifier of the boundary bits `tin` (`kin.bit`) and `tout` (`kout.bit`)
    checks once `block` and `prev` are eliminated: a constant row is its constant, a copy row
    is its source output bit, each XORed with the previous output bit on a continuation row;
    an expected output bit is its public bit. A row is never both constant and copy. -/
def EliminatedWiringEqs (logRows : Nat) (pub : TableAssignment) (tin tout : Nat → Bool)
    (copySrc spongeSrc : Nat → Nat) : Prop :=
  ∀ r, r < 1 <<< logRows →
    ¬(pubFlag pub "kin" "is_const" r = true ∧ pubFlag pub "kin" "copy" r = true) ∧
    (pubFlag pub "kin" "is_const" r = true →
      tin r = (pubFlag pub "kin" "const" r != (pubFlag pub "kin" "sponge" r && tout (spongeSrc r)))) ∧
    (pubFlag pub "kin" "copy" r = true →
      tin r = (tout (copySrc r) != (pubFlag pub "kin" "sponge" r && tout (spongeSrc r)))) ∧
    (pubFlag pub "kout" "is_root" r = true → tout r = pubFlag pub "kout" "root" r)

/-- `src` sends every active pop row to an active push row. -/
def MatchMaps (N : Nat) (pop push : Nat → Bool) (src : Nat → Nat) : Prop :=
  ∀ r, r < N → pop r = true → src r < N ∧ push (src r) = true

/-- No two active pop rows share a push row. -/
def MatchInj (N : Nat) (pop : Nat → Bool) (src : Nat → Nat) : Prop :=
  ∀ r₀, r₀ < N → ∀ r₁, r₁ < N → pop r₀ = true → pop r₁ = true → src r₀ = src r₁ → r₀ = r₁

/-- Every active push row is some active pop row's source. -/
def MatchOnto (N : Nat) (pop push : Nat → Bool) (src : Nat → Nat) : Prop :=
  ∀ s, s < N → push s = true → ∃ r, r < N ∧ pop r = true ∧ src r = s

/-- Distinct active push rows have distinct keys. -/
def PushKeysInj (N : Nat) (push : Nat → Bool) (key : Nat → List Fp61) : Prop :=
  ∀ s₀, s₀ < N → ∀ s₁, s₁ < N → push s₀ = true → push s₁ = true → key s₀ = key s₁ → s₀ = s₁

/-- A one-to-one matching of active pops onto active pushes whose pop keys are the matched
    push keys. -/
def OneToOneMatch (N : Nat) (pop push : Nat → Bool) (src : Nat → Nat)
    (popKey pushKey : Nat → List Fp61) : Prop :=
  MatchMaps N pop push src ∧ MatchInj N pop src ∧ MatchOnto N pop push src ∧
    PushKeysInj N push pushKey ∧ ∀ r, r < N → pop r = true → popKey r = pushKey (src r)

/-- The digest copies: `copy` rows matched one to one onto `digest` rows by `(id, slot)`. -/
def DigestCopyMatch (logRows : Nat) (pub : TableAssignment) (copySrc : Nat → Nat) : Prop :=
  OneToOneMatch (1 <<< logRows) (pubFlag pub "kin" "copy") (pubFlag pub "kout" "digest") copySrc
    (fun r => [pub "kin" "copy_src" r, pub "kin" "copy_slot" r])
    (fun s => [pub "kout" "id" s, pub "kout" "slot" s])

/-- The continuations: `sponge` rows matched one to one onto `next` rows by `(id, slot)`. -/
def SpongeCopyMatch (logRows : Nat) (pub : TableAssignment) (spongeSrc : Nat → Nat) : Prop :=
  OneToOneMatch (1 <<< logRows) (pubFlag pub "kin" "sponge") (pubFlag pub "kout" "next") spongeSrc
    (fun r => [pub "kin" "id" r, pub "kin" "slot" r])
    (fun s => [pub "kout" "next_id" s, pub "kout" "slot" s])

/-- The previous-output bit of a row (`0` off continuation rows). -/
def elimPrev (pub : TableAssignment) (tout : Nat → Bool) (spongeSrc : Nat → Nat) (r : Nat) : Bool :=
  pubFlag pub "kin" "sponge" r && tout (spongeSrc r)

/-- The block bit of a row: the copied bit, the constant, or what makes the input come out. -/
def elimBlock (pub : TableAssignment) (tin tout : Nat → Bool) (copySrc spongeSrc : Nat → Nat)
    (r : Nat) : Bool :=
  if pubFlag pub "kin" "copy" r then tout (copySrc r)
  else if pubFlag pub "kin" "is_const" r then pubFlag pub "kin" "const" r
  else (tin r != elimPrev pub tout spongeSrc r)

/-- The witness the eliminated equations determine. -/
def elimWitness (pub : TableAssignment) (tin tout : Nat → Bool) (copySrc spongeSrc : Nat → Nat) :
    TableAssignment := fun tbl col r =>
  if tbl == "kin" then
    if col == "bit" then bitOf (tin r)
    else if col == "block" then bitOf (elimBlock pub tin tout copySrc spongeSrc r)
    else if col == "prev" then bitOf (elimPrev pub tout spongeSrc r)
    else Fp61.ofNat 0
  else if tbl == "kout" && col == "bit" then bitOf (tout r)
  else Fp61.ofNat 0

private theorem isBit_eq (x : Fp61) (h : IsBit x) : x = bitOf (x == Fp61.ofNat 1) := by
  rcases h with rfl | rfl <;> decide

private theorem kinRowEnv_with (isConst cnst copy sponge bit block prev : Bool) (o : String → Fp61) :
    rowGatesHold wotsMerkleWiringDescriptor "kin"
        (fun n => if n == "is_const" then bitOf isConst else if n == "const" then bitOf cnst
          else if n == "copy" then bitOf copy else if n == "sponge" then bitOf sponge
          else if n == "bit" then bitOf bit else if n == "block" then bitOf block
          else if n == "prev" then bitOf prev else o n) =
      rowGatesHold wotsMerkleWiringDescriptor "kin" (kinRowEnv isConst cnst copy sponge bit block prev) :=
  rfl

private theorem koutRowEnv_with (digest next isRoot root bit : Bool) (o : String → Fp61) :
    rowGatesHold wotsMerkleWiringDescriptor "kout"
        (fun n => if n == "digest" then bitOf digest else if n == "next" then bitOf next
          else if n == "is_root" then bitOf isRoot else if n == "root" then bitOf root
          else if n == "bit" then bitOf bit else o n) =
      rowGatesHold wotsMerkleWiringDescriptor "kout" (koutRowEnv digest next isRoot root bit) :=
  rfl

private theorem bitOf_isBit (b : Bool) : IsBit (bitOf b) := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem bitOf_beq_one (b : Bool) : (bitOf b == Fp61.ofNat 1) = b := by
  cases b <;> decide

private theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ (l : List α), l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hf => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_on f l h.2 (fun x hx y hy => hf x (by simp [hx]) y (by simp [hy]))⟩
    intro hmem
    obtain ⟨x, hx, hfx⟩ := List.mem_map.mp hmem
    have := hf x (by simp [hx]) a (by simp) hfx
    exact h.1 (this ▸ hx)

private theorem termCollect_eq {d : CanonicalDescriptor} {pub w : TableAssignment}
    {term : EmitLinMemTerm} {t : EmitTable}
    (ht : d.tables.find? (fun t => t.name == term.table) = some t)
    (hb : ∀ r, r < 1 <<< t.logRows →
      IsBit (evalEmitExpr (evalEmitColAt (d := d) pub w t r) term.multiplicity)) :
    linmemTermCollect d pub w term = some (((List.range (1 <<< t.logRows)).filter (fun r =>
        evalEmitExpr (evalEmitColAt (d := d) pub w t r) term.multiplicity == Fp61.ofNat 1)).map
        (fun r => evalEmitTuple (evalEmitColAt (d := d) pub w t r) term.tuple)) := by
  unfold linmemTermCollect
  rw [ht]
  simp only
  rw [if_pos (List.all_eq_true.mpr ?_)]
  intro r hr
  rcases hb r (List.mem_range.mp hr) with h | h <;> rw [h] <;> decide

/-- A LinMem bus of one push and one pop term holds when the active pops are matched one to one
    onto the active pushes with equal tuples. -/
private theorem busSat_of_match {d : CanonicalDescriptor} {pub w : TableAssignment}
    {b : EmitLinMemBus} {pushT popT : EmitLinMemTerm} {t tq : EmitTable}
    (hterms : b.terms = [pushT, popT]) (hpush : pushT.op = "push") (hpop : popT.op = "pop")
    (htp : d.tables.find? (fun t => t.name == pushT.table) = some t)
    (htq : d.tables.find? (fun t => t.name == popT.table) = some tq)
    (hN : tq.logRows = t.logRows)
    (pushB popB : Nat → Bool) (pushTup popTup : Nat → List Fp61) (src : Nat → Nat)
    (hpm : ∀ r, r < 1 <<< t.logRows →
      evalEmitExpr (evalEmitColAt (d := d) pub w t r) pushT.multiplicity = bitOf (pushB r))
    (hqm : ∀ r, r < 1 <<< t.logRows →
      evalEmitExpr (evalEmitColAt (d := d) pub w tq r) popT.multiplicity = bitOf (popB r))
    (hpt : ∀ r, r < 1 <<< t.logRows → evalEmitTuple (evalEmitColAt (d := d) pub w t r) pushT.tuple = pushTup r)
    (hqt : ∀ r, r < 1 <<< t.logRows → evalEmitTuple (evalEmitColAt (d := d) pub w tq r) popT.tuple = popTup r)
    (hm : OneToOneMatch (1 <<< t.logRows) popB pushB src popTup pushTup) :
    linmemBusSat d pub w b = true := by
  obtain ⟨hMaps, hInj, hOnto, hKeys, hEq⟩ := hm
  have hP := termCollect_eq htp (fun r hr => hpm r hr ▸ bitOf_isBit _)
  have hQ := termCollect_eq htq (fun r hr => hqm r (hN ▸ hr) ▸ bitOf_isBit _)
  rw [hN] at hQ
  let rows := List.range (1 <<< t.logRows)
  let pushes := (rows.filter (fun r =>
      evalEmitExpr (evalEmitColAt (d := d) pub w t r) pushT.multiplicity == Fp61.ofNat 1)).map
      (fun r => evalEmitTuple (evalEmitColAt (d := d) pub w t r) pushT.tuple)
  let pops := (rows.filter (fun r =>
      evalEmitExpr (evalEmitColAt (d := d) pub w tq r) popT.multiplicity == Fp61.ofNat 1)).map
      (fun r => evalEmitTuple (evalEmitColAt (d := d) pub w tq r) popT.tuple)
  have hCP : collectLinMemOp d pub w "push" b.terms = some pushes := by
    rw [hterms]
    simp only [collectLinMemOp, hP, hQ, hpush, hpop, show ("pop" == "push") = false from by decide,
      show ("push" == "push") = true from by decide, show ("push" == "pop") = false from by decide,
      show ("pop" == "pop") = true from by decide, ite_true, ite_false, Bool.false_eq_true,
      List.append_nil, List.nil_append]
    rfl
  have hCQ : collectLinMemOp d pub w "pop" b.terms = some pops := by
    rw [hterms]
    simp only [collectLinMemOp, hP, hQ, hpush, hpop, show ("pop" == "push") = false from by decide,
      show ("push" == "push") = true from by decide, show ("push" == "pop") = false from by decide,
      show ("pop" == "pop") = true from by decide, ite_true, ite_false, Bool.false_eq_true,
      List.append_nil, List.nil_append]
    rfl
  have memRow : ∀ (tt : EmitTable) (m : EmitExpr) (B : Nat → Bool),
      (∀ r, r < 1 <<< t.logRows → evalEmitExpr (evalEmitColAt (d := d) pub w tt r) m = bitOf (B r)) →
      ∀ r, r ∈ rows.filter (fun r => evalEmitExpr (evalEmitColAt (d := d) pub w tt r) m == Fp61.ofNat 1) ↔
        r < 1 <<< t.logRows ∧ B r = true := by
    intro tt m B hB r
    rw [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hr, ha⟩
      exact ⟨hr, by rw [hB r hr, bitOf_beq_one] at ha; exact ha⟩
    · rintro ⟨hr, ha⟩
      exact ⟨hr, by rw [hB r hr, bitOf_beq_one]; exact ha⟩
  have hPerm : pushes.Perm pops := by
    have nodupRows : ∀ (tt : EmitTable) (m : EmitExpr), (rows.filter (fun r =>
        evalEmitExpr (evalEmitColAt (d := d) pub w tt r) m == Fp61.ofNat 1)).Nodup :=
      fun _ _ => List.Nodup.sublist List.filter_sublist List.nodup_range
    have hpushNodup : pushes.Nodup := by
      apply nodup_map_on _ _ (nodupRows _ _)
      intro x hx y hy hxy
      obtain ⟨hxN, hxa⟩ := (memRow _ _ pushB hpm x).mp hx
      obtain ⟨hyN, hya⟩ := (memRow _ _ pushB hpm y).mp hy
      rw [hpt x hxN, hpt y hyN] at hxy
      exact hKeys x hxN y hyN hxa hya hxy
    have hpopNodup : pops.Nodup := by
      apply nodup_map_on _ _ (nodupRows _ _)
      intro x hx y hy hxy
      obtain ⟨hxN, hxa⟩ := (memRow _ _ popB hqm x).mp hx
      obtain ⟨hyN, hya⟩ := (memRow _ _ popB hqm y).mp hy
      rw [hqt x hxN, hqt y hyN, hEq x hxN hxa, hEq y hyN hya] at hxy
      obtain ⟨hsx, hpx⟩ := hMaps x hxN hxa
      obtain ⟨hsy, hpy⟩ := hMaps y hyN hya
      exact hInj x hxN y hyN hxa hya (hKeys _ hsx _ hsy hpx hpy hxy)
    apply (List.perm_ext_iff_of_nodup hpushNodup hpopNodup).mpr
    intro tup
    simp only [pushes, pops, List.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hsN, hsa⟩ := (memRow _ _ pushB hpm s).mp hs
      obtain ⟨r, hrN, hra, hrs⟩ := hOnto s hsN hsa
      refine ⟨r, (memRow _ _ popB hqm r).mpr ⟨hrN, hra⟩, ?_⟩
      rw [hqt r hrN, hpt s hsN, hEq r hrN hra, hrs]
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨hrN, hra⟩ := (memRow _ _ popB hqm r).mp hr
      obtain ⟨hsN, hsa⟩ := hMaps r hrN hra
      refine ⟨src r, (memRow _ _ pushB hpm (src r)).mpr ⟨hsN, hsa⟩, ?_⟩
      rw [hqt r hrN, hpt (src r) hsN, hEq r hrN hra]
  unfold linmemBusSat
  rw [hCP, hCQ, hterms]
  simp only [List.all_cons, List.all_nil, hpush, hpop, Bool.and_true]
  rw [show ("push" == "push" || "push" == "pop") = true from by decide,
    show ("pop" == "push" || "pop" == "pop") = true from by decide, Bool.true_and, Bool.true_and,
    List.all_eq_true]
  intro tup _
  exact decide_eq_true (hPerm.count_eq tup)

private theorem colAt_pub {d : CanonicalDescriptor} {pub w : TableAssignment} {t : EmitTable}
    {r : Nat} {n : String} (h : t.columns.find? (fun c => c.name == n) = some (.pubCol n)) :
    evalEmitColAt (d := d) pub w t r n = pub t.name n r := by
  unfold evalEmitColAt; rw [h]

private theorem colAt_com {d : CanonicalDescriptor} {pub w : TableAssignment} {t : EmitTable}
    {r : Nat} {n : String} (h : t.columns.find? (fun c => c.name == n) = some (.committed n)) :
    evalEmitColAt (d := d) pub w t r n = w t.name n r := by
  unfold evalEmitColAt; rw [h]

private theorem kinCols (logRows : Nat) : (wiringKinTable logRows).columns = (wiringKinTable 0).columns := rfl
private theorem koutCols (logRows : Nat) : (wiringKoutTable logRows).columns = (wiringKoutTable 0).columns := rfl

/-- The Boolean content of one input row: the eliminated equations give the row relation of
    `wiringKinRow_iff` for the eliminated `block` and `prev`. -/
private theorem kin_row_bool (K C S cn t a b : Bool) (hKC : ¬(K = true ∧ C = true))
    (hK : K = true → t = (cn != (S && b))) (hC : C = true → t = (a != (S && b))) :
    (K = true → (if C then a else if K then cn else (t != (S && b))) = cn) ∧
    (S = false → t = (if C then a else if K then cn else (t != (S && b)))) ∧
    (S = true → t = ((S && b) != (if C then a else if K then cn else (t != (S && b))))) := by
  revert hKC hK hC; revert K C S cn t a b; decide

private theorem witness_kin (pub : TableAssignment) (tin tout : Nat → Bool) (cs ss : Nat → Nat)
    (r : Nat) :
    elimWitness pub tin tout cs ss "kin" "bit" r = bitOf (tin r) ∧
    elimWitness pub tin tout cs ss "kin" "block" r = bitOf (elimBlock pub tin tout cs ss r) ∧
    elimWitness pub tin tout cs ss "kin" "prev" r = bitOf (elimPrev pub tout ss r) ∧
    elimWitness pub tin tout cs ss "kout" "bit" r = bitOf (tout r) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [elimWitness]

/-- **Completeness of the eliminated wiring equations.** If the public columns are bits, the
    active `copy` and `sponge` rows are matched one to one onto the active `digest` and `next`
    rows by their keys (`DigestCopyMatch`, `SpongeCopyMatch`), and the boundary bits satisfy the
    eliminated equations, then some witness with exactly those boundary bits satisfies the
    descriptor. With `compileWotsMerkleWiringDescriptor_sound` this is what a verifier that
    checks only the eliminated equations on `kin.bit`/`kout.bit` proves. -/
theorem compileWotsMerkleWiringDescriptor_complete (logRows : Nat) (pub : TableAssignment)
    (tin tout : Nat → Bool) (copySrc spongeSrc : Nat → Nat)
    (hBits : WiringPubBits logRows pub)
    (hDigest : DigestCopyMatch logRows pub copySrc)
    (hSponge : SpongeCopyMatch logRows pub spongeSrc)
    (hEqs : EliminatedWiringEqs logRows pub tin tout copySrc spongeSrc) :
    ∃ wit : TableAssignment,
      (∀ r, wit "kin" "bit" r = bitOf (tin r)) ∧ (∀ r, wit "kout" "bit" r = bitOf (tout r)) ∧
      Sat (compileWotsMerkleWiringDescriptor logRows) pub wit := by
  let D := compileWotsMerkleWiringDescriptor logRows
  let w := elimWitness pub tin tout copySrc spongeSrc
  refine ⟨w, fun r => (witness_kin pub tin tout copySrc spongeSrc r).1,
    fun r => (witness_kin pub tin tout copySrc spongeSrc r).2.2.2, ?_⟩
  have hFindKin : D.tables.find? (fun t => t.name == "kin") = some (wiringKinTable logRows) := by
    show [wiringKinTable logRows, wiringKoutTable logRows].find? _ = _
    simp only [List.find?]; rfl
  have hFindKout : D.tables.find? (fun t => t.name == "kout") = some (wiringKoutTable logRows) := by
    show [wiringKinTable logRows, wiringKoutTable logRows].find? _ = _
    simp only [List.find?]; rfl
  let envK := fun r => evalEmitColAt (d := D) pub w (wiringKinTable logRows) r
  let envO := fun r => evalEmitColAt (d := D) pub w (wiringKoutTable logRows) r
  have kp : ∀ (n : String) r, (wiringKinTable 0).columns.find? (fun c => c.name == n) = some (.pubCol n) →
      envK r n = pub "kin" n r := fun n r h => colAt_pub (by rw [kinCols]; exact h)
  have kc : ∀ (n : String) r, (wiringKinTable 0).columns.find? (fun c => c.name == n) = some (.committed n) →
      envK r n = w "kin" n r := fun n r h => colAt_com (by rw [kinCols]; exact h)
  have op : ∀ (n : String) r, (wiringKoutTable 0).columns.find? (fun c => c.name == n) = some (.pubCol n) →
      envO r n = pub "kout" n r := fun n r h => colAt_pub (by rw [koutCols]; exact h)
  have oc : ∀ (n : String) r, (wiringKoutTable 0).columns.find? (fun c => c.name == n) = some (.committed n) →
      envO r n = w "kout" n r := fun n r h => colAt_com (by rw [koutCols]; exact h)
  -- Every input and output row satisfies its table's gates.
  have hKinRow : ∀ r, r < 1 <<< logRows → rowGatesHold wotsMerkleWiringDescriptor "kin" (envK r) = true := by
    intro r hr
    obtain ⟨b1, b2, b3, b4, -, -, -, -⟩ := hBits r hr
    obtain ⟨wb, wbl, wp, -⟩ := witness_kin pub tin tout copySrc spongeSrc r
    have e : envK r = fun n => if n == "is_const" then bitOf (pubFlag pub "kin" "is_const" r)
        else if n == "const" then bitOf (pubFlag pub "kin" "const" r)
        else if n == "copy" then bitOf (pubFlag pub "kin" "copy" r)
        else if n == "sponge" then bitOf (pubFlag pub "kin" "sponge" r)
        else if n == "bit" then bitOf (tin r)
        else if n == "block" then bitOf (elimBlock pub tin tout copySrc spongeSrc r)
        else if n == "prev" then bitOf (elimPrev pub tout spongeSrc r) else envK r n := by
      funext n
      split
      · next h => rw [beq_iff_eq] at h; subst h; rw [kp _ _ (by decide)]; exact isBit_eq _ b1
      split
      · next h => rw [beq_iff_eq] at h; subst h; rw [kp _ _ (by decide)]; exact isBit_eq _ b2
      split
      · next h => rw [beq_iff_eq] at h; subst h; rw [kp _ _ (by decide)]; exact isBit_eq _ b3
      split
      · next h => rw [beq_iff_eq] at h; subst h; rw [kp _ _ (by decide)]; exact isBit_eq _ b4
      split
      · next h => rw [beq_iff_eq] at h; subst h; rw [kc _ _ (by decide)]; exact wb
      split
      · next h => rw [beq_iff_eq] at h; subst h; rw [kc _ _ (by decide)]; exact wbl
      split
      · next h => rw [beq_iff_eq] at h; subst h; rw [kc _ _ (by decide)]; exact wp
      rfl
    rw [e, kinRowEnv_with, wiringKinRow_iff]
    obtain ⟨hKC, hK, hC, -⟩ := hEqs r hr
    exact kin_row_bool _ _ _ _ _ _ _ hKC hK hC
  have hKoutRow : ∀ r, r < 1 <<< logRows → rowGatesHold wotsMerkleWiringDescriptor "kout" (envO r) = true := by
    intro r hr
    obtain ⟨-, -, -, -, b5, b6, b7, b8⟩ := hBits r hr
    obtain ⟨-, -, -, wo⟩ := witness_kin pub tin tout copySrc spongeSrc r
    have e : envO r = fun n => if n == "digest" then bitOf (pubFlag pub "kout" "digest" r)
        else if n == "next" then bitOf (pubFlag pub "kout" "next" r)
        else if n == "is_root" then bitOf (pubFlag pub "kout" "is_root" r)
        else if n == "root" then bitOf (pubFlag pub "kout" "root" r)
        else if n == "bit" then bitOf (tout r) else envO r n := by
      funext n
      split
      · next h => rw [beq_iff_eq] at h; subst h; rw [op _ _ (by decide)]; exact isBit_eq _ b5
      split
      · next h => rw [beq_iff_eq] at h; subst h; rw [op _ _ (by decide)]; exact isBit_eq _ b6
      split
      · next h => rw [beq_iff_eq] at h; subst h; rw [op _ _ (by decide)]; exact isBit_eq _ b7
      split
      · next h => rw [beq_iff_eq] at h; subst h; rw [op _ _ (by decide)]; exact isBit_eq _ b8
      split
      · next h => rw [beq_iff_eq] at h; subst h; rw [oc _ _ (by decide)]; exact wo
      rfl
    rw [e, koutRowEnv_with, wiringKoutRow_iff]
    exact (hEqs r hr).2.2.2
  have hTables : ∀ g ∈ wotsMerkleWiringDescriptor.polyGates, g.table = "kin" ∨ g.table = "kout" := by
    decide
  unfold Sat
  refine ⟨?_, fun p hp => absurd hp (by simp [D, compileWotsMerkleWiringDescriptor]), ?_,
    fun bb hbb => absurd hbb (by simp [D, compileWotsMerkleWiringDescriptor])⟩
  · intro g hg
    have hg' : g ∈ wotsMerkleWiringDescriptor.polyGates := hg
    unfold polyGateSat
    rcases hTables g hg' with ht | ht
    · rw [ht, hFindKin]
      apply List.all_eq_true.mpr
      intro r hr
      have hrow := hKinRow r (List.mem_range.mp hr)
      unfold rowGatesHold at hrow
      exact (List.all_eq_true.mp hrow) g (List.mem_filter.mpr ⟨hg', by rw [ht]; decide⟩)
    · rw [ht, hFindKout]
      apply List.all_eq_true.mpr
      intro r hr
      have hrow := hKoutRow r (List.mem_range.mp hr)
      unfold rowGatesHold at hrow
      exact (List.all_eq_true.mp hrow) g (List.mem_filter.mpr ⟨hg', by rw [ht]; decide⟩)
  · intro b hb
    have hb' : b = digestCopyBus ∨ b = spongeCopyBus := by
      change b ∈ [digestCopyBus, spongeCopyBus] at hb
      simpa using hb
    rcases hb' with rfl | rfl
    · obtain ⟨hM, hI, hO, hK, hE⟩ := hDigest
      refine busSat_of_match (t := wiringKoutTable logRows) (tq := wiringKinTable logRows) rfl rfl rfl
        hFindKout hFindKin rfl (pubFlag pub "kout" "digest") (pubFlag pub "kin" "copy")
        (fun s => [pub "kout" "id" s, pub "kout" "slot" s, bitOf (tout s)])
        (fun r => [pub "kin" "copy_src" r, pub "kin" "copy_slot" r,
          bitOf (elimBlock pub tin tout copySrc spongeSrc r)]) copySrc ?_ ?_ ?_ ?_ ?_
      · intro r hr
        show envO r "digest" = _
        rw [op _ _ (by decide)]; exact isBit_eq _ (hBits r hr).2.2.2.2.1
      · intro r hr
        show envK r "copy" = _
        rw [kp _ _ (by decide)]; exact isBit_eq _ (hBits r hr).2.2.1
      · intro r _
        show [envO r "id", envO r "slot", envO r "bit"] = _
        rw [op _ _ (by decide), op _ _ (by decide), oc _ _ (by decide),
          show w "kout" "bit" r = bitOf (tout r) from (witness_kin pub tin tout copySrc spongeSrc r).2.2.2]
      · intro r _
        show [envK r "copy_src", envK r "copy_slot", envK r "block"] = _
        rw [kp _ _ (by decide), kp _ _ (by decide), kc _ _ (by decide),
          show w "kin" "block" r = _ from (witness_kin pub tin tout copySrc spongeSrc r).2.1]
      · refine ⟨hM, hI, hO, ?_, ?_⟩
        · intro s₀ h₀ s₁ h₁ a₀ a₁ hkey
          simp only [List.cons.injEq] at hkey
          exact hK s₀ h₀ s₁ h₁ a₀ a₁ (by dsimp only; rw [hkey.1, hkey.2.1])
        · intro r hr ha
          have hk := hE r hr ha
          simp only [List.cons.injEq, and_true] at hk
          simp only [elimBlock, ha, ite_true]
          rw [hk.1, hk.2]
    · obtain ⟨hM, hI, hO, hK, hE⟩ := hSponge
      refine busSat_of_match (t := wiringKoutTable logRows) (tq := wiringKinTable logRows) rfl rfl rfl
        hFindKout hFindKin rfl (pubFlag pub "kout" "next") (pubFlag pub "kin" "sponge")
        (fun s => [pub "kout" "next_id" s, pub "kout" "slot" s, bitOf (tout s)])
        (fun r => [pub "kin" "id" r, pub "kin" "slot" r, bitOf (elimPrev pub tout spongeSrc r)])
        spongeSrc ?_ ?_ ?_ ?_ ?_
      · intro r hr
        show envO r "next" = _
        rw [op _ _ (by decide)]; exact isBit_eq _ (hBits r hr).2.2.2.2.2.1
      · intro r hr
        show envK r "sponge" = _
        rw [kp _ _ (by decide)]; exact isBit_eq _ (hBits r hr).2.2.2.1
      · intro r _
        show [envO r "next_id", envO r "slot", envO r "bit"] = _
        rw [op _ _ (by decide), op _ _ (by decide), oc _ _ (by decide),
          show w "kout" "bit" r = bitOf (tout r) from (witness_kin pub tin tout copySrc spongeSrc r).2.2.2]
      · intro r _
        show [envK r "id", envK r "slot", envK r "prev"] = _
        rw [kp _ _ (by decide), kp _ _ (by decide), kc _ _ (by decide),
          show w "kin" "prev" r = _ from (witness_kin pub tin tout copySrc spongeSrc r).2.2.1]
      · refine ⟨hM, hI, hO, ?_, ?_⟩
        · intro s₀ h₀ s₁ h₁ a₀ a₁ hkey
          simp only [List.cons.injEq] at hkey
          exact hK s₀ h₀ s₁ h₁ a₀ a₁ (by dsimp only; rw [hkey.1, hkey.2.1])
        · intro r hr ha
          have hk := hE r hr ha
          simp only [List.cons.injEq, and_true] at hk
          simp only [elimPrev, ha, Bool.true_and]
          rw [hk.1, hk.2]

private theorem oneToOne_of_inactive (N : Nat) (pop push : Nat → Bool) (src : Nat → Nat)
    (popKey pushKey : Nat → List Fp61) (hpop : ∀ r, r < N → pop r = false)
    (hpush : ∀ r, r < N → push r = false) : OneToOneMatch N pop push src popKey pushKey := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr ha; rw [hpop r hr] at ha; cases ha
  · intro r₀ h₀ _ _ ha; rw [hpop r₀ h₀] at ha; cases ha
  · intro s hs ha; rw [hpush s hs] at ha; cases ha
  · intro s₀ h₀ _ _ ha; rw [hpush s₀ h₀] at ha; cases ha
  · intro r hr ha; rw [hpop r hr] at ha; cases ha

/-- Two copy rows whose keys both name the one digest row: every hypothesis of
    `compileWotsMerkleWiringDescriptor_complete` holds except injectivity of the copy matching. -/
def dupCopyPub : TableAssignment := fun tbl col r =>
  if tbl == "kout" && r == 0 && col == "digest" then Fp61.ofNat 1
  else if tbl == "kin" && r < 2 && col == "copy" then Fp61.ofNat 1
  else Fp61.ofNat 0

private theorem dup_collect_length (wit : TableAssignment) (term : EmitLinMemTerm) (t : EmitTable)
    (ht : (compileWotsMerkleWiringDescriptor 1).tables.find? (fun t => t.name == term.table) = some t)
    (hlog : t.logRows = 1)
    (B : Nat → Bool)
    (hB : ∀ r, r < 2 → evalEmitExpr (evalEmitColAt (d := compileWotsMerkleWiringDescriptor 1) dupCopyPub wit t r)
      term.multiplicity = bitOf (B r)) :
    ∃ L, linmemTermCollect (compileWotsMerkleWiringDescriptor 1) dupCopyPub wit term = some L ∧
      L.length = ((List.range 2).filter B).length := by
  have hb : ∀ r, r < 1 <<< t.logRows → IsBit (evalEmitExpr
      (evalEmitColAt (d := compileWotsMerkleWiringDescriptor 1) dupCopyPub wit t r) term.multiplicity) := by
    intro r hr; rw [hlog] at hr; rw [hB r hr]; exact bitOf_isBit _
  refine ⟨_, termCollect_eq ht hb, ?_⟩
  rw [List.length_map, hlog]
  congr 1
  apply List.filter_congr
  intro r hr
  rw [hB r (List.mem_range.mp hr), bitOf_beq_one]

/-- The one-to-one hypothesis is needed: with two copy rows on one digest row the eliminated
    equations, the bits, the sponge matching and every other part of the copy matching hold, yet
    no witness satisfies the descriptor (`digest_copy` pushes one tuple and pops two). -/
#tooth tooth_wots_merkle_complete_needs_one_to_one :
    WiringPubBits 1 dupCopyPub ∧
    EliminatedWiringEqs 1 dupCopyPub (fun _ => false) (fun _ => false) (fun _ => 0) (fun _ => 0) ∧
    SpongeCopyMatch 1 dupCopyPub (fun _ => 0) ∧
    MatchMaps 2 (pubFlag dupCopyPub "kin" "copy") (pubFlag dupCopyPub "kout" "digest") (fun _ => 0) ∧
    MatchOnto 2 (pubFlag dupCopyPub "kin" "copy") (pubFlag dupCopyPub "kout" "digest") (fun _ => 0) ∧
    PushKeysInj 2 (pubFlag dupCopyPub "kout" "digest")
      (fun s => [dupCopyPub "kout" "id" s, dupCopyPub "kout" "slot" s]) ∧
    (∀ r, r < 2 → pubFlag dupCopyPub "kin" "copy" r = true →
      [dupCopyPub "kin" "copy_src" r, dupCopyPub "kin" "copy_slot" r] =
        [dupCopyPub "kout" "id" 0, dupCopyPub "kout" "slot" 0]) ∧
    ¬ MatchInj 2 (pubFlag dupCopyPub "kin" "copy") (fun _ => 0) ∧
    ¬ ∃ wit, Sat (compileWotsMerkleWiringDescriptor 1) dupCopyPub wit := by
  refine ⟨by unfold WiringPubBits; decide, by unfold EliminatedWiringEqs; decide,
    oneToOne_of_inactive _ _ _ _ _ _ (by decide) (by decide),
    by unfold MatchMaps; decide, by unfold MatchOnto; decide, by unfold PushKeysInj; decide,
    by decide, by unfold MatchInj; decide, ?_⟩
  rintro ⟨wit, hSat⟩
  have hBus := hSat.2.2.1 digestCopyBus (by simp [compileWotsMerkleWiringDescriptor])
  obtain ⟨pushes, pops, hP, hQ, -, hPerm⟩ := linmemBusSat_sound_counts hBus
  have hFindKin : (compileWotsMerkleWiringDescriptor 1).tables.find? (fun t => t.name == "kin") =
      some (wiringKinTable 1) := by
    show [wiringKinTable 1, wiringKoutTable 1].find? _ = _
    simp only [List.find?]; rfl
  have hFindKout : (compileWotsMerkleWiringDescriptor 1).tables.find? (fun t => t.name == "kout") =
      some (wiringKoutTable 1) := by
    show [wiringKinTable 1, wiringKoutTable 1].find? _ = _
    simp only [List.find?]; rfl
  obtain ⟨Lp, hLp, hLpLen⟩ := dup_collect_length wit digestPushTerm (wiringKoutTable 1) hFindKout rfl
    (pubFlag dupCopyPub "kout" "digest") (by
      intro r hr
      show evalEmitColAt (d := compileWotsMerkleWiringDescriptor 1) dupCopyPub wit (wiringKoutTable 1) r "digest" = _
      rw [colAt_pub (by rw [koutCols]; decide)]
      revert r; decide)
  obtain ⟨Lq, hLq, hLqLen⟩ := dup_collect_length wit digestPopTerm (wiringKinTable 1) hFindKin rfl
    (pubFlag dupCopyPub "kin" "copy") (by
      intro r hr
      show evalEmitColAt (d := compileWotsMerkleWiringDescriptor 1) dupCopyPub wit (wiringKinTable 1) r "copy" = _
      rw [colAt_pub (by rw [kinCols]; decide)]
      revert r; decide)
  have hPush : collectLinMemOp (compileWotsMerkleWiringDescriptor 1) dupCopyPub wit "push"
      digestCopyBus.terms = some Lp := by
    simp only [digestCopyBus, collectLinMemOp, hLp, hLq,
      show (digestPopTerm.op == "push") = false from by decide,
      show (digestPushTerm.op == "push") = true from by decide,
      ite_true, Bool.false_eq_true, ite_false, List.append_nil]
  have hPop : collectLinMemOp (compileWotsMerkleWiringDescriptor 1) dupCopyPub wit "pop"
      digestCopyBus.terms = some Lq := by
    simp only [digestCopyBus, collectLinMemOp, hLp, hLq,
      show (digestPushTerm.op == "pop") = false from by decide,
      show (digestPopTerm.op == "pop") = true from by decide,
      ite_true, Bool.false_eq_true, ite_false, List.append_nil]
  rw [hPush] at hP; rw [hPop] at hQ
  cases hP; cases hQ
  have hLen := hPerm.length_eq
  rw [hLpLen, hLqLen] at hLen
  revert hLen; decide

end Dsig.Emit
