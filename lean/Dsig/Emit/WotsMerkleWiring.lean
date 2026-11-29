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

end Dsig.Emit
