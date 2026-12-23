-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Wired
import PanZk.Zkvm.LastProofSteps

/-!
# An accepted last proof runs the steps

The table of the last proof has a row for each gate of a circuit (`Dsig.LastProof.Wired`), and a circuit that passes `Circuit.check` is of a
list of straight-line programs (`PanZk.Zkvm.LastProofSteps`). Together: a table whose rows hold and whose public rows are a statement's has in
its free blocks three streams that every program accepts, and the statement's words are in the first of them (`wired_steps`). So an accepted
proof is of such streams, but for the eleven cases of the coins that `Dsig.LastProof.accepted_wired` counts (`accepted_steps`).
-/

namespace PanZk.Zkvm.LastProofSteps

open PanZk.Zkvm.TransparentRun
open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.BinField Dsig.LastProof
open Dsig.Piop.CommRingOps (zero one mul)

set_option autoImplicit false

/-- The 64 bits of a word. -/
def bitsOf (w : Nat) : List Nat := (List.range 64).map fun u => (w.testBit u).toNat

/-- The public rows of a statement: `1`, `Z`, `Z^2`, then its words, three a row. -/
def pubOf (stmt : List Nat) : Nat → Limbs
  | 0 => ⟨[1], [], []⟩
  | 1 => ⟨[], [1], []⟩
  | 2 => ⟨[], [], [1]⟩
  | i + 3 => ⟨bitsOf (stmt.getD (3 * i) 0), bitsOf (stmt.getD (3 * i + 1) 0), bitsOf (stmt.getD (3 * i + 2) 0)⟩

theorem valueOf_pub_one (stmt : List Nat) : valueOf (pubOf stmt 0) = one := by
  show valueOf ⟨[1], [], []⟩ = _
  decide +kernel

theorem valueOf_pub_Z (stmt : List Nat) : valueOf (pubOf stmt 1) = K192.Z := by
  show valueOf ⟨[], [1], []⟩ = _
  decide +kernel

theorem valueOf_pub_Z2 (stmt : List Nat) : valueOf (pubOf stmt 2) = mul K192.Z K192.Z := by
  show valueOf ⟨[], [], [1]⟩ = _
  decide +kernel

/-- Word `e` of statement row `i` of a memory whose public row it is. -/
theorem stmt_word (W : Nat → GF2_64) (stmt : List Nat) (a i e : Nat) (he : e < 3)
    (h : memValue W a = valueOf (pubOf stmt (3 + i))) : W (a + e) = GF2_64.ofNat (stmt.getD (3 * i + e) 0) := by
  rw [Nat.add_comm 3 i] at h
  have h' : K192.mk3 (W a) (W (a + 1)) (W (a + 2)) = K192.mk3 (limbOf (bitsOf (stmt.getD (3 * i) 0)))
      (limbOf (bitsOf (stmt.getD (3 * i + 1) 0))) (limbOf (bitsOf (stmt.getD (3 * i + 2) 0))) := h
  unfold bitsOf at h'
  rw [limbOf_bits, limbOf_bits, limbOf_bits] at h'
  obtain ⟨h0, h1, h2⟩ := Circuit.mk3_inj h'
  match e, he with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

section Accepted

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- **A table whose rows hold runs the steps**: every program accepts the streams in the table's free blocks, the statement's words are in
the first stream where the circuit says, and the wiring run has the header's. -/
theorem wired_steps (progs : List (List (VOp bin192))) (C : Circuit) (hc : C.check progs = true) (stmt : List Nat)
    (T : Nat → E) (hw : Wired C.k C.gate (pubOf stmt) T) :
    (∀ prog, prog ∈ progs → accepts prog (C.streams (memWord T))) ∧
      (∀ j, j < C.stmt.length → C.streams (memWord T) 0 (C.stmt.getD j 0) = BitVec.ofNat 64 (stmt.getD j 0)) ∧
      ∀ i w, (i, w) ∈ C.wiring → C.streams (memWord T) 0 (C.header + i) = C.streams (memWord T) 0 w := by
  obtain ⟨hrows, hpub⟩ := hw
  have hsize := C.check_size progs hc
  obtain ⟨h1, h2, h3⟩ := Circuit.check_sound progs C hc (memWord T) (fun r hr => hrows r (Nat.lt_of_lt_of_le hr hsize))
    ((hpub 0 (by decide)).trans (valueOf_pub_one stmt)) ((hpub 1 (by decide)).trans (valueOf_pub_Z stmt))
    ((hpub 2 (by decide)).trans (valueOf_pub_Z2 stmt))
  refine ⟨h1, fun j hj => ?_, h3⟩
  have hl := C.check_stmt progs hc
  have h4 := stmt_word (memWord T) stmt _ (j / 3) (j % 3) (Nat.mod_lt _ (by decide)) (hpub (3 + j / 3) (by omega))
  rw [show 32 * (16 + (3 + j / 3)) = 32 * (19 + j / 3) by omega, Nat.div_add_mod] at h4
  rw [h2 j hj, h4]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; exact Nat.mod_mod _ _)

/-- **An accepted proof runs the steps**, or the coins fell in one of the eleven cases of `Dsig.LastProof.accepted_wired`, whose table names
the theorem that counts each. The counts that need a wiring that is `Gate.ok` have it from `Circuit.check_ok`. -/
theorem accepted_steps (progs : List (List (VOp bin192))) (C : Circuit) (hc : C.check progs = true) (stmt : List Nat)
    (T : Nat → E) (c : CoinsW E) (p : SentW E) (h : AcceptsW C.k C.nch (pubOf stmt) T c p) :
    ((∀ prog, prog ∈ progs → accepts prog (C.streams (memWord T))) ∧
      (∀ j, j < C.stmt.length → C.streams (memWord T) 0 (C.stmt.getD j 0) = BitVec.ofNat 64 (stmt.getD j 0)) ∧
      ∀ i w, (i, w) ∈ C.wiring → C.streams (memWord T) 0 (C.header + i) = C.streams (memWord T) 0 w) ∨
    (valuesW C.nch (pubOf stmt) c p ≠ truthsW C.nch T c ∧ combine c.gamma (valuesW C.nch (pubOf stmt) c p) = combine c.gamma (truthsW C.nch T c)) ∨
    (¬ Cells T (11 + C.k) ∧ mle (cellDefect T) c.tau = zero) ∨
    (mle (cellDefect T) c.tau ≠ zero ∧ scRun p.cells (fun _ => 6) [] zero c.z = some (evalMle (cellTerms T c.tau) c.z)) ∨
    ((List.range 4).map p.w ≠ wireTruths C.gate C.k c ∧ combine c.nu ((List.range 4).map p.w) = combine c.nu (wireTruths C.gate C.k c)) ∨
    (combine c.nu ((List.range 4).map p.w) ≠ combine c.nu (wireTruths C.gate C.k c) ∧
      scRun p.wires (fun _ => C.nch + 1) [] (combine c.nu ((List.range 4).map p.w)) c.r2 = some (evalMle (wireTerms C.nch T c) c.r2)) ∨
    ((List.range 12).map (fun j => p.rd (j / 3) (j % 3)) ≠ readTruths T C.gate c ∧
      combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3)) = combine c.mu (readTruths T C.gate c)) ∨
    (combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3)) ≠ combine c.mu (readTruths T C.gate c) ∧
      scRun p.reads (fun _ => 2) [] (combine c.mu ((List.range 12).map fun j => p.rd (j / 3) (j % 3))) c.s =
        some (evalMle (readTerms T C.gate C.k c) c.s)) ∨
    ((∃ r, r < 2 ^ C.k ∧ rowDefectW T C.gate c.beta r ≠ zero) ∧ mle (rowDefectW T C.gate c.beta) c.rho = zero) ∨
    (mle (rowDefectW T C.gate c.beta) c.rho ≠ zero ∧
      scRun p.rows (fun _ => 3) [] zero c.r = some (evalMle (rowTermsW T C.gate c.beta c.rho) c.r)) ∨
    ((∃ j, j < 16 ∧ pubDefect T c.beta (pubOf stmt) j ≠ zero) ∧ pubRowsE T c.beta c.xi = pubE c.beta c.xi (pubOf stmt)) ∨
    (¬ Wired C.k C.gate (pubOf stmt) T ∧ Cells T (11 + C.k) ∧ (∀ r, r < 2 ^ C.k → rowDefectW T C.gate c.beta r = zero) ∧
      ∀ j, j < 16 → pubDefect T c.beta (pubOf stmt) j = zero) :=
  (accepted_wired C.k C.nch C.gate (pubOf stmt) T c p h).imp_left (wired_steps progs C hc stmt T)

end Accepted

#assert_std_axioms wired_steps accepted_steps

end PanZk.Zkvm.LastProofSteps
