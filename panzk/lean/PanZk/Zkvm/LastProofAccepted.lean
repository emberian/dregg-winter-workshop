-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.LastProof.Hashed
import PanZk.Zkvm.LastProofHashing
import PanZk.Zkvm.TransparentOpeningClaim

/-!
# An accepted last proof is of a binary proof that its verifier accepts

The table of the last proof has a row for each gate of a circuit and, after them, the rows of every call a binary proof's transcript and
trees make (`Dsig.LastProof.Hashed`). A circuit that passes `Circuit.check` is of a list of straight-line programs, the binary verifier's
(`PanZk.Zkvm.LastProofSteps`), and a hashing that passes `Hashing.ok` and `Hashing.placed` has the calls where the streams' words are
(`PanZk.Zkvm.LastProofHashing`). Together (`whole_of_table`): a table of digits whose fixed cells are the circuit's (`Fixed`), whose rows
that are on hold, whose cells satisfy the hashing's equations and whose columns are its lanes exchanged, holds streams that are a binary
proof's (`Whole`):

* every program accepts them, the statement's words in the header are the public ones, and the wiring run's copies are the header's;
* stream 1 is what the word duplex draws, from the zero state, on the blocks of stream 0 (`Transcript`);
* every sponge's 17 words in stream 3 are `TurboSHAKE256` of its message (`Trees`);
* where the opening has lanes, stream 4 is their bits by columns, each word alone in a value (`Transposed`, `Pads`), which is what
  `TransparentOpeningClaim.start_accepts_ringClaim` asks of the words its program is given.
* a word of stream 5 is the word of stream 3 it is named for, or zero.

`accepted_whole`: an accepted proof (`Dsig.LastProof.AcceptsH`, its opening taken as true of a table) is of such streams, but for the
fifteen cases of the coins that `Dsig.LastProof.accepted_hashed` counts (`Counted`).
-/

namespace PanZk.Zkvm.LastProofSteps

open PanZk.Zkvm.TransparentRun
open Dsig.Piop Dsig.Piop.Twist Dsig.Piop.Twist.Shared Dsig.BinField Dsig.LastProof
open Dsig.Piop.CommRingOps (zero one mul)
open PanZk.Zkvm.TransparentOpeningClaim (Transposed Pads)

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

/-! ## The whole table's wiring -/

/-- The gate of every row of the table: a program's row has its gate; a row after them has no equation of its own and only its constant
word, which the hashing reads (a round's constant, a call's domain byte). -/
def gateAt (C : Circuit) (H : Hashing) (r : Nat) : Gate :=
  if r < C.rows.size then C.gate r else { (default : Gate) with kappa := (H.Q C.base r).kappa }

/-- Every row's gate fits the table, which the counts of `Dsig.LastProof.accepted_hashed` that are of a wiring ask. -/
theorem gateAt_ok (progs : List (List (VOp bin192))) (C : Circuit) (H : Hashing) (hc : C.check progs = true)
    (hok : H.ok C.base C.k = true) : ∀ r, r < 2 ^ C.k → (gateAt C H r).ok C.k C.nch = true := by
  intro r hr
  unfold gateAt
  split
  · exact C.check_ok progs hc r hr
  · have hκ := (H.rows_ok C.base hok r).2
    have h1 : 0 < 32 * 2 ^ C.k := Nat.mul_pos (by decide) (Nat.two_pow_pos C.k)
    have h2 : 0 < 4 ^ C.nch := Nat.pow_pos (by decide)
    simp only [Gate.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨hκ, fun t _ => ?_⟩, rfl⟩
    have : ({ (default : Gate) with kappa := (H.Q C.base r).kappa } : Gate).addr t = 0 := by unfold Gate.addr; split <;> rfl
    rw [this]
    exact ⟨⟨h1, by decide⟩, h2⟩

/-- The columns the table's check is of: the 64 rows from `base` on against the lanes' rows. -/
def colsOf (C : Circuit) : Option (Nat × Nat) := C.lanes.map fun l => (C.base, l.2)

section Accepted

variable {E : Type} [LawfulIntegralDomain E] [DecidableEq E]

/-- **The fixed cells of a table are a circuit's and its hashing's**: the wiring of every row, the kind of every row, and which rows are
off: those from `base` on. -/
structure Fixed (C : Circuit) (H : Hashing) (T : Nat → E) : Prop where
  wiring : FixedIs T (gateAt C H) C.k C.nch
  kinds : FixedHash T (H.Q C.base) C.k
  raw : ∀ r, r < 2 ^ C.k → T (cellAt r 31 7) = bitE (decide (C.base ≤ r))

/-- **What the streams of an accepted last proof are**: a binary proof's, which its verifier accepts. -/
structure Whole (progs : List (List (VOp bin192))) (C : Circuit) (H : Hashing) (stmt : List Nat) (S : Streams) : Prop where
  /-- Every program of the verifier accepts. -/
  accepts : ∀ prog, prog ∈ progs → accepts prog S
  /-- The statement's words in the header are the public ones. -/
  statement : ∀ j, j < C.stmt.length → S 0 (C.stmt.getD j 0) = BitVec.ofNat 64 (stmt.getD j 0)
  /-- The wiring run's copies of the statement's words are the header's. -/
  wiring : ∀ i w, (i, w) ∈ C.wiring → S 0 (C.header + i) = S 0 w
  /-- What is drawn is the word duplex's, from the zero state, on what is absorbed. -/
  transcript : Transcript S H.calls
  /-- Every tree digest is the sponge's of its message. -/
  trees : Trees S H.sponges
  /-- The words the opening's first claim is given are the lanes' bits by columns, each alone in a value. -/
  columns : ∀ off R, C.lanes = some (off, R) → Transposed bin192 S off 4 0 ∧ ∀ j, j < 192 → Pads bin192 S 4 (3 * j)
  /-- A word of stream 5 is the word of stream 3 it is named for, or zero. -/
  alone : ∀ i, i < H.aliases.length → S 5 i = match H.aliases.getD i none with
    | some a => S 3 a
    | none => 0#64

/-- A program of constants accepts a stream that has them. -/
theorem word_accepts (S : Streams) (header : Nat) (l : List (Nat × Nat)) (b : VSt bin192)
    (h : ((l.map fun p => (.word 0 (header + p.1) (BitVec.ofNat 64 p.2) : VOp bin192)).foldl (vstep S) b).ok = true) :
    b.ok = true ∧ ∀ p ∈ l, S 0 (header + p.1) = BitVec.ofNat 64 p.2 := by
  induction l generalizing b with
  | nil => exact ⟨h, fun p hp => by cases hp⟩
  | cons q l ih =>
    obtain ⟨h1, h2⟩ := ih _ h
    have h3 : b.ok = true ∧ S 0 (header + q.1) = BitVec.ofNat 64 q.2 := by simpa [vstep] using h1
    exact ⟨h3.1, fun p hp => by
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h3.2
      · exact h2 p hp⟩

/-- **What a last proof of chosen public words says of the binary proof's statement**: the words that are shown are the public ones, each at its
place, and those that are held are their constants. -/
theorem Whole.shown {progs : List (List (VOp bin192))} {C : Circuit} {H : Hashing} {stmt : List Nat} {S : Streams} (sh : Shown)
    (h : Whole progs C H stmt S) (hp : sh.prog C.header ∈ progs) (hC : C.stmt = sh.order.map (C.header + ·)) :
    (∀ j, j < sh.order.length → S 0 (C.header + sh.order.getD j 0) = BitVec.ofNat 64 (stmt.getD j 0)) ∧
      ∀ p ∈ sh.fixed, S 0 (C.header + p.1) = BitVec.ofNat 64 p.2 := by
  refine ⟨fun j hj => ?_, (word_accepts S C.header sh.fixed _ (h.accepts _ hp)).2⟩
  have h1 := h.statement j (by rw [hC, List.length_map]; exact hj)
  rw [hC] at h1
  simpa [List.getD_eq_getElem?_getD, hj] using h1

/-- **What the receipt of a custody vault's circuit says**: of the statement of a batch of the custody book, words 0 to 3 of the receipt are the run's argument,
4 to 7 the root before, 8 to 11 the root after and 12 to 31 the twenty outputs in their order, of a run from the book's entry that ended well. -/
theorem Whole.custody {progs : List (List (VOp bin192))} {C : Circuit} {H : Hashing} {stmt : List Nat} {S : Streams}
    (h : Whole progs C H stmt S) (hp : Shown.custody.prog C.header ∈ progs) (hC : C.stmt = Shown.custody.order.map (C.header + ·)) :
    (∀ i, i < 4 → S 0 (C.header + (15 + i)) = BitVec.ofNat 64 (stmt.getD i 0)) ∧
    (∀ i, i < 4 → S 0 (C.header + (4 + i)) = BitVec.ofNat 64 (stmt.getD (4 + i) 0)) ∧
    (∀ i, i < 4 → S 0 (C.header + (11 + i)) = BitVec.ofNat 64 (stmt.getD (8 + i) 0)) ∧
    (∀ i, i < 20 → S 0 (C.header + (19 + i)) = BitVec.ofNat 64 (stmt.getD (12 + i) 0)) ∧
    S 0 C.header = 0#64 ∧ S 0 (C.header + 1) = 0#64 ∧ S 0 (C.header + 2) = 0#64 ∧ S 0 (C.header + 3) = 4294967296#64 ∧
    S 0 (C.header + 10) = 0#64 := by
  obtain ⟨a, b⟩ := h.shown _ hp hC
  have w : ∀ j i, j < 32 → Shown.custody.order.getD j 0 = i → S 0 (C.header + i) = BitVec.ofNat 64 (stmt.getD j 0) := fun j i hj e => by
    rw [← e]; exact a j hj
  refine ⟨fun i hi => w i _ (by omega) ?_, fun i hi => w (4 + i) _ (by omega) ?_, fun i hi => w (8 + i) _ (by omega) ?_,
    fun i hi => w (12 + i) _ (by omega) ?_, b (0, 0) (by decide), b (1, 0) (by decide), b (2, 0) (by decide), b (3, 2 ^ 32) (by decide),
    b (10, 0) (by decide)⟩
  · exact (by decide : ∀ i, i < 4 → Shown.custody.order.getD i 0 = 15 + i) i hi
  · exact (by decide : ∀ i, i < 4 → Shown.custody.order.getD (4 + i) 0 = 4 + i) i hi
  · exact (by decide : ∀ i, i < 4 → Shown.custody.order.getD (8 + i) 0 = 11 + i) i hi
  · exact (by decide : ∀ i, i < 20 → Shown.custody.order.getD (12 + i) 0 = 19 + i) i hi

/-- **What the receipt of a `custodySpanBook` circuit says**: identical 32-word `SettleStatementV3` layout
to `Whole.custody`, with entry region `9` (`rSpanSettle`). -/
theorem Whole.custodySpan {progs : List (List (VOp bin192))} {C : Circuit} {H : Hashing} {stmt : List Nat} {S : Streams}
    (h : Whole progs C H stmt S) (hp : Shown.custodySpan.prog C.header ∈ progs) (hC : C.stmt = Shown.custodySpan.order.map (C.header + ·)) :
    (∀ i, i < 4 → S 0 (C.header + (15 + i)) = BitVec.ofNat 64 (stmt.getD i 0)) ∧
    (∀ i, i < 4 → S 0 (C.header + (4 + i)) = BitVec.ofNat 64 (stmt.getD (4 + i) 0)) ∧
    (∀ i, i < 4 → S 0 (C.header + (11 + i)) = BitVec.ofNat 64 (stmt.getD (8 + i) 0)) ∧
    (∀ i, i < 20 → S 0 (C.header + (19 + i)) = BitVec.ofNat 64 (stmt.getD (12 + i) 0)) ∧
    S 0 C.header = 9#64 ∧ S 0 (C.header + 1) = 0#64 ∧ S 0 (C.header + 2) = 0#64 ∧ S 0 (C.header + 3) = 4294967296#64 ∧
    S 0 (C.header + 10) = 0#64 := by
  obtain ⟨a, b⟩ := h.shown _ hp hC
  have w : ∀ j i, j < 32 → Shown.custodySpan.order.getD j 0 = i → S 0 (C.header + i) = BitVec.ofNat 64 (stmt.getD j 0) := fun j i hj e => by
    rw [← e]; exact a j hj
  refine ⟨fun i hi => w i _ (by omega) ?_, fun i hi => w (4 + i) _ (by omega) ?_, fun i hi => w (8 + i) _ (by omega) ?_,
    fun i hi => w (12 + i) _ (by omega) ?_, b (0, 9) (by decide), b (1, 0) (by decide), b (2, 0) (by decide), b (3, 2 ^ 32) (by decide),
    b (10, 0) (by decide)⟩
  · exact (by decide : ∀ i, i < 4 → Shown.custodySpan.order.getD i 0 = 15 + i) i hi
  · exact (by decide : ∀ i, i < 4 → Shown.custodySpan.order.getD (4 + i) 0 = 4 + i) i hi
  · exact (by decide : ∀ i, i < 4 → Shown.custodySpan.order.getD (8 + i) 0 = 11 + i) i hi
  · exact (by decide : ∀ i, i < 20 → Shown.custodySpan.order.getD (12 + i) 0 = 19 + i) i hi

/-- **A table whose rows hold and whose cells are hashed holds a binary proof that its verifier accepts.** `p` is any number above 81
below which the numbers are distinct in the field. -/
theorem whole_of_table (progs : List (List (VOp bin192))) (C : Circuit) (H : Hashing) (hc : C.check progs = true)
    (hok : H.ok C.base C.k = true) (hpl : H.placed C = true) (stmt : List Nat) (T : Nat → E)
    (p : Nat) (hp : 81 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (hfix : Fixed C H T) (hT : Cells T (11 + C.k)) (hw : WiredOn C.k (gateAt C H) (pubOf stmt) T)
    (hh : ∀ x, x < 2 ^ (11 + C.k) → hashDefect T x = zero ∧ hashBit T x = zero)
    (hcol : ∀ D R, colsOf C = some (D, R) → Cols D R T) :
    Whole progs C H stmt (C.streams (memWord T)) := by
  have hsize := C.check_size progs hc
  have hbase := H.placed_base C hpl
  have hrows : ∀ r, r < C.rows.size → RowHolds (memWord T) (C.rows.getD r default) r := fun r hr => by
    have h1 := hw.1 r (Nat.lt_of_lt_of_le hr hsize) (by
      rw [hfix.raw r (Nat.lt_of_lt_of_le hr hsize), show decide (C.base ≤ r) = false from decide_eq_false (by omega)]
      rfl)
    unfold gateAt at h1
    rwa [ite_eq_left hr] at h1
  have hpub := hw.2
  have h1 := (hpub 0 (by decide)).trans (valueOf_pub_one stmt)
  obtain ⟨hacc, hst, hwir⟩ := Circuit.check_sound progs C hc (memWord T) hrows h1
    ((hpub 1 (by decide)).trans (valueOf_pub_Z stmt)) ((hpub 2 (by decide)).trans (valueOf_pub_Z2 stmt))
  have hH : Hashed C.k (H.Q C.base) T := hashed_of_accepted p hp hinj hfix.kinds (fun r _ => (H.rows_ok C.base hok r).1) hT hh
  refine ⟨hacc, fun j hj => ?_, hwir, transcript_of_hashed H C hH hok hpl, trees_of_hashed H C hH hok hpl, fun off R hl => ?_,
    fun i hi => ?_⟩
  · have hl := C.check_stmt progs hc
    have h4 := stmt_word (memWord T) stmt _ (j / 3) (j % 3) (Nat.mod_lt _ (by decide)) (hpub (3 + j / 3) (by omega))
    rw [show 32 * (16 + (3 + j / 3)) = 32 * (19 + j / 3) by omega, Nat.div_add_mod] at h4
    rw [hst j hj, h4]
    exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; exact Nat.mod_mod _ _)
  · obtain ⟨_, _, hlane, hgiven⟩ := Circuit.check_lanes progs C hc (memWord T) hrows h1 off R hl
    have hcols : Cols C.base R T := hcol C.base R (by unfold colsOf; rw [hl]; rfl)
    have word : ∀ s o, (C.streams (memWord T) s o).toNat = (memWord T (C.wordAddr s o)).val := fun s o => by
      show (BitVec.ofNat 64 (memWord T (C.wordAddr s o)).val).toNat = _
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (memWord T _).isLt
    have given : ∀ j, j < 192 → memWord T (C.wordAddr 4 (3 * j)) = memWord T (32 * (C.base + j % 64) + j / 64) ∧
        memWord T (C.wordAddr 4 (3 * j + 1)) = zero ∧ memWord T (C.wordAddr 4 (3 * j + 2)) = zero := fun j hj => by
      have h2 := hgiven j hj
      rw [Circuit.extAt_streams] at h2
      exact Circuit.mk3_inj h2
    have lane : ∀ u e, u < 64 → e < 3 → memWord T (32 * (R + u) + e) = memWord T (C.wordAddr 0 (off + 3 * u + e)) := fun u e hu he => by
      have h2 := hlane u hu
      rw [Circuit.extAt_streams] at h2
      obtain ⟨h0, h1', h2'⟩ := Circuit.mk3_inj
        (show K192.mk3 (memWord T (32 * (R + u))) (memWord T (32 * (R + u) + 1)) (memWord T (32 * (R + u) + 2)) = _ from h2)
      match e, he with
      | 0, _ => exact h0
      | 1, _ => exact h1'
      | 2, _ => exact h2'
    refine ⟨fun k hk u hu => ?_, fun j hj l hl => ?_⟩
    · have hk' : k < 192 := hk
      show (C.streams (memWord T) 4 (0 + 3 * k)).toNat.testBit u = (C.streams (memWord T) 0 (off + 3 * u + k / 64)).toNat.testBit (k % 64)
      rw [Nat.zero_add, word, word, (given k hk').1, ← lane u (k / 64) hu (by omega)]
      exact cols_words hcols (k % 64) u (k / 64) (Nat.mod_lt _ (by decide)) hu (by omega)
    · have hl' : l < 2 := hl
      have hz : ∀ o, memWord T (C.wordAddr 4 o) = zero → C.streams (memWord T) 4 o = 0#64 := fun o ho => by
        show BitVec.ofNat 64 (memWord T (C.wordAddr 4 o)).val = 0#64
        rw [ho]
        rfl
      match l, hl' with
      | 0, _ => exact hz _ (given j hj).2.1
      | 1, _ => exact hz _ (given j hj).2.2
  · have e := H.placed_alone C hpl i hi
    have h0 := Circuit.check_zero progs C hc (memWord T) hrows h1
    show BitVec.ofNat 64 (memWord T (C.wordAddr 5 i)).val = _
    rw [e]
    cases H.aliases.getD i none with
    | some a => rfl
    | none => show BitVec.ofNat 64 (memWord T 0).val = 0#64; rw [h0]; rfl

/-- **The fifteen cases of the coins** that `Dsig.LastProof.accepted_hashed` counts, for the table of a circuit and its hashing: a combination
by a coin that hides a difference, or a sum-check that passes on a claim that is not true. The table of `Dsig.LastProof.Hashed` names the
theorem that counts each. -/
def Counted (C : Circuit) (H : Hashing) (stmt : List Nat) (T : Nat → E) (c : CoinsH E) (pr : SentH E) : Prop :=
  (valuesH C.nch (pubOf stmt) (colsOf C) c pr ≠ truthsH C.k C.nch T (colsOf C) c ∧
    combine c.gamma (valuesH C.nch (pubOf stmt) (colsOf C) c pr) = combine c.gamma (truthsH C.k C.nch T (colsOf C) c)) ∨
  (¬ Cells T (11 + C.k) ∧ mle (cellDefect T) c.tau = zero) ∨
  (mle (cellDefect T) c.tau ≠ zero ∧ scRun pr.cells (fun _ => 6) [] zero c.z = some (evalMle (cellTerms T c.tau) c.z)) ∨
  ((List.range 4).map pr.w ≠ wireTruths (gateAt C H) C.k c.toCoinsW ∧
    combine c.nu ((List.range 4).map pr.w) = combine c.nu (wireTruths (gateAt C H) C.k c.toCoinsW)) ∨
  (combine c.nu ((List.range 4).map pr.w) ≠ combine c.nu (wireTruths (gateAt C H) C.k c.toCoinsW) ∧
    scRun pr.wires (fun _ => C.nch + 1) [] (combine c.nu ((List.range 4).map pr.w)) c.r2 =
      some (evalMle (wireTerms C.nch T c.toCoinsW) c.r2)) ∨
  ((List.range 12).map (fun j => pr.rd (j / 3) (j % 3)) ≠ readTruths T (gateAt C H) c.toCoinsW ∧
    combine c.mu ((List.range 12).map fun j => pr.rd (j / 3) (j % 3)) = combine c.mu (readTruths T (gateAt C H) c.toCoinsW)) ∨
  (combine c.mu ((List.range 12).map fun j => pr.rd (j / 3) (j % 3)) ≠ combine c.mu (readTruths T (gateAt C H) c.toCoinsW) ∧
    scRun pr.reads (fun _ => 2) [] (combine c.mu ((List.range 12).map fun j => pr.rd (j / 3) (j % 3))) c.s =
      some (evalMle (readTerms T (gateAt C H) C.k c.toCoinsW) c.s)) ∨
  ((∃ r, r < 2 ^ C.k ∧ rowDefectR T (gateAt C H) c.beta r ≠ zero) ∧ mle (rowDefectR T (gateAt C H) c.beta) c.rho = zero) ∨
  (mle (rowDefectR T (gateAt C H) c.beta) c.rho ≠ zero ∧
    scRun pr.rows (fun _ => 4) [] zero c.r = some (evalMle (rowTermsR T (gateAt C H) c.beta c.rho) c.r)) ∨
  ((∃ j, j < 16 ∧ pubDefect T c.beta (pubOf stmt) j ≠ zero) ∧ pubRowsE T c.beta c.xi = pubE c.beta c.xi (pubOf stmt)) ∨
  (¬ WiredOn C.k (gateAt C H) (pubOf stmt) T ∧ Cells T (11 + C.k) ∧ (∀ r, r < 2 ^ C.k → rowDefectR T (gateAt C H) c.beta r = zero) ∧
    ∀ j, j < 16 → pubDefect T c.beta (pubOf stmt) j = zero) ∨
  ((∃ x, x < 2 ^ (11 + C.k) ∧ hashDefectL T c.lambda x ≠ zero) ∧
    mle (fun y => hashDefectL T c.lambda (hCell C.k y)) c.tauh = zero) ∨
  (mle (fun y => hashDefectL T c.lambda (hCell C.k y)) c.tauh ≠ zero ∧
    scRun pr.hash (hashDeg C.k) [] zero c.zh = some (evalMle (hashTerms C.k T c.tauh c.lambda) c.zh)) ∨
  ((∃ x, x < 2 ^ (11 + C.k) ∧ (hashDefect T x ≠ zero ∨ hashBit T x ≠ zero)) ∧
    ∀ x, x < 2 ^ (11 + C.k) → hashDefectL T c.lambda x = zero) ∨
  (∃ D R, (colsOf C) = some (D, R) ∧ ¬ Cols D R T ∧ mle (colsDefect D R T) c.kappa = zero)

/-- **An accepted last proof is of a binary proof that its verifier accepts**, or the coins fell in one of the fifteen cases `Counted`. The
checks are those of a table of `2^k` rows whose wiring is `gateAt` and whose columns are `colsOf`; the opening is taken as true of `T`. -/
theorem accepted_whole (progs : List (List (VOp bin192))) (C : Circuit) (H : Hashing) (hc : C.check progs = true)
    (hok : H.ok C.base C.k = true) (hpl : H.placed C = true) (stmt : List Nat) (T : Nat → E)
    (p : Nat) (hp : 81 < p) (hinj : ∀ a b : Nat, a < p → b < p → (natToRing a : E) = natToRing b → a = b)
    (hfix : Fixed C H T) (c : CoinsH E) (pr : SentH E) (h : AcceptsH C.k C.nch (pubOf stmt) (colsOf C) T c pr) :
    Whole progs C H stmt (C.streams (memWord T)) ∨ Counted C H stmt T c pr :=
  (accepted_hashed C.k C.nch (gateAt C H) (pubOf stmt) (colsOf C) T c pr h).imp_left fun ⟨hT, hw, hh, hcol⟩ =>
    whole_of_table progs C H hc hok hpl stmt T p hp hinj hfix hT hw hh hcol

end Accepted

#assert_std_axioms gateAt_ok Whole.shown Whole.custody Whole.custodySpan whole_of_table accepted_whole

end PanZk.Zkvm.LastProofSteps
