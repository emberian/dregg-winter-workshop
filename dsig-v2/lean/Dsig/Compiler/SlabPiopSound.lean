import Dsig.Compiler.SlabCircuit
import Dsig.Compiler.SlabGadgets
import Dsig.Spine.Batch
import Dsig.Spine.Wiring
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Compiler.SlabPiopSound` — the coprocessor obligations of a lowered `SlabCircuit` imply `Sat`

`dsig_slab::slab_circuit` lowers a `SlabCircuit` onto four kinds of coprocessor over one committed
bit table: `WordAndZkCo` (the AND rows and one defining row per projection word), `IntMulZkCo`
(one `130 × 130 → 260`-bit product per `mulRows` entry), one `SelfShoutZkCo` per (table,
component) column, and `WiringZk` (the copy and constant constraints that tie the other three
to the words and to the public statement).

This file states what each coprocessor establishes about the bit table (`WordAndHolds`,
`IntMulHolds`, `ShoutHolds`, `WiringHolds`) and proves that the four together give
`SlabCircuit.Sat` of the word trace read off the table
(`slabClaimsHold_implies_slabCircuitSat`).

What is proved and what is assumed:

* The lowering is modelled, not extracted. `SlabPlan` and `SlabPlan.Lowers` describe the output of
  `LoadedSlabCircuit::from_slbc_bytes`, and `planWiring` lists the constraints
  `LoadedSlabCircuit::plan` pushes into its `Wiring`. Both were written by reading the Rust; no
  theorem relates them to the Rust code.
* The four `*Holds` predicates are the *relations* of the coprocessors. In `slabSpine_sound` and
  `slab_unsat_opening_bound` a coprocessor's soundness is the deterministic hypothesis `contract`,
  of the same shape as in `Dsig.Spine.spine_sound`. Their soundness over their own coins, through
  the claim batch and the `BinPcs` opening, is `Dsig.Compiler.DeployedSlabSound.deployed_slab_binPcs_sound`.
* The obligations are stated over `allAndRows` and `allShoutReads`. The Rust loader expands the
  `blocks` of an `SLBC` v2 circuit into their instances' rows and reads in the order of those two
  lists (every block's instances, then the flat rows) before lowering, so one model covers v1
  (`blocks = []`) and v2. That the loader's expansion equals Lean's `allAndRows` /
  `allShoutReads` is, like the rest of the model, by inspection.
* Positions are abstract functions (`wordPos`, `mulPos`, ...). The Rust writes a run as
  `p + i`; every `bit_position` it calls is `offset + index` with the bit index in the low
  bits, so `position(x, 0) + i = position(x, i)` on every run it emits.
-/

namespace Dsig.Compiler.SlabPiopSound

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.BinField Dsig.Spine Dsig.Spine.Wiring Dsig.Piop Dsig.Category CommRingOps

set_option autoImplicit false

/-! ## Bits of a natural number -/

/-- `Σ_{i < n} f i · 2^i`. -/
def natOfBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => natOfBits n f + (if f n then 2 ^ n else 0)

theorem natOfBits_lt : ∀ (n : Nat) (f : Nat → Bool), natOfBits n f < 2 ^ n
  | 0, _ => by simp [natOfBits]
  | n + 1, f => by
    have ih := natOfBits_lt n f
    simp only [natOfBits, Nat.pow_succ]
    generalize 2 ^ n = p at ih ⊢
    split <;> omega

theorem natOfBits_congr {f g : Nat → Bool} :
    ∀ (n : Nat), (∀ i, i < n → f i = g i) → natOfBits n f = natOfBits n g
  | 0, _ => rfl
  | n + 1, h => by
    simp only [natOfBits]
    rw [natOfBits_congr n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem natOfBits_zero {f : Nat → Bool} :
    ∀ (n : Nat), (∀ i, i < n → f i = false) → natOfBits n f = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [natOfBits]
    rw [natOfBits_zero n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    rfl

theorem natOfBits_add (f : Nat → Bool) (n : Nat) :
    ∀ m, natOfBits (n + m) f = natOfBits n f + 2 ^ n * natOfBits m (fun i => f (n + i))
  | 0 => by simp [natOfBits]
  | m + 1 => by
    show natOfBits (n + m + 1) f = _
    simp only [natOfBits]
    rw [natOfBits_add f n m, Nat.pow_add]
    by_cases hfm : f (n + m) = true <;> simp [hfm, Nat.mul_add, Nat.add_assoc]

/-- Bits `n ..< n + m` all zero: the number is its low `n` bits. -/
theorem natOfBits_low (f : Nat → Bool) (n m : Nat) (hz : ∀ b, b < m → f (n + b) = false) :
    natOfBits (n + m) f = natOfBits n f := by
  rw [natOfBits_add, natOfBits_zero m hz, Nat.mul_zero, Nat.add_zero]

theorem natOfBits_testBit (x : Nat) : ∀ n, natOfBits n (fun i => x.testBit i) = x % 2 ^ n
  | 0 => by simp [natOfBits, Nat.mod_one]
  | n + 1 => by
    simp only [natOfBits]
    rw [natOfBits_testBit x n, Nat.mod_pow_succ]
    have ht : x.testBit n = decide (x / 2 ^ n % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    have h2 : x / 2 ^ n % 2 = 0 ∨ x / 2 ^ n % 2 = 1 := by omega
    rcases h2 with h | h <;> simp [ht, h]

/-- A 64-bit word is determined by its bits. -/
theorem ofNat_natOfBits (f : Nat → Bool) (v : BitVec 64)
    (h : ∀ b, b < 64 → f b = v.getLsbD b) : BitVec.ofNat 64 (natOfBits 64 f) = v := by
  have h1 : natOfBits 64 f = natOfBits 64 (fun i => v.toNat.testBit i) := natOfBits_congr 64 h
  rw [h1, natOfBits_testBit]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]

/-! ## Bit table access -/

/-- Bit `p` of the committed table: bit `p % 64` of packed word `p / 64`. -/
def tableBit (wTable : Nat → GF2_64) (p : Nat) : Bool := (wTable (p / 64)).val.testBit (p % 64)

/-- The claim "position `p` of an `n`-variable table holds `v`". -/
def bitClaim (n p : Nat) (v : Bool) : Claim BinExt320 := ((lsbBits n p).map bit, bit v)

theorem bit_inj {a b : Bool} (h : (bit a : BinExt320) = bit b) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd h LawfulIntegralDomain.zero_ne_one
  · exact absurd h.symm LawfulIntegralDomain.zero_ne_one
  · rfl

theorem lsbBits_add : ∀ (a b p : Nat), lsbBits (a + b) p = lsbBits a p ++ lsbBits b (p / 2 ^ a)
  | 0, b, p => by simp [lsbBits]
  | a + 1, b, p => by
    rw [Nat.add_right_comm]
    simp only [lsbBits, List.cons_append]
    rw [lsbBits_add a b (p / 2), Nat.div_div_eq_div_mul, ← Nat.pow_succ']

theorem bitsNat_lsbBits_mod : ∀ (n y : Nat), bitsNat (lsbBits n y) = y % 2 ^ n
  | 0, y => by simp [lsbBits, bitsNat, Nat.mod_one]
  | n + 1, y => by
    simp only [lsbBits, bitsNat, bitsNat_lsbBits_mod n (y / 2)]
    rw [Nat.pow_succ', Nat.mod_mul]
    by_cases h : y % 2 = 1
    · simp [h]
    · have h0 : y % 2 = 0 := by omega
      simp [h0]

/-- A point claim on the committed table is a statement about one table bit. -/
theorem bitClaim_holds_iff (wTable : Nat → GF2_64) (n p : Nat) (v : Bool) (hn : 6 ≤ n)
    (hp : p < 2 ^ n) :
    (bitClaim n p v).Holds (committedBitTable wTable) ↔ tableBit wTable p = v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 6 + m := ⟨n - 6, by omega⟩
  have hsplit : lsbBits (6 + m) p = lsbBits 6 p ++ lsbBits m (p / 64) := lsbBits_add 6 m p
  have htake : (lsbBits (6 + m) p).take 6 = lsbBits 6 p := by
    rw [hsplit, List.take_left' (lsbBits_length 6 p)]
  have hdrop : (lsbBits (6 + m) p).drop 6 = lsbBits m (p / 64) := by
    rw [hsplit, List.drop_left' (lsbBits_length 6 p)]
  have hlo : bitsNat (lsbBits 6 p) = p % 64 := bitsNat_lsbBits_mod 6 p
  have hhi : bitsNat (lsbBits m (p / 64)) = p / 64 :=
    bitsNat_lsbBits m _ (Nat.div_lt_of_lt_mul (by rw [Nat.pow_add] at hp; exact hp))
  show mle ((lsbBits (6 + m) p).map bit) (committedBitTable wTable) = bit v ↔ _
  rw [mle_bits]
  unfold committedBitTable tableBit
  rw [htake, hdrop, hlo, hhi]
  exact ⟨fun h => bit_inj h, fun h => by rw [h]⟩

/-! ## The plan -/

/-- The lowering of a circuit, as `LoadedSlabCircuit::from_slbc_bytes` and
`LoadedSlabCircuit::plan` compute it.

* `wordPos idx bit`: `word_co.bit_position(&layout, idx, bit)`, the table position of bit `bit`
  of word `idx` of the extended word system (`plan`, closure `word`).
* `projections`: `LoadedSlabCircuit::projections`. Extended word `numWords + k` holds
  `projections[k]`, an operand that is not a bare witness word (`LoadedSlabCircuit::slot`).
* `mulSlots`: `LoadedSlabCircuit::mul_slots`, the `[lhs, rhs, lo, hi]` extended word indices of
  each `mulRows` entry (`from_slbc_bytes`).
* `mulPos k field bit`: `mul.bit_position(&layout, k, MUL_OFF[field], bit)`, field `0` is `a`,
  `1` is `b`, `2` is `c` (`plan`, closure `at`).
* `reads`: `LoadedSlabCircuit::reads`, the address word and the value words of each read
  (`ShoutRead::addr`, `ShoutRead::vals`).
* `columns`: `LoadedSlabCircuit::columns`, one `ShoutColumn` `(table, comp, reads)` per
  `SelfShoutZkCo`.
* `arenaPos col k bit`, `addrPos col i bit`, `valPos col i bit`: `arena_bit_position`,
  `addr_bit_position` and `val_bit_position` of the coprocessor of column `col` (`plan`). -/
structure SlabPlan where
  wordPos : Nat → Nat → Nat
  projections : List SlabLin
  mulSlots : List (Nat × Nat × Nat × Nat)
  mulPos : Nat → Nat → Nat → Nat
  reads : List (Nat × List Nat)
  columns : List (Nat × Nat × List Nat)
  arenaPos : Nat → Nat → Nat → Nat
  addrPos : Nat → Nat → Nat → Nat
  valPos : Nat → Nat → Nat → Nat

/-- Extended word `s` holds the operand `lin` (`LoadedSlabCircuit::slot`): `lin` is the bare
word `s`, or `s` is the projection word allocated for `lin`. -/
def SlotOf (c : SlabCircuit) (P : SlabPlan) (lin : SlabLin) (s : Nat) : Prop :=
  lin = SlabLin.word s ∨ ∃ k, s = c.numWords + k ∧ P.projections[k]? = some lin

/-- `P` is a lowering of `c`: what `from_slbc_bytes` guarantees about its output when it
succeeds.

* `mul_len`, `mul_slot`: the `mulRows` loop, each operand passed through `slot`.
* `reads_len`, `read_slot`: the reads loop, address and values passed through `slot`.
* `read_table`: the check `"read of unknown table or wrong arity"`.
* `read_column`: the column loop `for comp in 0..n_vals`, which appends read `i` to the column
  `(table, comp)`.
* `table_bits`: the check `"table address bits outside 1..=32"`.
* `column_table`: a column is only created for a table that passed `read_table`. -/
structure SlabPlan.Lowers (P : SlabPlan) (c : SlabCircuit) : Prop where
  mul_len : P.mulSlots.length = c.mulRows.length
  mul_slot : ∀ (i : Nat) (r : SlabMul64Row) (s : Nat × Nat × Nat × Nat),
    c.mulRows[i]? = some r → P.mulSlots[i]? = some s →
    SlotOf c P r.lhs s.1 ∧ SlotOf c P r.rhs s.2.1 ∧ SlotOf c P r.lo s.2.2.1 ∧
      SlotOf c P r.hi s.2.2.2
  reads_len : P.reads.length = c.allShoutReads.length
  read_slot : ∀ (i : Nat) (rd : ShoutReadRow) (s : Nat × List Nat),
    c.allShoutReads[i]? = some rd → P.reads[i]? = some s →
    SlotOf c P rd.addr s.1 ∧ s.2.length = rd.vals.length ∧
      ∀ (j : Nat) (lin : SlabLin) (v : Nat), rd.vals[j]? = some lin → s.2[j]? = some v →
        SlotOf c P lin v
  read_table : ∀ rd ∈ c.allShoutReads, ∃ decl, c.shoutTables[rd.tableId]? = some decl ∧
    rd.vals.length = decl.tupleWords
  read_column : ∀ (i : Nat) (rd : ShoutReadRow), c.allShoutReads[i]? = some rd →
    ∀ j, j < rd.vals.length →
      ∃ (col q : Nat) (rs : List Nat), P.columns[col]? = some (rd.tableId, j, rs) ∧
        rs[q]? = some i
  table_bits : ∀ t ∈ c.shoutTables, 1 ≤ t.addrBits ∧ t.addrBits ≤ 32
  column_table : ∀ col ∈ P.columns, col.1 < c.shoutTables.length

/-! ## The obligations -/

/-- The extended word trace read off the bit table: word `i` is bits `wordPos i 0 ..< 64`. -/
def slabTrace (P : SlabPlan) (wTable : Nat → GF2_64) (i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (natOfBits 64 fun b => tableBit wTable (P.wordPos i b))

/-- Relation of `WordAndZkCo` on the lowered word system: the circuit's AND rows, then the
defining row `(0 &&& 0) ^^^ (lin ^^^ word (numWords + k)) = 0` of each projection word
(`LoadedSlabCircuit::slot`). -/
def WordAndHolds (c : SlabCircuit) (P : SlabPlan) (wTable : Nat → GF2_64) : Prop :=
  (∀ r ∈ c.allAndRows, r.Sat (slabTrace P wTable)) ∧
  ∀ (k : Nat) (lin : SlabLin), P.projections[k]? = some lin →
    (SlabAndRow.eqLin lin (SlabLin.word (c.numWords + k))).Sat (slabTrace P wTable)

/-- Relation of `IntMulZkCo`: in every slot, `a * b = c` over the naturals, `a` and `b` of 130
bits and `c` of 260. -/
def IntMulHolds (P : SlabPlan) (wTable : Nat → GF2_64) : Prop :=
  ∀ k, k < P.mulSlots.length →
    natOfBits 130 (fun b => tableBit wTable (P.mulPos k 0 b)) *
        natOfBits 130 (fun b => tableBit wTable (P.mulPos k 1 b)) =
      natOfBits 260 (fun b => tableBit wTable (P.mulPos k 2 b))

/-- Relation of the `SelfShoutZkCo` of every column: the 64 value bits of query `q` are the 64
bits of the arena entry its `addrBits` address bits name. -/
def ShoutHolds (c : SlabCircuit) (P : SlabPlan) (wTable : Nat → GF2_64) : Prop :=
  ∀ (col : Nat) (t : Nat × Nat × List Nat), P.columns[col]? = some t →
    ∀ decl, c.shoutTables[t.1]? = some decl →
      ∀ q, q < t.2.2.length → ∀ b, b < 64 →
        tableBit wTable (P.valPos col q b) =
          tableBit wTable (P.arenaPos col
            (natOfBits decl.addrBits fun a => tableBit wTable (P.addrPos col q a)) b)

/-- `Wiring::equal_run`: positions `p i` and `q i` hold the same bit, for `i < len`. -/
def equalRun (p q : Nat → Nat) (len : Nat) : List (Constraint Bool) :=
  (List.range len).map fun i => Constraint.equal (p i) (q i)

/-- `Wiring::fix_word` / `Wiring::fix`: position `p i` holds `v i`, for `i < len`. -/
def fixRun (p : Nat → Nat) (v : Nat → Bool) (len : Nat) : List (Constraint Bool) :=
  (List.range len).map fun i => Constraint.fixed (p i) (v i)

/-- `f x` when `l[k]? = some x`, nothing otherwise. -/
def withElem {α β : Type} (l : List α) (k : Nat) (f : α → List β) : List β :=
  match l[k]? with
  | some x => f x
  | none => []

/-- `for (k, x) in l.iter().enumerate()`, collecting `f k x`. -/
def flatMapIdx {α β : Type} (l : List α) (f : Nat → α → List β) : List β :=
  (List.range l.length).flatMap fun k => withElem l k (f k)

/-- `fix_word(word(idx, 0), value, 64)` for each `(idx, value)` of `pub_io_words.zip(pub_io)`. -/
def pubIoWiring (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64)) :
    List (Constraint Bool) :=
  flatMapIdx c.pubIoWords fun k idx =>
    withElem pubIo k fun v => fixRun (P.wordPos idx) (fun b => v.getLsbD b) 64

/-- The four `equal_run`s tying `lhs`, `rhs`, `lo`, `hi` to `a[0..64]`, `b[0..64]`, `c[0..64]`
and `c[64..128]` of multiplication slot `k`. -/
def mulCopies (P : SlabPlan) (k : Nat) (s : Nat × Nat × Nat × Nat) : List (Constraint Bool) :=
  equalRun (P.wordPos s.1) (P.mulPos k 0) 64 ++
    equalRun (P.wordPos s.2.1) (P.mulPos k 1) 64 ++
    equalRun (P.wordPos s.2.2.1) (P.mulPos k 2) 64 ++
    equalRun (P.wordPos s.2.2.2) (fun b => P.mulPos k 2 (64 + b)) 64

/-- `fix(at(0, bit), false)` for `bit` in `64..130`. -/
def mulPinA (P : SlabPlan) (k : Nat) : List (Constraint Bool) :=
  fixRun (fun b => P.mulPos k 0 (64 + b)) (fun _ => false) 66

/-- `fix(at(1, bit), false)` for `bit` in `64..130`. -/
def mulPinB (P : SlabPlan) (k : Nat) : List (Constraint Bool) :=
  fixRun (fun b => P.mulPos k 1 (64 + b)) (fun _ => false) 66

/-- `fix(at(2, bit), false)` for `bit` in `128..260`. -/
def mulPinC (P : SlabPlan) (k : Nat) : List (Constraint Bool) :=
  fixRun (fun b => P.mulPos k 2 (128 + b)) (fun _ => false) 132

/-- The `mul_slots` loop of `plan`. -/
def mulWiring (P : SlabPlan) : List (Constraint Bool) :=
  flatMapIdx P.mulSlots fun k s => mulCopies P k s ++ mulPinA P k ++ mulPinB P k ++ mulPinC P k

/-- `fix_word(word(rd.addr, addr_bits), 0, 64 - addr_bits)` for every read. -/
def readWiring (c : SlabCircuit) (P : SlabPlan) : List (Constraint Bool) :=
  flatMapIdx P.reads fun i s =>
    withElem c.allShoutReads i fun rd =>
      withElem c.shoutTables rd.tableId fun decl =>
        fixRun (fun b => P.wordPos s.1 (decl.addrBits + b)) (fun _ => false) (64 - decl.addrBits)

/-- Arena entry `k` of a column: fixed to the row-major constant `rows[k * tuple_words + comp]`
of a public table, or equal to witness word `off + k * tuple_words + comp`. -/
def arenaEntryWiring (P : SlabPlan) (col comp : Nat) (decl : ShoutTableDecl) (k : Nat) :
    List (Constraint Bool) :=
  match decl.source with
  | .publicTable rows =>
    fixRun (P.arenaPos col k)
      (fun b => (rows.flatten.getD (k * decl.tupleWords + comp) 0#64).getLsbD b) 64
  | .witnessSlice off =>
    equalRun (P.wordPos (off + k * decl.tupleWords + comp)) (P.arenaPos col k) 64

/-- Query `q` of a column, which is read `rs[q]`: its address bits equal the low `addrBits` bits
of the read's address word, its value bits equal the read's value word `vals[comp]`. -/
def queryWiring (P : SlabPlan) (col comp : Nat) (decl : ShoutTableDecl) (rs : List Nat) :
    List (Constraint Bool) :=
  flatMapIdx rs fun q i =>
    withElem P.reads i fun s =>
      equalRun (P.wordPos s.1) (P.addrPos col q) decl.addrBits ++
        withElem s.2 comp fun v => equalRun (P.wordPos v) (P.valPos col q) 64

/-- The `columns` loop of `plan`. -/
def shoutWiring (c : SlabCircuit) (P : SlabPlan) : List (Constraint Bool) :=
  flatMapIdx P.columns fun col t =>
    withElem c.shoutTables t.1 fun decl =>
      (List.range (2 ^ decl.addrBits)).flatMap (arenaEntryWiring P col t.2.1 decl) ++
        queryWiring P col t.2.1 decl t.2.2

/-- Every constraint `plan` pushes into its `Wiring`, in the order it pushes them. -/
def planWiring (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64)) :
    List (Constraint Bool) :=
  pubIoWiring c P pubIo ++ mulWiring P ++ readWiring c P ++ shoutWiring c P

/-- Every constraint of `l` holds on the bit table `m`. -/
def AllHold (m : Nat → Bool) (l : List (Constraint Bool)) : Prop := ∀ k ∈ l, k.Holds m

/-- Relation of `WiringZk`: every constraint of the plan holds on the committed bit table. -/
def WiringHolds (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64))
    (wTable : Nat → GF2_64) : Prop :=
  AllHold (tableBit wTable) (planWiring c P pubIo)

/-- The relations of the four coprocessors of a lowered circuit. -/
def SlabClaimsHold (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64))
    (wTable : Nat → GF2_64) : Prop :=
  WordAndHolds c P wTable ∧ IntMulHolds P wTable ∧ ShoutHolds c P wTable ∧
    WiringHolds c P pubIo wTable

/-! ## Reading constraints off the wiring -/

theorem allHold_append {m : Nat → Bool} {l₁ l₂ : List (Constraint Bool)} :
    AllHold m (l₁ ++ l₂) ↔ AllHold m l₁ ∧ AllHold m l₂ :=
  ⟨fun h => ⟨fun x hx => h x (List.mem_append.2 (Or.inl hx)),
      fun x hx => h x (List.mem_append.2 (Or.inr hx))⟩,
    fun h x hx => (List.mem_append.1 hx).elim (h.1 x) (h.2 x)⟩

theorem allHold_equalRun {m : Nat → Bool} {p q : Nat → Nat} {n : Nat} :
    AllHold m (equalRun p q n) ↔ ∀ i, i < n → m (p i) = m (q i) := by
  constructor
  · intro h i hi
    exact h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (List.mem_range.1 hi)

theorem allHold_fixRun {m : Nat → Bool} {p : Nat → Nat} {v : Nat → Bool} {n : Nat} :
    AllHold m (fixRun p v n) ↔ ∀ i, i < n → m (p i) = v i := by
  constructor
  · intro h i hi
    exact h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (List.mem_range.1 hi)

theorem allHold_flatMap_range {m : Nat → Bool} {f : Nat → List (Constraint Bool)} {n k : Nat}
    (h : AllHold m ((List.range n).flatMap f)) (hk : k < n) : AllHold m (f k) :=
  fun x hx => h x (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, hx⟩)

theorem allHold_withElem {α : Type} {m : Nat → Bool} {l : List α} {k : Nat} {x : α}
    {f : α → List (Constraint Bool)} (h : AllHold m (withElem l k f)) (hk : l[k]? = some x) :
    AllHold m (f x) := by
  unfold withElem at h
  rw [hk] at h
  exact h

theorem allHold_flatMapIdx {α : Type} {m : Nat → Bool} {l : List α} {k : Nat} {x : α}
    {f : Nat → α → List (Constraint Bool)} (h : AllHold m (flatMapIdx l f))
    (hk : l[k]? = some x) : AllHold m (f k x) :=
  allHold_withElem (allHold_flatMap_range h (List.getElem?_eq_some_iff.1 hk).1) hk

/-! ## The trace -/

theorem slabTrace_toNat (P : SlabPlan) (wTable : Nat → GF2_64) (i : Nat) :
    (slabTrace P wTable i).toNat = natOfBits 64 fun b => tableBit wTable (P.wordPos i b) := by
  unfold slabTrace
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (natOfBits_lt 64 _)]

theorem slabTrace_eq_of_bits (P : SlabPlan) (wTable : Nat → GF2_64) (i : Nat) (v : BitVec 64)
    (h : ∀ b, b < 64 → tableBit wTable (P.wordPos i b) = v.getLsbD b) :
    slabTrace P wTable i = v :=
  ofNat_natOfBits _ v h

theorem slabTrace_congr (P : SlabPlan) (wTable : Nat → GF2_64) (i j : Nat)
    (h : ∀ b, b < 64 → tableBit wTable (P.wordPos i b) = tableBit wTable (P.wordPos j b)) :
    slabTrace P wTable i = slabTrace P wTable j :=
  congrArg (BitVec.ofNat 64) (natOfBits_congr 64 h)

/-- An operand evaluates to the word of its slot. -/
theorem slot_eval {c : SlabCircuit} {P : SlabPlan} {wTable : Nat → GF2_64}
    (hW : WordAndHolds c P wTable) {lin : SlabLin} {s : Nat} (h : SlotOf c P lin s) :
    lin.eval (slabTrace P wTable) = slabTrace P wTable s := by
  rcases h with rfl | ⟨k, rfl, hk⟩
  · exact eval_word _ _
  · rw [(eqLin_sat_iff _ _ _).1 (hW.2 k lin hk), eval_word]

/-- Entry `k * tw + j` of a row-major table whose rows all have `tw` words is word `j` of row
`k`. -/
theorem flatten_getD {tw : Nat} (d : BitVec 64) :
    ∀ (rows : List (List (BitVec 64))), (∀ r ∈ rows, r.length = tw) → ∀ (k j : Nat), j < tw →
      rows.flatten.getD (k * tw + j) d = (rows.getD k []).getD j d
  | [], _, k, j, _ => by simp
  | r :: rs, h, 0, j, hj => by
    have hr : r.length = tw := h r List.mem_cons_self
    simp only [List.getD_eq_getElem?_getD, List.flatten_cons, Nat.zero_mul, Nat.zero_add]
    rw [List.getElem?_append_left (by omega)]
    simp
  | r :: rs, h, k + 1, j, hj => by
    have hr : r.length = tw := h r List.mem_cons_self
    have hidx : (k + 1) * tw + j = r.length + (k * tw + j) := by
      rw [hr, Nat.succ_mul]; omega
    have ih := flatten_getD d rs (fun r hr => h r (List.mem_cons_of_mem _ hr)) k j hj
    simp only [List.getD_eq_getElem?_getD] at ih ⊢
    rw [List.flatten_cons, hidx, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, ih]
    simp

/-! ## Soundness of the lowering -/

theorem pubIo_sound (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64))
    (wTable : Nat → GF2_64) (hWi : AllHold (tableBit wTable) (pubIoWiring c P pubIo))
    (k : Nat) (hk : k < pubIo.length) (hkw : k < c.pubIoWords.length) :
    slabTrace P wTable (c.pubIoWords[k]'hkw) = pubIo[k]'hk := by
  unfold pubIoWiring at hWi
  have h0 := allHold_flatMapIdx hWi (List.getElem?_eq_getElem hkw)
  have h1 := allHold_withElem h0 (List.getElem?_eq_getElem hk)
  exact slabTrace_eq_of_bits _ _ _ _ (allHold_fixRun.1 h1)

theorem mulRow_sound {c : SlabCircuit} {P : SlabPlan} {wTable : Nat → GF2_64}
    (hP : P.Lowers c) (hW : WordAndHolds c P wTable) (hM : IntMulHolds P wTable)
    (hWi : AllHold (tableBit wTable) (mulWiring P)) (r : SlabMul64Row) (hr : r ∈ c.mulRows) :
    r.Sat (slabTrace P wTable) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  obtain ⟨hil, _⟩ := List.getElem?_eq_some_iff.1 hi
  have his : i < P.mulSlots.length := by rw [hP.mul_len]; exact hil
  obtain ⟨s, hs⟩ : ∃ s, P.mulSlots[i]? = some s := ⟨_, List.getElem?_eq_getElem his⟩
  obtain ⟨sl, sr, slo, shi⟩ := hP.mul_slot i r s hi hs
  unfold mulWiring at hWi
  have hw : AllHold (tableBit wTable)
      (mulCopies P i s ++ mulPinA P i ++ mulPinB P i ++ mulPinC P i) :=
    allHold_flatMapIdx hWi hs
  simp only [allHold_append, mulCopies, mulPinA, mulPinB, mulPinC, allHold_equalRun,
    allHold_fixRun] at hw
  obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hlo⟩, hhi⟩, za⟩, zb⟩, zc⟩ := hw
  have hm := hM i his
  have eA : natOfBits 130 (fun b => tableBit wTable (P.mulPos i 0 b)) =
      natOfBits 64 (fun b => tableBit wTable (P.mulPos i 0 b)) :=
    natOfBits_low (fun b => tableBit wTable (P.mulPos i 0 b)) 64 66 za
  have eB : natOfBits 130 (fun b => tableBit wTable (P.mulPos i 1 b)) =
      natOfBits 64 (fun b => tableBit wTable (P.mulPos i 1 b)) :=
    natOfBits_low (fun b => tableBit wTable (P.mulPos i 1 b)) 64 66 zb
  have eC : natOfBits 260 (fun b => tableBit wTable (P.mulPos i 2 b)) =
      natOfBits 64 (fun b => tableBit wTable (P.mulPos i 2 b)) +
        2 ^ 64 * natOfBits 64 (fun b => tableBit wTable (P.mulPos i 2 (64 + b))) := by
    have h1 : natOfBits 260 (fun b => tableBit wTable (P.mulPos i 2 b)) =
        natOfBits 128 (fun b => tableBit wTable (P.mulPos i 2 b)) :=
      natOfBits_low (fun b => tableBit wTable (P.mulPos i 2 b)) 128 132 zc
    rw [h1]
    exact natOfBits_add (fun b => tableBit wTable (P.mulPos i 2 b)) 64 64
  rw [eA, eB, eC] at hm
  unfold SlabMul64Row.Sat
  rw [slot_eval hW sl, slot_eval hW sr, slot_eval hW slo, slot_eval hW shi, slabTrace_toNat,
    slabTrace_toNat, slabTrace_toNat, slabTrace_toNat, natOfBits_congr 64 ha,
    natOfBits_congr 64 hb, natOfBits_congr 64 hlo, natOfBits_congr 64 hhi]
  exact hm

theorem read_sound {c : SlabCircuit} (hwf : c.WF) {P : SlabPlan} {wTable : Nat → GF2_64}
    (hP : P.Lowers c) (hW : WordAndHolds c P wTable) (hS : ShoutHolds c P wTable)
    (hWr : AllHold (tableBit wTable) (readWiring c P))
    (hWs : AllHold (tableBit wTable) (shoutWiring c P)) (rd : ShoutReadRow)
    (hrd : rd ∈ c.allShoutReads) : rd.Sat c.shoutTables (slabTrace P wTable) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hrd
  obtain ⟨hil, _⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨s, hs⟩ : ∃ s, P.reads[i]? = some s :=
    ⟨_, List.getElem?_eq_getElem (by rw [hP.reads_len]; exact hil)⟩
  obtain ⟨sa, svl, sv⟩ := hP.read_slot i rd s hi hs
  obtain ⟨decl, hdecl, harity⟩ := hP.read_table rd hrd
  have hmem : decl ∈ c.shoutTables := List.mem_of_getElem? hdecl
  obtain ⟨_, hab⟩ := hP.table_bits decl hmem
  -- the address word is its low `addrBits` bits
  obtain ⟨A, hA⟩ : ∃ A, A = natOfBits decl.addrBits fun b => tableBit wTable (P.wordPos s.1 b) :=
    ⟨_, rfl⟩
  have hAlt : A < 2 ^ decl.addrBits := by rw [hA]; exact natOfBits_lt _ _
  unfold readWiring at hWr
  have hz0 := allHold_flatMapIdx hWr hs
  have hz1 := allHold_withElem hz0 hi
  have hz2 := allHold_withElem hz1 hdecl
  have hz := allHold_fixRun.1 hz2
  have haddr : (rd.addr.eval (slabTrace P wTable)).toNat = A := by
    rw [slot_eval hW sa, slabTrace_toNat, hA]
    have h := natOfBits_low (fun b => tableBit wTable (P.wordPos s.1 b)) decl.addrBits
      (64 - decl.addrBits) hz
    rw [show decl.addrBits + (64 - decl.addrBits) = 64 by omega] at h
    exact h
  refine ⟨decl, hdecl, harity, ?_, ?_⟩
  · rw [haddr]; exact hAlt
  · intro j hj
    rw [haddr]
    obtain ⟨col, q, rs, hcol, hq⟩ := hP.read_column i rd hi j hj
    obtain ⟨v, hv⟩ : ∃ v, s.2[j]? = some v :=
      ⟨_, List.getElem?_eq_getElem (by rw [svl]; exact hj)⟩
    rw [slot_eval hW (sv j _ v (List.getElem?_eq_getElem hj) hv)]
    unfold shoutWiring at hWs
    have hc0 := allHold_flatMapIdx hWs hcol
    have hc1 := allHold_withElem hc0 hdecl
    have hc : AllHold (tableBit wTable)
        ((List.range (2 ^ decl.addrBits)).flatMap (arenaEntryWiring P col j decl) ++
          queryWiring P col j decl rs) := hc1
    obtain ⟨hAr, hQ⟩ := allHold_append.1 hc
    unfold queryWiring at hQ
    have hq0 := allHold_flatMapIdx hQ hq
    have hq1 := allHold_withElem hq0 hs
    have hq' : AllHold (tableBit wTable)
        (equalRun (P.wordPos s.1) (P.addrPos col q) decl.addrBits ++
          withElem s.2 j fun v => equalRun (P.wordPos v) (P.valPos col q) 64) := hq1
    have hqa := allHold_equalRun.1 (allHold_append.1 hq').1
    have hqv0 := allHold_withElem (allHold_append.1 hq').2 hv
    have hqv := allHold_equalRun.1 hqv0
    have hsh := hS col _ hcol decl hdecl q (List.getElem?_eq_some_iff.1 hq).1
    have hA' : natOfBits decl.addrBits (fun a => tableBit wTable (P.addrPos col q a)) = A := by
      rw [hA]; exact (natOfBits_congr _ hqa).symm
    rw [hA'] at hsh
    have hk := allHold_flatMap_range hAr hAlt
    unfold arenaEntryWiring at hk
    cases hsrc : decl.source with
    | publicTable rows =>
      simp only [hsrc] at hk
      have hrows : ∀ r ∈ rows, r.length = decl.tupleWords := by
        have hd := (hwf.2.2.2.1 decl hmem).2
        simp only [hsrc] at hd
        exact hd.2
      have hfix := allHold_fixRun.1 hk
      have hent : decl.entryWord (slabTrace P wTable) A j =
          rows.flatten.getD (A * decl.tupleWords + j) 0#64 := by
        simp only [ShoutTableDecl.entryWord, hsrc]
        exact (flatten_getD 0#64 rows hrows A j (by rw [← harity]; exact hj)).symm
      rw [hent]
      exact slabTrace_eq_of_bits P wTable v _ (fun b hb => by
        rw [hqv b hb, hsh b hb]; exact hfix b hb)
    | witnessSlice off =>
      simp only [hsrc] at hk
      have heq := allHold_equalRun.1 hk
      have hent : decl.entryWord (slabTrace P wTable) A j =
          slabTrace P wTable (off + A * decl.tupleWords + j) := by
        simp only [ShoutTableDecl.entryWord, hsrc]
      rw [hent]
      exact slabTrace_congr P wTable _ _ (fun b hb => by
        rw [hqv b hb, hsh b hb]; exact (heq b hb).symm)

/-- **Soundness of the lowering.** If the relations of the four coprocessors hold on the
committed bit table, the word trace read off the table satisfies the circuit. The trace is the
extended one: words from `numWords` on are projection words, which `Sat` never reads. -/
theorem slabClaimsHold_implies_slabCircuitSat (c : SlabCircuit) (hwf : c.WF) (P : SlabPlan)
    (hP : P.Lowers c) (pubIo : List (BitVec 64)) (hlen : pubIo.length = c.pubIoWords.length)
    (wTable : Nat → GF2_64) (h : SlabClaimsHold c P pubIo wTable) :
    c.Sat pubIo (slabTrace P wTable) := by
  obtain ⟨hW, hM, hS, hWi⟩ := h
  unfold WiringHolds planWiring at hWi
  simp only [allHold_append] at hWi
  obtain ⟨⟨⟨hWpub, hWmul⟩, hWread⟩, hWshout⟩ := hWi
  exact ⟨hlen, pubIo_sound c P pubIo wTable hWpub, hW.1, mulRow_sound hP hW hM hWmul,
    read_sound hwf hP hW hS hWread hWshout⟩

/-! ## Validating a loader plan against the source operands -/

/-- The two branches of `LoadedSlabCircuit::slot`. A projection must be in the
extension, so subtraction cannot silently alias slot zero. -/
def checkSlot (c : SlabCircuit) (P : SlabPlan) (l : SlabLin) (s : Nat) : Bool :=
  decide (l = SlabLin.word s) ||
    (decide (c.numWords ≤ s) && decide (P.projections[s - c.numWords]? = some l))

theorem checkSlot_sound {c : SlabCircuit} {P : SlabPlan} {l : SlabLin} {s : Nat}
    (h : checkSlot c P l s = true) : SlotOf c P l s := by
  simp only [checkSlot, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hle, he⟩
  · exact .inl h
  · exact .inr ⟨s - c.numWords, by omega, he⟩

private def checkPairs {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && checkPairs f as bs
  | _, _ => false

private theorem checkPairs_sound {α β : Type} {f : α → β → Bool} :
    ∀ {as : List α} {bs : List β}, checkPairs f as bs = true →
    as.length = bs.length ∧ ∀ (i : Nat) (a : α) (b : β), as[i]? = some a → bs[i]? = some b → f a b = true
  | [], [], _ => ⟨rfl, by simp⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | _ :: as, _ :: bs, h => by
    simp only [checkPairs, Bool.and_eq_true] at h
    obtain ⟨len, rest⟩ := checkPairs_sound h.2
    refine ⟨congrArg Nat.succ len, ?_⟩
    intro i a b ha hb
    cases i with
    | zero => cases ha; cases hb; exact h.1
    | succ i => exact rest i a b ha hb

/-- Validate the multiplication and read slots, the widths of referenced tables,
and coverage of each query by its component column. The actual bit positions
remain those of `P`, used unchanged by the four relations. -/
def SlabPlan.checkLayout (P : SlabPlan) (c : SlabCircuit) : Bool :=
  checkPairs (fun (r : SlabMul64Row) (s : Nat × Nat × Nat × Nat) =>
    checkSlot c P r.lhs s.1 && checkSlot c P r.rhs s.2.1 &&
    checkSlot c P r.lo s.2.2.1 && checkSlot c P r.hi s.2.2.2) c.mulRows P.mulSlots &&
  checkPairs (fun (r : ShoutReadRow) (s : Nat × List Nat) =>
    checkSlot c P r.addr s.1 && checkPairs (checkSlot c P) r.vals s.2) c.allShoutReads P.reads &&
  c.allShoutReads.all (fun r =>
    (c.shoutTables[r.tableId]?).any (fun d => r.vals.length == d.tupleWords)) &&
  (List.range c.allShoutReads.length).all (fun i =>
    (c.allShoutReads[i]?).any fun r =>
      (List.range r.vals.length).all fun j =>
        P.columns.any fun col => col.1 == r.tableId && col.2.1 == j && col.2.2.contains i) &&
  c.shoutTables.all (fun t => decide (1 ≤ t.addrBits ∧ t.addrBits ≤ 32)) &&
  P.columns.all (fun col => decide (col.1 < c.shoutTables.length))

theorem SlabPlan.checkLayout_sound {P : SlabPlan} {c : SlabCircuit}
    (h : P.checkLayout c = true) : P.Lowers c := by
  unfold SlabPlan.checkLayout at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨mul, reads⟩, tabs⟩, queries⟩, bits⟩, cols⟩ := h
  obtain ⟨lm, hm⟩ := checkPairs_sound mul
  obtain ⟨lr, hr⟩ := checkPairs_sound reads
  refine ⟨lm.symm, ?_, lr.symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i r s hi hs
    have ok := hm i r s hi hs
    simp only [Bool.and_eq_true] at ok
    exact ⟨checkSlot_sound ok.1.1.1, checkSlot_sound ok.1.1.2,
      checkSlot_sound ok.1.2, checkSlot_sound ok.2⟩
  · intro i r s hi hs
    have ok := Bool.and_eq_true_iff.mp (hr i r s hi hs)
    obtain ⟨len, vals⟩ := checkPairs_sound ok.2
    exact ⟨checkSlot_sound ok.1, len.symm, fun j l v hl hv => checkSlot_sound (vals j l v hl hv)⟩
  · intro r hr
    have ok := List.all_eq_true.mp tabs r hr
    cases hd : c.shoutTables[r.tableId]? with
    | none => simp [hd] at ok
    | some d => exact ⟨d, rfl, by simpa [hd] using ok⟩
  · intro i r hi j hj
    have ok := List.all_eq_true.mp queries i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
    simp only [hi, Option.any_some, List.all_eq_true, List.mem_range] at ok
    obtain ⟨⟨tid, comp, rs⟩, hm, hcol⟩ := List.any_eq_true.mp (ok j hj)
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcol
    obtain ⟨⟨rfl, rfl⟩, hmem⟩ := hcol
    obtain ⟨col, hc⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hmem
    exact ⟨col, q, rs, hc, hq⟩
  · exact fun t ht => of_decide_eq_true (List.all_eq_true.mp bits t ht)
  · exact fun col hc => of_decide_eq_true (List.all_eq_true.mp cols col hc)

/-- Verify the plan before interpreting the coprocessor claims. -/
theorem checkedLayout_sat (c : SlabCircuit) (hwf : c.WF) (P : SlabPlan)
    (h : P.checkLayout c = true) (pubIo : List (BitVec 64)) (hlen : pubIo.length = c.pubIoWords.length)
    (wTable : Nat → GF2_64) (hc : SlabClaimsHold c P pubIo wTable) :
    c.Sat pubIo (slabTrace P wTable) :=
  slabClaimsHold_implies_slabCircuitSat c hwf P (SlabPlan.checkLayout_sound h) pubIo hlen wTable hc

/-! ## Spine packaging -/

/-- A `fixed` wiring constraint is a point claim on the committed table. -/
theorem fixed_holds_iff_bitClaim (wTable : Nat → GF2_64) (n p : Nat) (v : Bool) (hn : 6 ≤ n)
    (hp : p < 2 ^ n) :
    (Constraint.fixed p v).Holds (tableBit wTable) ↔
      (bitClaim n p v).Holds (committedBitTable wTable) :=
  (bitClaim_holds_iff wTable n p v hn hp).symm

/-- The coprocessors of a lowered circuit as the spine sees them: the claims each verifier
returned and the relation it is for. The `SelfShoutZkCo`s of all columns are one entry, whose
claims are the concatenation of theirs. -/
def slabCoprocessors (c : SlabCircuit) (P : SlabPlan) (pubIo : List (BitVec 64))
    (wTable : Nat → GF2_64) (wordClaims mulClaims shoutClaims wiringClaims : List (Claim BinExt320)) :
    List (Coprocessor BinExt320) :=
  [⟨wordClaims, WordAndHolds c P wTable⟩, ⟨mulClaims, IntMulHolds P wTable⟩,
    ⟨shoutClaims, ShoutHolds c P wTable⟩, ⟨wiringClaims, WiringHolds c P pubIo wTable⟩]

theorem sat_of_relations (c : SlabCircuit) (hwf : c.WF) (P : SlabPlan) (hP : P.Lowers c)
    (pubIo : List (BitVec 64)) (hlen : pubIo.length = c.pubIoWords.length)
    (wTable : Nat → GF2_64) (wordClaims mulClaims shoutClaims wiringClaims : List (Claim BinExt320))
    (hrel : ∀ co ∈ slabCoprocessors c P pubIo wTable wordClaims mulClaims shoutClaims wiringClaims,
      co.relation) :
    c.Sat pubIo (slabTrace P wTable) :=
  slabClaimsHold_implies_slabCircuitSat c hwf P hP pubIo hlen wTable
    ⟨hrel _ List.mem_cons_self,
      hrel _ (List.mem_cons_of_mem _ List.mem_cons_self),
      hrel _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      hrel _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))⟩

/-- If each coprocessor's relation follows from its own claims being true of the committed
table (`contract`, assumed), then all claims being true gives `Sat`. -/
theorem slabSpine_sound (c : SlabCircuit) (hwf : c.WF) (P : SlabPlan) (hP : P.Lowers c)
    (pubIo : List (BitVec 64)) (hlen : pubIo.length = c.pubIoWords.length)
    (wTable : Nat → GF2_64) (wordClaims mulClaims shoutClaims wiringClaims : List (Claim BinExt320))
    (contract : ∀ co ∈ slabCoprocessors c P pubIo wTable wordClaims mulClaims shoutClaims
        wiringClaims,
      (∀ cl ∈ co.claims, cl.Holds (committedBitTable wTable)) → co.relation)
    (hclaims : ∀ cl ∈ allClaims
        (slabCoprocessors c P pubIo wTable wordClaims mulClaims shoutClaims wiringClaims),
      cl.Holds (committedBitTable wTable)) :
    c.Sat pubIo (slabTrace P wTable) :=
  sat_of_relations c hwf P hP pubIo hlen wTable wordClaims mulClaims shoutClaims wiringClaims
    fun co hco => contract co hco fun cl hcl =>
      hclaims cl (List.mem_flatMap.2 ⟨co, hco, hcl⟩)

/-- Under the same contracts, if the trace read off the committed table does not satisfy the
circuit, the batched opening holds for at most `K - 1` of any distinct challenges, `K` the
number of claims (`Dsig.Spine.spine_sound`). -/
theorem slab_unsat_opening_bound (c : SlabCircuit) (hwf : c.WF) (P : SlabPlan) (hP : P.Lowers c)
    (pubIo : List (BitVec 64)) (hlen : pubIo.length = c.pubIoWords.length)
    (wTable : Nat → GF2_64) (wordClaims mulClaims shoutClaims wiringClaims : List (Claim BinExt320))
    (contract : ∀ co ∈ slabCoprocessors c P pubIo wTable wordClaims mulClaims shoutClaims
        wiringClaims,
      (∀ cl ∈ co.claims, cl.Holds (committedBitTable wTable)) → co.relation)
    (hunsat : ¬ c.Sat pubIo (slabTrace P wTable)) (S : List BinExt320) (hS : S.Nodup) :
    (S.filter fun η => decide (OpeningHolds (committedBitTable wTable)
        (allClaims (slabCoprocessors c P pubIo wTable wordClaims mulClaims shoutClaims
          wiringClaims)) η)).length ≤
      (allClaims (slabCoprocessors c P pubIo wTable wordClaims mulClaims shoutClaims
        wiringClaims)).length - 1 :=
  spine_sound _ _ contract
    (Classical.byContradiction fun hno => hunsat
      (sat_of_relations c hwf P hP pubIo hlen wTable wordClaims mulClaims shoutClaims
        wiringClaims fun co hco => Classical.byContradiction fun hn => hno ⟨co, hco, hn⟩))
    S hS

/-! ## The zero pins of a multiplication operand are needed -/

instance (m : Nat → Bool) (k : Constraint Bool) : Decidable (k.Holds m) := by
  cases k <;> (unfold Constraint.Holds; infer_instance)

instance (m : Nat → Bool) (l : List (Constraint Bool)) : Decidable (AllHold m l) := by
  unfold AllHold; infer_instance

/-- One multiplication `w 0 * w 1 = w 2 + 2^64 * w 3` on four bare words. -/
def pinCircuit : SlabCircuit :=
  { numWords := 4, pubIoWords := [], andRows := [],
    mulRows := [⟨SlabLin.word 0, SlabLin.word 1, SlabLin.word 2, SlabLin.word 3⟩] }

/-- Words at bits `64 * i`, the multiplication slot at bit `1024` with `a`, `b`, `c` at offsets
`0`, `130`, `260`. -/
def pinPlan : SlabPlan :=
  { wordPos := fun i b => 64 * i + b
    projections := []
    mulSlots := [(0, 1, 2, 3)]
    mulPos := fun k field b =>
      1024 * (k + 1) + (match field with | 0 => 0 | 1 => 130 | _ => 260) + b
    reads := []
    columns := []
    arenaPos := fun _ _ _ => 0
    addrPos := fun _ _ _ => 0
    valPos := fun _ _ _ => 0 }

/-- Words `(0, 1, 0, 1)`; in the slot `a = 2^64` (bit 64 set, low word `0`), `b = 1`,
`c = 2^64`. -/
def pinTable : Nat → GF2_64 := fun i =>
  if i = 1 ∨ i = 3 ∨ i = 17 then ⟨1, by decide⟩
  else if i = 18 then ⟨4, by decide⟩
  else if i = 21 then ⟨16, by decide⟩
  else ⟨0, by decide⟩

/-- Changing a bare operand to a nonexistent projection fails validation. -/
example : pinPlan.checkLayout pinCircuit = true ∧
    ({ pinPlan with mulSlots := [(pinCircuit.numWords, 1, 2, 3)] } : SlabPlan).checkLayout pinCircuit = false := by
  decide +kernel

theorem pinPlan_lowers : pinPlan.Lowers pinCircuit :=
  SlabPlan.checkLayout_sound (by decide +kernel)

/-- The wiring of `pinPlan` is the four copies and the three zero pins of its one slot. -/
theorem pinPlan_wiring :
    planWiring pinCircuit pinPlan [] =
      mulCopies pinPlan 0 (0, 1, 2, 3) ++ mulPinA pinPlan 0 ++ mulPinB pinPlan 0 ++
        mulPinC pinPlan 0 := by
  simp [planWiring, pubIoWiring, mulWiring, readWiring, shoutWiring, flatMapIdx, withElem,
    pinCircuit, pinPlan]

/-- Dropping the zero pins of operand `a` is unsound: on `pinTable` the word, multiplication and
lookup relations hold and every wiring constraint other than `mulPinA` holds, yet the circuit is
not satisfied (`0 * 1 ≠ 0 + 2^64 * 1`), because `IntMulZkCo` multiplied `a = 2^64`. -/
theorem mul_upper_pin_load_bearing :
    pinCircuit.WF ∧ pinPlan.Lowers pinCircuit ∧
    WordAndHolds pinCircuit pinPlan pinTable ∧ IntMulHolds pinPlan pinTable ∧
    ShoutHolds pinCircuit pinPlan pinTable ∧
    AllHold (tableBit pinTable)
      (mulCopies pinPlan 0 (0, 1, 2, 3) ++ mulPinB pinPlan 0 ++ mulPinC pinPlan 0) ∧
    ¬ AllHold (tableBit pinTable) (mulPinA pinPlan 0) ∧
    ¬ pinCircuit.Sat [] (slabTrace pinPlan pinTable) := by
  refine ⟨?_, pinPlan_lowers, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro idx h; cases h
    · intro r h; cases h
    · intro r h
      rw [List.mem_singleton.1 h]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> exact bounded_word (by decide)
    · intro t h; cases h
    · intro rd h; cases h
  · intro r h; cases h
  · intro k lin h; cases h
  · intro k hk
    have hk0 : k = 0 := Nat.lt_one_iff.1 hk
    subst hk0
    decide +kernel
  · intro col t h; cases h
  · decide +kernel
  · decide +kernel
  · intro h
    have hrow := h.2.2.2.1 _ (List.mem_singleton.2 rfl)
    revert hrow
    unfold SlabMul64Row.Sat
    decide +kernel

#assert_std_axioms slabClaimsHold_implies_slabCircuitSat slabSpine_sound slab_unsat_opening_bound
  bitClaim_holds_iff

end Dsig.Compiler.SlabPiopSound
