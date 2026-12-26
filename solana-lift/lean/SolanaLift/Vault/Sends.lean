-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Ends
import SolanaLift.Vault.System
import SolanaLift.Vault.OrderSound
import PanZk.Zkvm.SolanaSquaredBook.OrderFill

/-!
# What a deposit and a filled order write

* `deposit_acts`: a deposit that goes through is the model's (`Acts.send` of `PanZk.Zkvm.SolanaSquaredBook.Boundary`): the vault's account is the port with one more entry (`Held`), the lamports went from
  the payer to it, and the entry has its record (`IsEntry`, `Recorded`) at the address of its number (`Placed`).
* `fill_orders`: an order that is filled makes the deposit of its invoice in the same way, and leaves the record that it was filled (`Marked`). It is the model's fill (`Orders.fill` of
  `PanZk.Zkvm.SolanaSquaredBook.OrderFill`) by the rule of the bytes that the program checks (`byteRule`).

`vault_deposits` and `vault_fills_orders` say it of the deployed file.

Both are read of one run on symbols (`goes`), whose last state has the transfer left (`sends`, `marks`).
-/

namespace SolanaLift.Vault
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit PanZk.Zkvm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.HiddenSponge Life
open PanZk.Zkvm.SemVmRegionsEmit hiding Port

set_option autoImplicit false

/-! ## Words that are there -/

theorem byte_at (v : UInt64) (k : Nat) (hk : k < 8) : (v >>> (.ofNat (8 * k)) &&& 255).toUInt8.toNat = v.toNat / 2 ^ (8 * k) % 256 := by
  have e : (UInt64.ofNat (8 * k)).toNat % 64 = 8 * k := by rw [lit_toNat (by omega)]; omega
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_shiftRight, e, Nat.shiftRight_eq_div_pow]; omega

/-- Two bytes and four as they were loaded are what their low bytes say. -/
theorem low_word (b : UInt64 → UInt8) (a : UInt64) {w : MemWidth} (hw : w = .b2 ∨ w = .b4) : lowOf w (wordOf b a w) = wordOf b a w := by
  have z : zero8.size = 8 := rfl
  have b0 : ∀ v : UInt64, (v &&& 255).toUInt8.toNat = v.toNat % 256 := fun v => by
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have or_ : ∀ {x y i : Nat}, x < 2 ^ i → x ||| y * 2 ^ i = x + y * 2 ^ i := fun {x y i} h => by
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.add_comm]
  rcases hw with rfl | rfl
  · unfold lowOf
    show ((( writeBytesLE zero8 0 .b2 (wordOf b a .b2)).get! 0).toUInt16 ||| ((writeBytesLE zero8 0 .b2 (wordOf b a .b2)).get! 1).toUInt16 <<< 8).toUInt64 = _
    have hv : (wordOf b a .b2).toNat < 65536 := by show (UInt16.toUInt64 _).toNat < _; rw [UInt16.toNat_toUInt64]; exact UInt16.toNat_lt _
    generalize wordOf b a .b2 = v at hv ⊢
    simp only [writeBytesLE, get!_set!, z, ByteArray.size_set!]
    show ((v &&& 255).toUInt8.toUInt16 ||| (v >>> 8 &&& 255).toUInt8.toUInt16 <<< 8).toUInt64 = v
    apply UInt64.toNat_inj.mp
    have e2 := byte_at v 1 (by omega)
    rw [show UInt64.ofNat (8 * 1) = 8 from rfl] at e2
    rw [UInt16.toNat_toUInt64, UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16, b0, e2, show (8 : UInt16).toNat % 16 = 8 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (a := v.toNat / 2 ^ (8 * 1) % 256 * 2 ^ 8) (by omega), or_ (by omega)]; omega
  · unfold lowOf
    show (((writeBytesLE zero8 0 .b4 (wordOf b a .b4)).get! 0).toUInt32 ||| ((writeBytesLE zero8 0 .b4 (wordOf b a .b4)).get! 1).toUInt32 <<< 8 |||
      ((writeBytesLE zero8 0 .b4 (wordOf b a .b4)).get! 2).toUInt32 <<< 16 ||| ((writeBytesLE zero8 0 .b4 (wordOf b a .b4)).get! 3).toUInt32 <<< 24).toUInt64 = _
    have hv : (wordOf b a .b4).toNat < 2 ^ 32 := by show (UInt32.toUInt64 _).toNat < _; rw [UInt32.toNat_toUInt64]; exact UInt32.toNat_lt _
    generalize wordOf b a .b4 = v at hv ⊢
    simp only [writeBytesLE, get!_set!, z, ByteArray.size_set!]
    show ((v &&& 255).toUInt8.toUInt32 ||| (v >>> 8 &&& 255).toUInt8.toUInt32 <<< 8 ||| (v >>> 16 &&& 255).toUInt8.toUInt32 <<< 16 ||| (v >>> 24 &&& 255).toUInt8.toUInt32 <<< 24).toUInt64 = v
    apply UInt64.toNat_inj.mp
    have e1 := byte_at v 1 (by omega); have e2 := byte_at v 2 (by omega); have e3 := byte_at v 3 (by omega)
    rw [show UInt64.ofNat (8 * 1) = 8 from rfl] at e1; rw [show UInt64.ofNat (8 * 2) = 16 from rfl] at e2; rw [show UInt64.ofNat (8 * 3) = 24 from rfl] at e3
    rw [UInt32.toNat_toUInt64]
    rw [UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32, UInt8.toNat_toUInt32,
      UInt8.toNat_toUInt32, b0, e1, e2, e3]
    simp only [show (8 : UInt32).toNat % 32 = 8 from rfl, show (16 : UInt32).toNat % 32 = 16 from rfl,
      show (24 : UInt32).toNat % 32 = 24 from rfl, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (a := v.toNat / 2 ^ (8 * 1) % 256 * 2 ^ 8) (by omega), Nat.mod_eq_of_lt (a := v.toNat / 2 ^ (8 * 2) % 256 * 2 ^ 16) (by omega),
      Nat.mod_eq_of_lt (a := v.toNat / 2 ^ (8 * 3) % 256 * 2 ^ 24) (by omega), or_ (x := v.toNat % 256) (by omega), or_ (x := v.toNat % 256 + _) (by omega), or_ (by omega)]; omega

/-- The memory reaches as far as a handler looks: the heap has its 32 KiB, and the input ends with the program's address. The runtime maps both. -/
structure Whole (g : GuestMem) (D l : Nat) : Prop where
  heap : ∃ y, wd g (heap + 32760) = some y
  input : ∃ y, wd g (D + l + 24) = some y

/-- What lies before a word of the input, or of the heap, that can be read can be read. -/
theorem load_below {g : GuestMem} (F : Flat g) {q p : Nat} {y : UInt64} (h : wd g q = some y) (hq : q + 8 < 2 ^ 41) {w : MemWidth} (e : p + size w ≤ q + 8)
    (r : input ≤ p ∨ (heap ≤ p ∧ q + 8 ≤ input)) : ∃ x, g.load w (.ofNat p) = some x := by
  have a := (load_some F h).1
  have s1 := F.stackSize; have s2 := F.heapSize; have s3 := F.inputSize; have s4 := F.roSize
  have ci : input = 17179869184 := rfl
  have ch : heap = 12884901888 := rfl
  have a7 := a 7 (by decide)
  have sw := size_pos w
  have n7 : (UInt64.ofNat q + UInt64.ofNat 7).toNat = q + 7 := by rw [ofNat_add, lit_toNat (by omega)]
  refine ⟨_, load_word F fun k hk => ?_⟩
  have nk : (UInt64.ofNat p + UInt64.ofNat k).toNat = p + k := by rw [ofNat_add, lit_toNat (by omega)]
  simp only [memOf, inStack, inInput, inHeap, inRo, n7, nk] at a7 ⊢
  omega

/-- What could be read can be read afterwards. -/
theorem Keeps.there {W : List (Nat × Nat)} {g g' : GuestMem} (K : Keeps W g g') (F : Flat g) {w : MemWidth} {a : UInt64} (h : ∃ x, g.load w a = some x) : ∃ x, g'.load w a = some x := by
  obtain ⟨x, h⟩ := h
  have r := (load_some F h).1
  exact ⟨_, load_word K.flat (by unfold Readable; rw [K.rd]; exact r)⟩

/-- What the port is after a deposit of `n` lamports for `back` in slot `now`. -/
def _root_.PanZk.Zkvm.SolanaSquared.Book.Port.sends (P : Port) (back : Dg) (n now : Nat) : Port :=
  ⟨{ P.v with deposits := P.v.deposits ++ [(back, n)], lamports := P.v.lamports + n }, P.sent ++ [P.counts now], P.window, P.gap⟩

/-- The account at `r` is the record of a deposit, the vault's entry `i`: of `n` lamports counted from the slot `from_`, which bring what was deposited to `sum`. In the instruction's data at `D` the lamports are at `a`,
who has them back at `b` and the ledger's account at `to`; the payer's account is at `p` and the program's address at `I`. -/
structure Recorded (g g' : GuestMem) (r p D I a b to i n sum from_ : Nat) : Prop where
  owner : ∀ j, j < 4 → ∃ x, wd g' (r + (aOwner + 8 * j)) = some x ∧ wd g (I + 8 * j) = some x
  len : wd g' (r + aLen) = some (.ofNat depositLen)
  tag : dw g' r 0 = some (Kit.word "SSQDEPST")
  index : ∃ x, dw g' r dIndex = some x ∧ x.toNat = i
  amount : ∃ x, dw g' r dAmount = some x ∧ wd g (D + a) = some x ∧ x.toNat = n
  to : ∀ w o, (w, o) ∈ pieces 50 → ∃ x, g'.load w (.ofNat (r + (aData + (dTo + o)))) = some x ∧ g.load w (.ofNat (D + (to + o))) = some x
  sum : ∃ x, dw g' r dSum = some x ∧ x.toNat = sum
  back : ∀ j, j < 4 → ∃ x, dw g' r (dBack + 8 * j) = some x ∧ wd g (D + (b + 8 * j)) = some x
  payer : ∀ j, j < 4 → ∃ x, dw g' r (dPayer + 8 * j) = some x ∧ wd g (p + (aKey + 8 * j)) = some x
  kind : dw g' r dKind = some (.ofNat kValue)
  /-- What the entry says of its content: the ledger's hash of who has it back, and nothing beside. -/
  data : ∃ x y : Nat → UInt64, (∀ j, j < 4 → dw g' r (dData + 8 * j) = some (x j) ∧ dw g' r (dBack + 8 * j) = some (y j)) ∧ dg4 x = turbo (dg4 y) Dg.zero
  slot : ∃ x, dw g' r dSlot = some x ∧ x.toNat = from_

/-- The account at `r` was nobody's and empty, and its address is the one that the runtime found under this program for three seeds: `SSQDEPST`, the address of the vault at `v`, and the number `i`. -/
structure Placed (S : Runtime) (g : GuestMem) (r v I i : Nat) : Prop where
  nobody : ∀ j, j < 4 → wd g (r + (aOwner + 8 * j)) = some 0
  empty : wd g (r + aLen) = some 0
  address : ∃ u u', S sysFindPda [.ofNat slices, 3, .ofNat I, .ofNat pdaAt, .ofNat bumpAt] u = some (0, u') ∧
    (∀ j, j < 4 → ∃ x, wd g (r + (aKey + 8 * j)) = some x ∧ wd u' (pdaAt + 8 * j) = some x) ∧
    wd u slices = some (.ofNat (nameAt 0)) ∧ wd u (slices + 8) = some 8 ∧ wd u (nameAt 0) = some (Kit.word "SSQDEPST") ∧
    wd u (slices + 16) = some (.ofNat (v + aKey)) ∧ wd u (slices + 24) = some 32 ∧ (∀ j, j < 4 → ∃ x, wd u (v + (aKey + 8 * j)) = some x ∧ wd g (v + (aKey + 8 * j)) = some x) ∧
    wd u (slices + 32) = some (.ofNat eIndex) ∧ wd u (slices + 40) = some 8 ∧ ∃ x, wd u eIndex = some x ∧ x.toNat = i

/-! ## What is read of a run that ends with a deposit -/

def kept_ : List Nat := fields.filter fun o => o != vDeposits && o != vDeposited && o != vNext

/-- The words of the record, by width and place in its account. `cg`, `ck` and `pg` are the numbers of the first words noted of the account made, of the slot and of the permutation. -/
def recordSays (a b to cg ck pg : Nat) : List (MemWidth × Nat × V) :=
  [(.b8, aLen, .new (cg + 2)), (.b8, aData + 0, .lit (Kit.word "SSQDEPST")), (.b8, aData + dIndex, was 2 vDeposits), (.b8, aData + dAmount, .old .b8 rData a),
    (.b8, aData + dSum, .bin .add (was 2 vDeposited) (.old .b8 rData a)), (.b8, aData + dKind, .lit (.ofNat kValue)), (.b8, aData + dSlot, .new ck)] ++
  (List.range 4).map (fun j => (.b8, aOwner + 8 * j, .new (cg + (3 + j)))) ++ (List.range 4).map (fun j => (.b8, aData + (dBack + 8 * j), .old .b8 rData (b + 8 * j))) ++
  (List.range 4).map (fun j => (.b8, aData + (dPayer + 8 * j), .old .b8 1 (aKey + 8 * j))) ++ (List.range 4).map (fun j => (.b8, aData + (dData + 8 * j), .new (pg + j))) ++
  (pieces 50).map fun (w, o) => (w, aData + (dTo + o), if w = .b8 then .old w rData (to + o) else .low w (.low w (.old w rData (to + o))))

def seedSays : List (Nat × V) :=
  [(slices, .lit (.ofNat (nameAt 0))), (slices + 8, .lit 8), (nameAt 0, .lit (Kit.word "SSQDEPST")), (slices + 16, .ptr 2 aKey), (slices + 24, .lit 32), (slices + 32, .lit (.ofNat eIndex)), (slices + 40, .lit 8),
    (eIndex, was 2 vDeposits)]

/-- The lanes before the permutation: a digest, a zero one, and the padding. -/
def laneSays (b i : Nat) : V := if i < 4 then .old .b8 rData (b + 8 * i) else if i = 8 then .lit 0x1F else if i = 16 then .lit 0x8000000000000000 else .lit 0

/-- The write is of the heap or in one of the ranges `W`: a region, where in it, and how many bytes. -/
def Cell.within (W : List (Nat × Nat × Nat)) : Cell → Bool
  | .word w r o _ => r == 0 && decide (o + size w ≤ 32768) || W.any fun x => x.1 == r && decide (x.2.1 ≤ o ∧ o + size w ≤ x.2.1 + x.2.2)
  | .gone r o n => r == 0 && decide (o + n ≤ 32768) || W.any fun x => x.1 == r && decide (x.2.1 ≤ o ∧ o + n ≤ x.2.1 + x.2.2)
  | .tail .. => false

/-- Where a deposit writes, by account: lamports of the payer and the vault, the vault's number and sum of entries with the chain between them, how many are resolved, the slot that the next is counted from, and the record. -/
def depositWrites : List (Nat × Nat × Nat) := [(1, aLamports, 8), (2, aLamports, 8), (2, aData + vDeposits, 48), (2, aData + vResolved, 8), (2, aData + vNext, 8), (3, aOwner, 48 + depositLen)]

/-- What is read of the state before the transfer of a deposit. `pv` is what the payer had when the record was made. -/
def sends (a b to cg ck pg : Nat) (pv : V) (W : List (Nat × Nat × Nat)) (o : Trail) : Bool :=
  let l (w : MemWidth) (r p : Nat) (v : V) : Bool := Sym.look w r p o.at_.sym.cells = some v
  transfers 1 2 (.old .b8 rData a) o.at_ && keeps o.at_.sym 2 kept_ &&
  l .b1 2 (aData + vFrozen) (.old .b1 2 (aData + vFrozen)) && l .b8 2 (aData + vDeposits) (.bin .add (was 2 vDeposits) (.lit 1)) &&
  l .b8 2 (aData + vDeposited) (.bin .add (was 2 vDeposited) (.old .b8 rData a)) && l .b8 2 aLamports (lam 2) && l .b8 1 aLamports (.new (cg + 1)) &&
  (recordSays a b to cg ck pg).all (fun (w, p, v) => l w 3 p v && decide (p + size w ≤ 10328) && (decide (p + size w ≤ 72) || decide (80 ≤ p))) &&
  [⟨.ne, .old .b8 rData a, .lit 0, true⟩, ⟨.le, .old .b8 rData a, .bin .sub most (was 2 vDeposited), true⟩, ⟨.eq, .old .b1 2 (aData + vFrozen), .lit 0, true⟩].all (fun f : Fact => [f] ∈ o.at_.sym.facts) &&
  l .b8 2 (aData + vNext) (.new (ck + 1)) && l .b8 0 (tagAt - heap) (.old .b8 0 (tagAt - heap)) &&
  o.evs.any (fun e => e.act = .count 2 && e.given = ck && e.notes = countNotes 2 && Sym.look .b8 2 (aData + vNext) e.cells = some (was 2 vNext) && Sym.look .b8 2 (aData + vGap) e.cells = some (was 2 vGap)) &&
  o.evs.any (fun e => e.act = .create 1 3 3 depositLen && e.given = cg && e.notes = createNotes 1 3 && seedSays.all (fun (p, v) => Sym.look .b8 0 (p - heap) e.cells = some v) &&
    Sym.look .b8 1 aLamports e.cells = some pv && Sym.look .b8 3 aLen e.cells = some (.old .b8 3 aLen) && (List.range 4).all fun j =>
      Sym.look .b8 2 (aKey + 8 * j) e.cells = some (.old .b8 2 (aKey + 8 * j)) && Sym.look .b8 3 (aKey + 8 * j) e.cells = some (.old .b8 3 (aKey + 8 * j)) &&
      Sym.look .b8 3 (aOwner + 8 * j) e.cells = some (.old .b8 3 (aOwner + 8 * j)) && Sym.look .b8 rProg (8 * j) e.cells = some (.old .b8 rProg (8 * j))) &&
  o.evs.any (fun e => e.act = .permute && e.given = pg && e.notes = permuteNotes && (List.range 25).all fun i => Sym.look .b8 0 (lanes + 8 * i - heap) e.cells = some (laneSays b i)) &&
  o.at_.sym.cells.all (·.within W) && depositWrites.all (W.contains ·)

theorem gone_nil : ∀ (l : List (Dg × Nat)) (i : Nat), gone l i [] = 0
  | [], _ => rfl
  | _ :: l, i => by simp [gone, gone_nil l (i + 1)]

theorem len_le_amt : ∀ {l : List (Dg × Nat)}, (∀ e ∈ l, 0 < e.2) → l.length ≤ amt l
  | [], _ => Nat.zero_le _
  | e :: l, h => by
    have := len_le_amt fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h e List.mem_cons_self
    simp only [amt, List.length_cons, List.map_cons, List.sum_cons] at *; omega

/-- One block of the ledger's hash, of a digest and a zero one. -/
theorem block_ok {g m : GuestMem} (P : Permuted g m) {y : Nat → UInt64}
    (h : ∀ i, i < 25 → lane g i = (if i < 4 then y i else if i = 8 then 0x1F else if i = 16 then 0x8000000000000000 else 0 : UInt64).toBitVec) :
    (⟨lane m 0, lane m 1, lane m 2, lane m 3⟩ : Dg) = turbo (dg4 y) Dg.zero := by
  have start : ∀ i, i < 25 → lane g i = sponge64InitState 0x1f (fun i => ((dg4 y).words ++ Dg.zero.words).getD i 0#64) i := fun i hi => by
    rw [h i hi]
    have all : ∀ i : Fin 25, 8 ≤ i.val → (if i.val < 4 then 0 else if i.val = 8 then 0x1F else if i.val = 16 then 0x8000000000000000 else 0 : UInt64).toBitVec = sponge64PadLimb 0x1f i.val := by decide +kernel
    by_cases c : i < 8
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have := all ⟨i, hi⟩ (by simp only; omega)
      simp only [sponge64InitState, c, ite_false]
      rw [← this]; simp only [show ¬ i < 4 by omega, ite_false]
  have go : ∀ i, i < 25 → lane m i = keccakPRounds 12 12 (sponge64InitState 0x1f fun i => ((dg4 y).words ++ Dg.zero.words).getD i 0#64) i := fun i hi => by
    rw [P i hi]
    have cong : ∀ (k : Nat) {s t : Nat → BitVec 64}, (∀ j, j < 25 → s j = t j) → ∀ j, j < 25 → keccakPRounds 12 k s j = keccakPRounds 12 k t j := fun k => by
      induction k with
      | zero => exact fun e => e
      | succ k ih => intro s t e j _; rw [keccakPRounds_succ, keccakPRounds_succ]; exact Dsig.Compiler.SlabKeccak.keccakRoundBV_congr _ (ih e) j
    exact cong 12 start i hi
  rw [go 0 (by omega), go 1 (by omega), go 2 (by omega), go 3 (by omega)]
  exact (dgAt_four _).symm

variable {M : Type} {H : Comp} {Q : Asked} {N : Native M} {vault : Dg}

/-- **What a deposit is and leaves**: of `n` lamports for `back` in slot `now`, from the payer's account at `p` into the port `P`, whose account is at `v`, with a record at `r`. -/
structure Sent (H : Comp) (Q : Asked) (N : Native M) (vault : Dg) (S : Runtime) (g g' : GuestMem) (p v r D I a b to : Nat) (P : Port) (rent : Nat) (back : Dg) (n now : Nat) : Prop where
  clock : Clock S now
  some_ : 0 < n
  /-- Who has it back is what the instruction says. -/
  holder : ∃ x : Nat → UInt64, (∀ j, j < 4 → wd g (D + (b + 8 * j)) = some (x j)) ∧ dg4 x = back
  /-- It is the model's deposit, and the account is the port's after it. -/
  acts : Acts H Q N vault now P [] (P.sends back n now)
  held : Held (P.sends back n now) rent g' v
  entry : IsEntry (P.sends back n now) g' r P.v.deposits.length
  recorded : Recorded g g' r p D I a b to P.v.deposits.length n (amt P.v.deposits + n) (P.counts now)
  placed : Placed S g r v I P.v.deposits.length
  lamports : ∃ x y, wd g (v + aLamports) = some x ∧ wd g' (v + aLamports) = some y ∧ y.toNat = x.toNat + n

/-- **The slots that the runtime tells are far from the largest word**: an entry made then has a next that the vault's word can say. A slot of Solana takes 0.4 seconds and began at 0, the gap is at most
2^26 slots (`openChecks`), and each entry moves the slot on by one gap at most. -/
def Slots (S : Runtime) (P : Port) : Prop := ∀ now, Clock S now → P.counts now + P.gap < 2 ^ 64

/-! ## Its proof -/

/-- A word that a state on the way answers for, by its address. -/
theorem got {g0 g m : GuestMem} {c D l : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (W : Whole g D l) {ε : Env} (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g)
    {s : Sym} (K : Holds ε (regions c id) s m) {w : MemWidth} {r o a : Nat} {v : V} (hr : r ∈ regions c id) (hb : ε.base r = a) (ho : o + size w ≤ room r)
    (pl : input ≤ a ∧ a + o + size w ≤ D + l + 32 ∨ a = heap) (hl : Sym.look w r o s.cells = some v) : m.load w (.ofNat (a + o)) = some (v.val ε) := by
  have few := B.walked.few; have high := B.walked.high; have low := B.walked.low; have most := B.walked.most; simp only [maxLen] at most
  have ci : input = 17179869184 := rfl
  have cH : heap = 12884901888 := rfl
  obtain ⟨qh, eq_, yh, hh⟩ : ∃ q, q = 12884934648 ∧ ∃ y, wd g q = some y := ⟨_, rfl, W.heap⟩
  obtain ⟨yi, hi⟩ := W.input
  subst hb
  obtain ⟨y, hy⟩ : ∃ y, g.load w (.ofNat (ε.base r + o)) = some y := by
    rcases pl with ⟨h1, h2⟩ | h
    · exact load_below B.flat hi (by omega) (by omega) (.inl (by omega))
    · have : r = 0 := by
        rcases mem_regions.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
        · rfl
        · have : ε.base rData = D := by rw [eb]; rfl
          omega
        · have : ε.base rProg = D + l := by rw [eb]; rfl
          omega
        · have : ε.base (i + 1) = A i := by rw [eb]; exact base_acct (by omega)
          have := B.walked.walk.low i hi; omega
      subst this
      rw [show room 0 = 32768 from rfl] at ho
      exact load_below B.flat hh (by omega) (by omega) (.inr ⟨by omega, by omega⟩)
  exact K.field hr ho hl (by rw [e0]; exact hy)

theorem sent_ok {S : Runtime} (Y : SystemDoes S) {g0 g u g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (W : Whole g D l) (c4 : 4 ≤ c)
    {ε : Env} (eb : ε.base = baseOf A D l) (e0 : ε.g0 = g) {o : Trail} (K : Holds ε (regions c id) o.at_.sym u) (evs : ∀ e ∈ o.evs, e.holds S ε (regions c id))
    (r : Runs S statements o.at_.rest u g') {a b to cg ck pg : Nat} {pv : V} {X : List (Nat × Nat × Nat)} (says : sends a b to cg ck pg pv X o = true) (la : a + 8 ≤ l) (lb : b + 32 ≤ l) (lt : to + 50 ≤ l)
    (sm : l ≤ 60000) {P : Port} {rent : Nat} (hV : Held P rent g (A 1)) (k : Kept' P.v) (pos : ∀ e ∈ P.v.deposits, 0 < e.2) (time : Slots S P) :
    ∃ back n now, Sent H Q N vault S g g' (A 0) (A 1) (A 2) D (D + l) a b to P rent back n now ∧ (∃ x, wd g (D + a) = some x ∧ x.toNat = n) ∧
      (∃ y, wd g' (A 0 + aLamports) = some y ∧ y.toNat + n ≤ (pv.val ε).toNat) ∧
      (∀ x : UInt64, input ≤ x.toNat → (∀ w ∈ X, ¬ (ε.base w.1 + w.2.1 ≤ x.toNat ∧ x.toNat < ε.base w.1 + w.2.1 + w.2.2)) → (memOf g').byte x = (memOf g).byte x) ∧ ∀ t, wd g tagAt = some t → wd g' tagAt = some t := by
  have few := B.walked.few; have high := B.walked.high; have low := B.walked.low
  have ci : input = 17179869184 := rfl
  have cH : heap = 12884901888 := rfl
  have cinf : infosAt = 12884902504 := rfl
  have a1 : aKey = 8 := rfl
  have a2 : aOwner = 40 := rfl
  have a3 : aLamports = 72 := rfl
  have a4 : aLen = 80 := rfl
  have a5 : aData = 88 := rfl
  have gr : growth = 10240 := rfl
  have b0 : ε.base 0 = heap := K.lay.heap
  have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have b3 : ε.base 3 = A 2 := by rw [eb]; exact base_acct (i := 2) (by decide)
  have bd : ε.base rData = D := by rw [eb]; rfl
  have bp : ε.base rProg = D + l := by rw [eb]; rfl
  have m0 : 0 ∈ regions c id := mem_regions.2 (.inl rfl)
  have md : rData ∈ regions c id := mem_regions.2 (.inr (.inl rfl))
  have mp : rProg ∈ regions c id := mem_regions.2 (.inr (.inr (.inl rfl)))
  have mi : ∀ i, i < 4 → i + 1 ∈ regions c id := fun i hi => mem_regions.2 (.inr (.inr (.inr ⟨i, by omega, rfl, rfl⟩)))
  have r1 : room 1 = 10328 := rfl
  have r2 : room 2 = 10328 := rfl
  have r3 : room 3 = 10328 := rfl
  have acc : ∀ i, i < 4 → input ≤ A i ∧ A i + 10328 ≤ D := fun i hi => by
    have h1 := B.walked.walk.low i (by omega); have h2 := B.walked.walk.top i (by omega); simp only [span] at h2; omega
  -- Every word that is looked at is there.
  obtain ⟨qh, eq_, yh, hh⟩ : ∃ q, q = 12884934648 ∧ ∃ y, wd g q = some y := ⟨_, rfl, W.heap⟩
  obtain ⟨yi, hi⟩ := W.input
  have thereH : ∀ {w : MemWidth} {p : Nat}, heap ≤ p → p + size w ≤ heap + 32768 → ∃ x, g.load w (.ofNat p) = some x := fun h1 h2 => load_below B.flat hh (by omega) (by omega) (.inr ⟨h1, by omega⟩)
  have thereI : ∀ {w : MemWidth} {p : Nat}, input ≤ p → p + size w ≤ D + l + 32 → ∃ x, g.load w (.ofNat p) = some x := fun h1 h2 => load_below B.flat hi (by omega) (by omega) (.inl h1)
  have old : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε.base r = a → g.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε = x := fun hb e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0, e]; rfl
  have get : ∀ {s : Sym} {m : GuestMem}, Holds ε (regions c id) s m → ∀ {w : MemWidth} {r o a : Nat} {v : V}, r ∈ regions c id → ε.base r = a → o + size w ≤ room r →
      (input ≤ a ∧ a + o + size w ≤ D + l + 32 ∨ a = heap) → Sym.look w r o s.cells = some v → m.load w (.ofNat (a + o)) = some (v.val ε) := fun K _ _ _ _ _ hr hb ho pl hl => got B W eb e0 K hr hb ho pl hl
  simp only [sends, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true] at says
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨tr, kf⟩, lf⟩, ld⟩, ls⟩, lv⟩, lp⟩, rec⟩, f1, f2, f3⟩, ln⟩, ltag⟩, ⟨clk, hclk, ⟨⟨⟨ck1, ck2⟩, ck3⟩, ck4⟩, ck5⟩⟩, ⟨ec, hec, ⟨⟨⟨⟨⟨⟨ec1, ec2⟩, ec3⟩, seeds⟩, epv⟩, elen⟩, ej⟩⟩⟩, ⟨ep, hep, ⟨⟨ep1, ep2⟩, ep3⟩, lan⟩⟩, wi⟩, wo⟩ := says
  -- The transfer.
  obtain ⟨⟨xp, xv, mv1, mv2, mv3, mv4, mv5, mv6⟩, KT⟩ := transfer_ok Y K r tr m0 (mi 0 (by decide)) (mi 1 (by decide)) (by decide) (by decide) (by decide) (by rw [b1]; exact (acc 0 (by decide)).1) (by rw [b2]; exact (acc 1 (by decide)).1)
  rw [b1, b2] at KT; rw [b1] at mv1 mv5; rw [b2] at mv2 mv6
  have ap := fun i j (hi : i < 4) (hj : j < 4) (ne : i ≠ j) => K.lay.apart (i + 1) (mi i hi) (j + 1) (mi j hj) (by omega) (by omega)
  have ext : ∀ i, i < 4 → 10328 ≤ ε.ext (i + 1) := fun i hi => by have := K.lay.wide (i + 1) (mi i hi); rwa [show room (i + 1) = 10328 by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl] at this
  have x1 := ext 0 (by decide); have x2 := ext 1 (by decide); have x3 := ext 2 (by decide)
  have p12 := ap 0 1 (by decide) (by decide) (by decide); have p13 := ap 0 2 (by decide) (by decide) (by decide); have p23 := ap 1 2 (by decide) (by decide) (by decide)
  simp only [Nat.zero_add, Nat.reduceAdd, b1, b2, b3] at x1 x2 x3 p12 p13 p23
  have q0 := acc 0 (by decide); have q1 := acc 1 (by decide); have q2 := acc 2 (by decide)
  -- A word of the vault or the record at the end.
  have after : ∀ {w : MemWidth} {i p : Nat} {v : V}, i = 1 ∨ i = 2 → p + size w ≤ 10328 → p + size w ≤ 72 ∨ 80 ≤ p → Sym.look w (i + 1) p o.at_.sym.cells = some v → g'.load w (.ofNat (A i + p)) = some (v.val ε) := by
    intro w i p v hi h1 h2 hl
    have qi := acc i (by omega)
    rw [KT.load K.flat ?_]
    · refine get K (mi i (by omega)) (by rw [eb]; exact base_acct (by omega)) ?_ (.inl ⟨qi.1, by omega⟩) hl
      rcases hi with rfl | rfl <;> exact h1
    · intro w hw
      rw [lit_toNat (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hi with rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> simp only <;> omega
  -- The amount, and who has it back.
  obtain ⟨am, ham⟩ : ∃ x, wd g (D + a) = some x := thereI (w := .b8) (by omega) (by simp only [size]; omega)
  have va : (V.old .b8 rData a).val ε = am := old bd ham
  have backs : ∀ j, ∃ x, j < 4 → wd g (D + (b + 8 * j)) = some x := fun j => by
    by_cases hj : j < 4
    · obtain ⟨x, hx⟩ := thereI (w := .b8) (p := D + (b + 8 * j)) (by omega) (by simp only [size]; omega); exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hj⟩
  let xb : Nat → UInt64 := fun j => (backs j).choose
  have hb : ∀ j, j < 4 → wd g (D + (b + 8 * j)) = some (xb j) := fun j hj => (backs j).choose_spec hj
  have vb : ∀ j, j < 4 → (V.old .b8 rData (b + 8 * j)).val ε = xb j := fun j hj => old bd (hb j hj)
  -- The vault before.
  obtain ⟨dv, d1, d2⟩ := hV.made
  obtain ⟨sv, s1, s2⟩ := hV.sum
  obtain ⟨lv0, l1, l2⟩ := hV.lamports
  have vd : (was 2 vDeposits).val ε = dv := old b2 d1
  have vs : (was 2 vDeposited).val ε = sv := old b2 s1
  have vl : (lam 2).val ε = lv0 := old b2 l1
  have g1 := K.fact f1; have g2 := K.fact f2; have g3 := K.fact f3
  have big : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have := sv.toNat_lt; have := am.toNat_lt; have := dv.toNat_lt
  simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at g2
  rw [va, show (V.bin .sub most (was 2 vDeposited)).val ε = 0xffffffffffffffff - sv by show _ - V.val ε _ = _; rw [vs]; rfl, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, big]; omega), big] at g2
  have npos : 0 < am.toNat := by
    simp only [Fact.holds, evalJcc64, bne_iff_ne] at g1
    rw [va] at g1
    exact Nat.pos_of_ne_zero fun e => g1 (UInt64.toNat_inj.mp e)
  have live : P.v.frozen = false := by
    have z := hV.frozen
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at g3
    rw [old b2 z] at g3
    cases y : P.v.frozen with
    | false => rfl
    | true => rw [y] at g3; exact absurd (show (1 : UInt64) = 0 from g3) (by decide)
  have rn := (k.live live).1
  have ll := len_le_amt pos
  have sum' : (sv + am).toNat = amt P.v.deposits + am.toNat := by rw [UInt64.toNat_add]; omega
  have made' : (dv + 1).toNat = P.v.deposits.length + 1 := by rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]; omega
  -- The slot.
  have cF : eFrom = 12884903984 := rfl
  obtain ⟨now, fr, yn, clock, hfrom, fr1, vn, yn1⟩ : ∃ (now : Nat) (fr yn : UInt64), Clock S now ∧ ε.gave ck = fr ∧ fr.toNat = P.counts now ∧ ε.gave (ck + 1) = yn ∧ yn.toNat = P.counts now + P.gap := by
    obtain ⟨gc, mc, Hc, Cn, nn⟩ := evs clk hclk
    rw [ck1] at Cn
    change Counted S (ε.base 2) gc mc at Cn
    rw [b2] at Cn
    rw [ck3, ck2] at nn
    obtain ⟨t, nx, gp, f, y, ⟨u', hs, ht⟩, h1, h2, ⟨h3, h4⟩, h5, h6⟩ := Cn
    have rd : ∀ {q : Nat}, aData + q + 8 ≤ 10328 → Sym.look .b8 2 (aData + q) clk.cells = some (was 2 q) → ∃ x, wd gc (A 1 + (aData + q)) = some x ∧ dw g (A 1) q = some x := fun {q} hq hl => by
      obtain ⟨x, hx⟩ := thereI (w := .b8) (p := A 1 + (aData + q)) (by omega) (by simp only [size]; omega)
      have := get Hc (w := .b8) (mi 1 (by decide)) b2 (by rw [show room (1 + 1) = 10328 from r2]; exact hq) (.inl ⟨q1.1, by simp only [size]; omega⟩) hl
      rw [show (was 2 q).val ε = x from old b2 hx] at this; exact ⟨x, this, hx⟩
    obtain ⟨x, e1, e2⟩ := rd (q := vNext) (by decide) ck4
    rw [h1] at e1; cases e1
    obtain ⟨x, e1, e3⟩ := rd (q := vGap) (by decide) ck5
    rw [h2] at e1; cases e1
    obtain ⟨x, n1, n2⟩ := hV.next
    rw [e2] at n1; cases n1
    obtain ⟨x, n3, n4⟩ := hV.gap
    rw [e3] at n3; cases n3
    have cl : Clock S t.toNat := ⟨gc, u', t, hs, ht, rfl⟩
    have := time _ cl
    refine ⟨t.toNat, f, y, cl, ?_, by rw [n2, h4], ?_, by rw [n2] at this ⊢; omega⟩
    · refine (nn 0 0 (eFrom - heap) rfl).trans ?_
      rw [show ε.at_ 0 (eFrom - heap) = .ofNat eFrom by show UInt64.ofNat (ε.base 0 + _) = _; rw [b0]; exact congrArg _ (by omega), show mc.load .b8 (.ofNat eFrom) = some f from h3]; rfl
    · refine (nn 1 2 (aData + vNext) rfl).trans ?_
      rw [show ε.at_ 2 (aData + vNext) = .ofNat (A 1 + (aData + vNext)) by show UInt64.ofNat (ε.base 2 + _) = _; rw [b2], show mc.load .b8 _ = some y from h5]; rfl
  -- The account made.
  obtain ⟨ge, me, He, Cr, ne⟩ := evs ec hec
  rw [ec1] at Cr
  change Created S (ε.base 1) (ε.base 3) (ε.base rProg) 3 depositLen ge me at Cr
  rw [b1, b3, bp] at Cr
  rw [ec3, ec2] at ne
  have note : ∀ {j r o a : Nat} {x : UInt64}, (createNotes 1 3)[j]? = some (r, o) → ε.base r = a → wd me (a + o) = some x → (V.new (cg + j)).val ε = x := fun h hb e => by
    subst hb; refine (ne _ _ _ h).trans ?_
    rw [show me.load .b8 (ε.at_ _ _) = some _ from e]; rfl
  have ge_ : ∀ {i p : Nat} {v : V}, i < 4 → p + 8 ≤ 10328 → Sym.look .b8 (i + 1) p ec.cells = some v → wd ge (A i + p) = some (v.val ε) := fun {i p v} hi h1 hl => by
    have qi := acc i hi
    exact get He (w := .b8) (mi i hi) (by rw [eb]; exact base_acct (by omega)) (by rw [show room (i + 1) = 10328 by unfold room; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl]; exact h1)
      (.inl ⟨qi.1, by simp only [size]; omega⟩) hl
  have was_ : ∀ {i p : Nat}, i < 4 → p + 8 ≤ 10328 → Sym.look .b8 (i + 1) p ec.cells = some (.old .b8 (i + 1) p) → wd ge (A i + p) = wd g (A i + p) := fun {i p} hi h1 hl => by
    have qi := acc i hi
    obtain ⟨x, hx⟩ := thereI (w := .b8) (p := A i + p) (by omega) (by simp only [size]; omega)
    rw [ge_ hi h1 hl, old (by rw [eb]; exact base_acct (by omega)) hx]; exact hx.symm
  have geH : ∀ {p : Nat} {v : V}, heap ≤ p → p + 8 ≤ heap + 32768 → Sym.look .b8 0 (p - heap) ec.cells = some v → wd ge p = some (v.val ε) := fun {p v} h1 h2 hl => by
    have := get He (w := .b8) m0 b0 (by rw [show room 0 = 32768 from rfl]; simp only [size]; omega) (.inr rfl) hl
    rwa [show heap + (p - heap) = p by omega] at this
  have prog : ∀ j, j < 4 → ∃ x, wd ge (D + l + 8 * j) = some x ∧ wd g (D + l + 8 * j) = some x := fun j hj => by
    obtain ⟨x, hx⟩ := thereI (w := .b8) (p := D + l + 8 * j) (by omega) (by simp only [size]; omega)
    have := get He (w := .b8) mp bp (by rw [show room rProg = 65536 from rfl]; simp only [size]; omega) (.inl ⟨by omega, by simp only [size]; omega⟩) (ej j hj).2
    rw [old bp hx] at this; exact ⟨x, this, hx⟩
  -- What the payer had, and has.
  have payer : ∃ y, wd g' (A 0 + aLamports) = some y ∧ y.toNat + am.toNat ≤ (pv.val ε).toNat := by
    have h0 := ge_ (i := 0) (by decide) (by decide) epv
    have h1 := get K (w := .b8) (mi 0 (by decide)) b1 (by decide) (.inl ⟨q0.1, by simp only [size]; omega⟩) lp
    rw [show u.load .b8 (.ofNat (A 0 + aLamports)) = some xp from mv1] at h1
    have h1 := Option.some.inj h1
    rw [va] at mv3 mv5
    refine ⟨_, mv5, ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr mv3)]
    rcases Cr.paid with ⟨m, x, y, c1, c2, c3, c4, c5, c6⟩ | ⟨c1, -⟩
    · rw [note (j := 1) rfl b1 c5] at h1
      rw [h0] at c1; cases c1
      rw [h1] at mv3 ⊢
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr c3)] at mv3 ⊢; omega
    · rw [h0] at c1
      rw [note (j := 1) rfl b1 c1] at h1
      rw [h1] at mv3 ⊢; omega
  -- The record's words.
  have rw_ : ∀ {w : MemWidth} {p : Nat} {v : V}, (w, p, v) ∈ recordSays a b to cg ck pg → g'.load w (.ofNat (A 2 + p)) = some (v.val ε) := fun {w p v} hm => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := rec _ hm
    exact after (.inr rfl) h2 h3 h1
  have grp : ∀ {j : Nat} {f : Nat → MemWidth × Nat × V} {x : MemWidth × Nat × V}, j < 4 → f j = x → x ∈ (List.range 4).map f := fun hj e => List.mem_map.2 ⟨_, List.mem_range.2 hj, e⟩
  have wBack : ∀ j, j < 4 → dw g' (A 2) (dBack + 8 * j) = some (xb j) := fun j hj => by
    have := rw_ (w := .b8) (p := aData + (dBack + 8 * j)) (v := .old .b8 rData (b + 8 * j)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (grp hj rfl)))))
    rw [vb j hj] at this; exact this
  have wAmount : dw g' (A 2) dAmount = some am := by
    have := rw_ (w := .b8) (p := aData + dAmount) (v := .old .b8 rData a) (by
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? (i := 3) rfl)))))); rw [va] at this; exact this
  have head : ∀ {i : Nat} {w : MemWidth} {p : Nat} {v : V}, ([(.b8, aLen, .new (cg + 2)), (.b8, aData + 0, .lit (Kit.word "SSQDEPST")), (.b8, aData + dIndex, was 2 vDeposits), (.b8, aData + dAmount, .old .b8 rData a),
      (.b8, aData + dSum, .bin .add (was 2 vDeposited) (.old .b8 rData a)), (.b8, aData + dKind, .lit (.ofNat kValue)), (.b8, aData + dSlot, .new ck)] : List (MemWidth × Nat × V))[i]? = some (w, p, v) →
      g'.load w (.ofNat (A 2 + p)) = some (v.val ε) := fun h => rw_ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? h))))))
  have wData : ∀ j, j < 4 → dw g' (A 2) (dData + 8 * j) = some (ε.gave (pg + j)) := fun j hj =>
    rw_ (w := .b8) (p := aData + (dData + 8 * j)) (v := .new (pg + j)) (List.mem_append_left _ (List.mem_append_right _ (grp hj rfl)))
  -- The digest.
  have digest : dg4 (fun j => ε.gave (pg + j)) = turbo (dg4 xb) Dg.zero := by
    obtain ⟨gp, mp', Hp, Pd, np⟩ := evs ep hep
    rw [ep1] at Pd; rw [ep3, ep2] at np
    have cl : lanes = 12884903088 := rfl
    have h := block_ok (y := xb) Pd fun i hi => by
      have := get Hp (w := .b8) m0 b0 (by rw [show room 0 = 32768 from rfl]; simp only [size]; omega) (.inr rfl) (lan i hi)
      rw [show heap + (lanes + 8 * i - heap) = lanes + 8 * i by omega] at this
      unfold lane; rw [show wd gp (lanes + 8 * i) = _ from this]
      refine congrArg UInt64.toBitVec (show (laneSays b i).val ε = _ from ?_)
      unfold laneSays
      split
      · rename_i h4; exact vb i h4
      · split
        · rfl
        · split <;> rfl
    rw [← h]
    have w4 : ∀ j, j < 4 → (ε.gave (pg + j)).toBitVec = lane mp' j := fun j hj => by
      rw [np j 0 (lanes - heap + 8 * j) (by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl)]
      unfold lane wd
      rw [show ε.at_ 0 (lanes - heap + 8 * j) = .ofNat (lanes + 8 * j) by show UInt64.ofNat (ε.base 0 + _) = _; rw [b0]; exact congrArg _ (by omega)]
    unfold dg4; rw [w4 0 (by decide), w4 1 (by decide), w4 2 (by decide), w4 3 (by decide)]
  have wIndex : dw g' (A 2) dIndex = some dv := (head (i := 2) rfl).trans (congrArg some vd)
  have wSlot : dw g' (A 2) dSlot = some fr := (head (i := 6) rfl).trans (congrArg some hfrom)
  have entry : P.v.deposits.length ∉ P.v.reclaimed := by rw [rn]; exact List.not_mem_nil
  refine ⟨dg4 xb, am.toNat, now, ⟨clock, npos, ⟨xb, hb, rfl⟩, .send P _ _ live, ?_, ⟨⟨xb, am.toNat, List.getElem?_concat_length, wBack, am, wAmount, rfl⟩, entry⟩, ?_, ?_, ?_⟩, ⟨am, ham, rfl⟩, payer, ?_, fun t ht => ?_⟩
  · -- The vault.
    have wv : ∀ {p : Nat} {v : V}, p + 8 ≤ 10328 → p + 8 ≤ 72 ∨ 80 ≤ p → Sym.look .b8 2 p o.at_.sym.cells = some v → wd g' (A 1 + p) = some (v.val ε) := fun h1 h2 hl => after (w := .b8) (i := 1) (.inl rfl) h1 h2 hl
    have kw : ∀ o' ∈ kept_, ∀ x, dw g (A 1) o' = some x → dw g' (A 1) o' = some x := fun o' ho x e => by
      have := List.all_eq_true.mp kf o' ho
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      have h := wv (p := aData + o') this.2 (by omega) this.1
      rw [show (was 2 o').val ε = x from old b2 e] at h; exact h
    have go : ∀ {o' : Nat}, o' ∈ kept_ → ∀ {p : UInt64 → Prop}, (∃ x, dw g (A 1) o' = some x ∧ p x) → ∃ x, dw g' (A 1) o' = some x ∧ p x := fun ho _ ⟨x, e, q⟩ => ⟨x, kw _ ho x e, q⟩
    refine ⟨?_, ⟨dv + 1, (wv (by decide) (by decide) ld).trans (congrArg some (by show V.val ε _ + 1 = _; rw [vd])), by rw [made']; simp [Port.sends]⟩,
      ⟨sv + am, (wv (by decide) (by decide) ls).trans (congrArg some (by show V.val ε _ + V.val ε _ = _; rw [vs, va])), by rw [sum']; simp [Port.sends, amt]⟩,
      go (by decide) hV.inbox, go (by decide) ?_, go (by decide) hV.exited, go (by decide) ?_, go (by decide) hV.escaped, go (by decide) hV.settled, go (by decide) hV.lease, go (by decide) hV.wind,
      go (by decide) hV.window, go (by decide) hV.gap, ⟨yn, (wv (by decide) (by decide) ln).trans (congrArg some vn), fun t => ?_⟩, ?_, ?_⟩
    · have z := hV.frozen
      exact (after (w := .b1) (i := 1) (.inl rfl) (by decide) (by decide) lf).trans (congrArg some (old b2 z))
    · obtain ⟨x, h1, h2⟩ := hV.taken
      refine ⟨x, h1, h2.trans ?_⟩
      show amt (P.v.deposits.take P.v.inbox) = amt ((P.v.deposits ++ _).take P.v.inbox)
      rw [List.take_append_of_le_length k.inbox]
    · obtain ⟨x, h1, h2⟩ := hV.reclaimed
      refine ⟨x, h1, h2.trans ?_⟩
      show gone _ _ P.v.reclaimed = gone _ _ P.v.reclaimed
      rw [rn, gone_nil, gone_nil]
    · rw [yn1]; simp [Port.counts, Port.sends]
    · obtain ⟨x, hx, e⟩ := hV.root
      have : ∀ i, i < 4 → vState + 8 * i ∈ kept_ := by decide
      exact ⟨x, fun i hi => kw _ (this i hi) _ (hx i hi), e⟩
    · have h := get K (w := .b8) (mi 1 (by decide)) b2 (by decide) (.inl ⟨q1.1, by simp only [size]; omega⟩) lv
      rw [show u.load .b8 (.ofNat (A 1 + aLamports)) = some xv from mv2, vl] at h
      cases h; rw [va] at mv4 mv6
      exact ⟨_, mv6, by rw [UInt64.toNat_add]; show _ = rent + (P.v.lamports + am.toNat); omega⟩
  · -- The record.
    refine ⟨fun j hj => ?_, ?_, head (i := 1) rfl, ⟨dv, wIndex, d2⟩, ⟨am, wAmount, ham, rfl⟩, fun w o' hw => ?_, ⟨sv + am, (head (i := 4) rfl).trans (congrArg some (by show V.val ε _ + V.val ε _ = _; rw [vs, va])), by rw [sum', ]⟩,
      fun j hj => ⟨xb j, wBack j hj, hb j hj⟩, fun j hj => ?_, head (i := 5) rfl, ⟨_, xb, fun j hj => ⟨wData j hj, wBack j hj⟩, digest⟩, ⟨fr, wSlot, fr1⟩⟩
    · obtain ⟨x, h1, h2⟩ := prog j hj
      have h := rw_ (w := .b8) (p := aOwner + 8 * j) (v := .new (cg + (3 + j))) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (grp hj rfl))))))
      rw [note (j := 3 + j) (r := 3) (o := aOwner + 8 * j) (by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl) b3 (Cr.now.owner j hj)] at h
      rw [h1] at h
      exact ⟨x, h, h2⟩
    · have h := head (i := 0) rfl
      rw [note (j := 2) rfl b3 Cr.now.len] at h; exact h
    · have hm := rw_ (List.mem_append_right _ (List.mem_map.2 ⟨(w, o'), hw, rfl⟩))
      have ho : o' + size w ≤ 50 ∧ (w = .b8 ∨ w = .b2) := by
        have : ∀ x ∈ pieces 50, x.2 + size x.1 ≤ 50 ∧ (x.1 = .b8 ∨ x.1 = .b2) := by decide
        exact this _ hw
      obtain ⟨x, hx⟩ := thereI (w := w) (p := D + (to + o')) (by omega) (by omega)
      refine ⟨x, hm.trans (congrArg some ?_), hx⟩
      split
      · exact old bd hx
      · rename_i n8
        have w2 : w = .b2 := by rcases ho.2 with e | e; exact absurd e n8; exact e
        subst w2
        show lowOf .b2 (lowOf .b2 (V.val ε _)) = x
        rw [old bd hx, (load_some B.flat hx).2, low_word _ _ (.inl rfl), low_word _ _ (.inl rfl)]
    · obtain ⟨x, hx⟩ := thereI (w := .b8) (p := A 0 + (aKey + 8 * j)) (by omega) (by simp only [size]; omega)
      have h := rw_ (w := .b8) (p := aData + (dPayer + 8 * j)) (v := .old .b8 1 (aKey + 8 * j)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (grp hj rfl))))
      rw [old b1 hx] at h; exact ⟨x, h, hx⟩
  · -- Where it is.
    have sd : ∀ {i p : Nat} {v : V}, seedSays[i]? = some (p, v) → heap ≤ p ∧ p + 8 ≤ heap + 32768 → wd ge p = some (v.val ε) := fun {i p v} h h' => by
      have hs := seeds (p, v) (List.mem_of_getElem? h)
      exact geH (p := p) (v := v) h'.1 h'.2 hs
    have e3 : ∀ {p : Nat}, p + 8 ≤ 10328 → Sym.look .b8 3 p ec.cells = some (.old .b8 3 p) → wd ge (A 2 + p) = wd g (A 2 + p) := fun {p} h1 h2 => was_ (i := 2) (p := p) (by decide) h1 h2
    obtain ⟨u1, fnd, key⟩ := Cr.address
    refine ⟨fun j hj => ?_, ?_, ge, u1, fnd, fun j hj => ?_, sd (i := 0) rfl (by decide), sd (i := 1) rfl (by decide), sd (i := 2) rfl (by decide), ?_, sd (i := 4) rfl (by decide), fun j hj => ?_,
      sd (i := 5) rfl (by decide), sd (i := 6) rfl (by decide), dv, (sd (i := 7) rfl (by decide)).trans (congrArg some vd), d2⟩
    · rw [← e3 (by omega) (ej j hj).1.2]; exact Cr.nobody j hj
    · rw [← e3 (by decide) elen]; exact Cr.empty
    · obtain ⟨x, h1, h2⟩ := key j hj
      exact ⟨x, by rw [← e3 (by omega) (ej j hj).1.1.2]; exact h1, h2⟩
    · have h := sd (i := 3) rfl (by decide)
      rw [show (V.ptr 2 aKey).val ε = .ofNat (ε.base 2 + aKey) from rfl, b2] at h; exact h
    · obtain ⟨x, hx⟩ := thereI (w := .b8) (p := A 1 + (aKey + 8 * j)) (by omega) (by simp only [size]; omega)
      exact ⟨x, by rw [was_ (i := 1) (by decide) (by omega) (ej j hj).1.1.1]; exact hx, hx⟩
  · have h := get K (w := .b8) (mi 1 (by decide)) b2 (by decide) (.inl ⟨q1.1, by simp only [size]; omega⟩) lv
    rw [show u.load .b8 (.ofNat (A 1 + aLamports)) = some xv from mv2, vl] at h
    cases h; rw [va] at mv4 mv6
    exact ⟨_, _, l1, mv6, by rw [UInt64.toNat_add]; omega⟩
  · -- All else.
    intro x hx away
    have inX : ∀ w ∈ depositWrites, ¬ (ε.base w.1 + w.2.1 ≤ x.toNat ∧ x.toNat < ε.base w.1 + w.2.1 + w.2.2) := fun w hw => away w (by simpa using wo w hw)
    have i1 := inX (1, aLamports, 8) (by decide); have i2 := inX (2, aLamports, 8) (by decide)
    simp only [b1, b2] at i1 i2
    rw [KT.byte x fun ⟨w, hw, h1, h2⟩ => ?_]
    · have fr := K.frame.byte x
      rw [e0] at fr
      refine fr fun ⟨w, hw, h1, h2⟩ => ?_
      obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hw
      have hr := K.lay.small 0 m0
      have q := wi cl hc
      have hp : ∀ {q o n : Nat}, cl.range ε.base ε.ext = (ε.base q + o, n) → (q == 0 && decide (o + n ≤ 32768) || X.any fun x => x.1 == q && decide (x.2.1 ≤ o ∧ o + n ≤ x.2.1 + x.2.2)) = true → False := by
        intro q o n e t
        rw [e] at h1 h2; dsimp only at h1 h2
        simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
        rcases t with ⟨rfl, _⟩ | ⟨y, hy, rfl, h3, h4⟩
        · rw [b0] at h1 h2; omega
        · exact away y hy ⟨by omega, by omega⟩
      cases cl with
      | word => exact hp rfl q
      | gone => exact hp rfl q
      | tail => cases q
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp only at h1 h2 <;> omega
  · have ct : tagAt = 12884903064 := rfl
    rw [KT.wd K.flat (by omega) fun w hw => ?_]
    · exact tag_kept K m0 ltag (by rw [e0]; exact ht)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp only <;> omega

/-! ## The two handlers -/

/-- A handler run on symbols, and each state it comes to is as `says`. -/
def allSay (c : Nat) (h : Stm) (says : Trail → Bool) : Bool :=
  match goes (regions c id) 1000 40 ⟨⟨start c id, [], [h]⟩, []⟩ with
  | some l => l.all says
  | none => false

theorem ran_through {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {g0 g g' : GuestMem} {c D l : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (d : ∀ i j, i < c → j < c → i ≠ j → A i ≠ A j)
    {h : Stm} {says : Trail → Bool} (e : allSay c h says = true) (r : Runs S statements [h] g g') : ∃ o ε u, says o = true ∧ ε.base = baseOf A D l ∧ ε.ext = extOf L ∧ ε.g0 = g ∧ Holds ε (regions c id) o.at_.sym u ∧
      (∀ x ∈ o.at_.log, x.holds S ε (regions c id)) ∧ (∀ x ∈ o.evs, x.holds S ε (regions c id)) ∧ Runs S statements o.at_.rest u g' := by
  unfold allSay at e
  split at e
  · rename_i os ho
    obtain ⟨o, hm, ε, u, e1, e2, e3, K, l1, l2, r⟩ := goes_sound T Y 40 ho (start_holds B.flat B.walked (same_self d)) (start_long B.walked) (fun r hr h1 h2 => by
      rcases mem_regions.1 hr with rfl | rfl | rfl | ⟨i, hi, -, rfl⟩
      · omega
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · have := B.walked.walk.low i hi
        show input ≤ baseOf A D l (i + 1); rw [base_acct (by omega)]; omega) (fun _ h => by cases h) (fun _ h => by cases h) r
    exact ⟨o, ε, u, List.all_eq_true.mp e o hm, e1, e2, e3, K, l1, l2, r⟩
  · cases e

/-- The places that a handler wrote, in the accounts as they are given. -/
def Untouched (g g' : GuestMem) (A : Nat → Nat) (W : List (Nat × Nat × Nat)) : Prop :=
  ∀ x : UInt64, input ≤ x.toNat → (∀ w ∈ W, ¬ (A (w.1 - 1) + w.2.1 ≤ x.toNat ∧ x.toNat < A (w.1 - 1) + w.2.1 + w.2.2)) → (memOf g').byte x = (memOf g).byte x

def depositSays (o : Trail) : Bool :=
  [⟨.eq, .old .b8 0 (lenAt - heap), .lit 59, true⟩, ⟨.eq, .old .b8 0 (lenAt - heap), .lit 91, true⟩] ∈ o.at_.sym.facts &&
  [(4, 11), (8, 15)].any fun (cg, ck) => o.at_.sym.given == ck + 2 && (
    ([⟨.ne, .old .b8 0 (lenAt - heap), .lit 91, false⟩] ∈ o.at_.sym.facts && sends 1 59 9 cg ck 0 (lam 1) depositWrites o) ||
    ([⟨.ne, .old .b8 0 (lenAt - heap), .lit 91, true⟩] ∈ o.at_.sym.facts && sends 1 9 9 cg ck 0 (lam 1) depositWrites o))

theorem deposit_runs : allSay 4 Life.deposit depositSays = true := by decide +kernel

/-- **A deposit that goes through is the model's** (`Acts.send`), in the slot that the runtime told; its waiting is counted from the slot that the model says (`Port.counts`), which is in the record. The lamports are those the instruction says, from its second byte on; they go from the payer, the first
account, to the vault, the second, which is the port's before and after. The third account was nobody's and is the record of the entry, at the address of its number. Who has the lamports back from a
frozen vault is the last 32 bytes of the instruction where it has 91, and else the address the entry is for. No other byte of the input is written.

The four accounts are different, the port is one that the model leads to (`Kept'`), its entries are each of some lamports, as this one is, and the slots are as `Slots` says. -/
theorem deposit_acts {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l) (W : Whole g D l)
    (h : Life.deposit.eval S statements (n + 1) d g = .ok g') (four : ∀ i j, i < 4 → j < 4 → i ≠ j → A i ≠ A j) {P : Port} {rent : Nat} (hV : Held P rent g (A 1)) (k : Kept' P.v)
    (pos : ∀ e ∈ P.v.deposits, 0 < e.2) (time : Slots S P) :
    c = 4 ∧ (l = 59 ∨ l = 91) ∧ ∃ back m now, Sent H Q N vault S g g' (A 0) (A 1) (A 2) D (D + l) 1 (if l = 91 then 59 else 9) 9 P rent back m now ∧
      (∃ x, wd g (D + 1) = some x ∧ x.toNat = m) ∧ (∃ x y, wd g (A 0 + aLamports) = some x ∧ wd g' (A 0 + aLamports) = some y ∧ y.toNat + m ≤ x.toNat) ∧ Untouched g g' A depositWrites ∧
      ∀ t, wd g tagAt = some t → wd g' tagAt = some t := by
  have c4 : c = 4 := count_first (N := 4) B (by decide) h
  subst c4
  refine ⟨rfl, ?_⟩
  obtain ⟨o, ε, u, says, eb, -, e0, K, -, evs, r⟩ := ran_through T Y B four deposit_runs (Runs.one h)
  have b0 : ε.base 0 = heap := by rw [eb]; rfl
  have most := B.walked.most; simp only [maxLen] at most
  have vl : (V.old .b8 0 (lenAt - heap)).val ε = .ofNat l := by
    show (ε.g0.load .b8 (.ofNat (ε.base 0 + _))).getD 0 = _
    rw [b0, e0, show heap + (lenAt - heap) = lenAt from rfl, show g.load .b8 (.ofNat lenAt) = _ from B.walked.long]; rfl
  have num : ∀ m, m < 2 ^ 64 → (UInt64.ofNat l = .ofNat m ↔ l = m) := fun m hm => ⟨fun e => by
    have := congrArg UInt64.toNat e; rwa [lit_toNat (by omega), lit_toNat hm] at this, fun e => by rw [e]⟩
  simp only [depositSays, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true] at says
  obtain ⟨two, ⟨cg, ck⟩, -, -, says⟩ := says
  have l2 : l = 59 ∨ l = 91 := by
    obtain ⟨f, hf, z⟩ := K.facts _ two
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> simp only [Fact.holds, evalJcc64, beq_iff_eq] at z <;> rw [vl] at z
    · exact .inl ((num 59 (by decide)).1 z)
    · exact .inr ((num 91 (by decide)).1 z)
  refine ⟨l2, ?_⟩
  have low := B.walked.walk.low 0 (by decide); have top := B.walked.walk.top 0 (by decide); simp only [span] at top
  have gr : growth = 10240 := rfl
  have a5 : aData = 88 := rfl
  have a3 : aLamports = 72 := rfl
  have hD := B.walked.high; have hD' := B.walked.low
  have ci : input = 17179869184 := rfl
  obtain ⟨yi, hi⟩ := W.input
  obtain ⟨x0, hx0⟩ : ∃ x, wd g (A 0 + aLamports) = some x := load_below B.flat (w := .b8) hi (by omega) (by simp only [size]; omega) (.inl (by omega))
  have v0 : (lam 1).val ε = x0 := by
    show (ε.g0.load .b8 (.ofNat (ε.base 1 + _))).getD 0 = _
    rw [eb, base_acct (i := 0) (by decide), e0, show g.load .b8 _ = some x0 from hx0]; rfl
  have un : ∀ {b : Nat}, sends 1 b 9 cg ck 0 (lam 1) depositWrites o = true → b + 32 ≤ l → ∃ back m now, Sent H Q N vault S g g' (A 0) (A 1) (A 2) D (D + l) 1 b 9 P rent back m now ∧
      (∃ x, wd g (D + 1) = some x ∧ x.toNat = m) ∧ (∃ x y, wd g (A 0 + aLamports) = some x ∧ wd g' (A 0 + aLamports) = some y ∧ y.toNat + m ≤ x.toNat) ∧ Untouched g g' A depositWrites ∧
      ∀ t, wd g tagAt = some t → wd g' tagAt = some t := by
    intro b sy hb
    obtain ⟨back, m, now, s, am, ⟨y, h1, h2⟩, un, tag⟩ := sent_ok (H := H) (Q := Q) (N := N) (vault := vault) Y B W (by decide) eb e0 K evs r sy (by omega) hb (by omega) (by omega) hV k pos time
    refine ⟨back, m, now, s, am, ⟨x0, y, hx0, h1, by rw [v0] at h2; exact h2⟩, fun x hx away => un x hx fun w hw => ?_, tag⟩
    have := away w hw
    rw [eb]
    have hr : w.1 = (w.1 - 1) + 1 ∧ w.1 - 1 < 32 := by
      have : ∀ w ∈ depositWrites, w.1 = (w.1 - 1) + 1 ∧ w.1 - 1 < 32 := by decide
      exact this w hw
    rw [show baseOf A D l w.1 = A (w.1 - 1) by rw [hr.1]; exact base_acct hr.2]; exact this
  rcases says with ⟨f, sy⟩ | ⟨f, sy⟩
  · have z := K.fact f
    simp only [Fact.holds, evalJcc64, bne_eq_false_iff_eq] at z
    rw [vl] at z
    have e : l = 91 := (num 91 (by decide)).1 z
    rw [ite_eq_left e]; exact un sy (by omega)
  · have z := K.fact f
    simp only [Fact.holds, evalJcc64, bne_iff_ne] at z
    rw [vl] at z
    have e : l ≠ 91 := fun e => z ((num 91 (by decide)).2 e)
    rw [ite_eq_right e]; exact un sy (by omega)


/-! ## An order filled -/

section
open OrderFill (tI tP tT term termsLen invoiceLen payeeLen oText oId expiry Filled)

/-- The word at place `o` of some bytes. -/
def wordAt (bs : List UInt8) (o : Nat) : UInt64 := wordOf (fun x => bs.getD x.toNat 0) (.ofNat o) .b8

theorem wordAt_bytes {g : GuestMem} (F : Flat g) {a n o : Nat} {x : UInt64} (h : wd g (a + o) = some x) (ho : o + 8 ≤ n) (hn : n < 2 ^ 32) : wordAt (bytesAt g (.ofNat a) n) o = x := by
  rw [(load_some F h).2]
  have b : ∀ k, k < 8 → (bytesAt g (.ofNat a) n).getD (UInt64.ofNat o + .ofNat k).toNat 0 = (memOf g).byte (.ofNat (a + o) + .ofNat k) := fun k hk => by
    rw [ofNat_add, ofNat_add, lit_toNat (by omega)]
    have : o + k < n := by omega
    simp only [bytesAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this, Option.map_some, Option.getD_some]
    rw [ofNat_add, Nat.add_assoc]
  have b0 := b 0 (by decide)
  rw [show (UInt64.ofNat o + UInt64.ofNat 0) = .ofNat o by simp, show (UInt64.ofNat (a + o) + UInt64.ofNat 0) = .ofNat (a + o) by simp] at b0
  simp only [wordAt, wordOf]
  rw [b0, show UInt64.ofNat o + 1 = .ofNat o + .ofNat 1 from rfl, b 1 (by decide), show UInt64.ofNat o + 2 = .ofNat o + .ofNat 2 from rfl, b 2 (by decide),
    show UInt64.ofNat o + 3 = .ofNat o + .ofNat 3 from rfl, b 3 (by decide), show UInt64.ofNat o + 4 = .ofNat o + .ofNat 4 from rfl, b 4 (by decide),
    show UInt64.ofNat o + 5 = .ofNat o + .ofNat 5 from rfl, b 5 (by decide), show UInt64.ofNat o + 6 = .ofNat o + .ofNat 6 from rfl, b 6 (by decide),
    show UInt64.ofNat o + 7 = .ofNat o + .ofNat 7 from rfl, b 7 (by decide)]
  rfl

/-- Four words of the memory as a digest. -/
def dgIn (g : GuestMem) (a : Nat) : Dg := dg4 fun j => (wd g (a + 8 * j)).getD 0

/-- What the terms in the instruction's data at `D` ask: the vault's scope, lamports, the two fields that name the invoice, and the last second to fill it. -/
def asksOf (g : GuestMem) (D : Nat) : Asks :=
  ⟨dgIn g (D + term 32), (((be64 ixd (term 184)).val g).getD 0).toBitVec, dgIn g (D + term 192), dgIn g (D + term 256), ((expiry.val g).getD 0).toNat⟩

/-- An invoice's bytes as the model has it. Of the ledger's account, which is 50 bytes, `to` is the first 32; nothing is asked of it. -/
def invoiceOf (bs : List UInt8) : Invoice := ⟨dg4 fun j => wordAt bs (8 + 8 * j), (wordAt bs 40).toBitVec, dg4 fun j => wordAt bs (48 + 8 * j), dg4 fun j => wordAt bs (98 + 8 * j)⟩

/-- The payee's 20 bytes on the other chain. -/
def payeeOf (g : GuestMem) (D : Nat) : Dg := ⟨((wd g (D + tP)).getD 0).toBitVec, ((wd g (D + (tP + 8))).getD 0).toBitVec, ((g.load .b4 (.ofNat (D + (tP + 16)))).getD 0).toBitVec, 0⟩

/-- **What the program's bytes ask of an order.** Of the terms, what the model asks (`Reads`), where a vault's name is the runtime's hash of its scope. Of an invoice under them: that it is read from 130
bytes that begin with `SSQINV01`, has the terms' scope and lamports and somebody who has them back, and that the hash of those very bytes, `K`, is in both fields of the terms. This stands where the
model's own rule (`program`) has the ledger's hash of the invoice's blocks: Solana's program hashes the bytes with Keccak-256. Who has the deposit back is the invoice's to say, as there. -/
def byteRule (K : List UInt8 → Nat → UInt64) : Rule' :=
  ⟨Reads, fun a i => ∃ bs : List UInt8, bs.length = invoiceLen ∧ invoiceOf bs = i ∧ wordAt bs 0 = Kit.word "SSQINV01" ∧ i.scope = a.scope ∧ i.amount = a.amount ∧ i.back ≠ Dg.zero ∧
    dg4 (K bs) = a.pin ∧ dg4 (K bs) = a.commitment, fun i _ => i.back⟩

/-- `here` is the scope of the vault at `V` of the program at `I`, on the cluster that the instruction names: the hash of a name of 17 bytes, the program, the cluster and the vault's address. -/
def IsScope (K : List UInt8 → Nat → UInt64) (g : GuestMem) (D V I : Nat) (here : Dg) : Prop :=
  ∃ tag : List UInt8, tag.length = 17 ∧ here = dg4 (K (tag ++ bytesAt g (.ofNat I) 32 ++ bytesAt g (.ofNat D + 1) 32 ++ bytesAt g (.ofNat V + .ofNat aKey) 32))

/-- `k` is the order's id: the hash of `DRGXC/TERMS/v1` (the first 14 of two words' bytes) and of the terms. -/
def IsId (K : List UInt8 → Nat → UInt64) (g : GuestMem) (D : Nat) (k : Nat → UInt64) : Prop :=
  ∃ text : List UInt8, text.length = 16 ∧ wordAt text 0 = Kit.word "DRGXC/TE" ∧ wordAt text 8 = Kit.word "RMS/v1" ∧
    ∀ j, j < 4 → k j = K (text.take 14 ++ bytesAt g (.ofNat (D + tT)) termsLen) j

/-- The account at `r` is nobody's and empty, and its address is the one found under the program for two seeds, `JSP2REV1` and the order's id `k`. -/
structure Unmarked (S : Runtime) (g : GuestMem) (r I : Nat) (k : Nat → UInt64) : Prop where
  nobody : ∀ j, j < 4 → wd g (r + (aOwner + 8 * j)) = some 0
  empty : wd g (r + aLen) = some 0
  address : ∃ u u', S sysFindPda [.ofNat slices, 2, .ofNat I, .ofNat pdaAt, .ofNat bumpAt] u = some (0, u') ∧
    (∀ j, j < 4 → ∃ x, wd g (r + (aKey + 8 * j)) = some x ∧ wd u' (pdaAt + 8 * j) = some x) ∧
    wd u slices = some (.ofNat (nameAt 1)) ∧ wd u (slices + 8) = some 8 ∧ wd u (nameAt 1) = some (Kit.word "JSP2REV1") ∧
    wd u (slices + 16) = some (.ofNat oId) ∧ wd u (slices + 24) = some 32 ∧ ∀ j, j < 4 → wd u (oId + 8 * j) = some (k j)

/-- The account at `r` is the record that the order `k` was filled at `t`: whose it is, the order, what became of it, the time with its most significant byte first, who filled it (the account at `p`), and
whom the other chain pays. -/
structure Marked (g g' : GuestMem) (r p D I : Nat) (k : Nat → UInt64) (t : UInt64) : Prop where
  owner : ∀ j, j < 4 → ∃ x, wd g' (r + (aOwner + 8 * j)) = some x ∧ wd g (I + 8 * j) = some x
  len : wd g' (r + aLen) = some (.ofNat OrderFill.recordLen)
  tag : dw g' r 0 = some (Kit.word "JSP2REV1")
  order : ∀ j, j < 4 → dw g' r (8 + 8 * j) = some (k j)
  kind : g'.load .b1 (.ofNat (r + (aData + 40))) = some 1
  time : ∀ i, i < 8 → g'.load .b1 (.ofNat (r + (aData + (41 + i)))) = some (lowOf .b1 (t >>> .ofNat (56 - 8 * i)))
  solver : ∀ j, j < 4 → ∃ x, dw g' r (49 + 8 * j) = some x ∧ wd g (p + (aKey + 8 * j)) = some x
  payee : ∀ w o, (w, o) ∈ pieces payeeLen → ∃ x, g'.load w (.ofNat (r + (aData + (81 + o)))) = some x ∧ g.load w (.ofNat (D + (tP + o))) = some x

def fillWrites : List (Nat × Nat × Nat) := depositWrites ++ [(5, aOwner, 48 + OrderFill.recordLen)]

def markWords : List (MemWidth × Nat × V) :=
  [(.b8, aLen, .new 16), (.b8, aData + 0, .lit (Kit.word "JSP2REV1")), (.b1, aData + 40, .low .b1 (.lit 1))] ++
  (List.range 4).map (fun j => (.b8, aOwner + 8 * j, .new (14 + (3 + j)))) ++ (List.range 4).map (fun j => (.b8, aData + (8 + 8 * j), .new (4 + j))) ++
  (List.range 4).map (fun j => (.b8, aData + (49 + 8 * j), .old .b8 1 (aKey + 8 * j))) ++
  (List.range 8).map (fun i => (.b1, aData + (41 + i), .low .b1 (.bin .rsh (.new 9) (.lit (.ofNat (56 - 8 * i)))))) ++
  (pieces payeeLen).map fun (w, o) => (w, aData + (81 + o), if w = .b8 then .old w rData (tP + o) else .low w (.old w rData (tP + o)))

def markSeeds : List (Nat × V) :=
  [(slices, .lit (.ofNat (nameAt 1))), (slices + 8, .lit 8), (nameAt 1, .lit (Kit.word "JSP2REV1")), (slices + 16, .lit (.ofNat oId)), (slices + 24, .lit 32)] ++
  (List.range 4).map fun j => (oId + 8 * j, .new (4 + j))

/-- The words that the hash of the terms was asked of. -/
def idSays : List (Nat × V) :=
  [(slices, .lit (.ofNat oText)), (slices + 8, .lit 14), (slices + 16, .ptr rData tT), (slices + 24, .lit (.ofNat termsLen)), (oText, .lit (Kit.word "DRGXC/TE")), (oText + 8, .lit (Kit.word "RMS/v1"))]

def expiryV : V := (expiry.sym (regions 5 id) (start 5 id).cells).getD default
theorem expiryV_is : expiry.sym (regions 5 id) (start 5 id).cells = some expiryV := by decide +kernel
theorem expiryV_old : expiryV.before 0 = true := by decide +kernel

/-- What is read of a fill's run of the order's record. -/
def marks (o : Trail) : Bool :=
  transfers 1 2 (.old .b8 rData (tI + 40)) o.at_ && markWords.all (fun (w, p, v) => Sym.look w 5 p o.at_.sym.cells = some v && decide (p + size w ≤ 10328) && (decide (p + size w ≤ 72) || decide (80 ≤ p))) &&
  [[⟨.eq, .old .b8 0 (lenAt - heap), .lit (.ofNat (tP + payeeLen)), true⟩], [⟨.le, .new 9, expiryV, true⟩], [⟨.eq, .old .b8 rData tI, .lit (Kit.word "SSQINV01"), true⟩],
    (List.range 4).map fun j => ⟨.ne, .old .b8 rData (term 192 + 8 * j), .lit 0, true⟩, (List.range 4).map fun j => ⟨.ne, .old .b8 rData (term 256 + 8 * j), .lit 0, true⟩].all (fun f : List Fact => f ∈ o.at_.sym.facts) &&
  o.at_.log.any (fun k => k.name = sysClock && k.args = [.lit (.ofNat clockAt)] && k.given = 8 && k.notes = [(0, clockAt - heap), (0, clockAt + 32 - heap)]) &&
  o.at_.log.any (fun k => k.name = sysKeccak && k.args = [.lit (.ofNat slices), .lit 2, .lit (.ofNat oId)] && k.given = 4 && k.notes = (List.range 4).map (fun j => (0, oId - heap + 8 * j)) &&
    k.cells.all (·.within []) && idSays.all fun (p, v) => Sym.look .b8 0 (p - heap) k.cells = some v) &&
  o.evs.any (fun e => e.act = .create 1 5 2 OrderFill.recordLen && e.given = 14 && e.notes = createNotes 1 5 && markSeeds.all (fun (p, v) => Sym.look .b8 0 (p - heap) e.cells = some v) &&
    Sym.look .b8 1 aLamports e.cells = some (lam 1) && Sym.look .b8 5 aLen e.cells = some (.old .b8 5 aLen) && (List.range 4).all fun j =>
      Sym.look .b8 5 (aKey + 8 * j) e.cells = some (.old .b8 5 (aKey + 8 * j)) && Sym.look .b8 5 (aOwner + 8 * j) e.cells = some (.old .b8 5 (aOwner + 8 * j)) &&
      Sym.look .b8 rProg (8 * j) e.cells = some (.old .b8 rProg (8 * j)))

def fillSays (o : Trail) : Bool :=
  marks o && [(25, 32), (29, 36)].any fun (cg, ck) => o.at_.sym.given == ck + 2 && sends (tI + 40) (tI + 98) (tI + 48) cg ck 21 (.new 15) fillWrites o

theorem fill_runs : allSay 5 OrderFill.fill fillSays = true := by decide +kernel
end

section
open OrderFill (tI tP tT term termsLen invoiceLen payeeLen oText oId expiry Filled)

/-- The time, in seconds, that the runtime told. -/
def TimeTold (S : Runtime) (t : UInt64) : Prop := ∃ u u', S sysClock [.ofNat clockAt] u = some (0, u') ∧ u'.load .b8 (.ofNat (clockAt + 32)) = some t

theorem dg4_ne {x : Nat → UInt64} (h : ∃ j, j < 4 ∧ x j ≠ 0) : dg4 x ≠ Dg.zero := by
  obtain ⟨j, hj, ne⟩ := h
  intro e
  have z : ∀ {y : UInt64}, y.toBitVec = 0#64 → y = 0 := fun h => UInt64.toBitVec_inj.mp h
  have ha := congrArg Dg.a e; have hb := congrArg Dg.b e; have hc := congrArg Dg.c e; have hd := congrArg Dg.d e
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
  · exact ne (z ha)
  · exact ne (z hb)
  · exact ne (z hc)
  · exact ne (z hd)

theorem marked_ok {S : Runtime} {K : List UInt8 → Nat → UInt64} (T : Tidy' S) (Y : SystemDoes S) (Hs : Hashes S K) {g0 g u g' : GuestMem} {D l : Nat} {A L : Nat → Nat} (B : Began g0 g 5 A L D l) (W : Whole g D l)
    (five : ∀ i j, i < 5 → j < 5 → i ≠ j → A i ≠ A j) {ε : Env} (eb : ε.base = baseOf A D l) (ex : ε.ext = extOf L) (e0 : ε.g0 = g) {o : Trail} (R : Holds ε (regions 5 id) o.at_.sym u)
    (log : ∀ x ∈ o.at_.log, x.holds S ε (regions 5 id)) (evs : ∀ e ∈ o.evs, e.holds S ε (regions 5 id)) (r : Runs S statements o.at_.rest u g') (says : marks o = true) :
    l = tP + payeeLen ∧ ∃ (k : Nat → UInt64) (t : UInt64), IsId K g D k ∧ Unmarked S g (A 4) (D + l) k ∧ Marked g g' (A 4) (A 0) D (D + l) k t ∧ TimeTold S t ∧ (∀ e, expiry.val g = some e → t.toNat ≤ e.toNat) ∧
      wd g (D + tI) = some (Kit.word "SSQINV01") ∧ dgIn g (D + term 192) ≠ Dg.zero ∧ dgIn g (D + term 256) ≠ Dg.zero ∧
      ∃ x, wd g (A 0 + aLamports) = some x ∧ ((V.new 15).val ε).toNat ≤ x.toNat := by
  have high := B.walked.high; have low := B.walked.low; have most := B.walked.most; simp only [maxLen] at most
  have ci : input = 17179869184 := rfl
  have cH : heap = 12884901888 := rfl
  have cinf : infosAt = 12884902504 := rfl
  have a1 : aKey = 8 := rfl
  have a2 : aOwner = 40 := rfl
  have a3 : aLamports = 72 := rfl
  have a4 : aLen = 80 := rfl
  have a5 : aData = 88 := rfl
  have gr : growth = 10240 := rfl
  have k1 : tI = 409 := rfl
  have k2 : tP = 539 := rfl
  have k3 : tT = 33 := rfl
  have k4 : term 192 = 225 := rfl
  have k5 : term 256 = 289 := rfl
  have k6 : payeeLen = 20 := rfl
  have k7 : termsLen = 376 := rfl
  have cO : oId = 12884904224 := rfl
  have cX : oText = 12884904336 := rfl
  have b0 : ε.base 0 = heap := R.lay.heap
  have b1 : ε.base 1 = A 0 := by rw [eb]; exact base_acct (i := 0) (by decide)
  have b2 : ε.base 2 = A 1 := by rw [eb]; exact base_acct (i := 1) (by decide)
  have b5 : ε.base 5 = A 4 := by rw [eb]; exact base_acct (i := 4) (by decide)
  have bd : ε.base rData = D := by rw [eb]; rfl
  have bp : ε.base rProg = D + l := by rw [eb]; rfl
  have m0 : 0 ∈ regions 5 id := by decide
  have md : rData ∈ regions 5 id := by decide
  have mp : rProg ∈ regions 5 id := by decide
  have mi : ∀ i, i < 5 → i + 1 ∈ regions 5 id := by decide
  have rm : ∀ i, i < 5 → room (i + 1) = 10328 := by decide
  have acc : ∀ i, i < 5 → input ≤ A i ∧ A i + 10328 ≤ D := fun i hi => by
    have h1 := B.walked.walk.low i hi; have h2 := B.walked.walk.top i hi; simp only [span] at h2; omega
  have q0 := acc 0 (by decide); have q1 := acc 1 (by decide); have q4 := acc 4 (by decide)
  obtain ⟨yi, hi⟩ := W.input
  have thereI : ∀ {w : MemWidth} {p : Nat}, input ≤ p → p + size w ≤ D + l + 32 → ∃ x, g.load w (.ofNat p) = some x := fun h1 h2 => load_below B.flat hi (by omega) (by omega) (.inl h1)
  have old : ∀ {w : MemWidth} {r o a : Nat} {x : UInt64}, ε.base r = a → g.load w (.ofNat (a + o)) = some x → (V.old w r o).val ε = x := fun hb e => by
    show (ε.g0.load _ (.ofNat (ε.base _ + _))).getD 0 = _; rw [hb, e0, e]; rfl
  have getH : ∀ {s : Sym} {m : GuestMem}, Holds ε (regions 5 id) s m → ∀ {p : Nat} {v : V}, heap ≤ p ∧ p + 8 ≤ heap + 32768 → Sym.look .b8 0 (p - heap) s.cells = some v → wd m p = some (v.val ε) := by
    intro s m H p v hp hl
    have := got B W eb e0 H (w := .b8) m0 b0 (by rw [show room 0 = 32768 from rfl]; simp only [size]; omega) (.inr rfl) hl
    rwa [show heap + (p - heap) = p by omega] at this
  simp only [marks, Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true] at says
  obtain ⟨⟨⟨⟨⟨tr, words⟩, f1, f2, f3, f4, f5⟩, ⟨ck, hck, ⟨⟨ck1, ck2⟩, ck3⟩, ck4⟩⟩, ⟨kk, hkk, ⟨⟨⟨⟨kk1, kk2⟩, kk3⟩, kk4⟩, kk5⟩, kk6⟩⟩, ⟨ec, hec, ⟨⟨⟨⟨⟨ec1, ec2⟩, ec3⟩, seeds⟩, epv⟩, elen⟩, ej⟩⟩ := says
  -- The length of the instruction.
  have hl : l = tP + payeeLen := by
    have z := R.fact f1
    have vl : (V.old .b8 0 (lenAt - heap)).val ε = .ofNat l := old b0 (by rw [show heap + (lenAt - heap) = lenAt from rfl]; exact B.walked.long)
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at z
    rw [vl] at z
    have := congrArg UInt64.toNat (show UInt64.ofNat l = .ofNat (tP + payeeLen) from z)
    rwa [lit_toNat (by omega), lit_toNat (by omega)] at this
  -- The account made.
  obtain ⟨ge, me, He, Cr, ne⟩ := evs ec hec
  rw [ec1] at Cr
  change Created S (ε.base 1) (ε.base 5) (ε.base rProg) 2 OrderFill.recordLen ge me at Cr
  rw [b1, b5, bp] at Cr
  rw [ec3, ec2] at ne
  have note : ∀ {j r o a : Nat} {x : UInt64}, (createNotes 1 5)[j]? = some (r, o) → ε.base r = a → wd me (a + o) = some x → (V.new (14 + j)).val ε = x := fun h hb e => by
    subst hb; refine (ne _ _ _ h).trans ?_
    rw [show me.load .b8 (ε.at_ _ _) = some _ from e]; rfl
  have was_ : ∀ {i p : Nat}, i < 5 → p + 8 ≤ 10328 → Sym.look .b8 (i + 1) p ec.cells = some (.old .b8 (i + 1) p) → wd ge (A i + p) = wd g (A i + p) := fun {i p} hi h1 hl => by
    have qi := acc i hi
    have hb : ε.base (i + 1) = A i := by rw [eb]; exact base_acct (by omega)
    obtain ⟨x, hx⟩ := thereI (w := .b8) (p := A i + p) (by omega) (by simp only [size]; omega)
    have h := got B W eb e0 He (w := .b8) (mi i hi) hb (by rw [rm i hi]; exact h1) (.inl ⟨qi.1, by simp only [size]; omega⟩) hl
    rw [old hb hx] at h; exact h.trans hx.symm
  have prog : ∀ j, j < 4 → ∃ x, wd ge (D + l + 8 * j) = some x ∧ wd g (D + l + 8 * j) = some x := fun j hj => by
    obtain ⟨x, hx⟩ := thereI (w := .b8) (p := D + l + 8 * j) (by omega) (by simp only [size]; omega)
    have := got B W eb e0 He (w := .b8) mp bp (by rw [show room rProg = 65536 from rfl]; simp only [size]; omega) (.inl ⟨by omega, by simp only [size]; omega⟩) (ej j hj).2
    rw [old bp hx] at this; exact ⟨x, this, hx⟩
  -- The transfer writes none of it.
  obtain ⟨-, KT⟩ := transfer_ok Y R r tr m0 (mi 0 (by decide)) (mi 1 (by decide)) (by decide) (by decide) (by decide) (by rw [b1]; exact q0.1) (by rw [b2]; exact q1.1)
  rw [b1, b2] at KT
  have p15 := R.lay.apart 1 (mi 0 (by decide)) 5 (mi 4 (by decide)) (by decide) (by decide)
  have p25 := R.lay.apart 2 (mi 1 (by decide)) 5 (mi 4 (by decide)) (by decide) (by decide)
  have x1 := R.lay.wide 1 (mi 0 (by decide)); have x2 := R.lay.wide 2 (mi 1 (by decide)); have x5 := R.lay.wide 5 (mi 4 (by decide))
  rw [rm 0 (by decide)] at x1; rw [rm 1 (by decide)] at x2; rw [rm 4 (by decide)] at x5
  rw [b1, b5] at p15; rw [b2, b5] at p25
  have rw_ : ∀ {w : MemWidth} {p : Nat} {v : V}, (w, p, v) ∈ markWords → g'.load w (.ofNat (A 4 + p)) = some (v.val ε) := fun {w p v} hm => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := words _ hm
    dsimp only at h1 h2 h3
    rw [KT.load R.flat ?_]
    · exact got B W eb e0 R (mi 4 (by decide)) b5 (by rw [rm 4 (by decide)]; exact h2) (.inl ⟨q4.1, by omega⟩) h1
    · intro w hw
      rw [lit_toNat (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> simp only <;> omega
  have grp : ∀ {n j : Nat} {f : Nat → MemWidth × Nat × V} {x : MemWidth × Nat × V}, j < n → f j = x → x ∈ (List.range n).map f := fun hj e => List.mem_map.2 ⟨_, List.mem_range.2 hj, e⟩
  have nz : ∀ {b : Nat}, b + 32 ≤ l → ((List.range 4).map fun j => (⟨.ne, .old .b8 rData (b + 8 * j), .lit 0, true⟩ : Fact)) ∈ o.at_.sym.facts → dgIn g (D + b) ≠ Dg.zero := fun {b} hb hf => by
    obtain ⟨f, hf, z⟩ := R.facts _ hf
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hf
    have hj := List.mem_range.1 hj
    refine dg4_ne ⟨j, hj, ?_⟩
    simp only [Fact.holds, evalJcc64, bne_iff_ne] at z
    obtain ⟨x, hx⟩ := thereI (w := .b8) (p := D + (b + 8 * j)) (by omega) (by simp only [size]; omega)
    rw [old bd hx] at z
    rw [show D + b + 8 * j = D + (b + 8 * j) by omega, show wd g (D + (b + 8 * j)) = some x from hx]; exact z
  refine ⟨hl, fun j => ε.gave (4 + j), ε.gave 9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The id.
    obtain ⟨w, w', Hw, hs, kn⟩ := log kk hkk
    rw [kk1, kk2] at hs; rw [kk4, kk3] at kn
    have sd : ∀ {i p : Nat} {v : V}, idSays[i]? = some (p, v) → heap ≤ p ∧ p + 8 ≤ heap + 32768 → wd w p = some (v.val ε) := fun {i p v} h h' => by
      have hs := kk6 (p, v) (List.mem_of_getElem? h)
      exact getH Hw (p := p) (v := v) h' hs
    have hh := Hs w w' (.ofNat slices) (.ofNat oId) 0 [(.ofNat oText, .ofNat 14), (.ofNat (D + tT), .ofNat termsLen)] Hw.flat (by
      intro i x hx
      match i, hx with
      | 0, hx => cases hx; exact ⟨sd (i := 0) rfl (by decide), sd (i := 1) rfl (by decide)⟩
      | 1, hx =>
        cases hx
        refine ⟨?_, sd (i := 3) rfl (by decide)⟩
        have h := sd (i := 2) rfl (by decide)
        rw [show (V.ptr rData tT).val ε = .ofNat (ε.base rData + tT) from rfl, bd] at h; exact h
      | i + 2, hx => simp at hx) hs
    refine ⟨bytesAt w (.ofNat oText) 16, by simp [bytesAt], wordAt_bytes Hw.flat (o := 0) (sd (i := 4) rfl (by decide)) (by decide) (by decide),
      wordAt_bytes Hw.flat (o := 8) (sd (i := 5) rfl (by decide)) (by decide) (by decide), fun j hj => ?_⟩
    have h := hh j hj
    have kj := kn j 0 (oId - heap + 8 * j) (by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl)
    rw [show ε.at_ 0 (oId - heap + 8 * j) = .ofNat oId + .ofNat (8 * j) by
      show UInt64.ofNat (ε.base 0 + _) = _; rw [b0, ofNat_add]; exact congrArg _ (by omega), h] at kj
    show ε.gave (4 + j) = _
    rw [kj]
    show K _ j = K _ j
    have t14 : bytesAt w (.ofNat oText) (UInt64.ofNat 14).toNat = (bytesAt w (.ofNat oText) 16).take 14 := by
      rw [show (UInt64.ofNat 14).toNat = 14 from rfl]; simp only [bytesAt, ← List.map_take]; rfl
    have t2 : bytesAt w (.ofNat (D + tT)) (UInt64.ofNat termsLen).toNat = bytesAt g (.ofNat (D + tT)) termsLen := by
      rw [lit_toNat (by omega)]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      have fr := Hw.frame.byte (.ofNat (D + tT) + .ofNat i)
      rw [e0] at fr
      refine fr fun ⟨x, hx, h1, h2⟩ => ?_
      rw [ofNat_add, lit_toNat (by omega)] at h1 h2
      obtain ⟨cl, hc, rfl⟩ := List.mem_map.1 hx
      have q := kk5 cl hc
      cases cl with
      | word w r o v =>
        simp only [Cell.within, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at q
        obtain ⟨rfl, q⟩ := q
        simp only [Cell.range, b0] at h1 h2; omega
      | gone r o n =>
        simp only [Cell.within, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at q
        obtain ⟨rfl, q⟩ := q
        simp only [Cell.range, b0] at h1 h2; omega
      | tail => cases q
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, t14, t2]
  · -- Where the record is.
    have sd : ∀ {i p : Nat} {v : V}, markSeeds[i]? = some (p, v) → heap ≤ p ∧ p + 8 ≤ heap + 32768 → wd ge p = some (v.val ε) := fun {i p v} h h' => by
      have hs := seeds (p, v) (List.mem_of_getElem? h)
      exact getH He (p := p) (v := v) h' hs
    have e5 : ∀ {p : Nat}, p + 8 ≤ 10328 → Sym.look .b8 5 p ec.cells = some (.old .b8 5 p) → wd ge (A 4 + p) = wd g (A 4 + p) := fun {p} h1 h2 => was_ (i := 4) (p := p) (by decide) h1 h2
    obtain ⟨u1, fnd, key⟩ := Cr.address
    refine ⟨fun j hj => ?_, ?_, ge, u1, fnd, fun j hj => ?_, sd (i := 0) rfl (by decide), sd (i := 1) rfl (by decide), sd (i := 2) rfl (by decide), sd (i := 3) rfl (by decide), sd (i := 4) rfl (by decide), fun j hj => ?_⟩
    · rw [← e5 (by omega) (ej j hj).1.2]; exact Cr.nobody j hj
    · rw [← e5 (by decide) elen]; exact Cr.empty
    · obtain ⟨x, h1, h2⟩ := key j hj
      exact ⟨x, by rw [← e5 (by omega) (ej j hj).1.1]; exact h1, h2⟩
    · have hs := seeds (oId + 8 * j, .new (4 + j)) (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
      exact getH He (p := oId + 8 * j) (v := .new (4 + j)) ⟨by omega, by omega⟩ hs
  · -- The record.
    have one1 : lowOf .b1 1 = 1 := by decide +kernel
    refine ⟨fun j hj => ?_, ?_, ?_, fun j hj => ?_, ?_, fun i hi => ?_, fun j hj => ?_, fun w o' hw => ?_⟩
    · obtain ⟨x, h1, h2⟩ := prog j hj
      have h := rw_ (w := .b8) (p := aOwner + 8 * j) (v := .new (14 + (3 + j))) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (grp hj rfl))))))
      rw [note (j := 3 + j) (r := 5) (o := aOwner + 8 * j) (by rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl) b5 (Cr.now.owner j hj)] at h
      rw [h1] at h
      exact ⟨x, h, h2⟩
    · have h := rw_ (w := .b8) (p := aLen) (v := .new 16) (List.mem_of_getElem? (i := 0) rfl)
      rw [note (j := 2) rfl b5 Cr.now.len] at h; exact h
    · exact rw_ (w := .b8) (p := aData + 0) (v := .lit (Kit.word "JSP2REV1")) (List.mem_of_getElem? (i := 1) rfl)
    · exact rw_ (w := .b8) (p := aData + (8 + 8 * j)) (v := .new (4 + j)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (grp hj rfl)))))
    · have h := rw_ (w := .b1) (p := aData + 40) (v := .low .b1 (.lit 1)) (List.mem_of_getElem? (i := 2) rfl)
      rw [show (V.low .b1 (.lit 1)).val ε = lowOf .b1 1 from rfl, one1] at h; exact h
    · have h := rw_ (w := .b1) (p := aData + (41 + i)) (v := .low .b1 (.bin .rsh (.new 9) (.lit (.ofNat (56 - 8 * i))))) (List.mem_append_left _ (List.mem_append_right _ (grp hi rfl)))
      rw [h]
      show some (lowOf .b1 (ε.gave 9 >>> (UInt64.ofNat (56 - 8 * i) &&& 63))) = _
      have : UInt64.ofNat (56 - 8 * i) &&& 63 = .ofNat (56 - 8 * i) := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [this]
    · obtain ⟨x, hx⟩ := thereI (w := .b8) (p := A 0 + (aKey + 8 * j)) (by omega) (by simp only [size]; omega)
      have h := rw_ (w := .b8) (p := aData + (49 + 8 * j)) (v := .old .b8 1 (aKey + 8 * j)) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (grp hj rfl))))
      rw [old b1 hx] at h; exact ⟨x, h, hx⟩
    · have hm := rw_ (List.mem_append_right _ (List.mem_map.2 ⟨(w, o'), hw, rfl⟩))
      have ho : o' + size w ≤ 20 ∧ (w = .b8 ∨ w = .b4) := by
        have : ∀ x ∈ pieces payeeLen, x.2 + size x.1 ≤ 20 ∧ (x.1 = .b8 ∨ x.1 = .b4) := by decide
        exact this _ hw
      obtain ⟨x, hx⟩ := thereI (w := w) (p := D + (tP + o')) (by omega) (by omega)
      refine ⟨x, hm.trans (congrArg some ?_), hx⟩
      split
      · exact old bd hx
      · rename_i n8
        have w4 : w = .b4 := by rcases ho.2 with e | e; exact absurd e n8; exact e
        subst w4
        show lowOf .b4 (V.val ε _) = x
        rw [old bd hx, (load_some B.flat hx).2, low_word _ _ (.inr rfl)]
  · -- The clock.
    obtain ⟨w, w', Hw, hs, kn⟩ := log ck hck
    rw [ck1, ck2] at hs
    have k0 := kn 1 0 (clockAt + 32 - heap) (by rw [ck4]; rfl)
    rw [ck3, show ε.at_ 0 (clockAt + 32 - heap) = .ofNat (clockAt + 32) by show UInt64.ofNat (ε.base 0 + _) = _; rw [b0]; rfl] at k0
    have KC := T.tidy _ _ _ _ _ _ Hw.flat (show outArgs sysClock = some [(0, 40)] from rfl) hs
    obtain ⟨qh, eq_, yh, hh⟩ : ∃ q, q = 12884934648 ∧ ∃ y, wd g q = some y := ⟨_, rfl, W.heap⟩
    obtain ⟨z, hz⟩ := KC.there Hw.flat (w := .b8) (a := .ofNat (clockAt + 32)) (Hw.frame.there R.flat0 (by
      rw [e0]; have ca : clockAt = 12884902936 := rfl
      exact load_below B.flat hh (by omega) (by simp only [size]; omega) (.inr ⟨by omega, by omega⟩)))
    refine ⟨w, w', hs, ?_⟩
    rw [hz] at k0 ⊢; exact congrArg some k0.symm
  · -- In time.
    intro e he
    have z := R.fact f2
    simp only [Fact.holds, evalJcc64, decide_eq_true_eq, UInt64.le_iff_toNat_le] at z
    have v0 := E.sym_val (start_holds B.flat B.walked (same_self five)) expiryV_is he
    have G : (⟨baseOf A D l, extOf L, fun _ => 0, g⟩ : Env).Grows ε 0 := ⟨eb, ex, e0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    rw [G.val expiryV_old, ← v0] at z; exact z
  · have z := R.fact f3
    obtain ⟨x, hx⟩ := thereI (w := .b8) (p := D + tI) (by omega) (by simp only [size]; omega)
    simp only [Fact.holds, evalJcc64, beq_iff_eq] at z
    rw [old bd hx] at z
    exact (show wd g (D + tI) = some x from hx).trans (congrArg some z)
  · exact nz (by omega) f4
  · exact nz (by omega) f5
  · -- What the payer paid for the record.
    obtain ⟨x, hx⟩ := thereI (w := .b8) (p := A 0 + aLamports) (by omega) (by simp only [size]; omega)
    have h0 := was_ (i := 0) (p := aLamports) (by decide) (by decide) epv
    refine ⟨x, hx, ?_⟩
    rcases Cr.paid with ⟨m, x', y, c1, c2, c3, c4, c5, c6⟩ | ⟨c1, -⟩
    · rw [note (j := 1) rfl b1 c5]
      rw [h0, show wd g (A 0 + aLamports) = some x from hx] at c1; cases c1
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr c3)]; omega
    · rw [h0, show wd g (A 0 + aLamports) = some x from hx] at c1
      rw [note (j := 1) rfl b1 c1]; exact Nat.le_refl _

/-- **An order that is filled.** The deposit of its invoice is the model's (`Sent`, as in `deposit_acts`), in the slot that the runtime told; the last account, which was nobody's, is the record that this
order was filled, for the payee that the instruction names, at the time that the runtime told, which is no later than the terms' last (`Marked`, `Filled`). And it is the model's fill (`Orders.fill`), by
the rule of the bytes that the program checks (`byteRule`), at the scope of this vault.

For the model's step: `d` is the model's state of the vault and the orders, `terms` what an order's id stands for, which is what the instruction's terms say, and the order has no record in `d` (its account is
nobody's: a record that was made is an account of this program at the address of its order). `Q` are the blocks that the ledger's hash was asked of. The program does not ask it, so that the invoice's blocks
are among them is a premise.

The five accounts are different, and the port is as in `deposit_acts`. -/
theorem fill_orders {S : Runtime} {K : List UInt8 → Nat → UInt64} (T : Tidy' S) (Y : SystemDoes S) (Hs : Hashes S K) {g0 g g' : GuestMem} {c D l n d : Nat} {A L : Nat → Nat} (B : Began g0 g c A L D l)
    (W : Whole g D l) (h : OrderFill.fill.eval S statements (n + 1) d g = .ok g') (five : ∀ i j, i < 5 → j < 5 → i ≠ j → A i ≠ A j) {P : Port} {rent : Nat} (hV : Held P rent g (A 1)) (kp : Kept' P.v)
    (pos : ∀ e ∈ P.v.deposits, 0 < e.2) (slots : Slots S P) :
    c = 5 ∧ ∃ (back : Dg) (m now : Nat) (k : Nat → UInt64) (t : UInt64) (here : Dg),
      Sent H Q N vault S g g' (A 0) (A 1) (A 2) D (D + l) (tI + 40) (tI + 98) (tI + 48) P rent back m now ∧ (∃ x, wd g (D + (tI + 40)) = some x ∧ x.toNat = m) ∧
      Filled S K g (.ofNat D) (.ofNat (A 1)) (.ofNat (D + l)) ∧ IsScope K g D (A 1) (D + l) here ∧ IsId K g D k ∧ Unmarked S g (A 4) (D + l) k ∧ Marked g g' (A 4) (A 0) D (D + l) k t ∧ TimeTold S t ∧
      (∃ x y, wd g (A 0 + aLamports) = some x ∧ wd g' (A 0 + aLamports) = some y ∧ y.toNat + m ≤ x.toNat) ∧ Untouched g g' A fillWrites ∧ (∀ t, wd g tagAt = some t → wd g' tagAt = some t) ∧
      ∀ (d : Desk') (terms : Dg → Asks), d.v = P.v → terms (dg4 k) = asksOf g D → dg4 k ∉ d.records.map (·.1) →
        let i := invoiceOf (bytesAt g (.ofNat (D + tI)) invoiceLen)
        ChainIn H Q Dg.zero i.blocks → Orders H Q N vault here terms (byteRule K) t.toNat d
          ⟨(P.sends back m now).v, (dg4 k, .filled (payeeOf g D) t.toNat P.v.deposits.length) :: d.records, (P.v.deposits.length, i) :: d.made⟩ := by
  have c5 : c = 5 := by
    obtain ⟨u, h1, -⟩ := Res.bind_ok (show (OrderFill.fillChecks.eval S statements (n + 1) d g).bind (fun g => (OrderFill.record ++ OrderFill.deposit).eval S statements (n + 1) d g) = .ok g' from h)
    exact counted (r := 70) (N := 5) T.tidy OrderFill.fillChecks_quiet B h1 (by decide) (by decide +kernel)
  subst c5
  refine ⟨rfl, ?_⟩
  have F := OrderFill.fill_accepts T.tidy Hs B.flat B.walked.data_points (B.walked.acct_points (i := 1) (by decide)) B.walked.prog_points h
  obtain ⟨o, ε, u, says, eb, ex, e0, R, log, evs, r⟩ := ran_through T Y B five fill_runs (Runs.one h)
  simp only [fillSays, Bool.and_eq_true, List.any_eq_true] at says
  obtain ⟨mk, ⟨cg, ck⟩, -, -, sy⟩ := says
  obtain ⟨hl, k, t, isId, un, md, told, time, tag, nz1, nz2, x0, hx0, px⟩ := marked_ok T Y Hs B W five eb ex e0 R log evs r mk
  have k1 : tI = 409 := rfl
  have k2 : tP = 539 := rfl
  have k3 : term 32 = 65 := rfl
  have k4 : term 192 = 225 := rfl
  have k5 : term 256 = 289 := rfl
  have k6 : payeeLen = 20 := rfl
  have k7 : invoiceLen = 130 := rfl
  obtain ⟨back, m, now, s, ⟨am, ham, hm⟩, ⟨y, h1, h2⟩, ut, tagk⟩ := sent_ok (H := H) (Q := Q) (N := N) (vault := vault) Y B W (by decide) eb e0 R evs r sy (by omega) (by omega) (by omega) (by omega) hV kp pos slots
  obtain ⟨tg, tg1, scope⟩ := F.scope
  have at_ : ∀ {q : Nat}, q < 32768 → OrderFill.at8 g (.ofNat D) q = wd g (D + q) := fun hq => by unfold OrderFill.at8 wd; rw [ofNat_off _ hq]
  -- Words of the terms and of the invoice.
  have dgs : ∀ {q : Nat} {f : Nat → UInt64}, q + 32 < 32768 → (∀ j, j < 4 → OrderFill.at8 g (.ofNat D) (q + 8 * j) = some (f j)) → dgIn g (D + q) = dg4 f := fun {q f} hq h => dg4_congr fun j hj => by
    have := h j hj
    rw [at_ (by omega), ← Nat.add_assoc] at this
    rw [this]; rfl
  have inv : ∀ {q : Nat} {x : UInt64}, q + 8 ≤ 130 → wd g (D + (tI + q)) = some x → wordAt (bytesAt g (.ofNat (D + tI)) invoiceLen) q = x := fun h1 h2 =>
    wordAt_bytes B.flat (by rw [Nat.add_assoc]; exact h2) h1 (by decide)
  obtain ⟨xb, hxb, eb'⟩ := s.holder
  obtain ⟨a2, h3, h4⟩ := F.amount
  rw [at_ (by omega), ham] at h3; cases h3
  have iback : (invoiceOf (bytesAt g (.ofNat (D + tI)) invoiceLen)).back = back := by
    rw [← eb']
    show dg4 (fun j => wordAt (bytesAt g (.ofNat (D + tI)) invoiceLen) (98 + 8 * j)) = _
    exact dg4_congr fun j hj => inv (q := 98 + 8 * j) (x := xb j) (by omega) (by rw [show tI + (98 + 8 * j) = tI + 98 + 8 * j by omega]; exact hxb j hj)
  have iam : (invoiceOf (bytesAt g (.ofNat (D + tI)) invoiceLen)).amount = am.toBitVec := congrArg UInt64.toBitVec (inv (by decide) ham)
  have aam : (asksOf g D).amount = am.toBitVec := by show (((be64 ixd (term 184)).val g).getD 0).toBitVec = _; rw [h4]; rfl
  have big : (.ofNat D + .ofNat tI : UInt64) = .ofNat (D + tI) := ofNat_add _ _
  have pin := F.pin; have com := F.commitment
  rw [big] at pin com
  refine ⟨back, m, now, k, t, _, s, ⟨am, ham, hm⟩, F, ⟨tg, tg1, rfl⟩, isId, un, md, told, ⟨x0, y, hx0, h1, by omega⟩, fun x hx away => ut x hx fun w hw => ?_, tagk, fun d terms dv tm fresh asked => ?_⟩
  · have := away w hw
    rw [eb]
    have hr : w.1 = (w.1 - 1) + 1 ∧ w.1 - 1 < 32 := by
      have : ∀ w ∈ fillWrites, w.1 = (w.1 - 1) + 1 ∧ w.1 - 1 < 32 := by decide
      exact this w hw
    rw [show baseOf A D l w.1 = A (w.1 - 1) by rw [hr.1]; exact base_acct hr.2]; exact this
  · have rd : (byteRule K).reads (dg4 (K (tg ++ bytesAt g (.ofNat (D + l)) 32 ++ bytesAt g (.ofNat D + 1) 32 ++ bytesAt g (.ofNat (A 1) + .ofNat aKey) 32))) (terms (dg4 k)) := by
      rw [tm]
      refine ⟨dgs (by omega) scope, ?_, nz1, nz2⟩
      rw [aam]; intro e
      have : am.toNat = 0 := congrArg BitVec.toNat e
      have := s.some_; omega
    have nm : (byteRule K).names (terms (dg4 k)) (invoiceOf (bytesAt g (.ofNat (D + tI)) invoiceLen)) := by
      rw [tm]
      refine ⟨_, by simp [bytesAt], rfl, inv (by decide) tag, ?_, iam.trans aam.symm, ?_, (dgs (by omega) pin).symm, (dgs (by omega) com).symm⟩
      · show dg4 (fun j => wordAt (bytesAt g (.ofNat (D + tI)) invoiceLen) (8 + 8 * j)) = dg4 fun j => (wd g (D + term 32 + 8 * j)).getD 0
        refine dg4_congr fun j hj => ?_
        obtain ⟨x, z1, z2⟩ := F.same_scope j hj
        rw [at_ (by omega)] at z1 z2
        rw [show tI + 8 + 8 * j = tI + (8 + 8 * j) by omega] at z1
        rw [inv (q := 8 + 8 * j) (x := x) (by omega) z1, Nat.add_assoc, z2]; rfl
      · show (invoiceOf (bytesAt g (.ofNat (D + tI)) invoiceLen)).back ≠ Dg.zero
        rw [iback, ← eb']
        obtain ⟨w, q, x, hp, hx, nx⟩ := F.back
        have : ∀ x ∈ pieces 32, x.1 = .b8 ∧ ∃ j, j < 4 ∧ x.2 = 8 * j := by decide
        obtain ⟨e1, j, hj, e2⟩ := this _ hp
        dsimp only at e1 e2; subst e1; subst e2
        refine dg4_ne ⟨j, hj, ?_⟩
        have hx : wd g (D + (tI + 98 + 8 * j)) = some x := by rw [← at_ (by omega)]; exact hx
        rw [hxb j hj] at hx; cases hx; exact nx
    have py : payeeOf g D ≠ Dg.zero := by
      obtain ⟨w, q, x, hp, hx, nx⟩ := F.payee
      rw [ofNat_off _ (by
        have : ∀ x ∈ pieces payeeLen, x.2 < 32 := by decide
        have := this _ hp; dsimp only at this; omega)] at hx
      have : pieces payeeLen = [(.b8, 0), (.b8, 8), (.b4, 16)] := rfl
      rw [this] at hp
      have z : ∀ {y : UInt64}, y.toBitVec = 0#64 → y = 0 := fun h => UInt64.toBitVec_inj.mp h
      intro e
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := z (congrArg Dg.a e); rw [show wd g (D + tP) = some x from hx] at this; exact nx this
      · have := z (congrArg Dg.b e); rw [show wd g (D + (tP + 8)) = some x from hx] at this; exact nx this
      · have := z (congrArg Dg.c e); rw [hx] at this; exact nx this
    have live : P.v.frozen = false := by
      have l1 := F.live
      rw [ofNat_off _ (show aData + vFrozen < 32768 by decide)] at l1
      have := hV.frozen; rw [l1] at this
      cases y : P.v.frozen with
      | false => rfl
      | true => rw [y] at this; exact absurd (Option.some.inj this) (by decide)
    obtain ⟨v, rs, ms⟩ := d
    dsimp only at dv; subst dv
    have st := Orders.fill (H := H) (Q := Q) (N := N) (vault := vault) (R := byteRule K) (now := t.toNat) ⟨P.v, rs, ms⟩ (dg4 k) (payeeOf g D) Dg.zero _ live rd nm asked py
      (by rw [tm]; show t.toNat ≤ ((expiry.val g).getD 0).toNat; obtain ⟨m1, m2, t', e, -, -, z, -⟩ := F.time; rw [z]; exact time e z) fresh
    have hh : (byteRule K).holder (invoiceOf (bytesAt g (.ofNat (D + tI)) invoiceLen)) Dg.zero = back := iback
    have ha : (invoiceOf (bytesAt g (.ofNat (D + tI)) invoiceLen)).amount.toNat = m := by rw [iam]; exact hm
    rw [hh, ha] at st
    exact st

/-! ## Of the deployed file -/

/-- **A `DEPOSIT` that the deployed program takes is the model's**: `m` is the memory that the walk of the accounts leaves, in which they are as the runtime gave them (`Began`), and what is said of the
memory afterwards is of the one that the machine ends with. The premises on the accounts and the port are those of `deposit_acts`. -/
theorem vault_deposits {S : Runtime} (T : Tidy' S) (Y : SystemDoes S) {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S) {vm v : VmState} (E : Entry vm) (F : Flat vm.mem) {k : Nat}
    (e : Accepts out.prog h k vm v) : ∃ m c A L D l, Began vm.mem m c A L D l ∧ InputOpcode S vm.mem m D l ∧
      (vm.mem.load .b1 (.ofNat D) = some (.ofNat Life.opDeposit) → Whole m D l →
      (∀ i j, i < 4 → j < 4 → i ≠ j → A i ≠ A j) → ∀ {P : Port} {rent : Nat}, Held P rent m (A 1) → Kept' P.v → (∀ e ∈ P.v.deposits, 0 < e.2) → Slots S P →
      c = 4 ∧ (l = 59 ∨ l = 91) ∧ ∃ back n now, Sent H Q N vault S m v.mem (A 0) (A 1) (A 2) D (D + l) 1 (if l = 91 then 59 else 9) 9 P rent back n now ∧
        (∃ x, wd m (D + 1) = some x ∧ x.toNat = n) ∧ (∃ x y, wd m (A 0 + aLamports) = some x ∧ wd v.mem (A 0 + aLamports) = some y ∧ y.toNat + n ≤ x.toNat) ∧ Untouched m v.mem A depositWrites) := by
  obtain ⟨m, c, A, L, D, l, B, opIn, r⟩ := vault_ran b hS E F e
  refine ⟨m, c, A, L, D, l, B, opIn, fun t W four P rent hV kp pos slots => ?_⟩
  obtain ⟨n, m', r, fin⟩ := r _ Life.deposit (by simp only [handlers, List.mem_cons, true_or, or_true]) t
  obtain ⟨h1, h2, back, a, now, s, am, pay, un, kept⟩ := deposit_acts (H := H) (Q := Q) (N := N) (vault := vault) T Y B W r four hV kp pos slots
  rw [← opIn.tag, at_val] at t
  rw [fin (by rw [at_val]; exact kept _ t)]
  exact ⟨h1, h2, back, a, now, s, am, pay, un⟩

/-- **A `FILL` that the deployed program takes is the model's fill of that order**, with the deposit, the order's record and all else as `fill_orders` says of the memory that the machine ends with. -/
theorem vault_fills_orders {S : Runtime} {K : List UInt8 → Nat → UInt64} (T : Tidy' S) (Y : SystemDoes S) (Hs : Hashes S K) {out : Assembled} (b : build = .ok out) {h : SyscallHandler} (hS : Answers h S)
    {vm v : VmState} (E : Entry vm) (F : Flat vm.mem) {n : Nat} (e : Accepts out.prog h n vm v) : ∃ g c A L D l, Began vm.mem g c A L D l ∧ InputOpcode S vm.mem g D l ∧
      (vm.mem.load .b1 (.ofNat D) = some (.ofNat OrderFill.opFill) → Whole g D l → (∀ i j, i < 5 → j < 5 → i ≠ j → A i ≠ A j) → ∀ {P : Port} {rent : Nat}, Held P rent g (A 1) → Kept' P.v →
      (∀ e ∈ P.v.deposits, 0 < e.2) → Slots S P → c = 5 ∧ ∃ (back : Dg) (m now : Nat) (k : Nat → UInt64) (t : UInt64) (here : Dg),
        Sent H Q N vault S g v.mem (A 0) (A 1) (A 2) D (D + l) (tI + 40) (tI + 98) (tI + 48) P rent back m now ∧ (∃ x, wd g (D + (tI + 40)) = some x ∧ x.toNat = m) ∧
        Filled S K g (.ofNat D) (.ofNat (A 1)) (.ofNat (D + l)) ∧ IsScope K g D (A 1) (D + l) here ∧ IsId K g D k ∧ Unmarked S g (A 4) (D + l) k ∧ Marked g v.mem (A 4) (A 0) D (D + l) k t ∧ TimeTold S t ∧
        (∃ x y, wd g (A 0 + aLamports) = some x ∧ wd v.mem (A 0 + aLamports) = some y ∧ y.toNat + m ≤ x.toNat) ∧ Untouched g v.mem A fillWrites ∧
        ∀ (d : Desk') (terms : Dg → Asks), d.v = P.v → terms (dg4 k) = asksOf g D → dg4 k ∉ d.records.map (·.1) →
          let i := invoiceOf (bytesAt g (.ofNat (D + tI)) invoiceLen)
          ChainIn H Q Dg.zero i.blocks → Orders H Q N vault here terms (byteRule K) t.toNat d
            ⟨(P.sends back m now).v, (dg4 k, .filled (payeeOf g D) t.toNat P.v.deposits.length) :: d.records, (P.v.deposits.length, i) :: d.made⟩) := by
  obtain ⟨g, c, A, L, D, l, B, opIn, r⟩ := vault_ran b hS E F e
  refine ⟨g, c, A, L, D, l, B, opIn, fun tg W five P rent hV kp pos slots => ?_⟩
  obtain ⟨n, m', r, fin⟩ := r _ OrderFill.fill (by simp only [handlers, List.mem_cons, true_or, or_true]) tg
  obtain ⟨h1, back, m, now, k, t, here, s, am, fl, sc, ident, un, mk, told, pay, ut, kept, step⟩ := fill_orders (H := H) (Q := Q) (N := N) (vault := vault) T Y Hs B W r five hV kp pos slots
  rw [← opIn.tag, at_val] at tg
  rw [fin (by rw [at_val]; exact kept _ tg)]
  exact ⟨h1, back, m, now, k, t, here, s, am, fl, sc, ident, un, mk, told, pay, ut, step⟩
end

#assert_std_axioms sent_ok deposit_acts marked_ok fill_orders vault_deposits vault_fills_orders
end SolanaLift.Vault
