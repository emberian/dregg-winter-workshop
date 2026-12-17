import PanZk.Solana.Fold
import PanZk.Solana.BankStep
import PanZk.Solana.Blake3Slab

/-!
# Rows shared by the parts of the fold's Step circuit

The Step circuit (`PanZk.Solana.FoldStep.stepCircuit`) is a fixed sequence of parts, each of
which either performs one action of `Fold.Act` on the state words or leaves them unchanged. This
module holds what every part uses.

**Views.** A part reads its input state from words `B .. B + 1293` and writes its output state to
words `B' .. B' + 1293`. `decF g` is the register record that the view `g i = w (B + i)` holds:
`Fold.dec` read off a function instead of a list (`dec_stv`).

**Flags and masks.** Whether a part acts is bit 63 of a private flag word `f`; `msk f` is that
bit spread over the whole word (`sar 63`), so it is all ones or zero without a row. A select row
`selRow m x old out` makes `out` equal to `x` under an all-ones mask and to `old` under a zero
mask; a gated row `gzRow m L` makes `L` zero under an all-ones mask and says nothing under a zero
mask. `stageRows` writes every state word through one select row, so a part whose flags are off
copies its input state, and a part whose flags are on writes exactly the registers its action
changes (`stage_sound`).

**Arithmetic.** Carry rows (`Dsig.Compiler.SlabDsl.carryRow`) give a zero test (`nzRow`), an order
test (`geRow`) and additions; a masked AND row bounds a word below a power of two (`hiRow`).

**Compressions.** Every BLAKE3 compression of the Step circuit is `comp` (today
`Blake3Slab.compressRows`, 800 AND rows) and is used only through `comp_sound`.
-/

namespace PanZk.Solana.FoldStep

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Solana.Blake3
open PanZk.Solana.Fold
open PanZk.Passkey.Sha256Slab (u)

set_option autoImplicit false

attribute [local irreducible] List.range

/-- A view of the state words: word `i` of the state is `g i`. -/
abbrev View := Nat → Word

/-! ## Reading registers from a view -/

theorem u_eq_lo32 (x : Word) : u x = lo32 x := by
  apply UInt32.toNat_inj.1
  rw [LatticeSlab.u_toNat]
  simp [lo32]

/-- Byte `k` of a 32-bit word, little-endian. -/
def byteOf (x : UInt32) (k : Nat) : UInt8 := UInt8.ofNat (x.toNat / 256 ^ k % 256)

theorem leBytes32_eq (x : UInt32) : leBytes32 x = (List.range 4).map (byteOf x) := by
  rw [show List.range 4 = [0, 1, 2, 3] by simp [List.range_succ]]
  show [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8] =
    [byteOf x 0, byteOf x 1, byteOf x 2, byteOf x 3]
  have hx := x.toNat_lt
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;>
    simp only [byteOf, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, UInt8.toNat_ofNat',
      Nat.shiftRight_eq_div_pow, show (8 : UInt32).toNat % 32 = 8 from rfl,
      show (16 : UInt32).toNat % 32 = 16 from rfl, show (24 : UInt32).toNat % 32 = 24 from rfl] <;>
    omega

/-- Little-endian bytes of the low halves of words `i .. i + n - 1`. -/
def leF (g : View) (i n : Nat) : Bytes := (List.range n).flatMap fun j => leBytes32 (lo32 (g (i + j)))

/-- Big-endian bytes of the low halves of words `i .. i + n - 1`. -/
def beF (g : View) (i n : Nat) : Bytes := (List.range n).flatMap fun j => beBytes32 (lo32 (g (i + j)))

def w8F (g : View) (i : Nat) : W8 := Vector.ofFn fun j => lo32 (g (i + j.val))
def w16F (g : View) (i : Nat) : W16 := Vector.ofFn fun j => lo32 (g (i + j.val))

def outF (g : View) (i : Nat) : Output :=
  ⟨w8F g i, w16F g (i + 8), (g (i + 24)).toNat, lo32 (g (i + 25)), lo32 (g (i + 26))⟩

def entF (g : View) (j : Nat) : Entry := ⟨w8F g (stackAt + 9 * j), (g (stackAt + 9 * j + 8)).toNat⟩

def stackF (g : View) : List Entry := (List.range (min (g depthAt).toNat depthMax)).map (entF g)

/-- The registers of the state, each a run of state words. -/
inductive Reg
  | tag | h0 | h | k | n | first | last | active | key | hasOld | hasNew | oldDone | newDone
  | oldRoot | chunks | len | ended | depth | stack | rootSet | root | head | tail | acc | none
  deriving DecidableEq

/-- The register state word `i` belongs to. -/
def reg (i : Nat) : Reg :=
  if i < activeAt then
    if i < nAt then
      if i < hAt then (if i < h0At then .tag else .h0) else (if i < kAt then .h else .k)
    else
      if i < lastAt then (if i < firstAt then .n else .first) else .last
  else if i < chunksAt then
    if i < hasNewAt then
      if i < keyAt then .active else if i < hasOldAt then .key else .hasOld
    else
      if i < newDoneAt then (if i < oldDoneAt then .hasNew else .oldDone)
      else if i < oldRootAt then .newDone else .oldRoot
  else if i < rootSetAt then
    if i < endedAt then (if i < lenAt then .chunks else .len)
    else if i < depthAt then .ended else if i < stackAt then .depth else .stack
  else if i < headAt then (if i < rootAt then .rootSet else .root)
  else if i < tailAt then .head else if i < accAt then .tail else if i < stateWords then .acc else .none

/-- The positions of the registers. -/
theorem layout : tagAt = 0 ∧ h0At = 1 ∧ hAt = 9 ∧ kAt = 17 ∧ nAt = 18 ∧ firstAt = 19 ∧ lastAt = 27 ∧
    activeAt = 35 ∧ keyAt = 36 ∧ hasOldAt = 44 ∧ hasNewAt = 45 ∧ oldDoneAt = 46 ∧ newDoneAt = 47 ∧
    oldRootAt = 48 ∧ chunksAt = 75 ∧ lenAt = 76 ∧ endedAt = 77 ∧ depthAt = 78 ∧ stackAt = 79 ∧
    rootSetAt = 223 ∧ rootAt = 224 ∧ headAt = 251 ∧ tailAt = 253 ∧ accAt = 270 ∧ stateWords = 1294 ∧
    depthMax = 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Close an arithmetic goal about register positions. -/
macro "lay" : tactic =>
  `(tactic| (obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := layout; omega))

/-- The registers, each read from its own view. -/
def decR (G : Reg → View) : St where
  banks := (G .tag tagAt).getLsbD 0
  h0 := beF (G .h0) h0At 8
  h := beF (G .h) hAt 8
  k := (G .k kAt).toNat
  n := (G .n nAt).toNat
  first := leF (G .first) firstAt 8
  last := leF (G .last) lastAt 8
  acc := fun i => ⟨(G .acc (accAt + i.val)).toNat % 65536, Nat.mod_lt _ (by decide)⟩
  active := (G .active activeAt).getLsbD 0
  key := leF (G .key) keyAt 8
  hasOld := (G .hasOld hasOldAt).getLsbD 0
  hasNew := (G .hasNew hasNewAt).getLsbD 0
  oldDone := (G .oldDone oldDoneAt).getLsbD 0
  newDone := (G .newDone newDoneAt).getLsbD 0
  oldRoot := outF (G .oldRoot) oldRootAt
  chunks := (G .chunks chunksAt).toNat
  len := (G .len lenAt).toNat
  ended := (G .ended endedAt).getLsbD 0
  stack := (List.range (min (G .depth depthAt).toNat depthMax)).map (entF (G .stack))
  root := if (G .rootSet rootSetAt).getLsbD 0 then some (outF (G .root) rootAt) else none
  head := leF (G .head) headAt 2
  tail := (leF (G .tail) tailAt 17).take 65

/-- The registers a view holds: `Fold.dec` reading a function. -/
def decF (g : View) : St := decR fun _ => g

/-- The view whose register `r` is read from `G r`. -/
def updR (G : Reg → View) : View := fun i => G (reg i) i

/-- The state words of a view, as the ports carry them. -/
def stv (g : View) : List Word := (List.range stateWords).map g

theorem wd_stv (g : View) {i : Nat} (h : i < stateWords) : Fold.wd (stv g) i = g i := by
  simp [Fold.wd, stv, List.getD_eq_getElem?_getD, h]

theorem flatMap_range_congr {β : Type} {n : Nat} {f f' : Nat → List β} (h : ∀ j, j < n → f j = f' j) :
    (List.range n).flatMap f = (List.range n).flatMap f' := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      ih (fun j hj => h j (by omega)), List.flatMap_singleton, List.flatMap_singleton, h n (by omega)]

theorem leAt_stv (g : View) (i n : Nat) (h : i + n ≤ stateWords) : leAt (stv g) i n = leF g i n :=
  flatMap_range_congr fun j hj => by rw [u32At, wd_stv g (by omega)]

theorem beAt_stv (g : View) (i n : Nat) (h : i + n ≤ stateWords) : beAt (stv g) i n = beF g i n :=
  flatMap_range_congr fun j hj => by rw [u32At, wd_stv g (by omega)]

theorem w8At_stv (g : View) (i : Nat) (h : i + 8 ≤ stateWords) : w8At (stv g) i = w8F g i := by
  apply Vector.ext; intro j hj; simp [w8At, w8F, u32At, wd_stv g (show i + j < stateWords by omega)]

theorem w16At_stv (g : View) (i : Nat) (h : i + 16 ≤ stateWords) : w16At (stv g) i = w16F g i := by
  apply Vector.ext; intro j hj; simp [w16At, w16F, u32At, wd_stv g (show i + j < stateWords by omega)]

theorem outputAt_stv (g : View) (i : Nat) (h : i + 27 ≤ stateWords) : outputAt (stv g) i = outF g i := by
  simp only [outputAt, outF, natAt, u32At, w8At_stv g i (by omega), w16At_stv g (i + 8) (by omega),
    wd_stv g (show i + 24 < stateWords by omega), wd_stv g (show i + 25 < stateWords by omega),
    wd_stv g (show i + 26 < stateWords by omega)]

theorem dec_stv (g : View) : dec (stv g) = decF g := by
  have s : ∀ i, i < stateWords → Fold.wd (stv g) i = g i := fun i h => wd_stv g h
  simp only [dec, decF, decR, flagAt, natAt, s tagAt (by decide), s kAt (by decide), s nAt (by decide),
    s activeAt (by decide), s hasOldAt (by decide), s hasNewAt (by decide), s oldDoneAt (by decide),
    s newDoneAt (by decide), s chunksAt (by decide), s lenAt (by decide), s endedAt (by decide),
    s depthAt (by decide), s rootSetAt (by decide),
    beAt_stv g h0At 8 (by decide), beAt_stv g hAt 8 (by decide), leAt_stv g firstAt 8 (by decide),
    leAt_stv g lastAt 8 (by decide), leAt_stv g keyAt 8 (by decide), leAt_stv g headAt 2 (by decide),
    leAt_stv g tailAt 17 (by decide), outputAt_stv g oldRootAt (by decide),
    outputAt_stv g rootAt (by decide), St.mk.injEq, true_and, and_true]
  have e1 : stateWords = 1294 := rfl
  have e2 : accAt = 270 := rfl
  have e3 : stackAt = 79 := rfl
  have e4 : depthMax = 16 := rfl
  refine ⟨?_, ?_⟩
  · funext i; apply Fin.ext; simp only [s _ (show accAt + i.val < stateWords by rw [e1, e2]; omega)]
  · apply List.map_congr_left
    intro j hj
    have hj := List.mem_range.1 hj
    have : j < 16 := by omega
    simp only [entryAt, entF, natAt, w8At_stv g _ (show stackAt + 9 * j + 8 ≤ stateWords by
      rw [e1, e3]; omega), s _ (show stackAt + 9 * j + 8 < stateWords by rw [e1, e3]; omega)]

/-- Registers depend only on the state words. -/
theorem stv_congr {g g' : View} (h : ∀ i, i < stateWords → g' i = g i) : stv g' = stv g :=
  List.map_congr_left fun i hi => h i (List.mem_range.1 hi)

theorem decF_congr {g g' : View} (h : ∀ i, i < stateWords → g' i = g i) : decF g' = decF g := by
  have := congrArg dec (stv_congr h)
  rwa [dec_stv, dec_stv] at this

/-- `leF` as a byte map: byte `p` is byte `p % 4` of word `i + p / 4`. -/
theorem leF_eq (g : View) (i n : Nat) :
    leF g i n = (List.range (4 * n)).map fun p => byteOf (lo32 (g (i + p / 4))) (p % 4) := by
  induction n with
  | zero => simp [leF]
  | succ n ih =>
    rw [leF, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← leF, ih,
      show 4 * (n + 1) = 4 * n + 4 by omega, List.range_add, List.map_append, leBytes32_eq]
    congr 1
    simp only [List.map_map]
    apply List.map_congr_left
    intro p hp
    have := List.mem_range.1 hp
    simp only [Function.comp, show (4 * n + p) / 4 = n by omega, show (4 * n + p) % 4 = p by omega]

theorem leF_length (g : View) (i n : Nat) : (leF g i n).length = 4 * n := by
  rw [leF_eq]; simp

theorem leF_getElem (g : View) (i n p : Nat) (hp : p < (leF g i n).length) :
    (leF g i n)[p] = byteOf (lo32 (g (i + p / 4))) (p % 4) := by
  simp [leF_eq]

theorem leF_congr {g g' : View} {i n : Nat} (h : ∀ j, j < n → g' (i + j) = g (i + j)) :
    leF g' i n = leF g i n :=
  flatMap_range_congr fun j hj => by rw [h j hj]

theorem leF_shift {g g' : View} {i i' n : Nat} (h : ∀ j, j < n → g' (i' + j) = g (i + j)) :
    leF g' i' n = leF g i n :=
  flatMap_range_congr fun j hj => by rw [h j hj]

theorem beF_shift {g g' : View} {i i' n : Nat} (h : ∀ j, j < n → g' (i' + j) = g (i + j)) :
    beF g' i' n = beF g i n :=
  flatMap_range_congr fun j hj => by rw [h j hj]

theorem beF_length (g : View) (i n : Nat) : (beF g i n).length = 4 * n := by
  induction n with
  | zero => simp [beF]
  | succ n ih =>
    rw [beF, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← beF, List.length_append, ih]
    simp [beBytes32, wordBytes]; omega

theorem beF_congr {g g' : View} {i n : Nat} (h : ∀ j, j < n → g' (i + j) = g (i + j)) :
    beF g' i n = beF g i n :=
  flatMap_range_congr fun j hj => by rw [h j hj]

/-! ## Which register a word belongs to -/

section RegAt
/-- Decide `reg (base + j)` from the bound on `j`. -/
macro "reg_tac" : tactic => `(tactic| (unfold reg; repeat' split) <;> first | rfl | (exfalso; lay))

variable {j : Nat}
theorem reg_tag : reg tagAt = .tag := by reg_tac
theorem reg_h0 (h : j < 8) : reg (h0At + j) = .h0 := by reg_tac
theorem reg_h (h : j < 8) : reg (hAt + j) = .h := by reg_tac
theorem reg_k : reg kAt = .k := by reg_tac
theorem reg_n : reg nAt = .n := by reg_tac
theorem reg_first (h : j < 8) : reg (firstAt + j) = .first := by reg_tac
theorem reg_last (h : j < 8) : reg (lastAt + j) = .last := by reg_tac
theorem reg_active : reg activeAt = .active := by reg_tac
theorem reg_key (h : j < 8) : reg (keyAt + j) = .key := by reg_tac
theorem reg_hasOld : reg hasOldAt = .hasOld := by reg_tac
theorem reg_hasNew : reg hasNewAt = .hasNew := by reg_tac
theorem reg_oldDone : reg oldDoneAt = .oldDone := by reg_tac
theorem reg_newDone : reg newDoneAt = .newDone := by reg_tac
theorem reg_oldRoot (h : j < 27) : reg (oldRootAt + j) = .oldRoot := by reg_tac
theorem reg_chunks : reg chunksAt = .chunks := by reg_tac
theorem reg_len : reg lenAt = .len := by reg_tac
theorem reg_ended : reg endedAt = .ended := by reg_tac
theorem reg_depth : reg depthAt = .depth := by reg_tac
theorem reg_stack (h : j < 9 * depthMax) : reg (stackAt + j) = .stack := by reg_tac
theorem reg_rootSet : reg rootSetAt = .rootSet := by reg_tac
theorem reg_root (h : j < 27) : reg (rootAt + j) = .root := by reg_tac
theorem reg_head (h : j < 2) : reg (headAt + j) = .head := by reg_tac
theorem reg_tail (h : j < 17) : reg (tailAt + j) = .tail := by reg_tac
theorem reg_acc (h : j < 1024) : reg (accAt + j) = .acc := by reg_tac
theorem reg_lt {i : Nat} (h : reg i ≠ .none) : i < stateWords := by
  revert h; unfold reg; repeat' split
  all_goals first | (intro; lay) | (intro h; exact absurd rfl h)
end RegAt

theorem upd_at {G : Reg → View} {i : Nat} {r : Reg} (h : reg i = r) : updR G i = G r i := by
  simp only [updR, h]

theorem w8F_congr {g g' : View} {i : Nat} (h : ∀ j, j < 8 → g' (i + j) = g (i + j)) :
    w8F g' i = w8F g i := by
  apply Vector.ext; intro j hj; simp [w8F, h j hj]

theorem w16F_congr {g g' : View} {i : Nat} (h : ∀ j, j < 16 → g' (i + j) = g (i + j)) :
    w16F g' i = w16F g i := by
  apply Vector.ext; intro j hj; simp [w16F, h j hj]

theorem outF_congr {g g' : View} {i : Nat} (h : ∀ j, j < 27 → g' (i + j) = g (i + j)) :
    outF g' i = outF g i := by
  unfold outF
  rw [w8F_congr (fun j hj => h j (by omega)),
    w16F_congr (g := g) (fun j hj => by rw [Nat.add_assoc]; exact h (8 + j) (by omega)), h 24 (by omega),
    h 25 (by omega), h 26 (by omega)]

/-- **The registers of a view assembled register by register** are read from their own views. -/
theorem decF_updR (G : Reg → View) : decF (updR G) = decR G := by
  simp only [decF, decR, St.mk.injEq]
  refine ⟨by rw [upd_at reg_tag], beF_congr fun j hj => upd_at (reg_h0 hj),
    beF_congr fun j hj => upd_at (reg_h hj), by rw [upd_at reg_k], by rw [upd_at reg_n],
    leF_congr fun j hj => upd_at (reg_first hj), leF_congr fun j hj => upd_at (reg_last hj),
    funext fun i => Fin.ext (by
      show (updR G (accAt + i.val)).toNat % 65536 = _; rw [upd_at (reg_acc i.isLt)]),
    by rw [upd_at reg_active],
    leF_congr fun j hj => upd_at (reg_key hj), by rw [upd_at reg_hasOld],
    by rw [upd_at reg_hasNew], by rw [upd_at reg_oldDone], by rw [upd_at reg_newDone],
    outF_congr fun j hj => upd_at (reg_oldRoot hj), by rw [upd_at reg_chunks],
    by rw [upd_at reg_len], by rw [upd_at reg_ended], ?_, by rw [upd_at reg_rootSet,
      outF_congr fun j hj => upd_at (reg_root hj)],
    leF_congr fun j hj => upd_at (reg_head hj), by rw [leF_congr fun j hj => upd_at (reg_tail hj)]⟩
  rw [upd_at reg_depth]
  apply List.map_congr_left
  intro j hj
  have hj : j < depthMax := by have := List.mem_range.1 hj; omega
  simp only [entF]
  have e1 : w8F (updR G) (stackAt + 9 * j) = w8F (G .stack) (stackAt + 9 * j) :=
    w8F_congr fun k hk => by rw [Nat.add_assoc]; exact upd_at (reg_stack (by unfold depthMax at *; omega))
  have e2 : updR G (stackAt + 9 * j + 8) = G .stack (stackAt + 9 * j + 8) := by
    rw [Nat.add_assoc]; exact upd_at (reg_stack (by unfold depthMax at *; omega))
  rw [e1, e2]

/-! ## Actions -/

theorem Acts.trans {s m t : St} (a : Acts s m) (b : Acts m t) : Acts s t := by
  induction a with
  | refl => exact b
  | cons x _ ih => exact Acts.cons x (ih b)

theorem Acts.one {s t : St} (a : Act s t) : Acts s t := Acts.cons a (Acts.refl t)

/-! ## Masks -/

/-- All ones when `b`, zero otherwise. -/
def Mask (v : Word) (b : Bool) : Prop := v = if b then BitVec.allOnes 64 else 0#64

/-- Bit 63 of word `f` spread over the word. -/
def msk (f : Nat) : SlabLin := SlabLin.shift f (.sar 63)

/-- Bit 63 of a word. -/
def top (x : Word) : Bool := x.getLsbD 63

theorem sar63 (x : Word) : x.sshiftRight 63 = if x.getLsbD 63 then BitVec.allOnes 64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]
  have lhs : (!decide (64 ≤ i) && if 63 + i < 64 then x.getLsbD (63 + i) else x.getLsbD (64 - 1)) =
      x.getLsbD 63 := by
    by_cases i0 : i = 0
    · subst i0; rfl
    · simp only [show ¬ 64 ≤ i by omega, show ¬ 63 + i < 64 by omega, decide_false, Bool.not_false,
        Bool.true_and, ↓reduceIte]
  rw [lhs]
  cases h : x.getLsbD 63
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_zero]
  · simp only [↓reduceIte, BitVec.getLsbD_allOnes, hi, decide_true]

theorem msk_mask (w : Nat → BitVec 64) (f : Nat) : Mask ((msk f).eval w) (top (w f)) := by
  rw [msk, eval_shift]
  exact sar63 (w f)

theorem Mask.ones {v : Word} (h : Mask v true) : v = BitVec.allOnes 64 := h

theorem Mask.zero {v : Word} (h : Mask v false) : v = 0#64 := h

theorem Mask.not {v : Word} {b : Bool} (h : Mask v b) : Mask (~~~v) (!b) := by
  cases b <;> simp_all [Mask]

theorem Mask.not_lin {l : SlabLin} {w : Nat → BitVec 64} {b : Bool} (h : Mask (l.eval w) b) :
    Mask (l.not.eval w) (!b) := by
  rw [eval_not]; exact h.not

theorem Mask.xor {v v' : Word} {b b' : Bool} (h : Mask v b) (h' : Mask v' b') (ex : !(b && b')) :
    Mask (v ^^^ v') (b || b') := by
  cases b <;> cases b' <;> simp_all [Mask]

theorem Mask.and {v v' : Word} {b b' : Bool} (h : Mask v b) (h' : Mask v' b') :
    Mask (v &&& v') (b && b') := by
  cases b <;> cases b' <;> simp_all [Mask]

theorem Mask.top {v : Word} {b : Bool} (h : Mask v b) : top v = b := by
  cases b <;> simp_all [Mask, FoldStep.top]

/-- `out` is `x` under an all-ones mask `m`, `old` under a zero mask. -/
def selRow (m x : SlabLin) (old out : Nat) : SlabAndRow :=
  ⟨m, x.xor (SlabLin.word old), (SlabLin.word out).xor (SlabLin.word old)⟩

theorem selRow_sound {w : Nat → BitVec 64} {m x : SlabLin} {old out : Nat} {b : Bool}
    (h : (selRow m x old out).Sat w) (hm : Mask (m.eval w) b) :
    w out = if b then x.eval w else w old := by
  have e := PanZk.Passkey.Sha256Slab.andRow_eq h
  simp only [eval_xor, eval_word] at e
  rw [hm] at e
  cases b with
  | true =>
    simp only [↓reduceIte, BitVec.allOnes_and] at e ⊢
    have := congrArg (· ^^^ w old) e
    simpa [BitVec.xor_assoc] using this
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and] at e ⊢
    have := congrArg (· ^^^ w old) e
    simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at this
    exact this

/-- `L` is zero under an all-ones mask `m`. -/
def gzRow (m L : SlabLin) : SlabAndRow := ⟨m, L, SlabLin.zero⟩

theorem gzRow_sound {w : Nat → BitVec 64} {m L : SlabLin} (h : (gzRow m L).Sat w)
    (hm : Mask (m.eval w) true) : L.eval w = 0#64 := by
  have e := PanZk.Passkey.Sha256Slab.andRow_eq h
  rw [eval_zero, hm.ones, BitVec.allOnes_and] at e
  exact e.symm

/-! ## Bits of words -/

theorem top_shr (x : Word) : (x >>> 63).toNat = if top x then 1 else 0 := by
  have := BankStep.top_bit x
  rw [← this, top]
  rw [BitVec.getLsbD_ushiftRight]
  cases x.getLsbD 63 <;> rfl

/-- Bit 0 of word `i` moved to bit 63: a row `gzRow m (bit0 i)` says bit 0 is clear. -/
def bit0 (i : Nat) : SlabLin := SlabLin.shift i (.sll 63)

theorem bit0_zero {w : Nat → BitVec 64} {i : Nat} (h : (bit0 i).eval w = 0#64) :
    (w i).getLsbD 0 = false := by
  rw [bit0, eval_shift, eval_sll _ _ (by decide)] at h
  have := congrArg (fun v => v.getLsbD 63) h
  simpa [BitVec.getLsbD_shiftLeft] using this

/-- Bit 0 of word `i`, inverted, at bit 63: `gzRow m (bit1 i)` says bit 0 is set. -/
def bit1 (i : Nat) : SlabLin := (bit0 i).xor (SlabLin.const (BitVec.allOnes 64 <<< 63))

theorem bit1_one {w : Nat → BitVec 64} {i : Nat} (h : (bit1 i).eval w = 0#64) :
    (w i).getLsbD 0 = true := by
  rw [bit1, eval_xor, eval_const, bit0, eval_shift, eval_sll _ _ (by decide)] at h
  have := congrArg (fun v => v.getLsbD 63) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero] at this
  cases e : (w i).getLsbD 0
  · simp only [show (63 : UInt8).toNat = 63 from rfl, Nat.lt_irrefl, decide_false, Bool.not_false,
      Nat.sub_self, e] at this
    simp at this
  · rfl

theorem bool_of_ite {b : Bool} {P : Prop} [Decidable P]
    (h : (if b = true then 1 else 0 : Nat) = if P then 1 else 0) : b = decide P := by
  by_cases hp : P <;> cases b <;> simp_all

/-! ## Carry rows -/

/-- Word `c`'s bit 63 is set exactly when `x` is not zero (the carry out of `x + 2^64 - 1`). -/
def nzRow (x : SlabLin) (c : Nat) : SlabAndRow :=
  carryRow x (SlabLin.const (BitVec.allOnes 64)) SlabLin.zero c

theorem nzRow_sound {w : Nat → BitVec 64} {x : SlabLin} {c : Nat} (h : (nzRow x c).Sat w) :
    top (w c) = decide (x.eval w ≠ 0#64) := by
  have s := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) h).1
  rw [eval_const, eval_zero, top_shr, BitVec.getLsbD_zero, Bool.toNat_false, Nat.add_zero,
    BitVec.toNat_allOnes] at s
  rw [bool_of_ite s]
  have hx : x.eval w ≠ 0#64 ↔ (x.eval w).toNat ≠ 0 := by
    constructor
    · intro hne heq; exact hne (BitVec.eq_of_toNat_eq (by rw [heq]; rfl))
    · intro hne heq; exact hne (by rw [heq]; rfl)
  have := (x.eval w).isLt
  apply decide_eq_decide.2
  rw [hx]
  omega

/-- Word `c`'s bit 63 is set exactly when `y ≤ x` (the carry out of `x + ¬y + 1`). -/
def geRow (x y : SlabLin) (c : Nat) : SlabAndRow := carryRow x y.not (SlabLin.const 1#64) c

theorem geRow_sound {w : Nat → BitVec 64} {x y : SlabLin} {c : Nat} (h : (geRow x y c).Sat w) :
    top (w c) = decide ((y.eval w).toNat ≤ (x.eval w).toNat) := by
  have s := (carryRow_spec (fun i hi => by rw [eval_const]; exact one_bits i hi) h).1
  rw [eval_const, eval_not, top_shr, BitVec.toNat_not] at s
  have one : ((1#64).getLsbD 0).toNat = 1 := by decide
  rw [one] at s
  have := (y.eval w).isLt
  rw [bool_of_ite s]
  apply decide_eq_decide.2
  omega

/-- `x + y`, read with the carry word `c` of `addRow x y c` (no wrap when both are small). -/
theorem add_toNat {w : Nat → BitVec 64} {x y : SlabLin} {c : Nat}
    (h : (PanZk.Passkey.Sha256Slab.addRow x y c).Sat w) (hs : (x.eval w).toNat + (y.eval w).toNat < 2 ^ 64) :
    ((PanZk.Passkey.Sha256Slab.sumLin x y c).eval w).toNat = (x.eval w).toNat + (y.eval w).toNat := by
  rw [PanZk.Passkey.Sha256Slab.addRow_sum h, BitVec.toNat_add, Nat.mod_eq_of_lt hs]

/-- `z = x ∧ ¬(2^k - 1)`: when `z` is zero, `x < 2^k`. -/
def hiRow (x : SlabLin) (k z : Nat) : SlabAndRow :=
  ⟨x, SlabLin.const (~~~ (BitVec.ofNat 64 (2 ^ k - 1))), SlabLin.word z⟩

theorem hiRow_sound {w : Nat → BitVec 64} {x : SlabLin} {k z : Nat} (h : (hiRow x k z).Sat w)
    (hz : w z = 0#64) : (x.eval w).toNat < 2 ^ k := by
  have e := PanZk.Passkey.Sha256Slab.andRow_eq h
  rw [eval_word, eval_const, hz] at e
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [BitVec.testBit_toNat]
  by_cases i64 : i < 64
  · have := congrArg (fun v => v.getLsbD i) e
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one, i64, decide_true, Bool.true_and,
      show ¬ i < k by omega, decide_false, Bool.not_false, Bool.and_true, Nat.zero_testBit] at this
    exact this.symm
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- The words from base `B`. -/
def view (w : Nat → BitVec 64) (B : Nat) : View := fun i => w (B + i)

/-! ## Bytes and their order -/

theorem byteOf_toNat (x : UInt32) (k : Nat) : (byteOf x k).toNat = x.toNat / 256 ^ k % 256 := by
  simp [byteOf, UInt8.toNat_ofNat']

theorem leF_getElem_toNat (g : View) (i n p : Nat) (hp : p < (leF g i n).length) :
    (leF g i n)[p].toNat = (lo32 (g (i + p / 4))).toNat / 256 ^ (p % 4) % 256 := by
  rw [leF_getElem, byteOf_toNat]

/-- A byte row reading byte `p` of the words from `ib` gives that byte of their `leF`. -/
theorem byteRow_leF {w : Nat → BitVec 64} {ib p t n : Nat} (h : (BankStep.byteRow ib p t).Sat w)
    (hp : p < (leF (view w ib) 0 n).length) : (w t).toNat = (leF (view w ib) 0 n)[p].toNat := by
  rw [BankStep.byteRow_sound h, leF_getElem_toNat, BankStep.imgByte, u_eq_lo32]
  simp [view]

/-- The carry out of a borrow chain over 32 byte words, most significant first, says the bytes
compare lexicographically. -/
theorem lt_of_chain {w : Nat → BitVec 64} {X Y c : Nat} (xs ys : Bytes) (hx : xs.length = 32)
    (hy : ys.length = 32) (bx : ∀ p (hp : p < 32), (w (X + p)).toNat = (xs[p]'(by omega)).toNat)
    (by' : ∀ p (hp : p < 32), (w (Y + p)).toNat = (ys[p]'(by omega)).toNat)
    (h : ∀ r ∈ BankStep.ltRows ((List.range 32).map fun p =>
      (SlabLin.word (X + p), SlabLin.word (Y + p))) c, r.Sat w)
    (t : top (w c) = true) : xs < ys := by
  have chain := BankStep.ltRows_sound w _ c (by simp) h
  rw [top_shr, t] at chain
  have lt := chain.1 rfl
  simp only [List.map_map, Function.comp_def, eval_word] at lt
  have ex : (List.range 32).map (fun p => (w (X + p)).toNat) = xs.map UInt8.toNat := by
    apply List.ext_getElem (by simp [hx])
    intro p h1 h2; simp only [List.getElem_map, List.getElem_range]; exact bx p (by simpa using h1)
  have ey : (List.range 32).map (fun p => (w (Y + p)).toNat) = ys.map UInt8.toNat := by
    apply List.ext_getElem (by simp [hy])
    intro p h1 h2; simp only [List.getElem_map, List.getElem_range]; exact by' p (by simpa using h1)
  rw [ex, ey] at lt
  exact BankStep.lex_of_D_lt xs ys (by rw [hx, hy]) lt

theorem Mask.of_zero {v : Word} {b : Bool} (h : Mask v b) (z : v = 0#64) : b = false := by
  cases b
  · rfl
  · rw [h.ones] at z; exact absurd z (by decide)

theorem gzRow_word {w : Nat → BitVec 64} {m : SlabLin} {z : Nat} (h : (gzRow m (SlabLin.word z)).Sat w)
    (hm : Mask (m.eval w) true) : w z = 0#64 := by
  have := gzRow_sound h hm; rwa [eval_word] at this

theorem toNat_eq_zero {x : Word} : x.toNat = 0 ↔ x = 0#64 := by
  constructor
  · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  · intro h; rw [h]; rfl

/-! ## A stage: every state word through one select row -/

/-- Word `B' + i` is `nw (reg i) i` under the mask of register `reg i`, word `B + i` otherwise. -/
def stageRows (mask : Reg → SlabLin) (nw : Reg → Nat → SlabLin) (B B' : Nat) : List SlabAndRow :=
  (List.range stateWords).map fun i => selRow (mask (reg i)) (nw (reg i) i) (B + i) (B' + i)


/-- **A stage writes the registers its masks select.** -/
theorem stage_sound {w : Nat → BitVec 64} {mask : Reg → SlabLin} {nw : Reg → Nat → SlabLin} {B B' : Nat}
    (h : ∀ r ∈ stageRows mask nw B B', r.Sat w) (M : Reg → Bool)
    (hM : ∀ r, Mask ((mask r).eval w) (M r)) :
    decF (view w B') = decR fun r => bif M r then (fun i => (nw r i).eval w) else view w B := by
  rw [← decF_updR]
  apply decF_congr
  intro i hi
  have := selRow_sound (h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)) (hM (reg i))
  simp only [view, this, updR]
  cases M (reg i) <;> rfl

/-- A stage whose masks are all off copies its input. -/
theorem stage_off {w : Nat → BitVec 64} {mask : Reg → SlabLin} {nw : Reg → Nat → SlabLin} {B B' : Nat}
    (h : ∀ r ∈ stageRows mask nw B B', r.Sat w) (hM : ∀ r, Mask ((mask r).eval w) false) :
    decF (view w B') = decF (view w B) := by
  rw [stage_sound h (fun _ => false) hM]
  rfl

theorem mask_zero (w : Nat → BitVec 64) : Mask (SlabLin.zero.eval w) false := rfl

/-- The mask `m` on the registers `regs`, zero on the others. -/
def regMask (regs : Reg → Bool) (m : SlabLin) (r : Reg) : SlabLin := if regs r then m else SlabLin.zero

/-- **A stage gated by one mask**: off, it copies its input; on, it writes the registers `regs`. -/
theorem stage_regs {w : Nat → BitVec 64} {regs : Reg → Bool} {m : SlabLin} {nw : Reg → Nat → SlabLin}
    {B B' : Nat} (h : ∀ r ∈ stageRows (regMask regs m) nw B B', r.Sat w) {b : Bool}
    (hm : Mask (m.eval w) b) :
    decF (view w B') = bif b then decR (fun r => bif regs r then (fun i => (nw r i).eval w) else view w B)
      else decF (view w B) := by
  rw [stage_sound h (fun r => b && regs r) (fun r => by
    unfold regMask; cases regs r <;> simp only [Bool.and_true, Bool.and_false, ↓reduceIte, Bool.false_eq_true]
    · exact mask_zero w
    · exact hm)]
  cases b <;> simp only [Bool.false_and, Bool.true_and, Bool.cond_false, Bool.cond_true] <;> rfl

/-! ## BLAKE3 compressions -/

/-- One BLAKE3 compression reading its inputs where `x` says, writing `compWords` words from `n`. -/
def comp (x : Blake3Slab.Inputs) (n : Nat) : List SlabAndRow := Blake3Slab.compressRows x n

def compWords : Nat := Blake3Slab.freshWords

/-- Output word `i` of the compression writing from `n`. -/
def compOut (n i : Nat) : Nat := n + 784 + i

theorem comp_sound (x : Blake3Slab.Inputs) (n : Nat) (w : Nat → BitVec 64) (cv : W8) (m : W16)
    (t : Nat) (len flags : UInt32) (h : ∀ r ∈ comp x n, r.Sat w)
    (hcv : ∀ i : Fin 8, lo32 (w (x.cv i)) = cv[i])
    (hm : ∀ i : Fin 16, lo32 (w (x.msg i)) = m[i])
    (hiv : ∀ k : Fin 4, lo32 (w (x.iv k)) = iv[k])
    (ht : lo32 (w (x.param 0)) = UInt32.ofNat t) (hth : lo32 (w (x.param 1)) = UInt32.ofNat (t / 2 ^ 32))
    (hlen : lo32 (w (x.param 2)) = len) (hflags : lo32 (w (x.param 3)) = flags) :
    ∀ i : Fin 16, lo32 (w (compOut n i.val)) = (compress cv m t len flags)[i] := by
  intro i
  rw [← u_eq_lo32]
  exact Blake3Slab.compressRows_sound x n w cv m t len flags h
    (fun i => by rw [u_eq_lo32]; exact hcv i) (fun i => by rw [u_eq_lo32]; exact hm i)
    (fun i => by rw [u_eq_lo32]; exact hiv i) (by rw [u_eq_lo32]; exact ht)
    (by rw [u_eq_lo32]; exact hth) (by rw [u_eq_lo32]; exact hlen) (by rw [u_eq_lo32]; exact hflags) i

end PanZk.Solana.FoldStep
