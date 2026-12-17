import Dsig.Compiler.ArxReloc
import Dsig.Compiler.SlabArx
import PanZk.Zkvm.Sha256XorAnd
import PanZk.Solana.Blake3

/-!
# The BLAKE3 compression function as an add-rotate-xor program

`prog : Dsig.Compiler.Arx.Prog 32` computes `Blake3.compress`: registers `0 .. 7` are the
chaining value, `8 .. 23` the message words, `24` and `25` the counter's low and high words, `26`
the block length and `27` the flags (`inputs`). Its first four ops are `lin` constants holding the
IV words (registers `28 .. 31`). One `G` is ten ops (`gProg`): six additions and four `lin` ops,
each the rotation of an XOR of two registers. The 56 `G`s run in round order with the message
registers permuted between rounds, as `Blake3.rounds` permutes the message. The last 16 ops are
`lin` ops forming the output words `s[i] ⊕ s[i + 8]` and `s[i + 8] ⊕ cv[i]`, and they are the
program's outputs: the first 8 the next chaining value, all 16 one extended-output block.

The coprocessor `ArxCo` commits per instance the 28 inputs, one advice word per addition
(`prog.adviceWords = 336`) and the 16 outputs; `lin` ops are free.

`prog_eval`: for every chaining value, message block, counter, block length and flags, the
program's outputs on `inputs cv m t len flags` are the 16 words of `compress cv m t len flags`.
With `Dsig.Compiler.Arx.rel_sound`, every input, advice and output assignment the coprocessor
accepts for `prog` carries the BLAKE3 compression of its inputs. `prog_wf`: registers in range.
`panzk-arx-emit` writes `Dsig.Compiler.Arx.encode prog` as `blake3_compress.arxp`.
-/

namespace PanZk.Solana.Blake3Arx

open Dsig.Compiler.Arx
open Dsig.Emit.RealCrypto (rotr)
open PanZk.Zkvm.Sha256XorAnd (rotr_bit)
open PanZk.Solana.Blake3

set_option autoImplicit false

abbrev BV := BitVec 32

/-! ## Words -/

theorem rotateRight_xor (x y : BV) (k : Nat) :
    (x ^^^ y).rotateRight k = x.rotateRight k ^^^ y.rotateRight k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateRight, BitVec.getLsbD_xor]
  split <;> simp [hi]

theorem rotr_toBitVec (x : UInt32) (r : Nat) (hr : r < 32) :
    (rotr x (UInt32.ofNat r)).toBitVec = x.toBitVec.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [rotr_bit x r hr i hi, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hr]
  split
  · congr 1; omega
  · simp only [hi, decide_true, Bool.true_and]; congr 1; omega

theorem zero_xor' (x : BV) : (0 : BV) ^^^ x = x := BitVec.zero_xor

/-! ## Registers carrying words -/

/-- Register `loc i` of `vs` carries word `i` of `s`. -/
def Holds {k : Nat} (vs : List BV) (loc : Fin k → Nat) (s : Vector UInt32 k) : Prop :=
  ∀ i : Fin k, loc i < vs.length ∧ vs.getD (loc i) 0 = s[i].toBitVec

theorem Holds.append {k : Nat} {vs : List BV} {loc : Fin k → Nat} {s : Vector UInt32 k}
    (h : Holds vs loc s) (ws : List BV) : Holds (vs ++ ws) loc s := by
  intro i
  obtain ⟨h1, h2⟩ := h i
  refine ⟨by simp only [List.length_append]; omega, ?_⟩
  rw [getD_append_lt h1, h2]

theorem Holds.evalOps {k : Nat} {vs : List BV} {loc : Fin k → Nat} {s : Vector UInt32 k}
    (h : Holds vs loc s) (ops : List (Op 32)) : Holds (evalOps vs ops) loc s := by
  obtain ⟨t, ht, -⟩ := evalOps_prefix ops vs
  rw [ht]
  exact h.append t

/-! ## One `G` -/

/-- One `G` reading state registers `pa pb pc pd` and message registers `mx my`, writing the ten
registers from `n`: `a + b`, `a1`, `d1`, `c1`, `b1`, `a1 + b1`, `a2`, `d2`, `c2`, `b2`. The new
`a, b, c, d` are registers `n + 6, n + 9, n + 8, n + 7`. -/
def gProg (pa pb pc pd mx my n : Nat) : List (Op 32) :=
  [.add pa pb,
   .add n mx,
   .lin 0 [(pd, .rotr 16), (n + 1, .rotr 16)],
   .add pc (n + 2),
   .lin 0 [(pb, .rotr 12), (n + 3, .rotr 12)],
   .add (n + 1) (n + 4),
   .add (n + 5) my,
   .lin 0 [(n + 2, .rotr 8), (n + 6, .rotr 8)],
   .add (n + 3) (n + 7),
   .lin 0 [(n + 4, .rotr 7), (n + 8, .rotr 7)]]

/-- The ten registers `gProg` writes, given the values it reads. -/
def gVals (A B C D X Y : BV) : List BV :=
  let s := A + B
  let a1 := s + X
  let d1 := 0 ^^^ D.rotateRight 16 ^^^ a1.rotateRight 16
  let c1 := C + d1
  let b1 := 0 ^^^ B.rotateRight 12 ^^^ c1.rotateRight 12
  let t := a1 + b1
  let a2 := t + Y
  let d2 := 0 ^^^ d1.rotateRight 8 ^^^ a2.rotateRight 8
  let c2 := c1 + d2
  let b2 := 0 ^^^ b1.rotateRight 7 ^^^ c2.rotateRight 7
  [s, a1, d1, c1, b1, t, a2, d2, c2, b2]

theorem gProg_eval (vs : List BV) (pa pb pc pd mx my : Nat) (ha : pa < vs.length)
    (hb : pb < vs.length) (hc : pc < vs.length) (hd : pd < vs.length) (hx : mx < vs.length)
    (hy : my < vs.length) :
    evalOps vs (gProg pa pb pc pd mx my vs.length) =
      vs ++ gVals (vs.getD pa 0) (vs.getD pb 0) (vs.getD pc 0) (vs.getD pd 0) (vs.getD mx 0)
        (vs.getD my 0) := by
  simp [gProg, gVals, evalOps, evalOp, linVal, Sh.eval, List.getElem?_append_left, ha, hb, hc, hd, hx, hy]

/-- `gVals` on the words of `A B C D X Y` is `G`'s intermediate values: registers `6, 9, 8, 7`
are `G`'s new `a, b, c, d`. -/
theorem gVals_spec (A B C D X Y : UInt32) :
    let a1 := A + B + X
    let d1 := rotr (D ^^^ a1) 16
    let c1 := C + d1
    let b1 := rotr (B ^^^ c1) 12
    let a2 := a1 + b1 + Y
    let d2 := rotr (d1 ^^^ a2) 8
    let c2 := c1 + d2
    let b2 := rotr (b1 ^^^ c2) 7
    gVals A.toBitVec B.toBitVec C.toBitVec D.toBitVec X.toBitVec Y.toBitVec =
      [(A + B).toBitVec, a1.toBitVec, d1.toBitVec, c1.toBitVec, b1.toBitVec, (a1 + b1).toBitVec,
        a2.toBitVec, d2.toBitVec, c2.toBitVec, b2.toBitVec] := by
  have r16 (x : UInt32) : (rotr x 16).toBitVec = x.toBitVec.rotateRight 16 := rotr_toBitVec x 16 (by decide)
  have r12 (x : UInt32) : (rotr x 12).toBitVec = x.toBitVec.rotateRight 12 := rotr_toBitVec x 12 (by decide)
  have r8 (x : UInt32) : (rotr x 8).toBitVec = x.toBitVec.rotateRight 8 := rotr_toBitVec x 8 (by decide)
  have r7 (x : UInt32) : (rotr x 7).toBitVec = x.toBitVec.rotateRight 7 := rotr_toBitVec x 7 (by decide)
  simp only [gVals, zero_xor', UInt32.toBitVec_add, UInt32.toBitVec_xor, r16, r12, r8, r7,
    rotateRight_xor]

/-! ## Rounds -/

/-- Ops so far, the register holding each of the 16 state words, and the next register. -/
structure Emit where
  ops : List (Op 32)
  loc : Fin 16 → Nat
  next : Nat

def upd (f : Fin 16 → Nat) (i : Fin 16) (v : Nat) : Fin 16 → Nat := fun j => if j = i then v else f j

def gEmit (mloc : Fin 16 → Nat) (e : Emit) (o : GOp) : Emit :=
  ⟨e.ops ++ gProg (e.loc o.a) (e.loc o.b) (e.loc o.c) (e.loc o.d) (mloc o.x) (mloc o.y) e.next,
   upd (upd (upd (upd e.loc o.a (e.next + 6)) o.b (e.next + 9)) o.c (e.next + 8)) o.d (e.next + 7),
   e.next + 10⟩

def roundEmit (mloc : Fin 16 → Nat) (e : Emit) : Emit := gOps.foldl (gEmit mloc) e

/-- `n` rounds; the message registers are permuted after each, as the message is. -/
def roundsEmit : Nat → (Fin 16 → Nat) → Emit → Emit
  | 0, _, e => e
  | n + 1, mloc, e => roundsEmit n (fun i => mloc (perm i)) (roundEmit mloc e)

/-- Running `e.ops` from `inp` gives `e.next` registers, and `e.loc` holds the state `s`. -/
def Inv (inp : List BV) (e : Emit) (s : W16) : Prop :=
  (evalOps inp e.ops).length = e.next ∧ Holds (evalOps inp e.ops) e.loc s

theorem gEmit_sound (inp : List BV) (mloc : Fin 16 → Nat) (m : W16) (hm : Holds inp mloc m)
    (e : Emit) (o : GOp) (s : W16) (hs : Inv inp e s) :
    Inv inp (gEmit mloc e o) (g s o.a o.b o.c o.d m[o.x] m[o.y]) := by
  obtain ⟨hn, hh⟩ := hs
  have hm' := hm.evalOps e.ops
  simp only [Inv, gEmit, evalOps_append]
  generalize evalOps inp e.ops = vs at hn hh hm'
  rw [← hn, gProg_eval vs _ _ _ _ _ _ (hh o.a).1 (hh o.b).1 (hh o.c).1 (hh o.d).1 (hm' o.x).1 (hm' o.y).1,
    (hh o.a).2, (hh o.b).2, (hh o.c).2, (hh o.d).2, (hm' o.x).2, (hm' o.y).2, gVals_spec]
  refine ⟨by simp, ?_⟩
  intro j
  simp only [upd, g]
  by_cases hd : j = o.d
  · subst hd; simp
  · by_cases hc : j = o.c
    · subst hc; simp [Fin.val_inj, Ne.symm hd, hd]
    · by_cases hb : j = o.b
      · subst hb; simp [Fin.val_inj, Ne.symm hd, Ne.symm hc, hd, hc]
      · by_cases ha : j = o.a
        · subst ha; simp [Fin.val_inj, Ne.symm hd, Ne.symm hc, Ne.symm hb, hd, hc, hb]
        · obtain ⟨hj1, hj2⟩ := hh j
          refine ⟨?_, ?_⟩
          · simp only [hd, hc, hb, ha, ↓reduceIte, List.length_append]; omega
          · simp only [hd, hc, hb, ha, ↓reduceIte, getD_append_lt hj1, hj2]
            simp [Fin.val_inj, Ne.symm hd, Ne.symm hc, Ne.symm hb, Ne.symm ha]

theorem foldl_sound (inp : List BV) (mloc : Fin 16 → Nat) (m : W16) (hm : Holds inp mloc m)
    (ops : List GOp) (e : Emit) (s : W16) (hs : Inv inp e s) :
    Inv inp (ops.foldl (gEmit mloc) e) (ops.foldl (fun s o => g s o.a o.b o.c o.d m[o.x] m[o.y]) s) := by
  induction ops generalizing e s with
  | nil => exact hs
  | cons o os ih => exact ih _ _ (gEmit_sound inp mloc m hm e o s hs)

theorem roundsEmit_sound (inp : List BV) (n : Nat) (mloc : Fin 16 → Nat) (m : W16)
    (hm : Holds inp mloc m) (e : Emit) (s : W16) (hs : Inv inp e s) :
    Inv inp (roundsEmit n mloc e) (rounds n s m) := by
  induction n generalizing mloc m e s with
  | zero => exact hs
  | succ n ih =>
    simp only [roundsEmit, rounds]
    refine ih (fun i => mloc (perm i)) (permute m) ?_ _ _ (foldl_sound inp mloc m hm gOps e s hs)
    intro i
    simpa [permute] using hm (perm i)

/-! ## The program -/

/-- The four IV words as `lin` constants: registers `28 .. 31`. -/
def ivOps : List (Op 32) :=
  [.lin iv[0].toBitVec [], .lin iv[1].toBitVec [], .lin iv[2].toBitVec [], .lin iv[3].toBitVec []]

/-- The initial state's registers: the chaining value `0 .. 7`, the IV `28 .. 31`, the counter,
block length and flags `24 .. 27`. -/
def initLoc (i : Fin 16) : Nat :=
  if i.val < 8 then i.val else if i.val < 12 then 20 + i.val else 12 + i.val

/-- Message word `i` is register `8 + i`. -/
def msgLoc (i : Fin 16) : Nat := 8 + i.val

/-- The seven rounds: 560 ops after the IV's four, writing registers `32 .. 591`. -/
def roundsE : Emit := roundsEmit 7 msgLoc ⟨ivOps, initLoc, 32⟩

/-- The register holding state word `i` after the rounds. -/
def outLoc (i : Nat) : Nat := if h : i < 16 then roundsE.loc ⟨i, h⟩ else 0

/-- Output word `i`: state `i` xor state `i + 8`, or state `i` xor chaining word `i - 8`. -/
def outOp (i : Nat) : Op 32 :=
  .lin 0 [(outLoc i, .id), (if i < 8 then outLoc (i + 8) else i - 8, .id)]

def outOps : List (Op 32) := (List.range 16).map outOp

/-- **The BLAKE3 compression function**: 28 inputs (`inputs`), 580 ops of which 336 are
additions, 16 outputs (registers `592 .. 607`). -/
def prog : Prog 32 where
  inputs := 28
  ops := roundsE.ops ++ outOps
  outputs := (List.range 16).map (roundsE.next + ·)

/-- Input register `k`: chaining value `0 .. 7`, message block `8 .. 23`, counter low and high
words, block length, flags. -/
def inWord (cv : W8) (m : W16) (t : Nat) (len flags : UInt32) (k : Fin 28) : UInt32 :=
  if k.val < 8 then cv[k.val % 8] else if k.val < 24 then m[(k.val - 8) % 16]
  else #v[UInt32.ofNat t, UInt32.ofNat (t / 2 ^ 32), len, flags][(k.val - 24) % 4]

/-- The 28 input registers. -/
def inputs (cv : W8) (m : W16) (t : Nat) (len flags : UInt32) : List BV :=
  List.ofFn fun k => (inWord cv m t len flags k).toBitVec

/-! ## The program computes `compress` -/

theorem inputs_length (cv : W8) (m : W16) (t : Nat) (len flags : UInt32) :
    (inputs cv m t len flags).length = 28 := by
  simp [inputs]

theorem inputs_getD (cv : W8) (m : W16) (t : Nat) (len flags : UInt32) (k : Nat) (hk : k < 28) :
    (inputs cv m t len flags).getD k 0 = (inWord cv m t len flags ⟨k, hk⟩).toBitVec := by
  rw [inputs, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hk, ↓reduceDIte, Option.getD_some]

theorem inputs_cv (cv : W8) (m : W16) (t : Nat) (len flags : UInt32) :
    Holds (inputs cv m t len flags) (fun i : Fin 8 => i.val) cv := by
  intro i
  have hi := i.isLt
  refine ⟨by simp only [inputs_length]; omega, ?_⟩
  simp only []
  rw [inputs_getD _ _ _ _ _ _ (by omega)]
  simp [inWord, hi, Nat.mod_eq_of_lt hi]

theorem inputs_msg (cv : W8) (m : W16) (t : Nat) (len flags : UInt32) :
    Holds (inputs cv m t len flags) msgLoc m := by
  intro i
  have hi := i.isLt
  refine ⟨by rw [inputs_length, msgLoc]; omega, ?_⟩
  rw [msgLoc, inputs_getD _ _ _ _ _ _ (by omega)]
  simp [inWord, Nat.mod_eq_of_lt hi, show ¬ (8 + i.val < 8) by omega, show 8 + i.val < 24 by omega]

theorem start_inv (cv : W8) (m : W16) (t : Nat) (len flags : UInt32) :
    Inv (inputs cv m t len flags) ⟨ivOps, initLoc, 32⟩ (start cv t len flags) := by
  have he : evalOps (inputs cv m t len flags) ivOps = inputs cv m t len flags ++
      [iv[0].toBitVec, iv[1].toBitVec, iv[2].toBitVec, iv[3].toBitVec] := by
    simp [ivOps, evalOps, evalOp, linVal]
  have hl := inputs_length cv m t len flags
  refine ⟨by rw [he]; simp [hl], ?_⟩
  rw [he]
  intro ⟨i, hi⟩
  refine ⟨by simp only [initLoc, List.length_append, hl, List.length_cons, List.length_nil]; split <;> (try split) <;> omega, ?_⟩
  by_cases h8 : i < 8
  · simp only [initLoc, h8, ↓reduceIte]
    rw [getD_append_lt (by omega), inputs_getD _ _ _ _ _ i (by omega)]
    simp [inWord, h8, Nat.mod_eq_of_lt h8, start, Vector.getElem_append_left h8]
  · have : i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [initLoc, start, inputs, inWord, List.getD_eq_getElem?_getD]
    all_goals (rw [Vector.getElem_append_right] <;> first | rfl | decide)

/-- **The program computes the BLAKE3 compression function**: on every chaining value, message
block, counter, block length and flags, its 16 outputs are the 16 words of `compress`. -/
theorem prog_eval (cv : W8) (m : W16) (t : Nat) (len flags : UInt32) :
    prog.eval (inputs cv m t len flags) = (compress cv m t len flags).toList.map UInt32.toBitVec := by
  have hr : Inv (inputs cv m t len flags) roundsE (rounds 7 (start cv t len flags) m) :=
    roundsEmit_sound _ 7 msgLoc m (inputs_msg cv m t len flags) _ _ (start_inv cv m t len flags)
  have hcv := (inputs_cv cv m t len flags).evalOps roundsE.ops
  obtain ⟨hn, hh⟩ := hr
  have hlen : 28 ≤ (evalOps (inputs cv m t len flags) roundsE.ops).length := by
    rw [evalOps_length, inputs_length]; omega
  simp only [Prog.eval, prog, evalOps_append]
  generalize evalOps (inputs cv m t len flags) roundsE.ops = R at hn hh hcv hlen
  have hl1 (i : Nat) (hi : i < 16) : outLoc i < R.length := by
    simp only [outLoc, hi, ↓reduceDIte]; exact (hh _).1
  have hl2 (i : Nat) (hi : i < 16) : (if i < 8 then outLoc (i + 8) else i - 8) < R.length := by
    split
    · exact hl1 _ (by omega)
    · omega
  have hwf : ∀ op ∈ outOps, op.WF R.length := by
    intro op hop
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hop
    have hi' := List.mem_range.1 hi
    simp [outOp, Op.WF, Sh.below, hl1 i hi', hl2 i hi']
  rw [← List.append_nil R, evalOps_local R outOps [] hwf, List.append_nil]
  apply List.ext_getElem
  · simp [outOps]
  · intro n h1 h2
    have hn16 : n < 16 := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, ← hn, getD_append_len]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [outOps, hn16]),
      Option.getD_some]
    simp only [outOps, List.getElem_map, List.getElem_range, outOp, evalOp, linVal, List.foldl,
      Sh.eval, zero_xor', Vector.getElem_toList, compress, Vector.getElem_ofFn]
    by_cases lo : n < 8
    · simp only [lo, ↓reduceIte, ↓reduceDIte, outLoc, hn16, show n + 8 < 16 by omega]
      rw [(hh ⟨n, hn16⟩).2, (hh ⟨n + 8, by omega⟩).2]
      rfl
    · simp only [lo, ↓reduceIte, ↓reduceDIte, outLoc, hn16]
      rw [(hh ⟨n, hn16⟩).2, (hcv ⟨n - 8, by omega⟩).2]
      rfl

theorem prog_wf : prog.WF := by decide +kernel

example : prog.adviceWords = 336 := by decide +kernel

example : roundsE.next = 592 := by decide +kernel

/-! ## One compression in a slab circuit

A slab circuit runs `prog` as a `Dsig.Compiler.SlabArx.ArxBlock` whose instances name, per
compression, the witness words of its 28 inputs and of its 16 outputs (`inst`). `inst_sound` is
what a consumer reads off one satisfied instance: the low halves of its output words are
`compress` of what the low halves of its input words carry. -/

open Dsig.Compiler.SlabArx (low)

/-- The compression reading its chaining value at `cv`, its block at `msg`, its counter's low and
high words, block length and flags at `param`, writing its 16 outputs at `out .. out + 15`. -/
def inst (cv : Fin 8 → Nat) (msg : Fin 16 → Nat) (param : Fin 4 → Nat) (out : Nat) :
    List Nat × List Nat :=
  (List.ofFn cv ++ List.ofFn msg ++ List.ofFn param, (List.range 16).map (out + ·))

/-- An instance of `prog` holds on the witness `w`: what `ArxBlock.Sat` states per instance. -/
def InstSat (w : Nat → BitVec 64) (x : List Nat × List Nat) : Prop :=
  x.2.map (low 32 w) = prog.eval (x.1.map (low 32 w))

theorem low_of {w : Nat → BitVec 64} {j : Nat} {v : UInt32}
    (h : UInt32.ofBitVec ((w j).setWidth 32) = v) : low 32 w j = v.toBitVec := by
  subst h; rfl

/-- The low halves of an instance's input words are `inputs` of what they carry. -/
theorem inst_inputs (w : Nat → BitVec 64) (cv : Fin 8 → Nat) (msg : Fin 16 → Nat)
    (param : Fin 4 → Nat) (out : Nat) (cvs : W8) (m : W16) (t : Nat) (len flags : UInt32)
    (hcv : ∀ i : Fin 8, UInt32.ofBitVec ((w (cv i)).setWidth 32) = cvs[i])
    (hm : ∀ i : Fin 16, UInt32.ofBitVec ((w (msg i)).setWidth 32) = m[i])
    (h0 : UInt32.ofBitVec ((w (param 0)).setWidth 32) = UInt32.ofNat t)
    (h1 : UInt32.ofBitVec ((w (param 1)).setWidth 32) = UInt32.ofNat (t / 2 ^ 32))
    (h2 : UInt32.ofBitVec ((w (param 2)).setWidth 32) = len)
    (h3 : UInt32.ofBitVec ((w (param 3)).setWidth 32) = flags) :
    (inst cv msg param out).1.map (low 32 w) = inputs cvs m t len flags := by
  apply List.ext_getElem (by simp [inst, inputs])
  intro k h1' h2'
  have hk : k < 28 := by simpa [inst] using h1'
  simp only [inst, inputs, List.getElem_map, List.getElem_ofFn]
  by_cases a : k < 8
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_ofFn, low_of (hcv ⟨k, a⟩)]
    simp [inWord, a, Nat.mod_eq_of_lt a]
  · by_cases b : k < 24
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
        List.getElem_ofFn, low_of (hm _)]
      simp [inWord, a, b, Nat.mod_eq_of_lt (show k - 8 < 16 by omega)]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
      have : k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · have e : inWord cvs m t len flags ⟨24, by omega⟩ = UInt32.ofNat t := by simp [inWord]
        simp only [List.length_append, List.length_ofFn, Nat.reduceAdd, Nat.reduceSub]
        rw [e, ← low_of h0]; rfl
      · have e : inWord cvs m t len flags ⟨25, by omega⟩ = UInt32.ofNat (t / 2 ^ 32) := by simp [inWord]
        simp only [List.length_append, List.length_ofFn, Nat.reduceAdd, Nat.reduceSub]
        rw [e, ← low_of h1]; rfl
      · have e : inWord cvs m t len flags ⟨26, by omega⟩ = len := by simp [inWord]
        simp only [List.length_append, List.length_ofFn, Nat.reduceAdd, Nat.reduceSub]
        rw [e, ← low_of h2]; rfl
      · have e : inWord cvs m t len flags ⟨27, by omega⟩ = flags := by simp [inWord]
        simp only [List.length_append, List.length_ofFn, Nat.reduceAdd, Nat.reduceSub]
        rw [e, ← low_of h3]; rfl

/-- **One satisfied compression instance.** If its input words carry `cv`, `m`, the counter `t`
(low and high word), `len` and `flags` in their low halves, its output words carry the 16 words of
`compress cv m t len flags`. -/
theorem inst_sound (w : Nat → BitVec 64) (cv : Fin 8 → Nat) (msg : Fin 16 → Nat)
    (param : Fin 4 → Nat) (out : Nat) (h : InstSat w (inst cv msg param out)) (cvs : W8) (m : W16)
    (t : Nat) (len flags : UInt32)
    (hcv : ∀ i : Fin 8, UInt32.ofBitVec ((w (cv i)).setWidth 32) = cvs[i])
    (hm : ∀ i : Fin 16, UInt32.ofBitVec ((w (msg i)).setWidth 32) = m[i])
    (h0 : UInt32.ofBitVec ((w (param 0)).setWidth 32) = UInt32.ofNat t)
    (h1 : UInt32.ofBitVec ((w (param 1)).setWidth 32) = UInt32.ofNat (t / 2 ^ 32))
    (h2 : UInt32.ofBitVec ((w (param 2)).setWidth 32) = len)
    (h3 : UInt32.ofBitVec ((w (param 3)).setWidth 32) = flags) :
    ∀ i : Fin 16, UInt32.ofBitVec ((w (out + i.val)).setWidth 32) = (compress cvs m t len flags)[i] := by
  have hin := inst_inputs w cv msg param out cvs m t len flags hcv hm h0 h1 h2 h3
  have he := h
  rw [InstSat, hin, prog_eval] at he
  intro i
  have := congrArg (fun l => l[i.val]?) he
  simp only [inst, List.getElem?_map, List.getElem?_range i.isLt, Option.map_some,
    Vector.getElem?_toList, Vector.getElem?_eq_getElem i.isLt, Option.some.injEq] at this
  apply UInt32.toBitVec_inj.1
  rw [Fin.getElem_fin, ← this]
  rfl

/-- The converse, for a consumer that computes the compression another way (rows): output words
carrying `compress` of what the input words carry satisfy the instance. -/
theorem inst_of_compress (w : Nat → BitVec 64) (cv : Fin 8 → Nat) (msg : Fin 16 → Nat)
    (param : Fin 4 → Nat) (out : Nat) (cvs : W8) (m : W16) (t : Nat) (len flags : UInt32)
    (hcv : ∀ i : Fin 8, UInt32.ofBitVec ((w (cv i)).setWidth 32) = cvs[i])
    (hm : ∀ i : Fin 16, UInt32.ofBitVec ((w (msg i)).setWidth 32) = m[i])
    (h0 : UInt32.ofBitVec ((w (param 0)).setWidth 32) = UInt32.ofNat t)
    (h1 : UInt32.ofBitVec ((w (param 1)).setWidth 32) = UInt32.ofNat (t / 2 ^ 32))
    (h2 : UInt32.ofBitVec ((w (param 2)).setWidth 32) = len)
    (h3 : UInt32.ofBitVec ((w (param 3)).setWidth 32) = flags)
    (hout : ∀ i : Fin 16, UInt32.ofBitVec ((w (out + i.val)).setWidth 32) = (compress cvs m t len flags)[i]) :
    InstSat w (inst cv msg param out) := by
  rw [InstSat, inst_inputs w cv msg param out cvs m t len flags hcv hm h0 h1 h2 h3, prog_eval]
  apply List.ext_getElem (by simp [inst])
  intro k h1' h2'
  have hk : k < 16 := by simpa [inst] using h1'
  simp only [inst, List.getElem_map, List.getElem_range, Vector.getElem_toList]
  exact low_of (hout ⟨k, hk⟩)

/-- `inst_of_compress` for an instance given as its word lists: input word `k < 28` and output
word `i < 16` are `x.1.getD k 0` and `x.2.getD i 0`. -/
theorem instSat_of_lists (w : Nat → BitVec 64) (x : List Nat × List Nat) (h1 : x.1.length = 28)
    (h2 : x.2.length = 16) (cvs : W8) (m : W16) (t : Nat) (len flags : UInt32)
    (hcv : ∀ i : Fin 8, UInt32.ofBitVec ((w (x.1.getD i.val 0)).setWidth 32) = cvs[i])
    (hm : ∀ i : Fin 16, UInt32.ofBitVec ((w (x.1.getD (8 + i.val) 0)).setWidth 32) = m[i])
    (h0 : UInt32.ofBitVec ((w (x.1.getD 24 0)).setWidth 32) = UInt32.ofNat t)
    (h1' : UInt32.ofBitVec ((w (x.1.getD 25 0)).setWidth 32) = UInt32.ofNat (t / 2 ^ 32))
    (h2' : UInt32.ofBitVec ((w (x.1.getD 26 0)).setWidth 32) = len)
    (h3 : UInt32.ofBitVec ((w (x.1.getD 27 0)).setWidth 32) = flags)
    (hout : ∀ i : Fin 16, UInt32.ofBitVec ((w (x.2.getD i.val 0)).setWidth 32) = (compress cvs m t len flags)[i]) :
    InstSat w x := by
  have e1 : x.1 = (inst (fun i => x.1.getD i.val 0) (fun i => x.1.getD (8 + i.val) 0)
      (fun k => x.1.getD (24 + k.val) 0) 0).1 := by
    apply List.ext_getElem (by simp [inst, h1])
    intro k a b
    have hk : k < 28 := by omega
    simp only [inst]
    have g : x.1[k] = x.1.getD k 0 := by simp [List.getD_eq_getElem?_getD, a]
    rw [g]
    by_cases c8 : k < 8
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_ofFn]
    · by_cases c24 : k < 24
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_ofFn]
        simp only [List.length_ofFn]
        congr 1; omega
      · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
        simp only [List.length_append, List.length_ofFn]
        congr 1; omega
  unfold InstSat
  rw [e1, inst_inputs w _ _ _ 0 cvs m t len flags hcv hm h0 h1' h2' h3, prog_eval]
  apply List.ext_getElem (by simp [h2])
  intro k a b
  have hk : k < 16 := by simpa [h2] using a
  simp only [List.getElem_map, Vector.getElem_toList]
  have g : x.2[k] = x.2.getD k 0 := by simp [List.getD_eq_getElem?_getD, h2, hk]
  rw [g]
  exact low_of (hout ⟨k, hk⟩)

-- The empty input's root block (the BLAKE3 digest of `[]` is its first 8 words).
#guard prog.eval (inputs iv (blockWords []) 0 0 (chunkStart ||| chunkEnd ||| rootFlag)) ==
  (compress iv (blockWords []) 0 0 (chunkStart ||| chunkEnd ||| rootFlag)).toList.map UInt32.toBitVec

#guard
  let cv : W8 := Vector.ofFn fun i => UInt32.ofNat (0x9E3779B9 * (i.val + 1))
  let m : W16 := Vector.ofFn fun i => UInt32.ofNat (0x85EBCA6B * (i.val + 3) + 0x1234567)
  let t := 0x1_2345_6789_ABCD
  prog.eval (inputs cv m t 64 (parentFlag ||| rootFlag)) ==
    (compress cv m t 64 (parentFlag ||| rootFlag)).toList.map UInt32.toBitVec

end PanZk.Solana.Blake3Arx
