import PanZk.Passkey.Sha256Slab
import PanZk.Solana.Blake3Arx

/-!
# The BLAKE3 compression function as `SlabCircuit` AND rows

As in `PanZk.Passkey.Sha256Slab`, a 32-bit value lives in the low half of a 64-bit witness word
(`Sha256Slab.u`), a rotation is the half-word `rotr32` shift, and an addition modulo `2^32` is one
64-bit carry row (`Sha256Slab.addRow`) whose sum agrees with the 32-bit sum on the low half.

One `G` is 14 rows over 14 fresh words (`gRows`): six carry rows and eight rows that name each
intermediate value (`a1 d1 c1 b1 a2 d2 c2 b2`) as a word, since a rotation applies to a word, not to a
linear form. A compression (`compressRows x n`) reads its chaining value, message block, counter,
block length, flags and the IV words wherever `x : Inputs` says they are, so chained compressions,
the 32 output blocks of one extended output and shared constants need no copying rows. It writes
`freshWords = 800` words from `n`: 56 `G`s in round order, then the 16 output words at `n + 784`.

`compressRows_sound`: when the rows hold and the input words carry `cv, m, t, len, flags` and the
IV, the output words carry `Blake3.compress cv m t len flags`, all 16 words (the first 8 are the
next chaining value, all 16 are one extended-output block). `compressRows_length`: 800 rows.

Slab circuits run BLAKE3 as instances of `Blake3Arx.prog` in an add-rotate-xor block
(`PanZk.Solana.LatticeSlab`). These rows remain for word circuits, which have no such block:
`instRows` discharges one instance (`instRows_sound`), and its one user is
`SolanaLift.Transfer.latticeStep` (with `PanZk.HashCost`'s row baseline).
-/

namespace PanZk.Solana.Blake3Slab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey.Sha256Slab (u u_xor u_add u_ofNat u_bit u32_ext wd rot rot_u addRow sumLin addRow_u)
open PanZk.Zkvm.Sha256XorAnd (rotr_bit)
open Dsig.Emit.RealCrypto (rotr)
open PanZk.Solana.Blake3

set_option autoImplicit false

theorem rotr_xor (x y : UInt32) (r : Nat) (hr : r < 32) :
    rotr (x ^^^ y) (UInt32.ofNat r) = rotr x (UInt32.ofNat r) ^^^ rotr y (UInt32.ofNat r) := by
  apply u32_ext
  intro i hi
  rw [UInt32.toBitVec_xor, BitVec.getLsbD_xor, rotr_bit _ r hr i hi, rotr_bit _ r hr i hi,
    rotr_bit _ r hr i hi, UInt32.toBitVec_xor, BitVec.getLsbD_xor]

/-! ## One `G` -/

/-- The four new values of `G` on `A B C D` with message words `X Y`. -/
def gq (A B C D X Y : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  let a1 := A + B + X
  let d1 := rotr (D ^^^ a1) 16
  let c1 := C + d1
  let b1 := rotr (B ^^^ c1) 12
  let a2 := a1 + b1 + Y
  let d2 := rotr (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := rotr (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

theorem g_eq (s : W16) (a b c d : Fin 16) (X Y : UInt32) :
    g s a b c d X Y =
      let q := gq s[a] s[b] s[c] s[d] X Y
      (((s.set a q.1).set b q.2.1).set c q.2.2.1).set d q.2.2.2 := rfl

/-- `rotr (x ⊕ y)` of two words, as a linear form. -/
def rotXor (i j r : Nat) : SlabLin := (rot i r).xor (rot j r)

theorem rotXor_u (w : Nat → BitVec 64) (i j r : Nat) (hr : r < 32) :
    u ((rotXor i j r).eval w) = rotr (u (w i) ^^^ u (w j)) (UInt32.ofNat r) := by
  rw [rotXor, eval_xor, u_xor, rot_u w i r hr, rot_u w j r hr, rotr_xor _ _ r hr]

/-- The rows of one `G` reading state words `pa pb pc pd` and message words `mx my`, writing the
14 words from `n`. The new `a, b, c, d` are words `n + 9, n + 13, n + 12, n + 10`. -/
def gRows (pa pb pc pd mx my n : Nat) : List SlabAndRow :=
  [addRow (wd pa) (wd pb) n,
   addRow (sumLin (wd pa) (wd pb) n) (wd mx) (n + 1),
   SlabAndRow.eqLin (wd (n + 2)) (sumLin (sumLin (wd pa) (wd pb) n) (wd mx) (n + 1)),
   SlabAndRow.eqLin (wd (n + 3)) (rotXor pd (n + 2) 16),
   addRow (wd pc) (wd (n + 3)) (n + 4),
   SlabAndRow.eqLin (wd (n + 5)) (sumLin (wd pc) (wd (n + 3)) (n + 4)),
   SlabAndRow.eqLin (wd (n + 6)) (rotXor pb (n + 5) 12),
   addRow (wd (n + 2)) (wd (n + 6)) (n + 7),
   addRow (sumLin (wd (n + 2)) (wd (n + 6)) (n + 7)) (wd my) (n + 8),
   SlabAndRow.eqLin (wd (n + 9)) (sumLin (sumLin (wd (n + 2)) (wd (n + 6)) (n + 7)) (wd my) (n + 8)),
   SlabAndRow.eqLin (wd (n + 10)) (rotXor (n + 3) (n + 9) 8),
   addRow (wd (n + 5)) (wd (n + 10)) (n + 11),
   SlabAndRow.eqLin (wd (n + 12)) (sumLin (wd (n + 5)) (wd (n + 10)) (n + 11)),
   SlabAndRow.eqLin (wd (n + 13)) (rotXor (n + 6) (n + 12) 7)]

theorem eq_u {w : Nat → BitVec 64} {i : Nat} {l : SlabLin}
    (h : (SlabAndRow.eqLin (wd i) l).Sat w) : u (w i) = u (l.eval w) := by
  have := (eqLin_sat_iff w _ _).1 h
  rw [eval_word] at this
  rw [this]

theorem gRows_sound (pa pb pc pd mx my n : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ gRows pa pb pc pd mx my n, r.Sat w) :
    gq (u (w pa)) (u (w pb)) (u (w pc)) (u (w pd)) (u (w mx)) (u (w my)) =
      (u (w (n + 9)), u (w (n + 13)), u (w (n + 12)), u (w (n + 10))) := by
  have r1 := addRow_u (h _ (by simp [gRows]) : (addRow (wd pa) (wd pb) n).Sat w)
  have r2 := addRow_u (h _ (by simp [gRows]) :
    (addRow (sumLin (wd pa) (wd pb) n) (wd mx) (n + 1)).Sat w)
  have e3 := eq_u (h _ (by simp [gRows]) :
    (SlabAndRow.eqLin (wd (n + 2)) (sumLin (sumLin (wd pa) (wd pb) n) (wd mx) (n + 1))).Sat w)
  have e4 := eq_u (h _ (by simp [gRows]) : (SlabAndRow.eqLin (wd (n + 3)) (rotXor pd (n + 2) 16)).Sat w)
  have r5 := addRow_u (h _ (by simp [gRows]) : (addRow (wd pc) (wd (n + 3)) (n + 4)).Sat w)
  have e6 := eq_u (h _ (by simp [gRows]) :
    (SlabAndRow.eqLin (wd (n + 5)) (sumLin (wd pc) (wd (n + 3)) (n + 4))).Sat w)
  have e7 := eq_u (h _ (by simp [gRows]) : (SlabAndRow.eqLin (wd (n + 6)) (rotXor pb (n + 5) 12)).Sat w)
  have r8 := addRow_u (h _ (by simp [gRows]) : (addRow (wd (n + 2)) (wd (n + 6)) (n + 7)).Sat w)
  have r9 := addRow_u (h _ (by simp [gRows]) :
    (addRow (sumLin (wd (n + 2)) (wd (n + 6)) (n + 7)) (wd my) (n + 8)).Sat w)
  have e10 := eq_u (h _ (by simp [gRows]) : (SlabAndRow.eqLin (wd (n + 9))
    (sumLin (sumLin (wd (n + 2)) (wd (n + 6)) (n + 7)) (wd my) (n + 8))).Sat w)
  have e11 := eq_u (h _ (by simp [gRows]) :
    (SlabAndRow.eqLin (wd (n + 10)) (rotXor (n + 3) (n + 9) 8)).Sat w)
  have r12 := addRow_u (h _ (by simp [gRows]) : (addRow (wd (n + 5)) (wd (n + 10)) (n + 11)).Sat w)
  have e13 := eq_u (h _ (by simp [gRows]) :
    (SlabAndRow.eqLin (wd (n + 12)) (sumLin (wd (n + 5)) (wd (n + 10)) (n + 11))).Sat w)
  have e14 := eq_u (h _ (by simp [gRows]) :
    (SlabAndRow.eqLin (wd (n + 13)) (rotXor (n + 6) (n + 12) 7)).Sat w)
  rw [r2, r1] at e3
  rw [rotXor_u w _ _ 16 (by decide)] at e4
  rw [r5] at e6
  rw [rotXor_u w _ _ 12 (by decide)] at e7
  rw [r9, r8] at e10
  rw [rotXor_u w _ _ 8 (by decide)] at e11
  rw [r12] at e13
  rw [rotXor_u w _ _ 7 (by decide)] at e14
  simp only [eval_word] at e3 e6 e10 e13
  simp only [gq]
  rw [e14, e13, e11, e10, e7, e6, e4, e3]
  rfl

/-! ## Rounds -/

/-- Rows so far, the word holding each of the 16 state words, and the next free word. -/
structure Emit where
  rows : List SlabAndRow
  loc : Fin 16 → Nat
  next : Nat

def upd (f : Fin 16 → Nat) (i : Fin 16) (v : Nat) : Fin 16 → Nat := fun j => if j = i then v else f j

def gEmit (mloc : Fin 16 → Nat) (e : Emit) (o : GOp) : Emit :=
  ⟨e.rows ++ gRows (e.loc o.a) (e.loc o.b) (e.loc o.c) (e.loc o.d) (mloc o.x) (mloc o.y) e.next,
   upd (upd (upd (upd e.loc o.a (e.next + 9)) o.b (e.next + 13)) o.c (e.next + 12)) o.d (e.next + 10),
   e.next + 14⟩

def roundEmit (mloc : Fin 16 → Nat) (e : Emit) : Emit := gOps.foldl (gEmit mloc) e

/-- `n` rounds; the message word locations are permuted after each, as the message is. -/
def roundsEmit : Nat → (Fin 16 → Nat) → Emit → Emit
  | 0, _, e => e
  | n + 1, mloc, e => roundsEmit n (fun i => mloc (perm i)) (roundEmit mloc e)

/-- The words at `loc` carry the state `s`. -/
def Inv (w : Nat → BitVec 64) (loc : Fin 16 → Nat) (s : W16) : Prop := ∀ i : Fin 16, u (w (loc i)) = s[i]

theorem foldl_rows (mloc : Fin 16 → Nat) (ops : List GOp) (e : Emit) :
    ∃ t, (ops.foldl (gEmit mloc) e).rows = e.rows ++ t := by
  induction ops generalizing e with
  | nil => exact ⟨[], by simp⟩
  | cons o os ih =>
    obtain ⟨t, ht⟩ := ih (gEmit mloc e o)
    refine ⟨gRows (e.loc o.a) (e.loc o.b) (e.loc o.c) (e.loc o.d) (mloc o.x) (mloc o.y) e.next ++ t, ?_⟩
    rw [List.foldl_cons, ht]
    simp [gEmit]

theorem roundsEmit_rows (n : Nat) (mloc : Fin 16 → Nat) (e : Emit) :
    ∃ t, (roundsEmit n mloc e).rows = e.rows ++ t := by
  induction n generalizing mloc e with
  | zero => exact ⟨[], by simp [roundsEmit]⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := foldl_rows mloc gOps e
    obtain ⟨t', ht'⟩ := ih (fun i => mloc (perm i)) (roundEmit mloc e)
    exact ⟨t ++ t', by rw [roundsEmit, ht', roundEmit, ht, List.append_assoc]⟩

theorem gEmit_sound (w : Nat → BitVec 64) (mloc : Fin 16 → Nat) (m : W16)
    (hm : ∀ i : Fin 16, u (w (mloc i)) = m[i]) (e : Emit) (o : GOp) (s : W16) (hs : Inv w e.loc s)
    (h : ∀ r ∈ (gEmit mloc e o).rows, r.Sat w) :
    Inv w (gEmit mloc e o).loc (g s o.a o.b o.c o.d m[o.x] m[o.y]) := by
  have hg := gRows_sound (e.loc o.a) (e.loc o.b) (e.loc o.c) (e.loc o.d) (mloc o.x) (mloc o.y) e.next w
    (fun r hr => h r (List.mem_append_right _ hr))
  rw [hs, hs, hs, hs, hm, hm] at hg
  rw [g_eq]
  simp only [hg]
  intro j
  simp only [gEmit, upd]
  by_cases hd : j = o.d
  · subst hd; simp
  · by_cases hc : j = o.c
    · subst hc; simp [Fin.val_inj, Ne.symm hd, hd]
    · by_cases hb : j = o.b
      · subst hb; simp [Fin.val_inj, Ne.symm hd, Ne.symm hc, hd, hc]
      · by_cases ha : j = o.a
        · subst ha; simp [Fin.val_inj, Ne.symm hd, Ne.symm hc, Ne.symm hb, hd, hc, hb]
        · simp [Fin.val_inj, Ne.symm hd, Ne.symm hc, Ne.symm hb, Ne.symm ha, hd, hc, hb, ha, hs j]

theorem foldl_sound (w : Nat → BitVec 64) (mloc : Fin 16 → Nat) (m : W16)
    (hm : ∀ i : Fin 16, u (w (mloc i)) = m[i]) (ops : List GOp) (e : Emit) (s : W16)
    (hs : Inv w e.loc s) (h : ∀ r ∈ (ops.foldl (gEmit mloc) e).rows, r.Sat w) :
    Inv w (ops.foldl (gEmit mloc) e).loc (ops.foldl (fun s o => g s o.a o.b o.c o.d m[o.x] m[o.y]) s) := by
  induction ops generalizing e s with
  | nil => exact hs
  | cons o os ih =>
    simp only [List.foldl_cons] at h ⊢
    obtain ⟨t, ht⟩ := foldl_rows mloc os (gEmit mloc e o)
    have h' : ∀ r ∈ (gEmit mloc e o).rows, r.Sat w := fun r hr => h r (by rw [ht]; exact List.mem_append_left _ hr)
    exact ih _ _ (gEmit_sound w mloc m hm e o s hs h') h

theorem roundsEmit_sound (w : Nat → BitVec 64) (n : Nat) (mloc : Fin 16 → Nat) (m : W16)
    (hm : ∀ i : Fin 16, u (w (mloc i)) = m[i]) (e : Emit) (s : W16) (hs : Inv w e.loc s)
    (h : ∀ r ∈ (roundsEmit n mloc e).rows, r.Sat w) :
    Inv w (roundsEmit n mloc e).loc (rounds n s m) := by
  induction n generalizing mloc m e s with
  | zero => exact hs
  | succ n ih =>
    simp only [roundsEmit, rounds] at h ⊢
    obtain ⟨t, ht⟩ := roundsEmit_rows n (fun i => mloc (perm i)) (roundEmit mloc e)
    have hr : Inv w (roundEmit mloc e).loc (round s m) :=
      foldl_sound w mloc m hm gOps e s hs (fun r hr => h r (by rw [ht]; exact List.mem_append_left _ hr))
    exact ih (fun i => mloc (perm i)) (permute m) (fun i => by simp [permute, hm]) _ _ hr h

/-! ## The compression -/

/-- Where one compression reads its inputs: the chaining value, the message block, the counter's
low and high words, the block length and the flags, and the four IV words. -/
structure Inputs where
  cv : Fin 8 → Nat
  msg : Fin 16 → Nat
  param : Fin 4 → Nat
  iv : Fin 4 → Nat

/-- Fresh words one compression writes: 56 `G`s of 14 words, then 16 output words. -/
def freshWords : Nat := 800

def initLoc (x : Inputs) (i : Fin 16) : Nat :=
  if h : i.val < 8 then x.cv ⟨i.val, h⟩
  else if h : i.val < 12 then x.iv ⟨i.val - 8, by omega⟩
  else x.param ⟨i.val - 12, by omega⟩

def roundsE (x : Inputs) (n : Nat) : Emit := roundsEmit 7 x.msg ⟨[], initLoc x, n⟩

/-- Output word `i`: state `i` xor state `i + 8`, or state `i` xor input chaining word `i - 8`. -/
def outLin (x : Inputs) (n i : Nat) : SlabLin :=
  let L := fun (j : Nat) => if h : j < 16 then (roundsE x n).loc ⟨j, h⟩ else 0
  if i < 8 then (wd (L i)).xor (wd (L (i + 8))) else
    (wd (L i)).xor (wd (if h' : i - 8 < 8 then x.cv ⟨i - 8, h'⟩ else 0))

def outRows (x : Inputs) (n : Nat) : List SlabAndRow :=
  (List.range 16).map fun i => SlabAndRow.eqLin (wd (n + 784 + i)) (outLin x n i)

/-- One compression reading `x`, writing words `n .. n + 799`; its output is `n + 784 + i`. -/
def compressRows (x : Inputs) (n : Nat) : List SlabAndRow := (roundsE x n).rows ++ outRows x n

theorem compressRows_sound (x : Inputs) (n : Nat) (w : Nat → BitVec 64) (cv : W8) (m : W16)
    (t : Nat) (len flags : UInt32) (h : ∀ r ∈ compressRows x n, r.Sat w)
    (hcv : ∀ i : Fin 8, u (w (x.cv i)) = cv[i])
    (hm : ∀ i : Fin 16, u (w (x.msg i)) = m[i])
    (hiv : ∀ k : Fin 4, u (w (x.iv k)) = iv[k])
    (ht : u (w (x.param 0)) = UInt32.ofNat t) (hth : u (w (x.param 1)) = UInt32.ofNat (t / 2 ^ 32))
    (hlen : u (w (x.param 2)) = len) (hflags : u (w (x.param 3)) = flags) :
    ∀ i : Fin 16, u (w (n + 784 + i.val)) = (compress cv m t len flags)[i] := by
  have init : Inv w (initLoc x) (start cv t len flags) := by
    intro ⟨i, hi⟩
    have cases : i < 8 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases cases with c | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [initLoc, c, ↓reduceDIte, start, Fin.getElem_fin]
      rw [Vector.getElem_append_left c]
      exact hcv ⟨i, c⟩
    all_goals simp only [initLoc, start, Fin.getElem_fin]
    all_goals rw [Vector.getElem_append_right]
    all_goals (try omega)
    all_goals simp only [Nat.reduceSub, Nat.reduceLT, ↓reduceDIte, Nat.lt_irrefl]
    · exact hiv 0
    · exact hiv 1
    · exact hiv 2
    · exact hiv 3
    · exact ht
    · exact hth
    · exact hlen
    · exact hflags
  have hrounds : Inv w (roundsE x n).loc (rounds 7 (start cv t len flags) m) :=
    roundsEmit_sound w 7 x.msg m hm _ _ init (fun r hr => h r (List.mem_append_left _ hr))
  intro ⟨i, hi⟩
  have e := eq_u (h _ (List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))
  rw [e]
  simp only [compress]
  by_cases lo : i < 8
  · simp only [outLin, lo, ↓reduceIte, ↓reduceDIte, hi, show i + 8 < 16 by omega, eval_xor, eval_word, u_xor]
    rw [hrounds ⟨i, hi⟩, hrounds ⟨i + 8, by omega⟩]
    simp only [Fin.getElem_fin, lo, ↓reduceDIte, Vector.getElem_ofFn]
  · simp only [outLin, lo, ↓reduceIte, ↓reduceDIte, hi, show i - 8 < 8 by omega, eval_xor, eval_word, u_xor]
    rw [hrounds ⟨i, hi⟩, hcv ⟨i - 8, by omega⟩]
    simp only [Fin.getElem_fin, lo, ↓reduceDIte, Vector.getElem_ofFn]

/-- 56 `G`s of 14 rows and 16 output rows. -/
theorem compressRows_length (x : Inputs) (n : Nat) : (compressRows x n).length = 800 := by
  have g (mloc : Fin 16 → Nat) (ops : List GOp) (e : Emit) :
      (ops.foldl (gEmit mloc) e).rows.length = e.rows.length + 14 * ops.length := by
    induction ops generalizing e with
    | nil => simp
    | cons o os ih => simp only [List.foldl_cons, ih, gEmit, gRows, List.length_append,
        List.length_cons, List.length_nil]; omega
  have r (k : Nat) (mloc : Fin 16 → Nat) (e : Emit) :
      (roundsEmit k mloc e).rows.length = e.rows.length + 112 * k := by
    induction k generalizing mloc e with
    | zero => simp [roundsEmit]
    | succ k ih => simp only [roundsEmit, ih, roundEmit, g, gOps]; simp; omega
  simp [compressRows, roundsE, r, outRows]

/-! ## One add-rotate-xor instance as rows -/

/-- Two words as the low and high halves of a counter. -/
theorem split64 (a b : UInt32) :
    a = UInt32.ofNat (a.toNat + 2 ^ 32 * b.toNat) ∧
      b = UInt32.ofNat ((a.toNat + 2 ^ 32 * b.toNat) / 2 ^ 32) := by
  have := a.toNat_lt
  have := b.toNat_lt
  constructor <;> apply UInt32.toNat_inj.1 <;> simp only [UInt32.toNat_ofNat'] <;> omega

/-- The rows computing the instance `x` of `Blake3Arx.prog` (28 input words, 16 output words): a
compression at fresh words `n .. n + 799` (with the four IV words at `ivl`) reading the instance's
input words, and 16 rows naming its output words. -/
def instRows (x : List Nat × List Nat) (ivl : Fin 4 → Nat) (n : Nat) : List SlabAndRow :=
  compressRows ⟨fun i => x.1.getD i.val 0, fun i => x.1.getD (8 + i.val) 0,
      fun k => x.1.getD (24 + k.val) 0, ivl⟩ n ++
    (List.range 16).map fun i => SlabAndRow.eqLin (wd (x.2.getD i 0)) (wd (n + 784 + i))

/-- **Rows discharge an instance.** -/
theorem instRows_sound (x : List Nat × List Nat) (ivl : Fin 4 → Nat) (n : Nat) (w : Nat → BitVec 64)
    (h1 : x.1.length = 28) (h2 : x.2.length = 16) (h : ∀ r ∈ instRows x ivl n, r.Sat w)
    (hiv : ∀ k : Fin 4, u (w (ivl k)) = iv[k]) : Blake3Arx.InstSat w x := by
  obtain ⟨ht, ht'⟩ := split64 (u (w (x.1.getD 24 0))) (u (w (x.1.getD 25 0)))
  have rows := compressRows_sound ⟨fun i => x.1.getD i.val 0, fun i => x.1.getD (8 + i.val) 0,
      fun k => x.1.getD (24 + k.val) 0, ivl⟩ n w
    (Vector.ofFn fun i : Fin 8 => u (w (x.1.getD i.val 0)))
    (Vector.ofFn fun i : Fin 16 => u (w (x.1.getD (8 + i.val) 0))) _
    (u (w (x.1.getD 26 0))) (u (w (x.1.getD 27 0)))
    (fun r hr => h r (List.mem_append_left _ hr)) (fun i => by simp) (fun i => by simp) hiv ht ht'
    rfl rfl
  exact Blake3Arx.instSat_of_lists w x h1 h2 (Vector.ofFn fun i : Fin 8 => u (w (x.1.getD i.val 0)))
    (Vector.ofFn fun i : Fin 16 => u (w (x.1.getD (8 + i.val) 0)))
    ((u (w (x.1.getD 24 0))).toNat + 2 ^ 32 * (u (w (x.1.getD 25 0))).toNat)
    (u (w (x.1.getD 26 0))) (u (w (x.1.getD 27 0))) (fun i => by simp [u]) (fun i => by simp [u])
    ht ht' rfl rfl (fun i => by
      have e := eq_u (h _ (List.mem_append_right _ (List.mem_map.2 ⟨i.val, List.mem_range.2 i.isLt, rfl⟩)))
      rw [eval_word] at e
      exact e.trans (rows i))

end PanZk.Solana.Blake3Slab
