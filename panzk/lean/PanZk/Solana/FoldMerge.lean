import PanZk.Solana.FoldChange

/-!
# The Step part that merges the two top subtrees of the image in progress

The stack holds `depth` entries at fixed positions (`Fold.stackAt + 9 j`); the two top entries are
at the dynamic positions `depth - 2` and `depth - 1`. The part reads them through one-hot
products (`muxRows`: entry `j` times the test `depth - 2 = j`, summed by XOR), checks BLAKE3's
conditions on their chunk counts, compresses their chaining values under the parent flag, and
either writes the parent's chaining value and count at position `depth - 2` (`Act.mergePush`) or
keeps the parent node as the root (`Act.mergeRoot`, when they are the only two).

`merge_acts`: every satisfying trace performs one of the two actions or, with both flags clear,
leaves the state as it was.
-/

namespace PanZk.Solana.FoldStep

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Solana.Blake3 PanZk.Solana.Fold
open PanZk.Passkey.Sha256Slab (addRow sumLin addRow_sum andRow_eq)
open PanZk.Solana.LatticeSlab (Consts constCount)

set_option autoImplicit false

local notation "W" => SlabLin.word

/-! ## XOR of many words -/

def xorAll (ls : List SlabLin) : SlabLin := ls.foldr SlabLin.xor SlabLin.zero

theorem xorAll_eval (w : Nat → BitVec 64) (ls : List SlabLin) :
    (xorAll ls).eval w = (ls.map (·.eval w)).foldr (· ^^^ ·) 0#64 := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [xorAll, List.foldr_cons, eval_xor] at ih ⊢; rw [ih]; rfl

theorem foldr_xor_init (l : List Word) (a : Word) :
    l.foldr (· ^^^ ·) a = l.foldr (· ^^^ ·) 0#64 ^^^ a := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.foldr_cons, ih, BitVec.xor_assoc]

theorem foldr_xor_range (g : Nat → Word) (n : Nat) :
    ((List.range (n + 1)).map g).foldr (· ^^^ ·) 0#64 = ((List.range n).map g).foldr (· ^^^ ·) 0#64 ^^^ g n := by
  rw [List.range_succ, List.map_append, List.foldr_append, List.map_singleton, List.foldr_cons,
    List.foldr_nil, BitVec.xor_zero, foldr_xor_init]

theorem foldr_xor_zero (g : Nat → Word) (n : Nat) (h : ∀ j, j < n → g j = 0#64) :
    ((List.range n).map g).foldr (· ^^^ ·) 0#64 = 0#64 := by
  induction n with
  | zero => simp
  | succ n ih => rw [foldr_xor_range, ih (fun j hj => h j (by omega)), h n (by omega), BitVec.xor_zero]

/-- One-hot XOR: if word `P j` is `v` at `j = p` and zero elsewhere, their XOR is `v`. -/
theorem xorAll_onehot (w : Nat → BitVec 64) (P : Nat → Nat) (n p : Nat) (v : Word) (hp : p < n)
    (h : ∀ j, j < n → w (P j) = if j = p then v else 0#64) :
    (xorAll ((List.range n).map fun j => W (P j))).eval w = v := by
  rw [xorAll_eval, List.map_map]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [foldr_xor_range]
    by_cases e : p = n
    · subst e
      rw [foldr_xor_zero _ _ (fun j hj => by simp only [Function.comp, eval_word, h j (by omega),
        show j ≠ p by omega, ↓reduceIte]), BitVec.zero_xor]
      simp only [Function.comp, eval_word, h p (by omega), ↓reduceIte]
    · rw [ih (by omega) (fun j hj => h j (by omega))]
      simp only [Function.comp, eval_word, h n (by omega), show n ≠ p by omega, ↓reduceIte,
        BitVec.xor_zero]

/-- `x - 1`, read with the carry word `c` of `nzRow x c`. -/
def decLin (x : SlabLin) (c : Nat) : SlabLin :=
  (x.xor (SlabLin.const (BitVec.allOnes 64))).xor ((sl1 c).xor SlabLin.zero)

theorem decLin_toNat {w : Nat → BitVec 64} {x : SlabLin} {c : Nat} (h : (nzRow x c).Sat w)
    (hx : (x.eval w).toNat ≠ 0) : ((decLin x c).eval w).toNat = (x.eval w).toNat - 1 := by
  have s := (carryRow_spec (fun i hi => by rw [eval_zero]; exact zero_bits i hi) h).2
  simp only [eval_const, eval_zero, BitVec.getLsbD_zero, Bool.toNat_false,
    Nat.add_zero, BitVec.toNat_allOnes] at s
  have e : (decLin x c).eval w = x.eval w ^^^ BitVec.allOnes 64 ^^^ (w c <<< 1 ^^^ 0#64) := by
    simp only [decLin, eval_xor, eval_const, eval_sl1, eval_zero]
  rw [e, s]
  have := (x.eval w).isLt
  omega

/-! ## The part -/

/-- The parent's chaining value is `compress iv (l.cv ++ r.cv) 0 64 PARENT`: its inputs. -/
def mergeIn (cb b : Nat) : Blake3Slab.Inputs where
  cv := fun i => cb + constCount + i.val
  msg := fun i => if i.val < 8 then b + 290 + i.val else b + 299 + (i.val - 8)
  param := fun k => match k with | 0 => cb | 1 => cb | 2 => cb + 64 | 3 => cb + 4
  iv := fun k => cb + constCount + k.val

/-- Either flag. -/
def eitherLin (b : Nat) : SlabLin := (msk b).xor (msk (b + 1))

def mergeRegs : Reg → Bool
  | .depth | .stack | .rootSet | .root => true
  | _ => false

/-- The slot a stack word belongs to. -/
def slotOf (i : Nat) : Nat := (i - stackAt) / 9

def mergeMask (b : Nat) : Reg → Nat → SlabLin
  | .depth, _ => eitherLin b
  | .stack, i => if slotOf i < 15 then W (b + 1114 + slotOf i) else SlabLin.zero
  | .rootSet, _ => msk (b + 1)
  | .root, _ => msk (b + 1)
  | _, _ => SlabLin.zero

def mergeRootNw (b k : Nat) : SlabLin :=
  if h : k < 8 then SlabLin.const (BitVec.ofNat 64 (iv[k]'h).toNat)
  else if k < 16 then W (b + 290 + (k - 8)) else if k < 24 then W (b + 299 + (k - 16))
  else if k = 24 then SlabLin.zero else if k = 25 then SlabLin.const 64#64 else SlabLin.const 4#64

def mergeNw (b : Nat) : Reg → Nat → SlabLin
  | .depth, _ => W (b + 1131)
  | .stack, i => if (i - stackAt) % 9 < 8 then W (compOut (b + 314) ((i - stackAt) % 9))
      else sumLin (W (b + 298)) (W (b + 307)) (b + 313)
  | .rootSet, _ => SlabLin.const 1#64
  | .root, i => mergeRootNw b (i - rootAt)
  | _, _ => SlabLin.zero

/-- Words from `b`: the two flags (push, root); `depth - 2` (carry, word) and its bound; the 15
one-hot tests; the products of the left (slot `j`) and right (slot `j + 1`) entries; the left and
right entries (9 words each); the count checks (6); the parent compression (800); the 15 write
masks; `depth - 1` (carry, word) and the depth written. -/
def mergeWords : Nat := 1132

def lc (b : Nat) : SlabLin := W (b + 298)
def rc (b : Nat) : SlabLin := W (b + 307)

def mergeChecks (B b : Nat) : List SlabAndRow :=
  [⟨msk b, msk (b + 1), SlabLin.zero⟩,
   gzRow (eitherLin b) (bit0 (B + tagAt)),
   gzRow (eitherLin b) (bit1 (B + activeAt)),
   gzRow (eitherLin b) (bit0 (B + rootSetAt)),
   addRow (W (B + depthAt)) (SlabLin.const (BitVec.ofNat 64 (2 ^ 64 - 2))) (b + 2),
   SlabAndRow.eqLin (W (b + 3)) (sumLin (W (B + depthAt)) (SlabLin.const (BitVec.ofNat 64 (2 ^ 64 - 2))) (b + 2)),
   geRow (W (b + 3)) (SlabLin.const 15#64) (b + 4),
   gzRow (eitherLin b) (msk (b + 4)),
   gzRow (msk (b + 1)) (W (b + 3)),
   nzRow (lc b) (b + 308),
   gzRow (eitherLin b) (msk (b + 308)).not,
   ⟨lc b, decLin (lc b) (b + 308), W (b + 309)⟩,
   gzRow (eitherLin b) (W (b + 309)),
   hiRow (lc b) 32 (b + 310),
   gzRow (eitherLin b) (W (b + 310)),
   nzRow (rc b) (b + 311),
   gzRow (eitherLin b) (msk (b + 311)).not,
   geRow (lc b) (rc b) (b + 312),
   gzRow (eitherLin b) (msk (b + 312)).not,
   addRow (lc b) (rc b) (b + 313),
   addRow (W (b + 3)) (SlabLin.const 1#64) (b + 1129),
   SlabAndRow.eqLin (W (b + 1130)) (sumLin (W (b + 3)) (SlabLin.const 1#64) (b + 1129)),
   selRow (msk (b + 1)) SlabLin.zero (b + 1130) (b + 1131)]

/-- The one-hot tests, the products, the two entries and the write masks. -/
def muxRows (B b : Nat) : List SlabAndRow :=
  (List.range 15).map (fun j => nzRow ((W (b + 3)).xor (SlabLin.const (BitVec.ofNat 64 j))) (b + 5 + j)) ++
  (List.range 15).flatMap (fun j => (List.range 9).map fun k =>
    ⟨(msk (b + 5 + j)).not, W (B + stackAt + 9 * j + k), W (b + 20 + 9 * j + k)⟩) ++
  (List.range 15).flatMap (fun j => (List.range 9).map fun k =>
    ⟨(msk (b + 5 + j)).not, W (B + stackAt + 9 * (j + 1) + k), W (b + 155 + 9 * j + k)⟩) ++
  (List.range 9).map (fun k => SlabAndRow.eqLin (W (b + 290 + k))
    (xorAll ((List.range 15).map fun j => W (b + 20 + 9 * j + k)))) ++
  (List.range 9).map (fun k => SlabAndRow.eqLin (W (b + 299 + k))
    (xorAll ((List.range 15).map fun j => W (b + 155 + 9 * j + k)))) ++
  (List.range 15).map (fun j => ⟨msk b, (msk (b + 5 + j)).not, W (b + 1114 + j)⟩)

def mergeRows (cb B B' b : Nat) : List SlabAndRow :=
  mergeChecks B b ++ muxRows B b ++ comp (mergeIn cb b) (b + 314) ++
    stageRows (mergeMask b) (mergeNw b) B B'

/-! ## What the checks and the products say -/

/-- What the rows give when either flag is set; `q` is `depth - 2`. -/
structure MergeFacts (w : Nat → BitVec 64) (B b q : Nat) : Prop where
  banks : (w (B + tagAt)).getLsbD 0 = false
  active : (w (B + activeAt)).getLsbD 0 = true
  noRoot : (w (B + rootSetAt)).getLsbD 0 = false
  q15 : q < 15
  depth : (w (B + depthAt)).toNat = q + 2
  left : ∀ k, k < 9 → w (b + 290 + k) = w (B + stackAt + 9 * q + k)
  right : ∀ k, k < 9 → w (b + 299 + k) = w (B + stackAt + 9 * (q + 1) + k)
  pow : ∃ j, (w (b + 298)).toNat = 2 ^ j
  rpos : 1 ≤ (w (b + 307)).toNat
  rle : (w (b + 307)).toNat ≤ (w (b + 298)).toNat
  lbound : (w (b + 298)).toNat < 2 ^ 32

theorem eq_mask {w : Nat → BitVec 64} {b j : Nat}
    (h : (nzRow ((W (b + 3)).xor (SlabLin.const (BitVec.ofNat 64 j))) (b + 5 + j)).Sat w) (hj : j < 15) :
    Mask ((msk (b + 5 + j)).not.eval w) (decide ((w (b + 3)).toNat = j)) := by
  have m := (msk_mask w (b + 5 + j)).not_lin
  rw [nzRow_sound h, eval_xor, eval_word, eval_const] at m
  have hb : (!decide (w (b + 3) ^^^ BitVec.ofNat 64 j ≠ 0#64)) = decide ((w (b + 3)).toNat = j) := by
    apply Bool.eq_iff_iff.2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not, decide_eq_true_eq]
    constructor
    · intro e
      have := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 e)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at this
      exact this
    · intro e
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), e,
        Nat.xor_self]
      rfl
  rw [hb] at m
  exact m

theorem prod_onehot {w : Nat → BitVec 64} {m : SlabLin} {x p : Nat} {c : Bool}
    (h : (SlabAndRow.mk m (W x) (W p)).Sat w) (hm : Mask (m.eval w) c) :
    w p = if c then w x else 0#64 := by
  have e := andRow_eq h
  rw [eval_word, eval_word, hm] at e
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.allOnes_and, BitVec.zero_and] at e ⊢ <;>
    exact e

theorem merge_facts {w : Nat → BitVec 64} {B b : Nat} (hc : ∀ r ∈ mergeChecks B b, r.Sat w)
    (hx : ∀ r ∈ muxRows B b, r.Sat w) (hE : Mask ((eitherLin b).eval w) true) :
    MergeFacts w B b (w (b + 3)).toNat := by
  have g : ∀ L, gzRow (eitherLin b) L ∈ mergeChecks B b → L.eval w = 0#64 :=
    fun L hL => gzRow_sound (hc _ hL) hE
  have q15 : (w (b + 3)).toNat < 15 := by
    have t := Mask.of_zero (msk_mask w (b + 4)) (g (msk (b + 4)) (by simp [mergeChecks]))
    rw [geRow_sound (hc (geRow (W (b + 3)) (SlabLin.const 15#64) (b + 4)) (by simp [mergeChecks])),
      eval_word, eval_const] at t
    simpa using t
  have dm2 : (w (b + 3)).toNat = ((w (B + depthAt)).toNat + (2 ^ 64 - 2)) % 2 ^ 64 := by
    have e := (eqLin_sat_iff w _ _).1 (hc (SlabAndRow.eqLin (W (b + 3))
      (sumLin (W (B + depthAt)) (SlabLin.const (BitVec.ofNat 64 (2 ^ 64 - 2))) (b + 2))) (by simp [mergeChecks]))
    rw [eval_word, addRow_sum (hc (addRow (W (B + depthAt)) (SlabLin.const (BitVec.ofNat 64 (2 ^ 64 - 2)))
      (b + 2)) (by simp [mergeChecks])), eval_word, eval_const] at e
    rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hd := (w (B + depthAt)).isLt
  have one : ∀ (o s base : Nat),
      (∀ j, j < 15 → ∀ k, k < 9 →
        (SlabAndRow.mk (msk (b + 5 + j)).not (W (B + stackAt + 9 * (j + s) + k)) (W (b + o + 9 * j + k))) ∈ muxRows B b) →
      (∀ k, k < 9 → SlabAndRow.eqLin (W (base + k))
        (xorAll ((List.range 15).map fun j => W (b + o + 9 * j + k))) ∈ muxRows B b) →
      ∀ k, k < 9 → w (base + k) = w (B + stackAt + 9 * ((w (b + 3)).toNat + s) + k) := by
    intro o s base hp he k hk
    have e := (eqLin_sat_iff w _ _).1 (hx _ (he k hk))
    rw [eval_word] at e
    rw [e]
    apply xorAll_onehot w (fun j => b + o + 9 * j + k) 15 _ _ q15
    intro j hj
    have em := eq_mask (hx (nzRow ((W (b + 3)).xor (SlabLin.const (BitVec.ofNat 64 j))) (b + 5 + j)) (by
      simp only [muxRows, List.mem_append, List.mem_map, List.mem_range]
      exact .inl (.inl (.inl (.inl (.inl ⟨j, hj, rfl⟩)))))) hj
    rw [prod_onehot (hx _ (hp j hj k hk)) em]
    by_cases e : j = (w (b + 3)).toNat
    · subst e; simp
    · simp [e, Ne.symm e]
  have left := one 20 0 (b + 290)
    (fun j hj k hk => by
      simp only [muxRows, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
      exact .inl (.inl (.inl (.inl (.inr ⟨j, hj, k, hk, by simp⟩)))))
    (fun k hk => by
      simp only [muxRows, List.mem_append, List.mem_map, List.mem_range]
      exact .inl (.inl (.inr ⟨k, hk, by simp [Nat.add_assoc]⟩)))
  have right := one 155 1 (b + 299)
    (fun j hj k hk => by
      simp only [muxRows, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
      exact .inl (.inl (.inl (.inr ⟨j, hj, k, hk, by simp⟩))))
    (fun k hk => by
      simp only [muxRows, List.mem_append, List.mem_map, List.mem_range]
      exact .inl (.inr ⟨k, hk, by simp [Nat.add_assoc]⟩))
  have nzl := Mask.of_zero (msk_mask w (b + 308)).not_lin (g (msk (b + 308)).not (by simp [mergeChecks]))
  rw [nzRow_sound (hc (nzRow (lc b) (b + 308)) (by simp [mergeChecks])), lc, eval_word] at nzl
  have lpos : (w (b + 298)).toNat ≠ 0 := by
    intro z; simp [toNat_eq_zero.1 z] at nzl
  have nzr := Mask.of_zero (msk_mask w (b + 311)).not_lin (g (msk (b + 311)).not (by simp [mergeChecks]))
  rw [nzRow_sound (hc (nzRow (rc b) (b + 311)) (by simp [mergeChecks])), rc, eval_word] at nzr
  have rpos : (w (b + 307)).toNat ≠ 0 := by
    intro z; simp [toNat_eq_zero.1 z] at nzr
  have ge := Mask.of_zero (msk_mask w (b + 312)).not_lin (g (msk (b + 312)).not (by simp [mergeChecks]))
  rw [geRow_sound (hc (geRow (lc b) (rc b) (b + 312)) (by simp [mergeChecks])), lc, rc, eval_word,
    eval_word] at ge
  have pw : (w (b + 298)).toNat &&& ((w (b + 298)).toNat - 1) = 0 := by
    have e := andRow_eq (hc ⟨lc b, decLin (lc b) (b + 308), W (b + 309)⟩ (by simp [mergeChecks]))
    rw [eval_word, gzRow_word (hc (gzRow (eitherLin b) (W (b + 309))) (by simp [mergeChecks])) hE] at e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_and, decLin_toNat (hc (nzRow (lc b) (b + 308)) (by simp [mergeChecks]))
      (by rw [lc, eval_word]; exact lpos)] at this
    simpa [lc, eval_word] using this.symm
  have hi := hiRow_sound (hc (hiRow (lc b) 32 (b + 310)) (by simp [mergeChecks]))
    (gzRow_word (hc (gzRow (eitherLin b) (W (b + 310))) (by simp [mergeChecks])) hE)
  rw [lc, eval_word] at hi
  refine ⟨bit0_zero (g (bit0 (B + tagAt)) (by simp [mergeChecks])),
    bit1_one (g (bit1 (B + activeAt)) (by simp [mergeChecks])),
    bit0_zero (g (bit0 (B + rootSetAt)) (by simp [mergeChecks])), q15, by omega,
    fun k hk => by simpa using left k hk, fun k hk => by simpa using right k hk,
    (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo lpos).1 pw, by omega, by simpa using ge, hi⟩

/-! ## The merge -/

/-- Which words the stage writes: the depth under either flag, slot `depth - 2` of the stack under
the push flag, the root under the root flag. -/
def mergeM (mp mr : Bool) (q : Nat) : Reg → Nat → Bool
  | .depth, _ => mp || mr
  | .stack, i => decide (slotOf i < 15) && (mp && decide (q = slotOf i))
  | .rootSet, _ => mr
  | .root, _ => mr
  | _, _ => false

theorem slotOf_at {j k : Nat} (hk : k < 9) : slotOf (stackAt + 9 * j + k) = j := by
  unfold slotOf; omega

theorem kOf_at {j k : Nat} (hk : k < 9) : (stackAt + 9 * j + k - stackAt) % 9 = k := by omega

theorem entF_congr {g g' : View} {j : Nat} (h : ∀ k, k < 9 → g' (stackAt + 9 * j + k) = g (stackAt + 9 * j + k)) :
    entF g' j = entF g j := by
  simp only [entF, w8F_congr fun k hk => h k (by omega), h 8 (by omega)]

theorem consts_lo {w : Nat → BitVec 64} {cb : Nat} (k : Consts w cb) {v : Nat} (hv : v < constCount) :
    lo32 (w (cb + v)) = UInt32.ofNat v := by rw [← u_eq_lo32]; exact k.small v hv

/-- The two top entries' chaining values, compressed under the parent flag. -/
theorem merge_chain {w : Nat → BitVec 64} {cb B b : Nat} (k : Consts w cb)
    (hp : ∀ r ∈ comp (mergeIn cb b) (b + 314), r.Sat w) {q : Nat} (F : MergeFacts w B b q) :
    ∀ i : Fin 8, lo32 (w (compOut (b + 314) i.val)) =
      (parentOutput (entF (view w B) q).cv (entF (view w B) (q + 1)).cv).chain[i] := by
  intro i
  have c := comp_sound (mergeIn cb b) (b + 314) w iv ((entF (view w B) q).cv ++ (entF (view w B) (q + 1)).cv)
    0 64 parentFlag hp (fun i => by rw [← u_eq_lo32]; exact k.ivFull i)
    (fun i => by
      simp only [mergeIn]
      split
      · rename_i hi
        rw [Fin.getElem_fin, Vector.getElem_append_left hi, F.left _ (by omega)]
        simp [entF, w8F, view, Nat.add_assoc]
      · rename_i hi
        rw [Fin.getElem_fin, Vector.getElem_append_right (show i.val < 8 + 8 by omega) (show 8 ≤ i.val by omega),
          F.right _ (by omega)]
        simp [entF, w8F, view, Nat.add_assoc])
    (fun k' => by rw [← u_eq_lo32]; exact k.ivFull ⟨k'.val, by omega⟩)
    (by simpa [mergeIn] using consts_lo k (v := 0) (by decide))
    (by simpa [mergeIn] using consts_lo k (v := 0) (by decide))
    (by simpa [mergeIn] using consts_lo k (v := 64) (by decide))
    (by simpa [mergeIn, parentFlag] using consts_lo k (v := 4) (by decide)) ⟨i.val, by omega⟩
  rw [show (parentOutput (entF (view w B) q).cv (entF (view w B) (q + 1)).cv).chain =
    first8 (compress iv ((entF (view w B) q).cv ++ (entF (view w B) (q + 1)).cv) 0 64 parentFlag) from rfl]
  simp only [first8, Fin.getElem_fin, Vector.getElem_ofFn] at c ⊢
  exact c

theorem merge_acts {w : Nat → BitVec 64} {cb B B' b : Nat} (k : Consts w cb)
    (h : ∀ r ∈ mergeRows cb B B' b, r.Sat w) : Acts (decF (view w B)) (decF (view w B')) := by
  simp only [mergeRows, List.mem_append] at h
  have hc : ∀ r ∈ mergeChecks B b, r.Sat w := fun r hr => h r (.inl (.inl (.inl hr)))
  have hx : ∀ r ∈ muxRows B b, r.Sat w := fun r hr => h r (.inl (.inl (.inr hr)))
  have hp : ∀ r ∈ comp (mergeIn cb b) (b + 314), r.Sat w := fun r hr => h r (.inl (.inr hr))
  have hs : ∀ r ∈ stageRows (mergeMask b) (mergeNw b) B B', r.Sat w := fun r hr => h r (.inr hr)
  have excl : (top (w b) && top (w (b + 1))) = false :=
    Mask.of_zero ((msk_mask w b).and (msk_mask w (b + 1))) (by
      have := andRow_eq (hc ⟨msk b, msk (b + 1), SlabLin.zero⟩ (by simp [mergeChecks]))
      rw [eval_zero] at this; exact this.symm)
  have hE : Mask ((eitherLin b).eval w) (top (w b) || top (w (b + 1))) := by
    rw [eitherLin, eval_xor]; exact (msk_mask w b).xor (msk_mask w (b + 1)) (by rw [excl]; rfl)
  have eqm : ∀ j, j < 15 → Mask ((msk (b + 5 + j)).not.eval w) (decide ((w (b + 3)).toNat = j)) :=
    fun j hj => eq_mask (hx _ (by
      simp only [muxRows, List.mem_append, List.mem_map, List.mem_range]
      exact .inl (.inl (.inl (.inl (.inl ⟨j, hj, rfl⟩)))))) hj
  have mpj : ∀ j, j < 15 → Mask (w (b + 1114 + j)) (top (w b) && decide ((w (b + 3)).toNat = j)) := by
    intro j hj
    have e := andRow_eq (hx ⟨msk b, (msk (b + 5 + j)).not, W (b + 1114 + j)⟩ (by
      simp only [muxRows, List.mem_append, List.mem_map, List.mem_range]
      exact .inr ⟨j, hj, rfl⟩))
    rw [eval_word] at e; rw [e]; exact (msk_mask w b).and (eqm j hj)
  have hM : ∀ i, i < stateWords → Mask ((mergeMask b (reg i) i).eval w)
      (mergeM (top (w b)) (top (w (b + 1))) (w (b + 3)).toNat (reg i) i) := by
    intro i _
    generalize reg i = r
    cases r <;> simp only [mergeMask, mergeM]
    all_goals first | exact mask_zero w | exact hE | exact msk_mask w (b + 1) | skip
    split
    · rename_i hs
      rw [eval_word]
      simp only [hs, decide_true, Bool.true_and]
      exact mpj _ hs
    · rename_i hs
      simp only [hs, decide_false, Bool.false_and]
      exact mask_zero w
  rw [stage_sound hs _ hM]
  have sel := selRow_sound (hc (selRow (msk (b + 1)) SlabLin.zero (b + 1130) (b + 1131))
    (by simp [mergeChecks])) (msk_mask w (b + 1))
  rw [eval_zero] at sel
  cases emp : top (w b) <;> cases emr : top (w (b + 1))
  · -- neither flag
    have e : (fun r i => bif mergeM false false (w (b + 3)).toNat r i then (mergeNw b r i).eval w
        else view w B i) = fun _ => view w B := by
      funext r i; cases r <;> simp [mergeM]
    rw [e]; exact Acts.refl _
  · -- the root
    rw [emr] at sel
    have F := merge_facts hc hx (by rw [emp, emr] at hE; exact hE)
    have q0 : (w (b + 3)).toNat = 0 := by
      rw [toNat_eq_zero]
      exact gzRow_word (hc (gzRow (msk (b + 1)) (W (b + 3))) (by simp [mergeChecks])) (emr ▸ msk_mask w (b + 1))
    rw [q0] at F
    have stack : (decF (view w B)).stack = [entF (view w B) 0, entF (view w B) 1] := by
      show (List.range (min (w (B + depthAt)).toNat depthMax)).map (entF (view w B)) = _
      rw [F.depth]; rfl
    have hroot : outF (fun i => (mergeRootNw b (i - rootAt)).eval w) rootAt =
        parentOutput (entF (view w B) 0).cv (entF (view w B) 1).cv := by
      simp only [outF, parentOutput, Output.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · apply Vector.ext; intro i hi
        simp [w8F, mergeRootNw, eval_const, lo32]
      · apply Vector.ext; intro i hi
        simp only [w16F, Vector.getElem_ofFn, mergeRootNw, show rootAt + 8 + i - rootAt = 8 + i by omega,
          show ¬ 8 + i < 8 by omega, ↓reduceDIte]
        by_cases lo : i < 8
        · simp only [show 8 + i < 16 by omega, ↓reduceIte, eval_word, Vector.getElem_append_left lo,
            show 8 + i - 8 = i by omega, F.left i (by omega)]
          simp [entF, w8F, view, Nat.add_assoc]
        · simp only [show ¬ 8 + i < 16 by omega, show 8 + i < 24 by omega, ↓reduceIte, eval_word,
            Vector.getElem_append_right (show i < 8 + 8 by omega) (show 8 ≤ i by omega), show 8 + i - 16 = i - 8 by omega,
            F.right (i - 8) (by omega)]
          simp [entF, w8F, view, Nat.add_assoc]
      · simp [mergeRootNw, eval_zero]
      · simp [mergeRootNw, eval_const, lo32]
      · simp [mergeRootNw, eval_const, lo32, parentFlag]
    have target : (decR fun r i => bif mergeM false true 0 r i then (mergeNw b r i).eval w else view w B i) =
        { decF (view w B) with stack := [], root := some (parentOutput (entF (view w B) 0).cv (entF (view w B) 1).cv) } := by
      simp only [decR, decF, St.mk.injEq]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        ?_, ?_, rfl, rfl⟩
      · simp only [mergeM, Bool.false_or, Bool.cond_true, mergeNw, eval_word, sel]; simp
      · simp only [mergeM, Bool.cond_true, mergeNw, eval_const]
        simp only [show (1#64).getLsbD 0 = true by decide, ↓reduceIte, ← hroot]
    rw [q0, target]
    apply Acts.one
    exact Act.mergeRoot _ _ _ F.banks F.active (by simp only [decF, decR, view, F.noRoot, Bool.false_eq_true, ↓reduceIte]) stack
      (by obtain ⟨j, hj⟩ := F.pow; exact ⟨j, by rw [← hj, F.left 8 (by omega)]; simp [entF, view, Nat.add_assoc]⟩)
      (by have := F.rpos; rw [F.right 8 (by omega)] at this; simpa [entF, view, Nat.add_assoc] using this)
      (by have := F.rle; rw [F.right 8 (by omega), F.left 8 (by omega)] at this
          simpa [entF, view, Nat.add_assoc] using this)
  · -- a push
    rw [emr] at sel
    have F := merge_facts hc hx (by rw [emp, emr] at hE; exact hE)
    have chain := merge_chain k hp F
    have d1 : (w (b + 1131)).toNat = (w (b + 3)).toNat + 1 := by
      rw [sel]
      have e := (eqLin_sat_iff w _ _).1 (hc (SlabAndRow.eqLin (W (b + 1130))
        (sumLin (W (b + 3)) (SlabLin.const 1#64) (b + 1129))) (by simp [mergeChecks]))
      rw [eval_word] at e
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [e, add_toNat (hc (addRow (W (b + 3)) (SlabLin.const 1#64) (b + 1129)) (by simp [mergeChecks]))
        (by rw [eval_word, eval_const]; have := F.q15; simp; omega)]
      simp [eval_word, eval_const]
    have hsum := add_toNat (hc (addRow (lc b) (rc b) (b + 313)) (by simp [mergeChecks]))
      (by rw [lc, rc, eval_word, eval_word]; have := F.lbound; have := F.rle; omega)
    rw [lc, rc, eval_word, eval_word] at hsum
    generalize hq : (w (b + 3)).toNat = q at *
    have hd : (decF (view w B)).stack = (List.range q).map (entF (view w B)) ++ [entF (view w B) q, entF (view w B) (q + 1)] := by
      show (List.range (min (w (B + depthAt)).toNat depthMax)).map (entF (view w B)) = _
      rw [F.depth, show min (q + 2) depthMax = q + 2 by have := F.q15; unfold depthMax; omega,
        List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]
      rfl
    have lcount : (entF (view w B) q).count = (w (b + 298)).toNat := by
      rw [F.left 8 (by omega)]; simp [entF, view, Nat.add_assoc]
    have rcount : (entF (view w B) (q + 1)).count = (w (b + 307)).toNat := by
      rw [F.right 8 (by omega)]; simp [entF, view, Nat.add_assoc]
    let G := fun i => bif mergeM true false q .stack i then (mergeNw b .stack i).eval w else view w B i
    have newStack : (List.range (min (bif mergeM true false q .depth depthAt then (mergeNw b .depth depthAt).eval w
        else view w B depthAt).toNat depthMax)).map (entF G) =
        (List.range q).map (entF (view w B)) ++
          [⟨(parentOutput (entF (view w B) q).cv (entF (view w B) (q + 1)).cv).chain, (entF (view w B) q).count + (entF (view w B) (q + 1)).count⟩] := by
      simp only [mergeM, Bool.true_or, Bool.cond_true, mergeNw, eval_word, d1]
      rw [show min (q + 1) depthMax = q + 1 by have := F.q15; unfold depthMax; omega, List.range_succ,
        List.map_append, List.map_singleton]
      have A : (List.range q).map (entF G) = (List.range q).map (entF (view w B)) := by
        apply List.map_congr_left
        intro j hj
        have hj := List.mem_range.1 hj
        exact entF_congr fun k hk => by
          simp only [G, mergeM, slotOf_at hk, show decide (q = j) = false by simp; omega, Bool.and_false,
            Bool.cond_false]
      rw [A]
      apply congrArg (List.map (entF (view w B)) (List.range q) ++ ·)
      apply congrArg (· :: [])
      · show (⟨w8F G (stackAt + 9 * q), (G (stackAt + 9 * q + 8)).toNat⟩ : Entry) = _
        refine Entry.mk.injEq _ _ _ _ ▸ ⟨?_, ?_⟩
        · apply Vector.ext; intro i hi
          simp only [w8F, Vector.getElem_ofFn, G, mergeM, slotOf_at (show i < 9 by omega),
            show q < 15 from F.q15, decide_true, Bool.true_and, Bool.cond_true, mergeNw,
            kOf_at (show i < 9 by omega), hi, ↓reduceIte, eval_word]
          have := chain ⟨i, hi⟩
          simp only [Fin.getElem_fin] at this
          exact this
        · simp only [G, mergeM, slotOf_at (show 8 < 9 by omega), show q < 15 from F.q15, decide_true,
            Bool.true_and, Bool.cond_true, mergeNw, kOf_at (show 8 < 9 by omega), Nat.lt_irrefl,
            ↓reduceIte]
          rw [hsum, lcount, rcount]
    have target : (decR fun r i => bif mergeM true false q r i then (mergeNw b r i).eval w else view w B i) =
        { decF (view w B) with stack := (List.range q).map (entF (view w B)) ++
          [⟨(parentOutput (entF (view w B) q).cv (entF (view w B) (q + 1)).cv).chain, (entF (view w B) q).count + (entF (view w B) (q + 1)).count⟩] } := by
      simp only [decR, decF, St.mk.injEq]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        newStack, rfl, rfl, rfl⟩
    rw [target]
    apply Acts.one
    exact Act.mergePush (decF (view w B)) ((List.range q).map (entF (view w B))) (entF (view w B) q)
      (entF (view w B) (q + 1)) F.banks F.active (by simp only [decF, decR, view, F.noRoot, Bool.false_eq_true, ↓reduceIte]) hd
      (by obtain ⟨j, hj⟩ := F.pow; exact ⟨j, by rw [lcount, hj]⟩)
      (by rw [rcount]; exact F.rpos) (by rw [rcount, lcount]; exact F.rle)
  · rw [emp, emr] at excl; exact absurd excl (by decide)

end PanZk.Solana.FoldStep
