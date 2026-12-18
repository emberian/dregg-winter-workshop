import Dsig.Compiler.SlabLinElim

/-!
# `Dsig.Compiler.SlabWidth` — which bits of each word can be nonzero

A slab circuit commits every word as 64 bits, but many hold a byte, a flag, a 32-bit lane or a
masked field. `widths c n` bounds each word by a mask of the bits that can be nonzero in any
satisfying witness (`widths_bounds`): rows propagate masks (a row that determines a word `y`
as `(a & b) ⊕ rest` bounds `y` by `(mask a & mask b) | mask rest`; a constant bounds itself; a
shift moves a mask as it moves the word, `SlabShiftOp.eval_and`), `n` rounds over the rows,
each update checked by the invariant rather than trusted.

This is the analysis width-aware passes read: which words could share a committed word, and how
far a circuit is from the next power-of-two stride a prover commits it in.
-/

namespace Dsig.Compiler.SlabWidth

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabCall

set_option autoImplicit false

/-! Every shift distributes over AND: each output bit is one input bit or zero. -/

theorem rotr_and (x y : BitVec 64) (n : Nat) :
    (x &&& y).rotateRight n = x.rotateRight n &&& y.rotateRight n := by
  ext i hi; simp [BitVec.getElem_rotateRight]; split <;> simp
theorem rotr32_and (x y : BitVec 32) (n : Nat) :
    (x &&& y).rotateRight n = x.rotateRight n &&& y.rotateRight n := by
  ext i hi; simp [BitVec.getElem_rotateRight]; split <;> simp
theorem extract_and (x y : BitVec 64) (s l : Nat) :
    BitVec.extractLsb' s l (x &&& y) = BitVec.extractLsb' s l x &&& BitVec.extractLsb' s l y := by
  ext i hi; simp
theorem append_and (a b : BitVec 32) (c d : BitVec 32) :
    (a &&& c).append (b &&& d) = a.append b &&& c.append d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  show ((a &&& c) ++ (b &&& d)).getLsbD i = ((a ++ b) &&& (c ++ d)).getLsbD i
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_and]
  split <;> rfl
theorem append_and' (a b : BitVec 32) (c d : BitVec 32) :
    (a &&& c) ++ (b &&& d) = (a ++ b) &&& (c ++ d) := append_and a b c d
theorem shl_and (a b : BitVec 64) (n : Nat) : (a &&& b) <<< n = a <<< n &&& b <<< n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  cases decide (i < n) <;> cases decide (i < 64) <;> simp
theorem shr_and (a b : BitVec 64) (n : Nat) : (a &&& b) >>> n = a >>> n &&& b >>> n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
theorem shl32_and (a b : BitVec 32) (n : Nat) : (a &&& b) <<< n = a <<< n &&& b <<< n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  cases decide (i < n) <;> cases decide (i < 32) <;> simp
theorem shr32_and (a b : BitVec 32) (n : Nat) : (a &&& b) >>> n = a >>> n &&& b >>> n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and]
theorem SlabShiftOp.eval_and (op : SlabShiftOp) (a b : BitVec 64) :
    op.eval (a &&& b) = op.eval a &&& op.eval b := by
  cases op with
  | id => rfl
  | sll s => simp only [SlabShiftOp.eval]; split <;> simp [shl_and]
  | srl s => simp only [SlabShiftOp.eval]; split <;> simp [shr_and]
  | sar s => simp only [SlabShiftOp.eval]; exact BitVec.sshiftRight_and_distrib a b _
  | rotr32 s =>
    simp only [SlabShiftOp.eval]; rw [extract_and, extract_and, rotr32_and, rotr32_and, append_and]
  | rotr64 s => exact rotr_and a b _
  | sll32 s => simp only [SlabShiftOp.eval]; split <;> simp [extract_and, shl32_and, append_and']
  | srl32 s => simp only [SlabShiftOp.eval]; split <;> simp [extract_and, shr32_and, append_and']
  | sll16 s =>
    by_cases hs : s.toNat < 16
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, SlabShiftOp.sll16_getLsbD s hs _ i hi]
      cases decide (s.toNat ≤ i % 16) <;> simp
    · simp only [SlabShiftOp.eval, show s.toNat ≥ 16 by omega, ↓reduceIte, BitVec.zero_and]

/-! ## Masks -/

/-- `x` has no bit outside `m`. -/
def Within (x m : BitVec 64) : Prop := x &&& m = x

theorem within_op (op : SlabShiftOp) {x m : BitVec 64} (h : Within x m) :
    Within (op.eval x) (op.eval m) := by
  unfold Within at *
  rw [← SlabShiftOp.eval_and, h]

theorem within_xor {x y mx my : BitVec 64} (hx : Within x mx) (hy : Within y my) :
    Within (x ^^^ y) (mx ||| my) := by
  unfold Within at *
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun v => v.getLsbD i) hx
  have h2 := congrArg (fun v => v.getLsbD i) hy
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or] at h1 h2 ⊢
  revert h1 h2
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases mx.getLsbD i <;> cases my.getLsbD i <;> decide

theorem within_and {x y mx my : BitVec 64} (hx : Within x mx) (hy : Within y my) :
    Within (x &&& y) (mx &&& my) := by
  unfold Within at *
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun v => v.getLsbD i) hx
  have h2 := congrArg (fun v => v.getLsbD i) hy
  simp only [BitVec.getLsbD_and] at h1 h2 ⊢
  revert h1 h2
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases mx.getLsbD i <;> cases my.getLsbD i <;> decide

theorem within_meet {x m1 m2 : BitVec 64} (h1 : Within x m1) (h2 : Within x m2) :
    Within x (m1 &&& m2) := by
  unfold Within at *
  rw [← BitVec.and_assoc, h1, h2]

/-- Entry `i` bounds word `i`; a missing entry is all ones. -/
abbrev Masks := Array (BitVec 64)

def Masks.get (M : Masks) (i : Nat) : BitVec 64 := M.getD i (BitVec.allOnes 64)

def Bounds (M : Masks) (w : Nat → BitVec 64) : Prop := ∀ i, Within (w i) (M.get i)

theorem Bounds.full (n : Nat) (w : Nat → BitVec 64) :
    Bounds (Array.replicate n (BitVec.allOnes 64)) w := by
  intro i
  unfold Masks.get Within
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> simp only [Option.getD_some, Option.getD_none, BitVec.and_allOnes]

theorem Bounds.set {M : Masks} {w : Nat → BitVec 64} (h : Bounds M w) {y : Nat} {m : BitVec 64}
    (hy : Within (w y) m) : Bounds (M.set! y m) w := by
  intro i
  unfold Masks.get
  simp only [Array.getD_eq_getD_getElem?, Array.set!, Array.getElem?_setIfInBounds]
  by_cases hyi : y = i
  · subst hyi
    by_cases hl : y < M.size
    · simpa [hl] using hy
    · have := h y
      unfold Masks.get at this
      simpa [hl, Array.getD_eq_getD_getElem?] using this
  · have := h i
    unfold Masks.get at this
    simpa [hyi, Array.getD_eq_getD_getElem?] using this

/-- A mask of a linear form's value. -/
def linMask (M : Masks) (l : SlabLin) : BitVec 64 :=
  l.terms.foldl (fun acc t => acc ||| t.2.eval (M.get t.1)) l.constWord

theorem linMask_within {M : Masks} {w : Nat → BitVec 64} (hb : Bounds M w) (l : SlabLin) :
    Within (l.eval w) (linMask M l) := by
  unfold SlabLin.eval linMask
  suffices ∀ (ts : List (Nat × SlabShiftOp)) (acc am : BitVec 64), Within acc am →
      Within (ts.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) acc)
        (ts.foldl (fun acc t => acc ||| t.2.eval (M.get t.1)) am) from
    this l.terms _ _ (by unfold Within; exact BitVec.and_self)
  intro ts
  induction ts with
  | nil => intro acc am h; exact h
  | cons t ts ih =>
    intro acc am h
    exact ih _ _ (within_xor h (within_op t.2 (hb t.1)))

/-! ## Rows -/

/-- Word `y` occurs once in row `r`'s `c` side, unshifted. -/
def defOk (y : Nat) (r : SlabAndRow) : Bool :=
  (r.c.terms.filter fun t => t.1 == y) == [(y, SlabShiftOp.id)]

theorem defOk_val {y : Nat} {r : SlabAndRow} (h : defOk y r = true) {w : Nat → BitVec 64}
    (hs : r.Sat w) : w y = (r.a.eval w &&& r.b.eval w) ^^^ (dropWord y r.c).eval w := by
  unfold defOk at h
  have hf : (r.c.terms.filter fun t => t.1 == y) = [(y, SlabShiftOp.id)] := by simpa using h
  have hc : r.c.eval w = (dropWord y r.c).eval w ^^^ w y := by
    rw [eval_eq, eval_eq, termsXor_split w (fun t => t.1 == y) r.c.terms, hf, termsXor_cons,
      termsXor_nil]
    show r.c.constWord ^^^ ((w y ^^^ 0#64) ^^^ termsXor w (r.c.terms.filter fun t => !(t.1 == y))) =
      (r.c.constWord ^^^ termsXor w (r.c.terms.filter fun t => !(t.1 == y))) ^^^ w y
    rw [BitVec.xor_zero]
    ac_rfl
  unfold SlabAndRow.Sat at hs
  rw [hc] at hs
  exact (xor_solve _ _ _).1 hs

/-- The mask row `r` gives word `y`. -/
def rowBound (M : Masks) (r : SlabAndRow) (y : Nat) : BitVec 64 :=
  (linMask M r.a &&& linMask M r.b) ||| linMask M (dropWord y r.c)

def rowStep (M : Masks) (r : SlabAndRow) : Masks :=
  r.c.terms.foldl (fun M t =>
    if t.2 == .id && defOk t.1 r then M.set! t.1 (M.get t.1 &&& rowBound M r t.1) else M) M

theorem rowStep_bounds {M : Masks} {w : Nat → BitVec 64} (r : SlabAndRow) (hs : r.Sat w)
    (hb : Bounds M w) : Bounds (rowStep M r) w := by
  unfold rowStep
  suffices ∀ (ts : List (Nat × SlabShiftOp)) (M : Masks), Bounds M w →
      Bounds (ts.foldl (fun M t =>
        if t.2 == .id && defOk t.1 r then M.set! t.1 (M.get t.1 &&& rowBound M r t.1) else M) M) w
    from this _ M hb
  intro ts
  induction ts with
  | nil => intro M h; exact h
  | cons t ts ih =>
    intro M h
    apply ih
    dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      apply h.set
      apply within_meet (h t.1)
      rw [defOk_val hc.2 hs]
      exact within_xor (within_and (linMask_within h r.a) (linMask_within h r.b))
        (linMask_within h _)
    · exact h

def roundStep (rows : List SlabAndRow) (M : Masks) : Masks := rows.foldl rowStep M

theorem roundStep_bounds {w : Nat → BitVec 64} :
    ∀ (rows : List SlabAndRow) (M : Masks), (∀ r ∈ rows, r.Sat w) → Bounds M w →
      Bounds (roundStep rows M) w
  | [], _, _, h => h
  | r :: rows, _, hr, h =>
    roundStep_bounds rows _ (fun r' h' => hr r' (List.mem_cons_of_mem _ h'))
      (rowStep_bounds r (hr r List.mem_cons_self) h)

/-- `n` rounds over the flat rows. -/
def widths (c : Circuit) (n : Nat) : Masks :=
  (List.range n).foldl (fun M _ => roundStep c.base.andRows M)
    (Array.replicate c.base.numWords (BitVec.allOnes 64))

/-- **The masks bound every satisfying witness**: no word of a satisfying witness has a bit
outside its mask. -/
theorem widths_bounds (c : Circuit) (n : Nat) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64)
    (hs : c.Sat pubIo w) (i : Nat) : w i &&& (widths c n).get i = w i := by
  have hrows : ∀ r ∈ c.base.andRows, r.Sat w := fun r hr => hs.1.2.2.1 r (List.mem_append.2 (.inr hr))
  suffices ∀ (k : List Nat) (M : Masks), Bounds M w →
      Bounds (k.foldl (fun M _ => roundStep c.base.andRows M) M) w from
    this _ _ (Bounds.full _ w) i
  intro k
  induction k with
  | nil => intro M h; exact h
  | cons _ k ih => intro M h; exact ih _ (roundStep_bounds _ _ hrows h)

/-- The number of low bits a mask spans. -/
def maskWidth (m : BitVec 64) : Nat := if m = 0#64 then 0 else m.toNat.log2 + 1

/-! ## Words no satisfying witness sets

A word whose mask is zero is zero in every satisfying witness. `zeroElim c n` substitutes the
constant zero for each such word that is neither public nor read by a call or a table
(`Dsig.Compiler.SlabLinElim.elimWith`), so no row reads it and `Circuit.compact` drops it; rows
that become trivial are dropped. `zeroElim_sound` and `zeroElim_complete` carry the witness both
ways (the substitution holds on every satisfying witness: `zeroSubst_holds`, from
`widths_bounds`). -/

open Dsig.Compiler.SlabLinElim (Subst Holds elimWith elimWith_sound elimWith_complete fixedWords
  marks)

/-- Zero for each word whose mask is zero, except public words and words a call or table reads. -/
def zeroSubst (c : Circuit) (n : Nat) : Subst :=
  let M := widths c n
  let held := marks c.base.numWords (c.base.pubIoWords ++ fixedWords [] c)
  (Array.range c.base.numWords).map fun i =>
    if M.get i == 0#64 && !held.getD i false then some (SlabLin.const 0#64) else none

theorem zeroSubst_holds (c : Circuit) (n : Nat) : Holds (zeroSubst c n) c := by
  intro pubIo w hs i e he
  have hb := widths_bounds c n pubIo w hs i
  simp only [zeroSubst, Dsig.Compiler.SlabLinElim.Subst.get, Array.getD_eq_getD_getElem?,
    Array.getElem?_map, Array.getElem?_range] at he
  split at he
  · simp only [Option.map_some, Option.getD_some] at he
    split at he
    · rename_i hz
      simp only [Option.some.injEq] at he
      subst he
      simp only [Bool.and_eq_true, beq_iff_eq] at hz
      rw [hz.1, BitVec.and_zero] at hb
      rw [eval_const, hb]
    · cases he
  · simp at he

/-- Substitute zero for the words `widths c n` bounds by zero. -/
def zeroElim (c : Circuit) (n : Nat) : Option Circuit := elimWith (zeroSubst c n) [] c

/-- **Soundness.** A satisfying witness `w` of the result, with every substituted word read as
zero, satisfies `c`. Who discharges `h`: the emitter. -/
theorem zeroElim_sound {c c' : Circuit} {n : Nat} (h : zeroElim c n = some c')
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c'.Sat pubIo w) :
    c.Sat pubIo ((zeroSubst c n).view w) :=
  (elimWith_sound h pubIo w hs).1

/-- **Completeness.** Every satisfying witness of `c` satisfies the result as it is. -/
theorem zeroElim_complete {c c' : Circuit} {n : Nat} (h : zeroElim c n = some c')
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (hs : c.Sat pubIo w) : c'.Sat pubIo w :=
  elimWith_complete h (zeroSubst_holds c n) pubIo w hs

end Dsig.Compiler.SlabWidth
