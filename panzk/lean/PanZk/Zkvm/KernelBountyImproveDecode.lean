-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.KernelBountyImprove

/-!
# From the two-word reads of region 3 to the SLBC codec

For the bytes of a canonical linear form, the walker compares the whole
operation and the word-info table supplies its renaming. A row kept by
region 5 needs exactly three of these comparisons.
-/

namespace PanZk.Zkvm.KernelBountyLeg

open SemVmRefine SemBookWP SemVmState SolanaSquared.Book
open MlDsaBook (wordByte w64_add)
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCircuit.Slbc
open Dsig.Compiler.SlabCall (Circuit renLin renRow linWords rowWords)
open Dsig.Compiler.SlabSupercompileTables (Tables WordInfo Plain RowTag Back)

set_option autoImplicit false

/-- Contiguous bytes at an absolute byte offset. -/
def AtBytes (m : Heap) (p : Nat) (xs : Bytes) : Prop := seg m 0 p xs.length = xs

variable {m : Heap} {p q : Nat} {x y u v base : Word}

theorem AtBytes.split {xs ys : Bytes} (h : AtBytes m p (xs ++ ys)) :
    AtBytes m p xs ∧ AtBytes m (p + xs.length) ys := by
  unfold AtBytes at h
  rw [List.length_append, seg_add] at h
  exact List.append_inj h (seg_length ..)

theorem AtBytes.byte {xs : Bytes} (h : AtBytes m p xs) {i : Nat} (hi : i < xs.length) :
    framed m 0 (p + i) = xs.getD i 0 := by
  have e := congrArg (fun l : Bytes => l.getD i 0) h
  simpa [seg, List.getD_eq_getElem?_getD, hi] using e

theorem AtBytes.part (m : Heap) (p a n : Nat) : AtBytes m (8 * p + a) (seg m p a n) := by
  unfold AtBytes
  rw [seg_length]
  unfold seg
  refine List.map_congr_left fun i _ => ?_
  rw [Nat.add_assoc, ← framed_shift, Nat.zero_add]

theorem Reads.byte (read : Reads m (w64 p) x y) (small : p < 2^60) (j i : Nat)
    (hj : j < 2) (hi : i < 8) :
    wordByte (if j = 0 then x else y) i = framed m 0 (p + (8 * j + i)) := by
  have a := framed_at m (p := 0) (a := p) (by omega) (8 * j + i)
  rw [Nat.mul_zero, Nat.zero_add] at a
  exact (read j hj i hi).trans a

theorem idx_nat (x : Word) : (idxOf x).toNat = x.toNat % 2^32 := by
  rw [idxOf, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

theorem idx_bytes (x : Word) : u32Bytes (idxOf x).toNat = (List.range 4).map (wordByte x) := by
  apply List.ext_getElem (by simp [u32Bytes])
  intro i hi hi'
  have b : i < 4 := by simpa using hi'
  rw [List.getElem_map, List.getElem_range, idx_nat]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;>
    apply UInt8.toNat_inj.mp <;>
    simp only [u32Bytes, List.getElem_cons_zero, List.getElem_cons_succ, wordByte, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat'] <;>
    omega

theorem id_of_bytes {a : Nat} (ha : a < 2^32)
    (h : ∀ i, i < 4 → wordByte x i = (u32Bytes a).getD i 0) : (idxOf x).toNat = a := by
  have e : u32Bytes (idxOf x).toNat = u32Bytes a := by
    rw [idx_bytes]
    apply List.ext_getElem (by simp [u32Bytes])
    intro i hi hi'
    rw [List.getElem_map, List.getElem_range, h i (by simpa using hi),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  have r := rdU32_enc (idxOf x).toNat [] (by rw [idx_nat]; omega)
  rw [e, rdU32_enc _ _ ha] at r
  exact (Prod.mk.inj (Option.some.inj r)).1.symm

theorem tag_nat (x : Word) : (tagOf x).toNat = (wordByte x 4).toNat := by
  rw [tagOf, BitVec.toNat_and, BitVec.toNat_ushiftRight, wordByte, UInt8.toNat_ofNat']
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

private theorem lowBytes (w : Word) (i : Nat) (hi : i < 2) :
    wordByte (w &&& 0xffff#64) i = wordByte w i :=
  wordByte_and _ _ _ (by rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl)

private theorem byte_shift (w : Word) (a i : Nat) :
    wordByte (w >>> (8 * a)) i = wordByte w (a + i) := by
  simp only [wordByte, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    Nat.mul_add, Nat.pow_add]

theorem Matches.code (h : Matches m base x y u v) (j : Nat) (hj : j < 2) :
    wordByte u (4+j) = wordByte x (4+j) := by
  rw [← byte_shift, ← byte_shift, ← lowBytes _ _ hj, ← lowBytes (x >>> (8*4)) _ hj, h.2.2.2.1]

theorem Matches.extra (h : Matches m base x y u v) (r : tagOf x = 128#64) (j : Nat) (hj : j < 2) :
    wordByte u (6+j) = wordByte x (6+j) ∧ wordByte v j = wordByte y j := by
  obtain ⟨s,t⟩ := h.2.2.2.2 r
  constructor
  · rw [show 6+j = 4+(2+j) by omega, ← byte_shift, ← byte_shift, ← byte_shift, ← byte_shift, s]
  · rw [← lowBytes _ _ hj, ← lowBytes y _ hj, t]

theorem op_length (op : SlabShiftOp) :
    op.bytes.length = if (op.bytes.getD 0 0).toNat = 128 then 6 else 2 := by
  cases op <;> rfl

theorem term_at {t : Nat × SlabShiftOp} (h : AtBytes m p (termBytes t))
    (fit : t.1 < 2^32) (small : p < 2^60) (read : Reads m (w64 p) x y) :
    (idxOf x).toNat = t.1 ∧ (wordByte x 4) = t.2.bytes.getD 0 0 ∧
    widthOf x = w64 (termBytes t).length := by
  obtain ⟨l,r⟩ := h.split
  have one : wordByte x 4 = t.2.bytes.getD 0 0 := by
    have e := r.byte (i := 0) (by rw [op_length]; split <;> decide)
    exact (read.byte small 0 4 (by decide) (by decide)).trans e
  refine ⟨id_of_bytes fit ?_, one, ?_⟩
  · intro i hi
    have a := read.byte small 0 i (by decide) (by omega)
    rw [Nat.mul_zero, Nat.zero_add] at a
    exact a.trans (l.byte hi)
  · rw [widthOf, termBytes, List.length_append, op_length, ← one, ← tag_nat]
    by_cases tag : tagOf x = 128#64
    · rw [tag]; rfl
    · have no : (tagOf x).toNat ≠ 128 := fun e => tag (BitVec.eq_of_toNat_eq e)
      rw [ite_eq_right tag, ite_eq_right no]; rfl

private theorem op_byte {t : Nat × SlabShiftOp} (h : AtBytes m p (termBytes t))
    (small : p < 2^60) (read : Reads m (w64 p) x y) {i : Nat} (hi : i < t.2.bytes.length) :
    t.2.bytes[i] = if i < 4 then wordByte x (4 + i) else wordByte y (i - 4) := by
  obtain ⟨_, r⟩ := h.split
  have e := r.byte hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at e
  rw [← e, show (u32Bytes t.1).length = 4 from rfl, Nat.add_assoc]
  split
  · simpa only [Nat.mul_zero, Nat.zero_add, ↓reduceIte] using (read.byte small 0 (4+i) (by decide) (by omega)).symm
  · have l := op_length t.2
    rw [show 4+i = 8*1+(i-4) by omega]
    exact (read.byte small 1 (i-4) (by decide) (by split at l <;> omega)).symm

theorem same_shift {t s : Nat × SlabShiftOp}
    (old : AtBytes m p (termBytes t)) (new : AtBytes m q (termBytes s))
    (ft : t.1 < 2^32) (fs : s.1 < 2^32)
    (bp : p < 2^60) (bq : q < 2^60)
    (r : Reads m (w64 p) x y) (r' : Reads m (w64 q) u v)
    (test : Matches m base x y u v) : s.2 = t.2 := by
  have a := (term_at old ft bp r).2.1
  have b := (term_at new fs bq r').2.1
  have first := b.symm.trans ((test.code 0 (by decide)).trans a)
  have e : s.2.bytes = t.2.bytes := by
    apply List.ext_getElem (by rw [op_length, op_length t.2, first])
    intro i h₁ h₂
    rw [op_byte new bq r' h₁, op_byte old bp r h₂]
    by_cases short : i < 2
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), test.code _ short]
    rw [op_length] at h₂
    split at h₂
    · next tag =>
      have ext : tagOf x = 128#64 := BitVec.eq_of_toNat_eq (by rw [tag_nat, a, tag]; rfl)
      by_cases low : i < 4
      · rw [ite_eq_left low, ite_eq_left low, show 4+i = 6+(i-2) by omega]
        exact (test.extra ext (i-2) (by omega)).1
      · rw [ite_eq_right low, ite_eq_right low]
        exact (test.extra ext (i-4) (by omega)).2
    · contradiction
  have h := SlabShiftOp.read?_bytes s.2 []
  rw [e, SlabShiftOp.read?_bytes] at h
  exact (Prod.mk.inj (Option.some.inj h)).1.symm

/-- Decode only the word-info portion of the actual tape. Indexing uses
the VM's word arithmetic, including its stride of four. -/
def readInfo (m : Heap) (base : Word) (i : Nat) : WordInfo :=
  ⟨decide (infoAt m base (w64 i) 0#64 = 1#64), (infoAt m base (w64 i) 1#64).toNat,
    (infoAt m base (w64 i) 2#64).toNat, (infoAt m base (w64 i) 3#64).toNat⟩

def readInfos (m : Heap) (base : Word) (n : Nat) := (List.range n).map (readInfo m base)

theorem info_read {t : Tables} {n i : Nat} (info : t.info = readInfos m base n) (bound : i < n) :
    t.word i = readInfo m base i := by
  simp [Tables.word, info, readInfos, List.getD_eq_getElem?_getD, bound]

abbrev TermsOf := List (Nat × SlabShiftOp)

private theorem id_tag (op : SlabShiftOp) :
    (op.bytes.getD 0 0).toNat = 0 ↔ op = .id := by
  cases op <;> simp [SlabShiftOp.bytes]

/-- Recover all old wire bounds, the end of the variable-width walk and
the exact contribution to SlabSupercompile.shifted. -/
theorem scan_bounds {ts : TermsOf} {s bound a b : Word}
    (fit : ∀ t ∈ ts, t.1 < 2^32)
    (old : AtBytes m p (ts.flatMap termBytes)) (small : p + (ts.flatMap termBytes).length < 2^60)
    (walk : Scanned m bound (w64 p) ts.length s a b) :
    (∀ t ∈ ts, t.1 < bound.toNat) ∧ a = w64 (p + (ts.flatMap termBytes).length) ∧
    b = s + w64 (ts.filter fun t => !decide (t.2 = .id)).length := by
  induction ts generalizing p s with
  | nil =>
    cases walk
    exact ⟨by simp, rfl, by simp [w64]⟩
  | cons t ts ih =>
    rw [List.flatMap_cons] at old small ⊢
    rw [List.length_append, ← Nat.add_assoc] at small ⊢
    cases walk with
    | @cons _ x y _ _ _ _ read check tail =>
      obtain ⟨head, rest⟩ := old.split
      obtain ⟨idx, tag, width⟩ := term_at head (fit _ List.mem_cons_self) (by omega) read
      rw [width, ← w64_add] at tail
      have h := ih (fun x hx => fit x (List.mem_cons_of_mem _ hx)) rest small tail
      refine ⟨List.forall_mem_cons.2 ⟨idx ▸ check.1, h.1⟩, h.2.1, ?_⟩
      have key := (tag_nat _).trans (congrArg UInt8.toNat tag)
      rw [h.2.2, List.filter_cons]
      by_cases id : t.2 = .id
      · have zero := BitVec.eq_of_toNat_eq (y := 0#64) (key.trans ((id_tag _).2 id))
        simp only [zero, ↓reduceIte, id, decide_true, Bool.not_true, Bool.false_eq_true, BitVec.add_zero]
      · have ne : tagOf x ≠ 0#64 := fun e => id ((id_tag t.2).1 (key.symm.trans (congrArg BitVec.toNat e)))
        simp only [ne, ↓reduceIte, decide_eq_false id, Bool.not_false, List.length_cons]
        rw [BitVec.add_assoc, Nat.add_comm _ 1, w64_add]
        rfl

/-- Equality of every shift (including all six RSM bytes), and the live,
non-private rename of each term in the form. Both returned addresses are exact. -/
theorem remap_terms {ts us : TermsOf} {t : Tables} {n : Nat} {a b : Word}
    (info : t.info = readInfos m base n) (bounded : ∀ x ∈ ts, x.1 < n)
    (ft : ∀ x ∈ ts, x.1 < 2^32) (fu : ∀ x ∈ us, x.1 < 2^32)
    (old : AtBytes m p (ts.flatMap termBytes)) (new : AtBytes m q (us.flatMap termBytes))
    (bp : p + (ts.flatMap termBytes).length < 2^60) (bq : q + (us.flatMap termBytes).length < 2^60)
    (len : us.length = ts.length) (walk : Remapped m base (w64 p) (w64 q) ts.length a b) :
    us = ts.map (fun x => (t.place x.1, x.2)) ∧ Plain t (ts.map Prod.fst) ∧
    a = w64 (p + (ts.flatMap termBytes).length) ∧ b = w64 (q + (us.flatMap termBytes).length) := by
  induction ts generalizing us p q with
  | nil =>
    obtain rfl : us = [] := List.eq_nil_of_length_eq_zero len
    cases walk
    exact ⟨rfl, by simp [Plain], rfl, rfl⟩
  | cons x xs ih =>
    cases us with
    | nil => cases len
    | cons u us =>
      rw [List.flatMap_cons] at old new bp bq
      rw [List.length_append, ← Nat.add_assoc] at bp bq
      obtain ⟨lo, ro⟩ := old.split
      obtain ⟨ln, rn⟩ := new.split
      cases walk with
      | cons read next test tail =>
        obtain ⟨xi, _, wx⟩ := term_at lo (ft _ List.mem_cons_self) (by omega) read
        obtain ⟨ui, _, wu⟩ := term_at ln (fu _ List.mem_cons_self) (by omega) next
        have op := same_shift lo ln (ft _ List.mem_cons_self) (fu _ List.mem_cons_self) (by omega) (by omega) read next test
        have size : (termBytes x).length = (termBytes u).length := by
          simp [termBytes, u32Bytes, op]
        rw [wx, ← w64_add, ← w64_add] at tail
        rw [show q + (termBytes x).length = q + (termBytes u).length by rw [size]] at tail
        have rest := ih (fun i hi => bounded i (List.mem_cons_of_mem _ hi))
          (fun i hi => ft i (List.mem_cons_of_mem _ hi)) (fun i hi => fu i (List.mem_cons_of_mem _ hi))
          ro rn bp bq (Nat.succ.inj len) tail
        have word := info_read info (bounded x List.mem_cons_self)
        obtain ⟨live, place, priv, _⟩ := test
        have e : u.1 = t.place x.1 := by
          rw [Tables.place, word, readInfo, ← xi, show ∀ z : Word, w64 z.toNat = z by simp [w64]]
          dsimp only
          rw [place, ui]
        have plain : (t.word x.1).live = true ∧ (t.word x.1).factor = 0 := by
          rw [word, readInfo, ← xi, show ∀ z : Word, w64 z.toNat = z by simp [w64]]
          exact ⟨decide_eq_true live, by dsimp only; rw [priv]; rfl⟩
        refine ⟨List.cons.injEq _ _ _ _ |>.mpr ⟨Prod.ext e op, rest.1⟩,
          List.forall_mem_cons.2 ⟨plain, rest.2.1⟩, ?_⟩
        simpa only [List.flatMap_cons, List.length_append, ← Nat.add_assoc] using rest.2.2

private theorem word_bytes (x : Word) : (List.range 8).map (wordByte x) = u64Bytes x := by
  apply List.ext_getElem (by simp [u64Bytes_length])
  intro i h _
  rw [List.getElem_map, List.getElem_range]
  have b : i < 8 := by simpa using h
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply UInt8.toNat_inj.mp <;>
    simp only [u64Bytes, u32Bytes, List.cons_append, List.nil_append, List.getElem_cons_zero,
      List.getElem_cons_succ, wordByte, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat'] <;> omega

theorem form_header {l : SlabLin} (bytes : AtBytes m p (linBytes l))
    (fit : l.FitsU32) (small : p + (linBytes l).length < 2^60)
    (read : Reads m (w64 p) x y) :
    x = l.constWord ∧ (idxOf y).toNat = l.terms.length ∧
    AtBytes m (p + 12) (l.terms.flatMap termBytes) ∧
    p + 12 + (l.terms.flatMap termBytes).length = p + (linBytes l).length := by
  have size : p + 12 + (l.terms.flatMap termBytes).length = p + (linBytes l).length := by
    simp only [linBytes, List.length_append, u64Bytes_length, show (u32Bytes l.terms.length).length = 4 from rfl]
    omega
  obtain ⟨hdr, rest⟩ := bytes.split
  obtain ⟨k, count⟩ := hdr.split
  rw [List.length_append, u64Bytes_length, show (u32Bytes l.terms.length).length = 4 from rfl] at rest
  rw [u64Bytes_length] at count
  have bp : p < 2^60 := by omega
  refine ⟨?_, id_of_bytes fit.1 ?_, rest, size⟩
  · have hx : seg m 0 p 8 = (List.range 8).map (wordByte x) := seg_word fun i hi => by
      simpa only [Nat.mul_zero, Nat.zero_add, ↓reduceIte] using read.byte bp 0 i (by decide) hi
    unfold AtBytes at k
    rw [u64Bytes_length, hx, word_bytes] at k
    have h := rdU64_enc x []
    rw [k, rdU64_enc] at h
    exact (Prod.mk.inj (Option.some.inj h)).1.symm
  · intro i hi
    have a := read.byte bp 1 i (by decide) (by omega)
    have c := count.byte (i := i) hi
    rw [Nat.add_assoc] at c
    exact a.trans c

theorem form_rename {l r : SlabLin} {t : Tables} {n : Nat} {a b : Word}
    (info : t.info = readInfos m base n) (bounded : ∀ i ∈ linWords l, i < n)
    (fl : l.FitsU32) (fr : r.FitsU32)
    (old : AtBytes m p (linBytes l)) (new : AtBytes m q (linBytes r))
    (bp : p + (linBytes l).length < 2^60) (bq : q + (linBytes r).length < 2^60)
    (check : FormRemap m (w64 p) (w64 q) base a b) :
    r = renLin t.place l ∧ Plain t (linWords l) ∧
    a = w64 (p + (linBytes l).length) ∧ b = w64 (q + (linBytes r).length) := by
  obtain ⟨k, x, y, ho, hn, count, walk⟩ := check
  obtain ⟨ko, co, so, bo⟩ := form_header old fl bp ho
  obtain ⟨kn, cn, sn, bn⟩ := form_header new fr bq hn
  rw [count, co] at cn
  rw [co, show 12#64 = w64 12 from rfl, ← w64_add, ← w64_add] at walk
  obtain ⟨terms, plain, ea, eb⟩ := remap_terms info
    (fun x hx => bounded x.1 (List.mem_map_of_mem hx)) fl.2 fr.2 so sn (bo ▸ bp) (bn ▸ bq) cn.symm walk
  rw [bo] at ea
  rw [bn] at eb
  refine ⟨?_, plain, ea, eb⟩
  have eq := kn.symm.trans ko
  cases r
  cases l
  dsimp only at eq terms
  unfold renLin
  rw [eq, terms]

end PanZk.Zkvm.KernelBountyLeg
