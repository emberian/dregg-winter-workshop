import PanZk.Solana.Blake3

/-!
# BLAKE3 tree openings

BLAKE3 hashes an image as a binary tree over its 1 KiB chunks (`Blake3.node`). A `Tree` gives
that tree in part: some chunks by their bytes, some subtrees only by their chaining value
(`Tree.closed`). Its chaining value and output (`Tree.chain`, `Tree.out`) are computed from the
given parts alone, so a proof that hashes a tree compresses only the open chunks and the parents
above them.

* `Tree.Opens.node`, `Tree.opensImage_out`: an opening of an actual chunk list computes its
  `node` output, so an opening of an image computes `rootOutput` of it and its lattice hash is
  `lattice img` (`lattice_eq`).
* `Tree.Pair`, `Tree.pair_opens`, `Tree.pair_image`: two openings of one shape that share the
  chaining value of every closed subtree. When the first opens an image, the second opens the
  image of the same length with its own chunks put in (`Tree.patch`), so a bank step that hashes
  such a pair hashes only the changed chunks, the parents above them and the root on each side,
  and the new image is the old one with the changed chunks replaced.
* What binds, each up to an explicit `Collision` (two distinct compression inputs, the counter
  taken modulo `2^64` as `compress` reads it, with equal chaining outputs; no property of the
  compression function is assumed):
  - `chunkOutput_binds`: two chunks with equal outputs at one counter are equal;
  - `part_binds`: a chunk given from its block `k` by a claimed chaining value and its remaining
    bytes, whose output is a chunk's, holds that chunk's bytes from block `k` and its chaining
    value after `k` blocks (the binding a suffix opening, hashing a changed chunk only from its
    first changed block, rests on);
  - `Tree.binds`, `Tree.root_binds`: an opening whose chaining value or output is that of a chunk
    list (an image) opens it: its closed values are the chunk list's subtree chaining values and
    its chunks are the chunks there;
  - `Tree.same_binds`: two openings of one shape with one chaining value agree on every chunk
    open in both;
  - `Tree.spine_binds`: two openings of any shapes whose rightmost chunks are open and whose
    chaining values are equal end at the same chunk with the same last chunk, so (with
    `chunks_last`) they are openings of images of one length;
  - `rootOutput_binds`: two images (shorter than `2^64` bytes) with one root output are equal.
-/

namespace PanZk.Solana.Blake3

set_option autoImplicit false

/-! ## Outputs, lattice coordinates and collisions -/

deriving instance DecidableEq for Output

/-- Coordinate `i` of the lattice hash of the input whose root output is `o`. -/
def Output.lat (o : Output) (i : Fin 1024) : Fin 65536 :=
  let x := (o.root (i.val / 32))[(i.val % 32) / 2]
  ⟨(x.toNat >>> (16 * (i.val % 2))) % 65536, Nat.mod_lt _ (by decide)⟩

theorem lattice_eq (img : List UInt8) (i : Fin 1024) : lattice img i = (rootOutput img).lat i := rfl

/-- The compression input of an output, as `compress` reads it: chaining value, message block,
counter modulo `2^64` (its two 32-bit words), block length and flags. -/
def Output.input (o : Output) : W8 × W16 × Nat × UInt32 × UInt32 :=
  (o.cv, o.block, o.counter % 2 ^ 64, o.len, o.flags)

/-- A BLAKE3 compression collision: two distinct compression inputs whose chaining outputs are
equal. -/
def Collision : Prop := ∃ o o' : Output, o.input ≠ o'.input ∧ o.chain = o'.chain

theorem Output.ext' {o o' : Output} (cv : o.cv = o'.cv) (block : o.block = o'.block)
    (ctr : o.counter = o'.counter) (len : o.len = o'.len) (flags : o.flags = o'.flags) : o = o' := by
  cases o; cases o'; simp_all

/-- Equal chaining outputs: the same compression input, or a collision. -/
theorem chain_eq {o o' : Output} (h : o.chain = o'.chain) : o.input = o'.input ∨ Collision := by
  by_cases e : o.input = o'.input
  · exact .inl e
  · exact .inr ⟨o, o', e, h⟩

/-- Equal chaining outputs at one counter: the same output, or a collision. -/
theorem chain_binds {o o' : Output} (ctr : o.counter = o'.counter) (h : o.chain = o'.chain) :
    o = o' ∨ Collision := by
  rcases chain_eq h with e | c
  · simp only [Output.input, Prod.mk.injEq] at e
    exact .inl (Output.ext' e.1 e.2.1 ctr e.2.2.2.1 e.2.2.2.2)
  · exact .inr c

theorem append8_inj {l r l' r' : W8} (h : l ++ r = l' ++ r') : l = l' ∧ r = r' := by
  constructor
  · apply Vector.ext; intro i hi
    have := congrArg (fun v : W16 => v[i]) h
    rwa [Vector.getElem_append_left hi, Vector.getElem_append_left hi] at this
  · apply Vector.ext; intro i hi
    rw [Vector.getElem_append_right' l hi, Vector.getElem_append_right' l' hi]
    exact congrArg (fun v : W16 => v[i + 8]'(by omega)) h

/-! ## Bytes of a block -/

/-- The little-endian value of a byte string (`le32` is its low 32 bits). -/
def leVal (xs : List UInt8) : Nat := xs.foldr (fun b acc => b.toNat + 256 * acc) 0

theorem leVal_lt (xs : List UInt8) : leVal xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [leVal]
  | cons x xs ih =>
    simp only [leVal, List.foldr_cons, List.length_cons, Nat.pow_succ] at ih ⊢
    have := x.toNat_lt
    have : 256 * (xs.foldr (fun b acc => b.toNat + 256 * acc) 0 + 1) ≤ 256 * 256 ^ xs.length :=
      Nat.mul_le_mul_left _ ih
    rw [Nat.mul_comm (256 ^ xs.length)]
    omega

theorem leVal_inj : ∀ (xs ys : List UInt8), xs.length = ys.length → leVal xs = leVal ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [leVal, List.foldr_cons] at h
    have hx := x.toNat_lt
    have hy := y.toNat_lt
    have e1 : x.toNat = y.toNat := by omega
    have e2 : leVal xs = leVal ys := by unfold leVal; omega
    rw [UInt8.toNat_inj.1 e1, leVal_inj xs ys (by simpa using hl) e2]

theorem le32_inj {xs ys : List UInt8} (hl : xs.length = ys.length) (h4 : xs.length ≤ 4)
    (h : le32 xs = le32 ys) : xs = ys := by
  apply leVal_inj xs ys hl
  have a := leVal_lt xs
  have b := leVal_lt ys
  have p : 256 ^ xs.length ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 256 > 0) h4) (by decide)
  rw [← hl] at b
  have := congrArg UInt32.toNat h
  simp only [le32, UInt32.toNat_ofNat'] at this
  change leVal xs % 2 ^ 32 = leVal ys % 2 ^ 32 at this
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- A block of at most 64 bytes is its message words and its length. -/
theorem blockWords_inj {b b' : List UInt8} (hl : b.length = b'.length) (h64 : b.length ≤ 64)
    (h : blockWords b = blockWords b') : b = b' := by
  apply List.ext_getElem hl
  intro p hp hp'
  have hi : p / 4 < 16 := by omega
  have w := congrArg (fun v : W16 => v[p / 4]) h
  simp only [blockWords, Vector.getElem_ofFn] at w
  have g := le32_inj (by simp [hl]) (by simp only [List.length_take]; omega) w
  have := congrArg (fun l : List UInt8 => l[p % 4]?) g
  simp only [List.getElem?_take, List.getElem?_drop, show p % 4 < 4 by omega, ↓reduceIte,
    show 4 * (p / 4) + p % 4 = p by omega, List.getElem?_eq_getElem hp,
    List.getElem?_eq_getElem hp'] at this
  exact Option.some.inj this

/-! ## Pieces -/

theorem pieces_flatten (k : Nat) (l : List UInt8) : (pieces k l).flatten = l := by
  induction l using pieces.induct k with
  | case1 l short => rw [pieces]; simp [short]
  | case2 l long ih => rw [pieces]; simp [long, ih]

/-! ## One chunk -/

theorem chunkOut_counter (first : Bool) (ctr : Nat) :
    ∀ (bs : List (List UInt8)) (cv : W8), (chunkOut cv first ctr bs).counter = ctr
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b' :: bs, cv => by rw [chunkOut]; exact chunkOut_counter false ctr (b' :: bs) _

/-- The chaining value after the blocks `bs` of a chunk, from `cv`. -/
def chunkCv (ctr : Nat) : W8 → Bool → List (List UInt8) → W8
  | cv, _, [] => cv
  | cv, first, b :: bs =>
    chunkCv ctr (first8 (compress cv (blockWords b) ctr 64 (if first then chunkStart else 0))) false bs

theorem chunkCv_snoc (ctr : Nat) (x : List UInt8) : ∀ (bs : List (List UInt8)) (cv : W8) (first : Bool),
    chunkCv ctr cv first (bs ++ [x]) =
      (Output.mk (chunkCv ctr cv first bs) (blockWords x) ctr 64
        (if first && bs.isEmpty then chunkStart else 0)).chain
  | [], cv, first => by simp [chunkCv, Output.chain]
  | b :: bs, cv, first => by
    simp only [List.cons_append, chunkCv]
    rw [chunkCv_snoc ctr x bs]
    simp

theorem chunkOut_snoc (ctr : Nat) (x : List UInt8) : ∀ (bs : List (List UInt8)) (cv : W8) (first : Bool),
    chunkOut cv first ctr (bs ++ [x]) =
      ⟨chunkCv ctr cv first bs, blockWords x, ctr, UInt32.ofNat x.length,
        (if first && bs.isEmpty then chunkStart else 0) ||| chunkEnd⟩
  | [], cv, first => by simp [chunkOut, chunkCv]
  | [b], cv, first => by simp [chunkOut, chunkCv]
  | b :: c :: bs, cv, first => by
    rw [List.cons_append, List.cons_append, chunkOut, ← List.cons_append, chunkOut_snoc ctr x (c :: bs)]
    simp [chunkCv]

theorem start_inj {b b' : Bool} (h : (if b then chunkStart else 0) = (if b' then chunkStart else 0)) :
    b = b' := by
  cases b <;> cases b' <;> revert h <;> decide

theorem startEnd_inj {b b' : Bool}
    (h : (if b then chunkStart else 0) ||| chunkEnd = (if b' then chunkStart else 0) ||| chunkEnd) :
    b = b' := by
  cases b <;> cases b' <;> revert h <;> decide

/-- The full blocks of a chunk before its last: equal chaining values from the chunk start, the
two lists empty together, mean equal blocks, or a collision. -/
theorem chunkCv_binds (ctr : Nat) : ∀ (n : Nat) (P P' : List (List UInt8)), P.length = n →
    (∀ x ∈ P, x.length = 64) → (∀ x ∈ P', x.length = 64) → P.isEmpty = P'.isEmpty →
    chunkCv ctr iv true P = chunkCv ctr iv true P' → P = P' ∨ Collision := by
  intro n
  induction n with
  | zero =>
    intro P P' hn _ _ e _
    have : P = [] := List.eq_nil_of_length_eq_zero hn
    subst this
    cases P' with
    | nil => exact .inl rfl
    | cons _ _ => simp at e
  | succ n ih =>
    intro P P' hn hP hP' e h
    rcases List.eq_nil_or_concat P with rfl | ⟨Q, x, rfl⟩
    · simp at hn
    rcases List.eq_nil_or_concat P' with rfl | ⟨Q', x', rfl⟩
    · simp at e
    simp only [List.concat_eq_append] at *
    rw [chunkCv_snoc, chunkCv_snoc] at h
    rcases chain_eq h with i | c
    · simp only [Output.input, Prod.mk.injEq] at i
      obtain ⟨cv, blk, _, _, fl⟩ := i
      have q : Q.isEmpty = Q'.isEmpty := by simpa using start_inj fl
      have xx : x = x' := blockWords_inj (by rw [hP x (by simp), hP' x' (by simp)])
        (by rw [hP x (by simp)]; exact Nat.le_refl _) blk
      rcases ih Q Q' (by simp at hn; omega) (fun y hy => hP y (by simp [hy]))
        (fun y hy => hP' y (by simp [hy])) q cv with qq | c
      · exact .inl (by rw [qq, xx])
      · exact .inr c
    · exact .inr c

/-- A chunk's blocks: full blocks, then a last block of at most 64 bytes. -/
theorem pieces_snoc (k : Nat) (l : List UInt8) :
    ∃ P b, pieces k l = P ++ [b] ∧ (∀ x ∈ P, x.length = k + 1) ∧ b.length ≤ k + 1 := by
  induction l using pieces.induct k with
  | case1 l short => exact ⟨[], l, by rw [pieces.eq_1]; simp [short], by simp, short⟩
  | case2 l long ih =>
    obtain ⟨P, b, e, hP, hb⟩ := ih
    refine ⟨l.take (k + 1) :: P, b, ?_, ?_, hb⟩
    · rw [pieces.eq_1]; simp [long, e]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp; omega
      · exact hP x hx

/-- Two chunks with equal outputs at one counter are equal, or a collision is exhibited. -/
theorem chunkOutput_binds {c c' : List UInt8} {a : Nat} (h : chunkOutput c a = chunkOutput c' a) :
    c = c' ∨ Collision := by
  obtain ⟨P, b, e, hP, hb⟩ := pieces_snoc 63 c
  obtain ⟨P', b', e', hP', hb'⟩ := pieces_snoc 63 c'
  simp only [chunkOutput, e, e', chunkOut_snoc] at h
  obtain ⟨cv, blk, _, len, fl⟩ := Output.mk.inj h
  have hl : b.length = b'.length := by
    have := congrArg UInt32.toNat len
    simp only [UInt32.toNat_ofNat'] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have bb := blockWords_inj hl (by omega) blk
  have q : P.isEmpty = P'.isEmpty := by simpa using startEnd_inj fl
  rcases chunkCv_binds a _ P P' rfl hP hP' q cv with pp | col
  · exact .inl (by rw [← pieces_flatten 63 c, e, pp, bb, ← e', pieces_flatten])
  · exact .inr col

/-- **A chunk's suffix from a chaining value binds the chunk's prefix.** Full blocks `P1 ++ R`
from the chunk start and full blocks `Q` from a given chaining value `cv` (not the chunk start)
with one chaining value after them: `R` and `Q` are equal and `cv` is the chaining value after
`P1`, or a collision is exhibited. -/
theorem chunkCv_part_binds (ctr : Nat) (P1 : List (List UInt8)) (hP1 : P1 ≠ []) (cv : W8) :
    ∀ (n : Nat) (R Q : List (List UInt8)), R.length = n → Q.length = n →
    (∀ x ∈ R, x.length = 64) → (∀ x ∈ Q, x.length = 64) →
    chunkCv ctr iv true (P1 ++ R) = chunkCv ctr cv false Q →
    (R = Q ∧ cv = chunkCv ctr iv true P1) ∨ Collision := by
  intro n
  induction n with
  | zero =>
    intro R Q hR hQ _ _ h
    obtain rfl := List.eq_nil_of_length_eq_zero hR
    obtain rfl := List.eq_nil_of_length_eq_zero hQ
    simp only [List.append_nil, chunkCv] at h
    exact .inl ⟨rfl, h.symm⟩
  | succ n ih =>
    intro R Q hR hQ hRl hQl h
    rcases List.eq_nil_or_concat R with rfl | ⟨R', x, rfl⟩
    · simp at hR
    rcases List.eq_nil_or_concat Q with rfl | ⟨Q', y, rfl⟩
    · simp at hQ
    simp only [List.concat_eq_append] at *
    rw [← List.append_assoc, chunkCv_snoc, chunkCv_snoc] at h
    rcases chain_eq h with i | c
    · simp only [Output.input, Prod.mk.injEq] at i
      obtain ⟨cvs, blk, _, _, _⟩ := i
      have xy : x = y := blockWords_inj (by rw [hRl x (by simp), hQl y (by simp)])
        (by rw [hRl x (by simp)]; exact Nat.le_refl _) blk
      rcases ih R' Q' (by simp at hR; omega) (by simp at hQ; omega)
        (fun z hz => hRl z (by simp [hz])) (fun z hz => hQl z (by simp [hz])) cvs with ⟨e, ecv⟩ | c
      · exact .inl ⟨by rw [e, xy], ecv⟩
      · exact .inr c
    · exact .inr c

/-- The first `k` blocks of a byte string of more than `64 k` bytes, and its pieces after them. -/
theorem pieces_split : ∀ (k : Nat) (l : List UInt8), 64 * k < l.length →
    pieces 63 l = (List.range k).map (fun i => (l.drop (64 * i)).take 64) ++ pieces 63 (l.drop (64 * k))
  | 0, l, _ => by simp
  | k + 1, l, h => by
    rw [pieces.eq_1, if_neg (by omega), pieces_split k (l.drop 64) (by simp; omega),
      List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.cons_append, List.drop_drop, Nat.mul_zero,
      List.drop_zero, List.cons.injEq, true_and]
    congr 1
    · apply List.map_congr_left; intro i _; simp only [Function.comp_apply]; congr 2; omega
    · congr 2; omega

theorem flatten_len64 (P : List (List UInt8)) (h : ∀ x ∈ P, x.length = 64) :
    P.flatten.length = 64 * P.length := by
  rw [List.length_flatten, List.map_congr_left (g := fun _ => 64) h, List.map_const',
    List.sum_replicate_nat, Nat.mul_comm]

/-- **A chunk given from block `k` by the chaining value before it binds the chunk.** If the
chunk's output from `cv` and the blocks of `bytes` (not the chunk start) is the output of the
chunk `c` of as many bytes from block `k` on, then `bytes` are `c`'s bytes from block `k` and `cv`
is `c`'s chaining value after its first `k` blocks, or a collision is exhibited. -/
theorem part_binds {c bytes : List UInt8} {cv : W8} {k a : Nat} (hk : 1 ≤ k) (hc : 64 * k < c.length)
    (hl : bytes.length = c.length - 64 * k) (h : chunkOut cv false a (pieces 63 bytes) = chunkOutput c a) :
    (c.drop (64 * k) = bytes ∧ cv = chunkCv a iv true ((List.range k).map fun i => (c.drop (64 * i)).take 64)) ∨
      Collision := by
  let P1 := (List.range k).map fun i => (c.drop (64 * i)).take 64
  have hP1 : P1 ≠ [] := by simp [P1]; omega
  have hP1l : ∀ x ∈ P1, x.length = 64 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hi
    simp only [List.length_take, List.length_drop]; omega
  obtain ⟨Q, y, e, hQ, hy⟩ := pieces_snoc 63 (c.drop (64 * k))
  obtain ⟨Q', y', e', hQ', hy'⟩ := pieces_snoc 63 bytes
  have split := pieces_split k c hc
  simp only [chunkOutput, split, e, ← List.append_assoc, chunkOut_snoc] at h
  rw [e', chunkOut_snoc] at h
  obtain ⟨cvs, blk, _, len, _⟩ := Output.mk.inj h
  have hyl : y'.length = y.length := by
    have := congrArg UInt32.toNat len
    simp only [UInt32.toNat_ofNat'] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have yy : y' = y := blockWords_inj hyl (by omega) blk
  have fB := congrArg List.length (pieces_flatten 63 (c.drop (64 * k)))
  have fb := congrArg List.length (pieces_flatten 63 bytes)
  rw [e] at fB
  rw [e'] at fb
  simp only [List.flatten_append, List.length_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.length_drop] at fB fb
  rw [flatten_len64 Q hQ] at fB
  rw [flatten_len64 Q' hQ'] at fb
  have ql : Q'.length = Q.length := by omega
  rcases chunkCv_part_binds a P1 hP1 cv Q.length Q Q' rfl ql hQ hQ' cvs.symm with ⟨qq, ecv⟩ | col
  · refine .inl ⟨?_, ecv⟩
    rw [← pieces_flatten 63 (c.drop (64 * k)), e, ← pieces_flatten 63 bytes, e', qq, yy]
  · exact .inr col

/-! ## Subtrees -/

theorem node_counter (cs : List (List UInt8)) (a : Nat) :
    (node cs a).counter = if cs.length ≤ 1 then a else 0 := by
  rw [node]
  split
  · simp only [chunkOutput, chunkOut_counter]
  · simp only [parentOutput]

theorem take_lt {α : Type} (l : List α) {k : Nat} (h : k < l.length) : (l.take k).length = k := by
  simp; omega

/-! ## Openings -/

/-- A BLAKE3 subtree given in part: a chunk by its bytes, a parent by its two subtrees, or a
subtree closed to its chaining value. -/
inductive Tree where
  | chunk (bytes : List UInt8)
  | join (l r : Tree)
  | closed (cv : W8)
  deriving Repr

namespace Tree

/-- The chaining value of an opening of `n` chunks whose first chunk has counter `a`, computed
from its parts: a closed subtree's given value, a chunk's chained blocks, or the parent over the
left `splitAt n` chunks and the rest. -/
def chain : Tree → Nat → Nat → W8
  | closed cv, _, _ => cv
  | chunk c, _, a => (chunkOutput c a).chain
  | join l r, n, a => (parentOutput (l.chain (splitAt n) a) (r.chain (n - splitAt n) (a + splitAt n))).chain

/-- The output of an open node, as `node` hands it to its parent or to the root. -/
def out : Tree → Nat → Nat → Option Output
  | closed _, _, _ => none
  | chunk c, _, a => some (chunkOutput c a)
  | join l r, n, a => some (parentOutput (l.chain (splitAt n) a) (r.chain (n - splitAt n) (a + splitAt n)))

theorem chain_of_out {t : Tree} {n a : Nat} {o : Output} (h : t.out n a = some o) :
    t.chain n a = o.chain := by
  cases t <;> simp only [out, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- `t` is an opening of the chunks `cs` (the first with counter `a`): every closed subtree's
value is the chaining value of the chunks it stands for, every chunk is the chunk there. -/
def Opens : Tree → List (List UInt8) → Nat → Prop
  | closed cv, cs, a => cs ≠ [] ∧ cv = (node cs a).chain
  | chunk c, cs, _ => cs = [c]
  | join l r, cs, a => 2 ≤ cs.length ∧ l.Opens (cs.take (splitAt cs.length)) a ∧
      r.Opens (cs.drop (splitAt cs.length)) (a + splitAt cs.length)

/-- An opening of an actual chunk list computes its chaining value and its output. -/
theorem Opens.node : ∀ {t : Tree} {cs : List (List UInt8)} {a : Nat}, t.Opens cs a →
    t.chain cs.length a = (Blake3.node cs a).chain ∧
      ∀ o, t.out cs.length a = some o → o = Blake3.node cs a
  | closed cv, cs, a, h => ⟨h.2, fun o e => by simp [out] at e⟩
  | chunk c, cs, a, h => by
    subst h
    have e : Blake3.node [c] a = chunkOutput c a := by rw [Blake3.node]; simp
    refine ⟨by rw [e]; rfl, fun o ho => ?_⟩
    simp only [out, Option.some.injEq] at ho
    rw [e, ← ho]
  | join l r, cs, a, h => by
    obtain ⟨two, hl, hr⟩ := h
    have klt := splitAt_lt two
    have il := Opens.node hl
    have ir := Opens.node hr
    rw [take_lt cs klt] at il
    rw [List.length_drop] at ir
    have e : Blake3.node cs a = parentOutput (Blake3.node (cs.take (splitAt cs.length)) a).chain
        (Blake3.node (cs.drop (splitAt cs.length)) (a + splitAt cs.length)).chain := by
      rw [Blake3.node]; simp only [show ¬ cs.length ≤ 1 by omega, ↓reduceDIte]
    refine ⟨by rw [chain, il.1, ir.1, e], fun o ho => ?_⟩
    simp only [out, Option.some.injEq] at ho
    rw [← ho, il.1, ir.1, e]

/-- An opening of an image: of the chunks `rootOutput` hashes. -/
def OpensImage (t : Tree) (img : List UInt8) : Prop := t.Opens (pieces 1023 img) 0

/-- **An opening of an image computes its root output**, so the lattice hash computed from the
opening is the image's (`lattice_eq`). -/
theorem opensImage_out {t : Tree} {img : List UInt8} (h : t.OpensImage img) {o : Output}
    (ho : t.out (pieces 1023 img).length 0 = some o) : o = rootOutput img :=
  (Opens.node h).2 o ho

/-! ## The shape of an opening -/

/-- Bytes in chunk `a` of an image of `len` bytes. -/
def _root_.PanZk.Solana.Blake3.chunkSize (len a : Nat) : Nat := min 1024 (len - 1024 * a)

/-- `t` has the shape of `n` chunks from chunk `a` of an image of `len` bytes: a chunk stands
for one chunk and has its length, a parent splits as `node` does, a closed subtree stands for at
least one chunk. -/
def Fits (len : Nat) : Tree → Nat → Nat → Prop
  | closed _, n, _ => 1 ≤ n
  | chunk c, n, a => n = 1 ∧ c.length = chunkSize len a
  | join l r, n, a => 2 ≤ n ∧ l.Fits len (splitAt n) a ∧ r.Fits len (n - splitAt n) (a + splitAt n)

/-- Chunk `j` of `cs` is chunk `a + j` of an image of `len` bytes. -/
def _root_.PanZk.Solana.Blake3.Shaped (len : Nat) (cs : List (List UInt8)) (a : Nat) : Prop :=
  ∀ j c, cs[j]? = some c → c.length = chunkSize len (a + j)

theorem _root_.PanZk.Solana.Blake3.Shaped.take {len a : Nat} {cs : List (List UInt8)}
    (h : Shaped len cs a) (k : Nat) : Shaped len (cs.take k) a := by
  intro j c hc
  rw [List.getElem?_take] at hc
  split at hc
  · exact h j c hc
  · simp at hc

theorem _root_.PanZk.Solana.Blake3.Shaped.drop {len a : Nat} {cs : List (List UInt8)}
    (h : Shaped len cs a) (k : Nat) : Shaped len (cs.drop k) (a + k) := by
  intro j c hc
  rw [List.getElem?_drop] at hc
  rw [h (k + j) c hc, Nat.add_assoc]

theorem pieces_shaped : ∀ (l : List UInt8) (a : Nat),
    Shaped (1024 * a + l.length) (pieces 1023 l) a := by
  intro l
  induction l using pieces.induct 1023 with
  | case1 l short =>
    intro a j c hc
    rw [pieces.eq_1 1023 l] at hc
    simp only [short, ↓reduceIte] at hc
    cases j with
    | zero => simp at hc; subst hc; simp [chunkSize]; omega
    | succ j => simp at hc
  | case2 l long ih =>
    intro a j c hc
    rw [pieces.eq_1 1023 l] at hc
    simp only [long, ↓reduceIte] at hc
    cases j with
    | zero => simp at hc; subst hc; simp [chunkSize]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hc
      have := ih (a + 1) j c hc
      simp only [List.length_drop] at this
      rw [this]
      unfold chunkSize
      exact congrArg (min 1024) (by omega)

/-- **What binds an opening.** An opening of the shape of `cs` whose chaining value (or output)
is that of the chunks `cs` opens `cs`: its closed values are the chaining values of the chunks
they stand for and its chunks are the chunks there, or a collision is exhibited. -/
theorem binds (len : Nat) : ∀ (t : Tree) (n a : Nat) (cs : List (List UInt8)), t.Fits len n a →
    cs.length = n →
    (t.chain n a = (Blake3.node cs a).chain → t.Opens cs a ∨ Collision) ∧
    (∀ o, t.out n a = some o → o = Blake3.node cs a → t.Opens cs a ∨ Collision)
  | closed cv, n, a, cs, f, hn => by
    refine ⟨fun h => .inl ⟨fun e => ?_, h⟩, fun o ho => by simp [out] at ho⟩
    subst e; simp only [Fits] at f; simp at hn; omega
  | chunk c, n, a, cs, f, hn => by
    obtain ⟨n1, _⟩ := f
    subst n1
    match cs, hn with
    | [c'], _ =>
      have e : Blake3.node [c'] a = chunkOutput c' a := by rw [Blake3.node]; simp
      have res : chunkOutput c a = chunkOutput c' a → Opens (chunk c) [c'] a ∨ Collision := by
        intro h
        rcases chunkOutput_binds h with e' | col
        · exact .inl (by rw [e']; rfl)
        · exact .inr col
      refine ⟨fun h => ?_, fun o ho ho' => ?_⟩
      · rw [e] at h
        rcases chain_binds (by simp [chunkOutput, chunkOut_counter]) h with o | col
        · exact res o
        · exact .inr col
      · simp only [out, Option.some.injEq] at ho
        exact res (by rw [ho, ho', e])
  | join l r, n, a, cs, f, hn => by
    obtain ⟨two, fl, fr⟩ := f
    have klt := splitAt_lt two
    have kpos := splitAt_pos n
    have il := binds len l (splitAt n) a (cs.take (splitAt n)) fl (take_lt cs (by omega))
    have ir := binds len r (n - splitAt n) (a + splitAt n) (cs.drop (splitAt n)) fr (by simp; omega)
    have e : Blake3.node cs a = parentOutput (Blake3.node (cs.take (splitAt n)) a).chain
        (Blake3.node (cs.drop (splitAt n)) (a + splitAt n)).chain := by
      rw [Blake3.node]; simp only [hn, show ¬ n ≤ 1 by omega, ↓reduceDIte]
    have res : parentOutput (l.chain (splitAt n) a) (r.chain (n - splitAt n) (a + splitAt n)) =
        Blake3.node cs a → Opens (join l r) cs a ∨ Collision := by
      intro h
      rw [e] at h
      obtain ⟨hl, hr⟩ := append8_inj (congrArg Output.block h)
      rcases il.1 hl with ol | col
      · rcases ir.1 hr with or | col
        · exact .inl ⟨by omega, by rw [hn]; exact ol, by rw [hn]; exact or⟩
        · exact .inr col
      · exact .inr col
    refine ⟨fun h => ?_, fun o ho ho' => ?_⟩
    · rcases chain_binds (by rw [node_counter, hn]; simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]; rfl)
        h with o | col
      · exact res o
      · exact .inr col
    · simp only [out, Option.some.injEq] at ho
      exact res (by rw [ho, ho'])

/-- **An opening whose root output is an image's opens that image**, or a collision is
exhibited. -/
theorem root_binds {t : Tree} {img : List UInt8} (f : t.Fits img.length (pieces 1023 img).length 0)
    (h : t.out (pieces 1023 img).length 0 = some (rootOutput img)) : t.OpensImage img ∨ Collision :=
  (binds img.length t _ 0 (pieces 1023 img) f rfl).2 _ h rfl

/-! ## Pair openings -/

/-- Two openings of one shape sharing the chaining value of every closed subtree; their chunks
may differ. -/
def Pair : Tree → Tree → Prop
  | closed c, closed c' => c = c'
  | chunk _, chunk _ => True
  | join l r, join l' r' => Pair l l' ∧ Pair r r'
  | _, _ => False

/-- The chunks `cs` with the chunks of `t` put in where `t` has them. -/
def patch : Tree → List (List UInt8) → List (List UInt8)
  | closed _, cs => cs
  | chunk c, _ => [c]
  | join l r, cs => l.patch (cs.take (splitAt cs.length)) ++ r.patch (cs.drop (splitAt cs.length))

/-- **The second of a pair opens the first's chunks with its own chunks put in.** -/
theorem pair_opens : ∀ (t t' : Tree) (cs : List (List UInt8)) (a : Nat), t.Opens cs a → Pair t t' →
    t'.Opens (t'.patch cs) a ∧ (t'.patch cs).length = cs.length
  | closed _, closed _, cs, a, h, p => by
    simp only [Pair] at p; subst p; exact ⟨h, rfl⟩
  | chunk _, chunk c', cs, a, h, _ => by
    simp only [Opens] at h; subst h; exact ⟨rfl, rfl⟩
  | join l r, join l' r', cs, a, h, p => by
    obtain ⟨two, hl, hr⟩ := h
    have klt := splitAt_lt two
    obtain ⟨ol, ll⟩ := pair_opens l l' _ a hl p.1
    obtain ⟨or, lr⟩ := pair_opens r r' _ _ hr p.2
    rw [take_lt cs klt] at ll
    have len : (patch (join l' r') cs).length = cs.length := by
      simp only [patch, List.length_append, ll, lr, List.length_drop]; omega
    refine ⟨⟨by rw [len]; exact two, ?_, ?_⟩, len⟩
    · rw [len]; simp only [patch]; rw [List.take_left' ll]; exact ol
    · rw [len]; simp only [patch]; rw [List.drop_left' ll]; exact or
  | closed _, chunk _, _, _, _, p => p.elim
  | closed _, join _ _, _, _, _, p => p.elim
  | chunk _, closed _, _, _, _, p => p.elim
  | chunk _, join _ _, _, _, _, p => p.elim
  | join _ _, closed _, _, _, _, p => p.elim
  | join _ _, chunk _, _, _, _, p => p.elim

theorem patch_shaped (len : Nat) : ∀ (t : Tree) (n a : Nat) (cs : List (List UInt8)), t.Fits len n a →
    cs.length = n → Shaped len cs a → Shaped len (t.patch cs) a ∧ (t.patch cs).length = n
  | closed _, _, _, _, _, hn, sh => ⟨sh, hn⟩
  | chunk c, n, a, cs, f, hn, _ => by
    obtain ⟨n1, cl⟩ := f
    refine ⟨fun j c' hc => ?_, by simp [patch, n1]⟩
    cases j with
    | zero => simp only [patch, List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc; simpa using cl
    | succ j => simp [patch] at hc
  | join l r, n, a, cs, f, hn, sh => by
    obtain ⟨two, fl, fr⟩ := f
    have klt := splitAt_lt two
    have il := patch_shaped len l _ a _ fl (take_lt cs (by omega)) (sh.take (splitAt n))
    have ir := patch_shaped len r _ _ _ fr (by simp; omega) (sh.drop (splitAt n))
    simp only [patch, hn]
    refine ⟨fun j c hc => ?_, by simp [il.2, ir.2]; omega⟩
    by_cases lo : j < splitAt n
    · rw [List.getElem?_append_left (by rw [il.2]; exact lo)] at hc; exact il.1 j c hc
    · rw [List.getElem?_append_right (by rw [il.2]; omega), il.2] at hc
      rw [ir.1 _ c hc, Nat.add_assoc, Nat.add_sub_cancel' (by omega)]

/-- Chunks of an image's shape put back together are its pieces. -/
theorem pieces_of_shaped : ∀ (cs : List (List UInt8)) (len a : Nat), 0 < cs.length →
    1024 * a + cs.flatten.length = len → 1024 * (a + cs.length - 1) < len ∨ cs.length = 1 →
    Shaped len cs a → pieces 1023 cs.flatten = cs
  | [], _, _, h, _, _, _ => absurd h (by simp)
  | [c], len, a, _, _, _, sh => by
    have := sh 0 c rfl
    simp only [chunkSize] at this
    rw [pieces.eq_1]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    simp only [show c.length ≤ 1023 + 1 by omega, ↓reduceIte]
  | c :: d :: rest, len, a, _, hl, hlast, sh => by
    have hc := sh 0 c rfl
    have hd := sh 1 d rfl
    simp only [chunkSize] at hc hd
    simp only [List.length_cons] at hlast
    have big : 1024 * (a + 1) < len := by
      rcases hlast with h | h
      · have : 1024 * (a + 1) ≤ 1024 * (a + (rest.length + 1 + 1) - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      · omega
    have c1024 : c.length = 1024 := by rw [hc]; omega
    have dpos : 0 < d.length := by rw [hd]; omega
    simp only [List.flatten_cons, List.length_append] at hl ⊢
    rw [pieces.eq_1]
    simp only [List.length_append, show ¬ c.length + (d.length + rest.flatten.length) ≤ 1023 + 1 by omega,
      ↓reduceIte]
    rw [List.take_left' c1024, List.drop_left' c1024]
    congr 1
    have := pieces_of_shaped (d :: rest) len (a + 1) (by simp)
      (by simp only [List.flatten_cons, List.length_append] at hl ⊢; omega)
      (by simp only [List.length_cons] at hlast ⊢; omega)
      (by intro j x hx; rw [show a + 1 + j = a + (j + 1) by omega]; exact sh (j + 1) x hx)
    simpa using this

theorem pieces_length_pos (l : List UInt8) : 0 < (pieces 1023 l).length := by
  rw [pieces]; split <;> simp

theorem pieces_last (l : List UInt8) :
    1024 * ((pieces 1023 l).length - 1) < l.length ∨ (pieces 1023 l).length = 1 := by
  induction l using pieces.induct 1023 with
  | case1 l short => rw [pieces]; simp [short]
  | case2 l long ih =>
    left
    rw [pieces]; simp only [long, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
    simp only [List.length_drop] at ih
    rcases ih with h | h
    · have := pieces_length_pos (l.drop 1024)
      rw [Nat.mul_sub, Nat.mul_one] at h
      omega
    · rw [h]; omega

/-- **A pair opening over an image.** When `t` opens `img` and `t'` pairs with it and has the
shape of `img`, `t'` opens the image of the same length whose chunks are `img`'s with `t'`'s
chunks put in, and its output is that image's root output. -/
theorem pair_image {t t' : Tree} {img : List UInt8} (h : t.OpensImage img) (p : Pair t t')
    (f : t'.Fits img.length (pieces 1023 img).length 0) :
    let img' := (t'.patch (pieces 1023 img)).flatten
    img'.length = img.length ∧ t'.OpensImage img' ∧
      ∀ o, t'.out (pieces 1023 img).length 0 = some o → o = rootOutput img' := by
  intro img'
  obtain ⟨op, plen⟩ := pair_opens t t' _ 0 h p
  have sh0 : Shaped img.length (pieces 1023 img) 0 := by simpa using pieces_shaped img 0
  obtain ⟨sh, _⟩ := patch_shaped img.length t' _ 0 _ f rfl sh0
  have hlen : img'.length = img.length := by
    have := congrArg List.length (pieces_flatten 1023 img)
    rw [← this]
    simp only [img', List.length_flatten]
    congr 1
    apply List.ext_getElem (by simp [plen])
    intro j h1 h2
    simp only [List.getElem_map]
    rw [sh j _ (List.getElem?_eq_getElem _), sh0 j _ (List.getElem?_eq_getElem _)]
  have pc : pieces 1023 img' = t'.patch (pieces 1023 img) := by
    have pos := pieces_length_pos img
    apply pieces_of_shaped _ img.length 0 (by omega) (by simp [img', hlen])
    · have := pieces_last img; rw [plen]; simpa using this
    · exact sh
  refine ⟨hlen, ?_, fun o ho => ?_⟩
  · unfold OpensImage; rw [pc]; exact op
  · have := (Opens.node op).2 o (by rw [plen]; exact ho)
    rw [this, rootOutput, pc]

/-! ## Chunks of an opening, full openings, and openings of different shapes -/

/-- Chunk `j` of an opening of `n` chunks from chunk `a`, when it is open. -/
def chunkAt : Tree → Nat → Nat → Nat → Option (List UInt8)
  | chunk c, _, a, j => if j = a then some c else none
  | join l r, n, a, j =>
    if j < a + splitAt n then l.chunkAt (splitAt n) a j else r.chunkAt (n - splitAt n) (a + splitAt n) j
  | closed _, _, _, _ => none

/-- Byte `p` of the image, when its chunk is open. -/
def byteAt (t : Tree) (n a p : Nat) : Option UInt8 := (t.chunkAt n a (p / 1024)).bind (·[p % 1024]?)

/-- Every open chunk of an opening of `cs` is the chunk of `cs` there. -/
theorem Opens.chunkAt : ∀ {t : Tree} {cs : List (List UInt8)} {a j : Nat} {c : List UInt8},
    t.Opens cs a → t.chunkAt cs.length a j = some c → a ≤ j ∧ cs[j - a]? = some c
  | closed _, _, _, _, _, _, h => by simp [Tree.chunkAt] at h
  | chunk c', cs, a, j, c, o, h => by
    simp only [Opens] at o; subst o
    simp only [Tree.chunkAt, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | join l r, cs, a, j, c, o, h => by
    obtain ⟨two, ol, or⟩ := o
    have klt := splitAt_lt two
    simp only [Tree.chunkAt] at h
    split at h
    · rw [← take_lt cs klt] at h
      obtain ⟨le, e⟩ := Opens.chunkAt ol h
      rw [List.getElem?_take] at e
      split at e
      · exact ⟨le, e⟩
      · simp at e
    · rename_i hj
      rw [show cs.length - splitAt cs.length = (cs.drop (splitAt cs.length)).length by simp] at h
      obtain ⟨le, e⟩ := Opens.chunkAt or h
      rw [List.getElem?_drop, show splitAt cs.length + (j - (a + splitAt cs.length)) = j - a by omega] at e
      exact ⟨by omega, e⟩

/-- The rightmost chunk of an opening is open. -/
def Spine : Tree → Prop
  | chunk _ => True
  | join _ r => r.Spine
  | closed _ => False

/-- The opening with every chunk open. -/
def full (cs : List (List UInt8)) : Tree :=
  if h : cs.length ≤ 1 then chunk (cs.headD [])
  else
    have pos : 0 < splitAt cs.length := splitAt_pos _
    have lt : splitAt cs.length < cs.length := splitAt_lt (by omega)
    join (full (cs.take (splitAt cs.length))) (full (cs.drop (splitAt cs.length)))
termination_by cs.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

theorem full_eq (cs : List (List UInt8)) : full cs = if cs.length ≤ 1 then chunk (cs.headD []) else
    join (full (cs.take (splitAt cs.length))) (full (cs.drop (splitAt cs.length))) := by
  rw [full]; split <;> simp_all

theorem full_spine : ∀ (n : Nat) (cs : List (List UInt8)), cs.length = n → (full cs).Spine := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro cs hn
  rw [full_eq]
  split
  · trivial
  · have := splitAt_lt (n := cs.length) (by omega)
    have := splitAt_pos cs.length
    exact ih (cs.length - splitAt cs.length) (by omega) _ (by simp)

theorem full_opens : ∀ (n : Nat) (cs : List (List UInt8)) (a : Nat), cs.length = n → 0 < n →
    (full cs).Opens cs a := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro cs a hn pos
  rw [full_eq]
  split
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (by omega : cs.length = 1)
    rfl
  · have two : 2 ≤ cs.length := by omega
    have klt := splitAt_lt two
    have kpos := splitAt_pos cs.length
    exact ⟨two, ih (splitAt cs.length) (by omega) _ a (take_lt cs klt) kpos,
      ih (cs.length - splitAt cs.length) (by omega) _ _ (by simp) (by omega)⟩

theorem full_fits (len : Nat) : ∀ (n : Nat) (cs : List (List UInt8)) (a : Nat), cs.length = n → 0 < n →
    Shaped len cs a → (full cs).Fits len n a := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro cs a hn pos sh
  rw [full_eq]
  split
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (by omega : cs.length = 1)
    exact ⟨hn.symm, by simpa using sh 0 c rfl⟩
  · have two : 2 ≤ cs.length := by omega
    have klt := splitAt_lt two
    have kpos := splitAt_pos cs.length
    subst hn
    exact ⟨two, ih _ klt _ a (take_lt cs klt) kpos (sh.take _),
      ih (cs.length - splitAt cs.length) (by omega) _ _ (by simp) (by omega) (sh.drop _)⟩

theorem full_chunkAt : ∀ (n : Nat) (cs : List (List UInt8)) (a j : Nat), cs.length = n →
    a ≤ j → j < a + n → (full cs).chunkAt n a j = cs[j - a]? := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro cs a j hn lo hi
  rw [full_eq]
  split
  · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (by omega : cs.length = 1)
    subst hn
    simp [Tree.chunkAt, show j = a by omega]
  · have two : 2 ≤ cs.length := by omega
    have klt := splitAt_lt two
    have kpos := splitAt_pos cs.length
    subst hn
    simp only [Tree.chunkAt]
    split
    · rw [ih _ klt _ a j (take_lt cs klt) lo (by omega), List.getElem?_take]
      simp only [show j - a < splitAt cs.length by omega, ↓reduceIte]
    · rw [ih (cs.length - splitAt cs.length) (by omega) _ _ j (by simp) (by omega) (by omega),
        List.getElem?_drop]
      congr 1; omega

/-- The open chunks of an opening that fits have their chunk's length. -/
theorem Fits.chunkAt_length {len : Nat} : ∀ {t : Tree} {n a j : Nat} {c : List UInt8},
    t.Fits len n a → t.chunkAt n a j = some c → c.length = chunkSize len j
  | closed _, _, _, _, _, _, h => by simp [Tree.chunkAt] at h
  | chunk c', _, a, j, c, f, h => by
    simp only [Tree.chunkAt, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact f.2
  | join _ _, _, _, _, _, f, h => by
    simp only [Tree.chunkAt] at h
    split at h
    · exact Fits.chunkAt_length f.2.1 h
    · exact Fits.chunkAt_length f.2.2 h

theorem chunkOutput_flags (c : List UInt8) (a : Nat) : (chunkOutput c a).flags ≠ parentFlag := by
  obtain ⟨P, b, e, _, _⟩ := pieces_snoc 63 c
  rw [chunkOutput, e, chunkOut_snoc]
  dsimp only
  generalize P.isEmpty = x
  cases x <;> decide

/-- **Openings of one shape with one chaining value agree on every chunk open in both**, or a
collision is exhibited. -/
theorem same_binds (len : Nat) : ∀ (t t' : Tree) (n a : Nat), t.Fits len n a → t'.Fits len n a →
    t.chain n a = t'.chain n a →
    (∀ j c c', t.chunkAt n a j = some c → t'.chunkAt n a j = some c' → c = c') ∨ Collision
  | closed _, _, _, _, _, _, _ => .inl fun _ _ _ h => by simp [Tree.chunkAt] at h
  | chunk _, closed _, _, _, _, _, _ => .inl fun _ _ _ _ h => by simp [Tree.chunkAt] at h
  | join _ _, closed _, _, _, _, _, _ => .inl fun _ _ _ _ h => by simp [Tree.chunkAt] at h
  | chunk c, chunk c', n, a, _, _, h => by
    rcases chain_binds (by simp [chunkOutput, chunkOut_counter]) h with e | col
    · rcases chunkOutput_binds e with e | col
      · subst e
        refine .inl fun j x y hx hy => ?_
        simp only [Tree.chunkAt, Option.ite_none_right_eq_some, Option.some.injEq] at hx hy
        rw [← hx.2, ← hy.2]
      · exact .inr col
    · exact .inr col
  | chunk _, join _ _, _, _, f, f', _ => by simp only [Fits] at f f'; omega
  | join _ _, chunk _, _, _, f, f', _ => by simp only [Fits] at f f'; omega
  | join l r, join l' r', n, a, f, f', h => by
    rcases chain_binds (by rfl) h with e | col
    · obtain ⟨hl, hr⟩ := append8_inj (congrArg Output.block e)
      rcases same_binds len l l' _ _ f.2.1 f'.2.1 hl with el | col
      · rcases same_binds len r r' _ _ f.2.2 f'.2.2 hr with er | col
        · refine .inl fun j x y hx hy => ?_
          simp only [Tree.chunkAt] at hx hy
          split at hx
          · rename_i hj; simp only [hj, ↓reduceIte] at hy; exact el j x y hx hy
          · rename_i hj; simp only [hj, ↓reduceIte] at hy; exact er j x y hx hy
        · exact .inr col
      · exact .inr col
    · exact .inr col

/-- **Openings of any shapes with one chaining value end alike.** Two openings whose rightmost
chunks are open and whose chaining values are equal end at the same chunk index with the same
last chunk, or a collision is exhibited (counters below `2^64`, as in every image BLAKE3 can
hash). -/
theorem spine_binds (len len' : Nat) : ∀ (t t' : Tree) (n n' a a' : Nat), t.Fits len n a →
    t'.Fits len' n' a' → t.Spine → t'.Spine → a + n ≤ 2 ^ 64 → a' + n' ≤ 2 ^ 64 →
    t.chain n a = t'.chain n' a' →
    (a + n = a' + n' ∧ ∃ c, t.chunkAt n a (a + n - 1) = some c ∧ t'.chunkAt n' a' (a' + n' - 1) = some c) ∨
      Collision
  | closed _, _, _, _, _, _, _, _, s, _, _, _, _ => s.elim
  | _, closed _, _, _, _, _, _, _, _, s, _, _, _ => s.elim
  | chunk c, chunk c', n, n', a, a', f, f', _, _, ba, ba', h => by
    obtain ⟨n1, _⟩ := f
    obtain ⟨n1', _⟩ := f'
    subst n1 n1'
    rcases chain_eq h with i | col
    · simp only [Output.input, Prod.mk.injEq] at i
      have aa : a = a' := by
        have := i.2.2.1
        simp only [chunkOutput, chunkOut_counter] at this
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      subst aa
      have o : chunkOutput c a = chunkOutput c' a :=
        Output.ext' i.1 i.2.1 (by simp [chunkOutput, chunkOut_counter]) i.2.2.2.1 i.2.2.2.2
      rcases chunkOutput_binds o with e | col
      · subst e
        exact .inl ⟨rfl, c, by simp [Tree.chunkAt], by simp [Tree.chunkAt]⟩
      · exact .inr col
    · exact .inr col
  | chunk c, join _ _, _, _, a, _, _, _, _, _, _, _, h => by
    rcases chain_eq h with i | col
    · simp only [Output.input, Prod.mk.injEq] at i
      exact absurd i.2.2.2.2 (chunkOutput_flags c a)
    · exact .inr col
  | join _ _, chunk c, _, _, _, a', _, _, _, _, _, _, h => by
    rcases chain_eq h with i | col
    · simp only [Output.input, Prod.mk.injEq] at i
      exact absurd i.2.2.2.2.symm (chunkOutput_flags c a')
    · exact .inr col
  | join l r, join l' r', n, n', a, a', f, f', s, s', ba, ba', h => by
    obtain ⟨two, _, fr⟩ := f
    obtain ⟨two', _, fr'⟩ := f'
    have klt := splitAt_lt two
    have klt' := splitAt_lt two'
    rcases chain_eq h with i | col
    · simp only [Output.input, Prod.mk.injEq] at i
      obtain ⟨_, hr⟩ := append8_inj i.2.1
      rcases spine_binds len len' r r' _ _ _ _ fr fr' s s' (by omega) (by omega) hr with ⟨e, c, hc, hc'⟩ | col
      · refine .inl ⟨by omega, c, ?_, ?_⟩
        · simp only [Tree.chunkAt, show ¬ a + n - 1 < a + splitAt n by omega, ↓reduceIte]
          rwa [show a + n - 1 = a + splitAt n + (n - splitAt n) - 1 by omega]
        · simp only [Tree.chunkAt, show ¬ a' + n' - 1 < a' + splitAt n' by omega, ↓reduceIte]
          rwa [show a' + n' - 1 = a' + splitAt n' + (n' - splitAt n') - 1 by omega]
      · exact .inr col
    · exact .inr col

/-- An image is its full chunks and its last chunk. -/
theorem length_of_pieces (l : List UInt8) :
    l.length = 1024 * ((pieces 1023 l).length - 1) + ((pieces 1023 l).getLastD []).length := by
  obtain ⟨P, b, e, hP, _⟩ := pieces_snoc 1023 l
  have f := congrArg List.length (pieces_flatten 1023 l)
  rw [e] at f ⊢
  simp only [List.flatten_append, List.length_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.length_flatten] at f
  rw [List.map_congr_left (g := fun _ => 1024) hP, List.map_const', List.sum_replicate_nat] at f
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel,
    List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton, Option.getD_some,
    Option.some_or]
  rw [← f]; simp [Nat.mul_comm]

theorem pieces_length_le (l : List UInt8) : (pieces 1023 l).length ≤ l.length + 1 := by
  induction l using pieces.induct 1023 with
  | case1 l short => rw [pieces.eq_1]; simp [short]
  | case2 l long ih =>
    rw [pieces.eq_1]; simp only [long, ↓reduceIte, List.length_cons]
    simp only [List.length_drop] at ih; omega

theorem full_root (img : List UInt8) :
    (full (pieces 1023 img)).out (pieces 1023 img).length 0 = some (rootOutput img) ∧
      (full (pieces 1023 img)).Fits img.length (pieces 1023 img).length 0 ∧
      (full (pieces 1023 img)).Spine := by
  have pos := pieces_length_pos img
  have o := full_opens _ (pieces 1023 img) 0 rfl pos
  refine ⟨?_, full_fits _ _ _ 0 rfl pos (by simpa using pieces_shaped img 0), full_spine _ _ rfl⟩
  cases e : (full (pieces 1023 img)).out (pieces 1023 img).length 0 with
  | none =>
    rw [full_eq] at e
    split at e <;> simp [Tree.out] at e
  | some x => rw [(Opens.node o).2 x e]; rfl

/-- **Two images with one root output are equal**, or a collision is exhibited (images shorter
than `2^64` bytes). -/
theorem _root_.PanZk.Solana.Blake3.rootOutput_binds {img img' : List UInt8} (hl : img.length < 2 ^ 64)
    (hl' : img'.length < 2 ^ 64) (h : rootOutput img = rootOutput img') : img = img' ∨ Collision := by
  obtain ⟨o, f, s⟩ := full_root img
  obtain ⟨o', f', s'⟩ := full_root img'
  have b := pieces_length_le img
  have b' := pieces_length_le img'
  have pos := pieces_length_pos img
  have pos' := pieces_length_pos img'
  rcases spine_binds _ _ _ _ _ _ 0 0 f f' s s' (by omega) (by omega)
    (by rw [chain_of_out o, chain_of_out o', h]) with ⟨n, c, hc, hc'⟩ | col
  · simp only [Nat.zero_add] at n hc hc'
    rw [full_chunkAt _ _ 0 _ rfl (by omega) (by omega)] at hc
    rw [full_chunkAt _ _ 0 _ rfl (by omega) (by omega)] at hc'
    have last : (pieces 1023 img).getLastD [] = (pieces 1023 img').getLastD [] := by
      rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
        List.getLast?_eq_getElem?]
      simp only [Nat.sub_zero] at hc hc'
      rw [hc, hc']
    have len : img.length = img'.length := by
      rw [length_of_pieces img, length_of_pieces img', n, last]
    rcases same_binds img.length _ _ _ 0 f (len ▸ n ▸ f') (by rw [chain_of_out o, n, chain_of_out o', h])
      with all | col
    · left
      have pc : pieces 1023 img = pieces 1023 img' := by
        apply List.ext_getElem? 
        intro j
        by_cases hj : j < (pieces 1023 img).length
        · obtain ⟨x, hx⟩ : ∃ x, (pieces 1023 img)[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
          obtain ⟨y, hy⟩ : ∃ y, (pieces 1023 img')[j]? = some y := ⟨_, List.getElem?_eq_getElem (n ▸ hj)⟩
          have := all j x y (by rw [full_chunkAt _ _ 0 _ rfl (by omega) (by omega)]; simpa using hx)
            (by rw [n, full_chunkAt _ _ 0 _ rfl (by omega) (by omega)]; simpa using hy)
          rw [hx, hy, this]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      rw [← pieces_flatten 1023 img, pc, pieces_flatten]
    · exact .inr col
  · exact .inr col

/-! ## Chunk counts and bytes -/

/-- The number of chunks of an image of `len` bytes (the empty image is one chunk). -/
def _root_.PanZk.Solana.Blake3.chunks (len : Nat) : Nat := if len ≤ 1024 then 1 else (len + 1023) / 1024

theorem pieces_length (l : List UInt8) : (pieces 1023 l).length = chunks l.length := by
  induction l using pieces.induct 1023 with
  | case1 l short => rw [pieces.eq_1]; simp only [short, ↓reduceIte, chunks]; simp
  | case2 l long ih =>
    rw [pieces.eq_1]; simp only [long, ↓reduceIte, List.length_cons, ih, List.length_drop, chunks]
    split <;> omega

theorem chunks_le (len : Nat) : chunks len ≤ len + 1 := by unfold chunks; split <;> omega

/-- An image is its full chunks and its last chunk. -/
theorem chunks_last (len : Nat) : len = 1024 * (chunks len - 1) + chunkSize len (chunks len - 1) := by
  unfold chunks chunkSize; split <;> omega

theorem pieces_byte (l : List UInt8) : ∀ p, p < l.length →
    ((pieces 1023 l)[p / 1024]?).bind (·[p % 1024]?) = l[p]? := by
  induction l using pieces.induct 1023 with
  | case1 l short =>
    intro p hp
    rw [pieces.eq_1]; simp only [short, ↓reduceIte]
    rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
  | case2 l long ih =>
    intro p hp
    rw [pieces.eq_1]; simp only [long, ↓reduceIte]
    by_cases lo : p < 1024
    · rw [Nat.div_eq_of_lt lo, Nat.mod_eq_of_lt lo]
      simp [lo]
    · have := ih (p - 1024) (by simp; omega)
      rw [show p / 1024 = (p - 1024) / 1024 + 1 by omega, List.getElem?_cons_succ,
        show p % 1024 = (p - 1024) % 1024 by omega, this, List.getElem?_drop,
        show 1023 + 1 + (p - 1024) = p by omega]

/-- Byte `p` of the full opening of an image is the image's byte `p`. -/
theorem full_byteAt (l : List UInt8) (p : Nat) (hp : p < l.length) :
    (full (pieces 1023 l)).byteAt (pieces 1023 l).length 0 p = l[p]? := by
  have c := chunks_last l.length
  have pl := pieces_length l
  unfold byteAt
  rw [full_chunkAt _ _ 0 _ rfl (by omega) (by unfold chunks at pl c; unfold chunkSize at c; split at pl <;> omega),
    Nat.sub_zero, pieces_byte l p hp]


end Tree

end PanZk.Solana.Blake3
