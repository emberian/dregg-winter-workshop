import PanZk.Solana.Blake3

/-!
# BLAKE3 tree openings

BLAKE3 hashes an image as a binary tree over its 1 KiB chunks (`Blake3.node`). A `Tree` gives
that tree in part: some chunks by their bytes, some subtrees only by their chaining value
(`Tree.closed`). Its chaining value and output (`Tree.chain`, `Tree.out`) are computed from the
given parts alone, so a proof that hashes a tree compresses only the open chunks and the parents
above them.

* `Opens.out`, `opensImage_out`: an opening of an actual byte string computes its `node` output,
  so an opening of an image computes `rootOutput` of it and its lattice hash is `lattice img`
  (`lattice_eq`).
* `Pair`, `pair_opens`, `pair_image`: two openings of one shape that share the chaining value of
  every closed subtree. When the first opens an image, the second opens that image with its own
  chunks put in (`patch`), so a bank step that hashes such a pair hashes only the changed chunks,
  the parents above them and the root on each side, and the new image is the old one with the
  changed chunks replaced.
* `node_binds`, `rootOutput_binds`, `tree_binds`, `root_binds`: what binds. Two chunk lists of
  the same shape with equal chaining values (or equal outputs) at a node are equal, and two
  images of equal length with equal root outputs are equal, unless a `Collision` is exhibited:
  two compression inputs with the same counter that differ in chaining value, message block,
  block length or flags and give the same chaining output. An opening whose root output is that
  of an image opens that image (its closed chaining values are the image's subtrees', its chunks
  the image's chunks), or a `Collision` is exhibited. No property of the compression function is
  assumed.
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

/-- A BLAKE3 compression collision: two compression inputs with the same counter that differ in
chaining value, message block, block length or flags, and whose chaining outputs are equal. -/
def Collision : Prop :=
  ∃ o o' : Output, o.counter = o'.counter ∧
    (o.cv ≠ o'.cv ∨ o.block ≠ o'.block ∨ o.len ≠ o'.len ∨ o.flags ≠ o'.flags) ∧ o.chain = o'.chain

theorem Output.ext' {o o' : Output} (cv : o.cv = o'.cv) (block : o.block = o'.block)
    (ctr : o.counter = o'.counter) (len : o.len = o'.len) (flags : o.flags = o'.flags) : o = o' := by
  cases o; cases o'; simp_all

/-- Equal chaining outputs at one counter: the same output, or a collision. -/
theorem chain_binds {o o' : Output} (ctr : o.counter = o'.counter) (h : o.chain = o'.chain) :
    o = o' ∨ Collision := by
  by_cases e : o.cv = o'.cv ∧ o.block = o'.block ∧ o.len = o'.len ∧ o.flags = o'.flags
  · exact .inl (Output.ext' e.1 e.2.1 ctr e.2.2.1 e.2.2.2)
  · refine .inr ⟨o, o', ctr, ?_, h⟩
    by_cases a : o.cv = o'.cv
    · by_cases b : o.block = o'.block
      · by_cases c : o.len = o'.len
        · exact .inr (.inr (.inr fun d => e ⟨a, b, c, d⟩))
        · exact .inr (.inr (.inl c))
      · exact .inr (.inl b)
    · exact .inl a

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

theorem pieces_le (k : Nat) (l : List UInt8) : ∀ x ∈ pieces k l, x.length ≤ k + 1 := by
  induction l using pieces.induct k with
  | case1 l short => rw [pieces]; simp [short]
  | case2 l long ih =>
    rw [pieces]; simp only [long, ↓reduceIte, List.mem_cons]
    rintro x (rfl | hx)
    · simp only [List.length_take]; omega
    · exact ih x hx

/-- Two lists of byte strings with pairwise equal lengths. -/
def SameLens : List (List UInt8) → List (List UInt8) → Prop
  | [], [] => True
  | x :: xs, y :: ys => x.length = y.length ∧ SameLens xs ys
  | _, _ => False

theorem SameLens.length : ∀ {xs ys : List (List UInt8)}, SameLens xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [SameLens.length h.2]

theorem SameLens.take : ∀ (k : Nat) {xs ys : List (List UInt8)}, SameLens xs ys →
    SameLens (xs.take k) (ys.take k)
  | 0, xs, ys, _ => by simp [SameLens]
  | _ + 1, [], [], _ => trivial
  | k + 1, _ :: _, _ :: _, h => ⟨h.1, SameLens.take k h.2⟩

theorem SameLens.drop : ∀ (k : Nat) {xs ys : List (List UInt8)}, SameLens xs ys →
    SameLens (xs.drop k) (ys.drop k)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | k + 1, _ :: _, _ :: _, h => SameLens.drop k h.2

theorem pieces_same (k : Nat) (l : List UInt8) :
    ∀ l' : List UInt8, l.length = l'.length → SameLens (pieces k l) (pieces k l') := by
  induction l using pieces.induct k with
  | case1 l short =>
    intro l' e
    rw [pieces.eq_1 k l, pieces.eq_1 k l']; simp only [short, ← e, ↓reduceIte]
    exact ⟨e, trivial⟩
  | case2 l long ih =>
    intro l' e
    rw [pieces.eq_1 k l, pieces.eq_1 k l']; simp only [long, ← e, ↓reduceIte]
    exact ⟨by simp [e], ih _ (by simp [e])⟩

/-! ## One chunk -/

theorem chunkOut_counter (first : Bool) (ctr : Nat) :
    ∀ (bs : List (List UInt8)) (cv : W8), (chunkOut cv first ctr bs).counter = ctr
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: b' :: bs, cv => by rw [chunkOut]; exact chunkOut_counter false ctr (b' :: bs) _

/-- The blocks of one chunk: equal outputs from blocks of equal lengths mean equal chaining
values in and equal blocks, or a collision. -/
theorem chunkOut_binds (ctr : Nat) : ∀ (bs bs' : List (List UInt8)) (cv cv' : W8) (first : Bool),
    SameLens bs bs' → (∀ x ∈ bs, x.length ≤ 64) →
    chunkOut cv first ctr bs = chunkOut cv' first ctr bs' → (cv = cv' ∧ bs = bs') ∨ Collision
  | [], [], cv, cv', first, _, _, h => .inl ⟨congrArg Output.cv h, rfl⟩
  | [b], [b'], cv, cv', first, s, le, h => by
    simp only [chunkOut] at h
    have := Output.mk.inj h
    exact .inl ⟨this.1, by rw [blockWords_inj s.1 (le b (by simp)) this.2.1]⟩
  | b :: c :: bs, b' :: c' :: bs', cv, cv', first, s, le, h => by
    rw [chunkOut, chunkOut] at h
    rcases chunkOut_binds ctr (c :: bs) (c' :: bs') _ _ false s.2
      (fun x hx => le x (List.mem_cons_of_mem _ hx)) h with ⟨e, rest⟩ | col
    · rcases chain_binds (o := ⟨cv, blockWords b, ctr, 64, if first then chunkStart else 0⟩)
        (o' := ⟨cv', blockWords b', ctr, 64, if first then chunkStart else 0⟩) rfl e with o | col
      · have := Output.mk.inj o
        exact .inl ⟨this.1, by rw [blockWords_inj s.1 (le b (by simp)) this.2.1, rest]⟩
      · exact .inr col
    · exact .inr col
  | [], _ :: _, _, _, _, s, _, _ => s.elim
  | _ :: _, [], _, _, _, s, _, _ => s.elim
  | [_], _ :: _ :: _, _, _, _, s, _, _ => s.2.elim
  | _ :: _ :: _, [_], _, _, _, s, _, _ => s.2.elim

/-- Two chunks of equal length with equal outputs are equal, or a collision is exhibited. -/
theorem chunkOutput_binds {c c' : List UInt8} {a : Nat} (hl : c.length = c'.length)
    (h : chunkOutput c a = chunkOutput c' a) : c = c' ∨ Collision := by
  rcases chunkOut_binds a _ _ iv iv true (pieces_same 63 c c' hl) (pieces_le 63 c) h with ⟨_, e⟩ | col
  · exact .inl (by rw [← pieces_flatten 63 c, e, pieces_flatten])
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

/-- **Equal outputs, or chaining values, at a node.** Two chunk lists of the same shape whose
`node` outputs are equal (or whose chaining values are) are equal, unless a collision is
exhibited. -/
theorem node_binds : ∀ (n : Nat) (cs cs' : List (List UInt8)) (a : Nat), cs.length = n →
    SameLens cs cs' →
    (node cs a = node cs' a → cs = cs' ∨ Collision) ∧
    ((node cs a).chain = (node cs' a).chain → cs = cs' ∨ Collision) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro cs cs' a hn s
  have hn' : cs'.length = n := s.length ▸ hn
  have out : node cs a = node cs' a → cs = cs' ∨ Collision := by
    intro h
    rw [node, node] at h
    by_cases one : cs.length ≤ 1
    · have one' : cs'.length ≤ 1 := by omega
      simp only [one, one', ↓reduceDIte] at h
      match cs, cs', s, h with
      | [], [], _, _ => exact .inl rfl
      | [c], [c'], s, h =>
        rcases chunkOutput_binds s.1 h with e | col
        · exact .inl (by rw [e])
        · exact .inr col
      | [], _ :: _, s, _ => exact s.elim
      | _ :: _, [], s, _ => exact s.elim
    · have one' : ¬ cs'.length ≤ 1 := by omega
      simp only [one, one', ↓reduceDIte] at h
      have two : 2 ≤ n := by omega
      have kpos := splitAt_pos n
      have klt := splitAt_lt two
      rw [hn, hn'] at h
      obtain ⟨hl, hr⟩ := append8_inj (congrArg Output.block h)
      rcases (ih (splitAt n) klt (cs.take (splitAt n)) (cs'.take (splitAt n)) a
        (take_lt cs (by omega)) (s.take _)).2 hl with el | col
      · rcases (ih (n - splitAt n) (by omega) (cs.drop (splitAt n)) (cs'.drop (splitAt n))
          (a + splitAt n) (by simp; omega) (s.drop _)).2 hr with er | col
        · exact .inl (by rw [← List.take_append_drop (splitAt n) cs, el, er, List.take_append_drop])
        · exact .inr col
      · exact .inr col
  refine ⟨out, fun h => ?_⟩
  rcases chain_binds (by rw [node_counter, node_counter, hn, hn']) h with e | col
  · exact out e
  · exact .inr col

/-- Two images of equal length with equal root outputs are equal, or a collision is exhibited. -/
theorem rootOutput_binds {img img' : List UInt8} (hl : img.length = img'.length)
    (h : rootOutput img = rootOutput img') : img = img' ∨ Collision := by
  rcases (node_binds _ (pieces 1023 img) (pieces 1023 img') 0 rfl
    (pieces_same 1023 img img' hl)).1 h with e | col
  · exact .inl (by rw [← pieces_flatten 1023 img, e, pieces_flatten])
  · exact .inr col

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
    cs.length = n → Shaped len cs a →
    (t.chain n a = (Blake3.node cs a).chain → t.Opens cs a ∨ Collision) ∧
    (∀ o, t.out n a = some o → o = Blake3.node cs a → t.Opens cs a ∨ Collision)
  | closed cv, n, a, cs, f, hn, _ => by
    refine ⟨fun h => .inl ⟨fun e => ?_, h⟩, fun o ho => by simp [out] at ho⟩
    subst e; simp only [Fits] at f; simp at hn; omega
  | chunk c, n, a, cs, f, hn, sh => by
    obtain ⟨n1, cl⟩ := f
    subst n1
    match cs, hn, sh with
    | [c'], _, sh =>
      have e : Blake3.node [c'] a = chunkOutput c' a := by rw [Blake3.node]; simp
      have same : c.length = c'.length := by
        have := sh 0 c' rfl; simp only [Nat.add_zero] at this
        rw [cl, this]
      have res : chunkOutput c a = chunkOutput c' a → Opens (chunk c) [c'] a ∨ Collision := by
        intro h
        rcases chunkOutput_binds same h with e' | col
        · exact .inl (by rw [e']; rfl)
        · exact .inr col
      refine ⟨fun h => ?_, fun o ho ho' => ?_⟩
      · rw [e] at h
        rcases chain_binds (by simp [chunkOutput, chunkOut_counter]) h with o | col
        · exact res o
        · exact .inr col
      · simp only [out, Option.some.injEq] at ho
        exact res (by rw [ho, ho', e])
  | join l r, n, a, cs, f, hn, sh => by
    obtain ⟨two, fl, fr⟩ := f
    have klt := splitAt_lt two
    have kpos := splitAt_pos n
    have il := binds len l (splitAt n) a (cs.take (splitAt n)) fl (take_lt cs (by omega)) (sh.take _)
    have ir := binds len r (n - splitAt n) (a + splitAt n) (cs.drop (splitAt n)) fr
      (by simp; omega) (sh.drop _)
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
  (binds img.length t _ 0 (pieces 1023 img) f rfl (by simpa using pieces_shaped img 0)).2 _ h rfl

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

end Tree

end PanZk.Solana.Blake3
