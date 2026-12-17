-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Finality.SolanaStep
import PanZk.Solana.Fold
import PanZk.Zkvm.CycleSound

/-!
# A folded chain of Solana banks is a `SolanaChain.Chain`

`PanZk.Solana.Fold` is the machine the fixed Step and Join programs of the bank fold run. This
module proves what a tree of its actions means: started from a run of no changes, every state it
reaches satisfies `Inv`, unless a SHA-256 collision is exhibited (`fold_sound`). For a chain of
banks `Inv` says there is a `SolanaChain.Chain` of exactly `k` steps from a bank whose hash is
`h0` and whose lattice vector hashes to it, to a bank whose hash is `h` (`receipt_of`). For a
run of changes it says there are account changes, addresses strictly increasing, each with live
images of that address that differ, whose lattice contributions sum to `acc`; for an image in
progress, that the stack holds BLAKE3 nodes of the chunks absorbed so far, so the root formed by
a merge or a single chunk is `rootOutput` of the image.

The steps of the proof:
* BLAKE3's tree (`Tiles`, `node_split`): a merge allowed by `Act` (left subtree a power of two of
  chunks, right one at least one and at most as many) is the parent `node` makes, because
  `splitAt (2^j + r) = 2^j`; chunks absorbed in order are `pieces 1023` of the image
  (`chunksOf_append`).
* The image's checks (`live_of`): `Finishable` says the image is `Live` and carries the change's
  address, read off the first 8 and last 65 bytes the registers keep.
* Banks (`BankInv`): a close opens the parent's vector from its hash; when the chain already
  holds the parent, the two vectors hash to the same value, so they are equal or `open_binds`
  gives a collision.

`fold_sound` is stated for any Step relation `R` and Join relation `J` whose every application
performs `Fold.Acts` and `Fold.JAct` on the decoded state words. The fixed circuits discharge
those two hypotheses (`stepCircuit_acts`, `joinCircuit_jact`); `PanZk.Zkvm.CycleSound.reaches`
supplies the `Run` for an accepted receipt.
-/

namespace Dreggference.Finality.SolanaFold

open PanZk.Solana.Fold
open PanZk.Solana.Blake3 (Output node chunkOutput parentOutput pieces rootOutput splitAt)
open PanZk.Solana.BankStep (Live keyOf lamportsOf Increasing latOpt)
open PanZk.Solana.BankSlab (Raw serialize bankHash)
open PanZk.Passkey (sha256)
open SolanaChain (State Block Chain Step Collision)

set_option autoImplicit false

abbrev Bytes := List UInt8

/-! ## BLAKE3's tree -/

/-- The chunks of an image: `pieces 1023`, and none for the empty image. -/
def chunksOf (b : Bytes) : List Bytes := if b = [] then [] else pieces 1023 b

theorem pieces_ne_nil (b : Bytes) : pieces 1023 b ≠ [] := by
  rw [pieces.eq_1]; split <;> simp

theorem chunksOf_eq_nil {b : Bytes} (h : chunksOf b = []) : b = [] := by
  unfold chunksOf at h
  split at h
  · assumption
  · exact absurd h (pieces_ne_nil b)

theorem pieces_full : ∀ (m : Nat) (b c : Bytes), b.length = 1024 * (m + 1) → 0 < c.length →
    c.length ≤ 1024 → pieces 1023 (b ++ c) = pieces 1023 b ++ [c]
  | 0, b, c, hb, hc, hc' => by
    rw [pieces.eq_1 _ (b ++ c), if_neg (by simp; omega), pieces.eq_1 _ b, if_pos (by omega),
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
      pieces.eq_1 _ c, if_pos (by omega)]
    rfl
  | m + 1, b, c, hb, hc, hc' => by
    rw [pieces.eq_1 _ (b ++ c), if_neg (by simp; omega), pieces.eq_1 _ b, if_neg (by omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      pieces_full m (b.drop 1024) c (by simp; omega) hc hc']
    rfl

theorem chunksOf_append {m : Nat} {b c : Bytes} (hb : b.length = 1024 * m) (hc : 0 < c.length)
    (hc' : c.length ≤ 1024) : chunksOf (b ++ c) = chunksOf b ++ [c] := by
  have ne : b ++ c ≠ [] := by
    intro e; rw [List.append_eq_nil_iff] at e; rw [e.2] at hc; simp at hc
  unfold chunksOf
  rw [if_neg ne]
  cases m with
  | zero =>
    have : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [if_pos rfl, List.nil_append, pieces.eq_1, if_pos (by omega)]
    rfl
  | succ m =>
    have : b ≠ [] := by intro e; subst e; simp at hb
    rw [if_neg this, pieces_full m b c hb hc hc']

theorem chunksOf_single {c : Bytes} (hc : 0 < c.length) (hc' : c.length ≤ 1024) :
    chunksOf c = [c] := by
  simpa [chunksOf] using chunksOf_append (m := 0) (b := []) rfl hc hc'

theorem splitAt_pow {j r : Nat} (h1 : 1 ≤ r) (h2 : r ≤ 2 ^ j) : splitAt (2 ^ j + r) = 2 ^ j := by
  unfold splitAt
  congr 1
  have pos : 0 < 2 ^ j := Nat.two_pow_pos j
  generalize hx : 2 ^ j + r - 1 = x
  have lo : 2 ^ j ≤ x := by omega
  have hi : x < 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
  have a := Nat.lt_log2_self (n := x)
  have b := Nat.log2_self_le (n := x) (by omega)
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
    omega
  · apply Nat.le_of_lt_succ
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
    omega

/-- A merge allowed by `Act` is the parent `node` makes. -/
theorem node_split (Q : List Bytes) (a cl cr : Nat) (hQ : Q.length = cl + cr) (pow : ∃ j, cl = 2 ^ j)
    (h1 : 1 ≤ cr) (h2 : cr ≤ cl) :
    node Q a = parentOutput (node (Q.take cl) a).chain (node (Q.drop cl) (a + cl)).chain := by
  obtain ⟨j, rfl⟩ := pow
  rw [node.eq_1, dif_neg (by omega)]
  simp only [hQ, splitAt_pow h1 h2]

/-- The stack tiles the chunks `P`, whose first has counter `a`: each entry is the chaining value
of the `node` of its run of chunks. -/
def Tiles : List Entry → List Bytes → Nat → Prop
  | [], P, _ => P = []
  | e :: es, P, a => 1 ≤ e.count ∧ e.count ≤ P.length ∧ e.cv = (node (P.take e.count) a).chain ∧
      Tiles es (P.drop e.count) (a + e.count)

theorem tiles_nil {st : List Entry} {a : Nat} (h : Tiles st [] a) : st = [] := by
  cases st with
  | nil => rfl
  | cons e es => obtain ⟨h1, h2, _⟩ := h; simp at h2; omega

theorem tiles_push (c : Bytes) : ∀ (st : List Entry) (P : List Bytes) (a : Nat), Tiles st P a →
    Tiles (st ++ [⟨(chunkOutput c (a + P.length)).chain, 1⟩]) (P ++ [c]) a
  | [], P, a, h => by
    simp only [Tiles] at h; subst h
    refine ⟨Nat.le_refl _, by simp, ?_, rfl⟩
    simp [node.eq_1]
  | e :: es, P, a, ⟨h1, h2, h3, h4⟩ => by
    refine ⟨h1, by simp; omega, by rw [List.take_append_of_le_length h2]; exact h3, ?_⟩
    rw [List.drop_append_of_le_length h2]
    have := tiles_push c es (P.drop e.count) (a + e.count) h4
    simpa [Nat.add_assoc, Nat.add_sub_cancel' h2] using this

theorem tiles_pair {l r : Entry} {P : List Bytes} {a : Nat} (h : Tiles [l, r] P a)
    (pow : ∃ j, l.count = 2 ^ j) (h1 : 1 ≤ r.count) (h2 : r.count ≤ l.count) :
    P.length = l.count + r.count ∧
    parentOutput l.cv r.cv = node P a := by
  obtain ⟨_, l2, l3, r1, r2, r3, hP⟩ := h
  simp only [List.drop_drop, List.length_drop] at hP r2
  have len : P.length = l.count + r.count := by
    have := congrArg List.length hP; simp at this; omega
  refine ⟨len, ?_⟩
  rw [node_split P a l.count r.count len pow h1 h2, l3, r3,
    List.take_of_length_le (show (P.drop l.count).length ≤ r.count by simp; omega)]

theorem tiles_merge {l r : Entry} (pow : ∃ j, l.count = 2 ^ j) (h1 : 1 ≤ r.count)
    (h2 : r.count ≤ l.count) : ∀ (pre : List Entry) (P : List Bytes) (a : Nat),
    Tiles (pre ++ [l, r]) P a →
    Tiles (pre ++ [⟨(parentOutput l.cv r.cv).chain, l.count + r.count⟩]) P a
  | [], P, a, h => by
    obtain ⟨len, eq⟩ := tiles_pair h pow h1 h2
    refine ⟨show 1 ≤ l.count + r.count by omega, show l.count + r.count ≤ P.length by omega, ?_, ?_⟩
    · show (parentOutput l.cv r.cv).chain = (node (P.take (l.count + r.count)) a).chain
      rw [List.take_of_length_le (by omega), eq]
    · show P.drop (l.count + r.count) = []
      exact List.drop_of_length_le (by omega)
  | e :: es, P, a, ⟨e1, e2, e3, e4⟩ => ⟨e1, e2, e3, tiles_merge pow h1 h2 es _ _ e4⟩


/-! ## The image in progress -/

theorem lastN_append {α : Type} (k : Nat) (l m : List α) :
    lastN k (lastN k l ++ m) = lastN k (l ++ m) := by
  unfold lastN
  simp only [List.length_append, List.length_drop]
  rw [← List.drop_append_of_le_length (Nat.sub_le _ _), List.drop_drop]
  congr 1; omega

/-- The registers of the image in progress agree with the bytes `b` absorbed so far. -/
structure ImgOk (s : St) (b : Bytes) : Prop where
  len : s.len = b.length
  chunks : s.chunks = (chunksOf b).length
  full : s.ended = false → b.length = 1024 * s.chunks
  head : s.head = (b ++ zeros 8).take 8
  tail : s.tail = lastN 65 (zeros 65 ++ b)
  stack : s.root = none → Tiles s.stack (chunksOf b) 0
  root : ∀ o, s.root = some o → s.stack = [] ∧ b ≠ [] ∧ o = rootOutput b

theorem img_reset (s : St) : ImgOk s.resetImage [] where
  len := rfl
  chunks := rfl
  full := fun _ => rfl
  head := rfl
  tail := by simp [St.resetImage, lastN, zeros]
  stack := fun _ => rfl
  root := fun o h => by simp [St.resetImage] at h

theorem nil_of_chunks {s : St} {b : Bytes} (ok : ImgOk s b) (h : s.chunks = 0) : b = [] :=
  chunksOf_eq_nil (List.eq_nil_of_length_eq_zero (ok.chunks ▸ h))

/-- The registers `absorb` writes, for a chunk that follows only full chunks. -/
theorem img_absorb {s : St} {b c : Bytes} (ok : ImgOk s b) (full : b.length = 1024 * s.chunks)
    (hc : 0 < c.length) (hc' : c.length ≤ 1024) :
    (s.absorb c).len = (b ++ c).length ∧ (s.absorb c).chunks = (chunksOf (b ++ c)).length ∧
    ((s.absorb c).ended = false → (b ++ c).length = 1024 * (s.absorb c).chunks) ∧
    (s.absorb c).head = (b ++ c ++ zeros 8).take 8 ∧
    (s.absorb c).tail = lastN 65 (zeros 65 ++ (b ++ c)) ∧
    chunksOf (b ++ c) = chunksOf b ++ [c] := by
  have ch := chunksOf_append full hc hc'
  refine ⟨by simp [St.absorb, ok.len], by simp [St.absorb, ch, ok.chunks], ?_, ?_, ?_, ch⟩
  · intro e
    simp only [St.absorb, decide_eq_false_iff_not, Nat.not_lt] at e ⊢
    simp only [List.length_append]; omega
  · simp only [St.absorb]
    split
    · rename_i h0
      rw [nil_of_chunks ok h0]; rfl
    · rename_i h0
      rw [ok.head, List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_append_of_le_length (by omega)]
  · simp only [St.absorb, ok.tail, ← List.append_assoc]
    exact lastN_append 65 _ c

theorem node_single (c : Bytes) (a : Nat) : node [c] a = chunkOutput c a := by
  rw [node.eq_1, dif_pos (by simp)]; rfl

theorem rootOutput_eq {b : Bytes} (h : b ≠ []) : rootOutput b = node (chunksOf b) 0 := by
  simp [rootOutput, chunksOf, h]

theorem img_chunkPush {s : St} {b c : Bytes} (ok : ImgOk s b) (root : s.root = none)
    (ended : s.ended = false) (hc : 0 < c.length) (hc' : c.length ≤ 1024) :
    ImgOk { s.absorb c with stack := s.stack ++ [⟨(chunkOutput c s.chunks).chain, 1⟩] } (b ++ c) := by
  obtain ⟨l, ch, f, hd, tl, cs⟩ := img_absorb ok (ok.full ended) hc hc'
  refine ⟨l, ch, f, by simpa using hd, tl, fun _ => ?_, fun o h => ?_⟩
  · rw [cs]
    have := tiles_push c s.stack (chunksOf b) 0 (ok.stack root)
    simpa [ok.chunks] using this
  · simp [St.absorb, root] at h

theorem img_chunkRoot {s : St} {b c : Bytes} (ok : ImgOk s b) (root : s.root = none)
    (zero : s.chunks = 0) (hc : 0 < c.length) (hc' : c.length ≤ 1024) :
    ImgOk { s.absorb c with root := some (chunkOutput c 0) } (b ++ c) := by
  have b0 := nil_of_chunks ok zero
  obtain ⟨l, ch, f, hd, tl, _⟩ := img_absorb ok (by rw [b0, zero]; rfl) hc hc'
  refine ⟨l, ch, f, by simpa using hd, tl, fun h => by simp at h, fun o h => ?_⟩
  simp only [Option.some.injEq] at h
  subst h b0
  have st : s.stack = [] := tiles_nil (by simpa [chunksOf] using ok.stack root)
  have ne : c ≠ [] := by intro e; subst e; simp at hc
  refine ⟨by simpa [St.absorb] using st, by simpa using ne, ?_⟩
  rw [List.nil_append, rootOutput_eq ne, chunksOf_single hc hc', node_single]

theorem img_mergePush {s : St} {b : Bytes} (ok : ImgOk s b) (root : s.root = none)
    {pre : List Entry} {l r : Entry} (st : s.stack = pre ++ [l, r]) (pow : ∃ j, l.count = 2 ^ j)
    (h1 : 1 ≤ r.count) (h2 : r.count ≤ l.count) :
    ImgOk { s with stack := pre ++ [⟨(parentOutput l.cv r.cv).chain, l.count + r.count⟩] } b :=
  ⟨ok.len, ok.chunks, ok.full, ok.head, ok.tail,
   fun _ => tiles_merge pow h1 h2 pre _ 0 (st ▸ ok.stack root), fun o h => by simp [root] at h⟩

theorem img_mergeRoot {s : St} {b : Bytes} (ok : ImgOk s b) (root : s.root = none)
    {l r : Entry} (st : s.stack = [l, r]) (pow : ∃ j, l.count = 2 ^ j)
    (h1 : 1 ≤ r.count) (h2 : r.count ≤ l.count) :
    ImgOk { s with stack := [], root := some (parentOutput l.cv r.cv) } b := by
  obtain ⟨len, eq⟩ := tiles_pair (st ▸ ok.stack root) pow h1 h2
  have ne : b ≠ [] := by
    intro e; subst e; simp [chunksOf] at len; omega
  refine ⟨ok.len, ok.chunks, ok.full, ok.head, ok.tail, fun h => by simp at h, fun o h => ?_⟩
  simp only [Option.some.injEq] at h
  exact ⟨rfl, ne, by rw [← h, eq, rootOutput_eq ne]⟩

theorem tail_eq {b : Bytes} (h : 65 ≤ b.length) : lastN 65 (zeros 65 ++ b) = b.drop (b.length - 65) := by
  unfold lastN
  generalize hz : zeros 65 = z
  have zl : z.length = 65 := by rw [← hz]; simp [zeros]
  rw [List.drop_append, List.drop_of_length_le (by simp [zl]; omega), List.nil_append,
    List.length_append, zl, show 65 + b.length - 65 - 65 = b.length - 65 by omega]

/-- A finished image is live and carries the change's address. -/
theorem live_of {s : St} {b : Bytes} {o : Output} (ok : ImgOk s b) (f : Finishable s o) :
    Live b ∧ keyOf b = s.key ∧ o = rootOutput b := by
  obtain ⟨_, _, ro⟩ := ok.root o f.root
  have l73 : 73 ≤ b.length := ok.len ▸ f.min
  have t := tail_eq (b := b) (by omega)
  have hd : s.head = b.take 8 := by
    rw [ok.head, List.take_append_of_le_length (by omega)]
  refine ⟨⟨⟨l73, ?_⟩, ?_, ?_⟩, ?_, ro⟩
  · have := f.max; rw [ok.len] at this
    simpa [maxImage, PanZk.Solana.maxData, PanZk.Solana.BankStep.maxImage] using this
  · have := f.flag
    rw [ok.tail, t, List.head?_drop] at this
    exact this
  · have := f.lamports
    rw [hd] at this
    exact this
  · have := f.key
    rw [ok.tail, t, List.drop_drop] at this
    rw [← this]; unfold keyOf; congr 1; omega


/-! ## Account changes -/

/-- A change the fold has closed: its address and its old and new images. -/
structure G where
  key : Bytes
  old : Option Bytes
  new : Option Bytes

structure G.Ok (g : G) : Prop where
  key : g.key.length = 32
  old : ∀ x, g.old = some x → Live x ∧ keyOf x = g.key
  new : ∀ x, g.new = some x → Live x ∧ keyOf x = g.key
  differ : g.old ≠ g.new

/-- The lattice contribution of closed changes at coordinate `i`. -/
def total (cs : List G) (i : Fin 1024) : Int := (cs.map fun g => latOpt g.new i - latOpt g.old i).sum

theorem total_append (cs ds : List G) (i : Fin 1024) : total (cs ++ ds) i = total cs i + total ds i := by
  simp [total, List.sum_append]

theorem increasing_snoc : ∀ (l : List Bytes) (k : Bytes), Increasing l →
    (∀ x, l.getLast? = some x → x < k) → Increasing (l ++ [k])
  | [], _, _, _ => trivial
  | [x], k, _, h => ⟨h x rfl, trivial⟩
  | x :: y :: rest, k, ⟨xy, inc⟩, h =>
    ⟨xy, increasing_snoc (y :: rest) k inc (fun z hz => h z (by simpa [List.getLast?_cons_cons] using hz))⟩

theorem increasing_append : ∀ (l m : List Bytes), Increasing l → Increasing m →
    (∀ x y, l.getLast? = some x → m.head? = some y → x < y) → Increasing (l ++ m)
  | [], _, _, hm, _ => hm
  | [x], [], _, _, _ => trivial
  | [x], y :: m, _, hm, h => ⟨h x y rfl rfl, hm⟩
  | x :: y :: rest, m, ⟨xy, inc⟩, hm, h =>
    ⟨xy, increasing_append (y :: rest) m inc hm
      (fun a b ha hb => h a b (by simpa [List.getLast?_cons_cons] using ha) hb)⟩

theorem eq_of_key : ∀ {cs : List G}, (cs.map G.key).Pairwise (· < ·) → ∀ {g g' : G}, g ∈ cs →
    g' ∈ cs → g.key = g'.key → g = g'
  | [], _, _, _, hg, _, _ => by cases hg
  | c :: rest, p, g, g', hg, hg', e => by
    rw [List.map_cons, List.pairwise_cons] at p
    have lt : ∀ h ∈ rest, c.key < h.key := fun h hh => p.1 _ (List.mem_map_of_mem hh)
    rcases List.mem_cons.1 hg with h1 | h1 <;> rcases List.mem_cons.1 hg' with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd (e ▸ lt g' h2) (List.lt_irrefl _)
    · subst h2; exact absurd (e.symm ▸ lt g h1) (List.lt_irrefl _)
    · exact eq_of_key p.2 h1 h2 e

/-- The account change of `g`, its images decoded into accounts. -/
def toChange (g : G) : PanZk.Solana.Change :=
  ⟨g.key, g.old.map SolanaStep.decode, g.new.map SolanaStep.decode⟩

theorem image_side {g : G} {f : G → Option Bytes} (side : ∀ x, f g = some x → Live x ∧ keyOf x = g.key) :
    (f g).map (fun x => PanZk.Solana.image g.key (SolanaStep.decode x)) = f g := by
  cases e : f g with
  | none => rfl
  | some x =>
    obtain ⟨live, key⟩ := side x e
    simp only [Option.map_some, ← key, SolanaStep.image_decode x live]

theorem delta_changes (cs : List G) (ok : ∀ g ∈ cs, g.Ok) :
    SolanaChain.delta (cs.map toChange) = ⟨cs.filterMap G.new, cs.filterMap G.old⟩ := by
  simp only [SolanaChain.delta, PanZk.Solana.pre, PanZk.Solana.post, List.filterMap_map]
  congr 1
  · exact SolanaStep.filterMap_congr' _ (fun g hg => by
      simp only [Function.comp_apply, toChange, PanZk.Solana.Change.post, Option.map_map]
      exact image_side (f := G.new) (ok g hg).new)
  · exact SolanaStep.filterMap_congr' _ (fun g hg => by
      simp only [Function.comp_apply, toChange, PanZk.Solana.Change.pre, Option.map_map]
      exact image_side (f := G.old) (ok g hg).old)

theorem shape_changes (cs : List G) (ok : ∀ g ∈ cs, g.Ok) (inc : Increasing (cs.map G.key))
    (n : cs.length ≤ 65536) : Bank.shape (SolanaChain.delta (cs.map toChange)) = true := by
  rw [delta_changes cs ok]
  have pw := SolanaStep.pairwise_of_increasing _ inc
  have ord : ∀ f : G → Option Bytes, (∀ g ∈ cs, ∀ x, f g = some x → keyOf x = g.key) →
      Bank.ordered (cs.filterMap f) := by
    intro f side
    unfold Bank.ordered
    rw [List.pairwise_filterMap]
    rw [List.pairwise_map] at pw
    refine pw.imp_of_mem (fun {a b} ha hb lt => ?_)
    intro x hx y hy
    show keyOf x < keyOf y
    rw [side a ha x hx, side b hb y hy]
    exact lt
  have live : ∀ f : G → Option Bytes, (∀ g ∈ cs, ∀ x, f g = some x → Live x) →
      ∀ x ∈ cs.filterMap f, Bank.valid x = true := by
    intro f hf x hx
    obtain ⟨g, hg, e⟩ := List.mem_filterMap.1 hx
    exact SolanaStep.valid_of x (hf g hg x e)
  have notin : ∀ x ∈ cs.filterMap G.new, x ∉ cs.filterMap G.old := by
    intro x hx hy
    obtain ⟨g, hg, e⟩ := List.mem_filterMap.1 hx
    obtain ⟨g', hg', e'⟩ := List.mem_filterMap.1 hy
    have same := eq_of_key pw hg hg'
      (((ok g hg).new x e).2.symm.trans ((ok g' hg').old x e').2)
    subst same
    exact (ok g hg).differ (e'.trans e.symm)
  have distinct : ((cs.filterMap G.old).map Bank.key ++ (cs.filterMap G.new).map Bank.key).eraseDups.length
      ≤ cs.length := by
    have sub : ((cs.filterMap G.old).map Bank.key ++ (cs.filterMap G.new).map Bank.key).eraseDups ⊆
        cs.map G.key := by
      intro k hk
      rw [List.mem_eraseDups, List.mem_append] at hk
      rcases hk with hk | hk
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
        obtain ⟨g, hg, e⟩ := List.mem_filterMap.1 hx
        exact List.mem_map.2 ⟨g, hg, ((ok g hg).old x e).2.symm⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
        obtain ⟨g, hg, e⟩ := List.mem_filterMap.1 hx
        exact List.mem_map.2 ⟨g, hg, ((ok g hg).new x e).2.symm⟩
    have := List.Nodup.length_le_of_subset (SolanaStep.nodup_eraseDups _) sub
    simpa using this
  unfold Bank.shape
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨ord _ (fun g hg x e => ((ok g hg).old x e).2),
    ord _ (fun g hg x e => ((ok g hg).new x e).2)⟩,
    live _ (fun g hg x e => ((ok g hg).old x e).1)⟩,
    live _ (fun g hg x e => ((ok g hg).new x e).1)⟩, fun x hx => ?_⟩, by omega⟩
  cases h : (cs.filterMap G.old).contains x
  · rfl
  · exact absurd (List.contains_iff_mem.1 h) (notin x hx)

theorem sum_side (cs : List G) (f : G → Option Bytes) (i : Fin 1024) :
    SignedDifference.sum (cs.filterMap f) (SignedDifference.value SolanaChain.L i) =
      (cs.map fun g => latOpt (f g) i).sum := by
  induction cs with
  | nil => rfl
  | cons g cs ih =>
    simp only [SignedDifference.sum] at ih ⊢
    rw [List.filterMap_cons]
    cases e : f g with
    | none => simp [latOpt, e, ih]
    | some x => simp [latOpt, e, ih, SignedDifference.value, SolanaChain.L]

theorem total_eq (cs : List G) (i : Fin 1024) :
    total cs i = (cs.map fun g => latOpt g.new i).sum - (cs.map fun g => latOpt g.old i).sum := by
  unfold total
  induction cs with
  | nil => rfl
  | cons g cs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- Adding a run's `acc` to a vector is `SolanaChain.advance` by its changes. -/
theorem advance_plus (raw acc : Raw) (cs : List G) (ok : ∀ g ∈ cs, g.Ok)
    (h : ∀ i, ((acc i).val : Int) = total cs i % 65536) :
    plus raw acc = SolanaChain.advance raw (cs.map toChange) := by
  funext i
  apply Fin.ext
  have hi := h i
  simp only [plus, Fin.val_add, SolanaChain.advance, SignedDifference.advance, SignedDifference.net,
    delta_changes cs ok, sum_side, SolanaChain.rawInt]
  rw [total_eq] at hi
  omega

/-! ## The change in progress and the run of changes -/

/-- What the registers of an open change hold: the images finished so far (`xo`, `xn`), the
sum `acc` including them, and the image in progress. -/
structure Cur (s : St) (cs : List G) : Prop where
  key : s.key.length = 32
  order : ∀ g, cs.getLast? = some g → g.key < s.key
  present : s.hasOld = true ∨ s.hasNew = true
  oldDone : s.oldDone = true → s.hasOld = true
  newDone : s.newDone = true → s.hasNew = true
  after : s.newDone = true → s.hasOld = true → s.oldDone = true
  ghosts : ∃ xo xn : Option Bytes, xo.isSome = s.oldDone ∧ xn.isSome = s.newDone ∧
    (∀ x, xo = some x → Live x ∧ keyOf x = s.key ∧ s.oldRoot = rootOutput x) ∧
    (∀ x, xn = some x → Live x ∧ keyOf x = s.key ∧ ∀ y, xo = some y → x ≠ y) ∧
    (∀ i, ((s.acc i).val : Int) = (total cs i + latOpt xn i - latOpt xo i) % 65536) ∧
    ∃ b, ImgOk s b

/-- A run of changes: closed changes `cs` with increasing addresses, `n`, `first`, `last` and
(between changes) `acc` read off them, and the change in progress. -/
def WorkInv (s : St) : Prop :=
  ∃ cs : List G, (∀ g ∈ cs, g.Ok) ∧ Increasing (cs.map G.key) ∧ cs.length = s.n ∧
    (∀ g, cs.head? = some g → s.first = g.key) ∧ (∀ g, cs.getLast? = some g → s.last = g.key) ∧
    (s.active = false → ∀ i, ((s.acc i).val : Int) = total cs i % 65536) ∧
    (s.active = true → Cur s cs)

/-- An action on the image registers keeps the run's invariant. -/
theorem work_img {s t : St} (w : WorkInv s) (act : s.active = true)
    (e : t.n = s.n ∧ t.first = s.first ∧ t.last = s.last ∧ t.acc = s.acc ∧ t.active = s.active ∧
      t.key = s.key ∧ t.hasOld = s.hasOld ∧ t.hasNew = s.hasNew ∧ t.oldDone = s.oldDone ∧
      t.newDone = s.newDone ∧ t.oldRoot = s.oldRoot)
    (img : ∀ b, ImgOk s b → ∃ b', ImgOk t b') : WorkInv t := by
  obtain ⟨en, ef, el, ea, eact, ek, eo, enw, eod, end_, er⟩ := e
  obtain ⟨cs, ok, inc, len, fst, lst, _, cur⟩ := w
  have c := cur act
  obtain ⟨xo, xn, so, sn, ho, hn, acc, b, ib⟩ := c.ghosts
  refine ⟨cs, ok, inc, len.trans en.symm, fun g h => ef ▸ fst g h, fun g h => el ▸ lst g h,
    fun h => absurd (eact.symm.trans h) (by simp [act]), fun _ => ?_⟩
  exact ⟨ek ▸ c.key, fun g h => ek ▸ c.order g h, eo ▸ enw ▸ c.present, fun h => eo ▸ c.oldDone (eod ▸ h),
    fun h => enw ▸ c.newDone (end_ ▸ h), fun h1 h2 => eod ▸ c.after (end_ ▸ h1) (eo ▸ h2),
    ⟨xo, xn, eod ▸ so, end_ ▸ sn, fun x h => ek ▸ er ▸ ho x h, fun x h => ek ▸ hn x h,
      fun i => ea ▸ acc i, img b ib⟩⟩


/-! ## Chains of banks -/

/-- `r` hashes to `h` behind some 32-byte prefix: the form of a bank hash. -/
def Opened (h : Bytes) (r : Raw) : Prop := ∃ x : Bytes, x.length = 32 ∧ h = sha256 (x ++ serialize r)

/-- A chain of `k` banks from a bank with hash `h0` (whose vector is opened from `h0` once the
chain is not empty) to a bank with hash `h`. -/
def BankInv (h0 h : Bytes) (k : Nat) : Prop :=
  ∃ (s0 s : State) (bs : List Block), bs.length = k ∧ s0.hash = h0 ∧ Chain s0 bs s ∧ s.hash = h ∧
    (k ≠ 0 → Opened h0 s0.raw)

theorem chain_nil {s t : State} (h : Chain s [] t) : s = t := by
  generalize e : ([] : List Block) = l at h
  cases h with
  | nil => rfl
  | snoc _ _ => simp at e

theorem chain_append {s m : State} {bs : List Block} (h1 : Chain s bs m) :
    ∀ {bs' : List Block} {t : State}, Chain m bs' t → Chain s (bs ++ bs') t := by
  intro bs' t h2
  induction h2 with
  | nil => simpa using h1
  | snoc _ st ih => rw [← List.append_assoc]; exact Chain.snoc ih st

theorem step_opened {p c : State} {b : Block} (st : Step p b c) : Opened c.hash c.raw :=
  ⟨sha256 (p.hash ++ PanZk.Solana.BankSlab.le64 b.signatures ++ b.last), SolanaChain.sha256_length _,
    st.hash⟩

theorem last_opened {s0 s : State} {bs : List Block} (h : Chain s0 bs s) (ne : bs ≠ []) :
    Opened s.hash s.raw := by
  cases h with
  | nil => exact absurd rfl ne
  | snoc _ st => exact step_opened st

theorem state_eq {s t : State} (h : s.hash = t.hash) (r : s.raw = t.raw) : s = t := by
  cases s; cases t; simp_all

/-! ## The invariant and its preservation -/

/-- What every state the fold reaches satisfies. -/
def Inv (s : St) : Prop :=
  (s.banks = true ∧ BankInv s.h0 s.h s.k) ∨ (s.banks = false ∧ WorkInv s)

theorem work_of {s : St} (inv : Inv s) (h : s.banks = false) : WorkInv s := by
  rcases inv with ⟨b, _⟩ | ⟨_, w⟩
  · rw [h] at b; cases b
  · exact w

theorem bank_of {s : St} (inv : Inv s) (h : s.banks = true) : BankInv s.h0 s.h s.k := by
  rcases inv with ⟨_, b⟩ | ⟨b, _⟩
  · exact b
  · rw [h] at b; cases b

theorem latOpt_some (x : Bytes) (i : Fin 1024) : latOpt (some x) i = (latticeOut (rootOutput x) i).val := rfl

theorem latOpt_none (i : Fin 1024) : latOpt none i = 0 := rfl

theorem act_inv {s t : St} (inv : Inv s) (a : Act s t) : Inv t := by
  cases a with
  | begin _ h hl tb th0 th tk =>
    refine .inl ⟨tb, ⟨h, fun _ => 0⟩, ⟨h, fun _ => 0⟩, [], tk.symm, ?_, .nil _, ?_,
      fun k => absurd tk k⟩
    · exact th0.symm
    · exact th.symm
  | openChange key o nw hb ha hk ho hord =>
    obtain ⟨cs, ok, inc, len, fst, lst, idle, _⟩ := work_of inv hb
    refine .inr ⟨hb, cs, ok, inc, len, fst, lst, fun h => by simp [St.resetImage] at h, fun _ => ?_⟩
    refine ⟨hk, fun g hg => ?_, by simpa [St.resetImage] using ho, fun h => by simp [St.resetImage] at h,
      fun h => by simp [St.resetImage] at h, fun h => by simp [St.resetImage] at h,
      ⟨none, none, rfl, rfl, by simp, by simp, fun i => ?_, [], img_reset _⟩⟩
    · rcases hord with h0 | hlt
      · rw [h0] at len; rw [List.eq_nil_of_length_eq_zero len] at hg; cases hg
      · rw [← lst g hg]; exact hlt
    · simp only [St.resetImage, latOpt_none, Int.add_zero, Int.sub_zero]
      have := idle ha i; simpa using this
  | chunkPush c hb ha hr he hc hc' =>
    refine .inr ⟨hb, work_img (work_of inv hb) ha ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun b ib => ⟨_, img_chunkPush ib hr he hc hc'⟩)⟩
  | chunkRoot c hb ha hr hz hc hc' =>
    refine .inr ⟨hb, work_img (work_of inv hb) ha ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun b ib => ⟨_, img_chunkRoot ib hr hz hc hc'⟩)⟩
  | mergePush pre l r hb ha hr st pow h1 h2 =>
    refine .inr ⟨hb, work_img (work_of inv hb) ha ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun b ib => ⟨_, img_mergePush ib hr st pow h1 h2⟩)⟩
  | mergeRoot l r hb ha hr st pow h1 h2 =>
    refine .inr ⟨hb, work_img (work_of inv hb) ha ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun b ib => ⟨_, img_mergeRoot ib hr st pow h1 h2⟩)⟩
  | finishOld o f ho hd =>
    obtain ⟨cs, ok, inc, len, fst, lst, _, cur⟩ := work_of inv f.work
    have c := cur f.active
    obtain ⟨xo, xn, so, sn, _, _, acc, b, ib⟩ := c.ghosts
    obtain ⟨live, key, ro⟩ := live_of ib f
    have xo0 : xo = none := by cases xo <;> simp_all
    have nd : s.newDone = false := by
      cases h : s.newDone
      · rfl
      · have := c.after h ho; rw [hd] at this; cases this
    have xn0 : xn = none := by cases xn <;> simp_all
    subst xo0 xn0
    refine .inr ⟨f.work, cs, ok, inc, len, fst, lst, fun h => by simp [St.resetImage, f.active] at h,
      fun _ => ⟨c.key, c.order, c.present, fun _ => ho, fun h => by simp [St.resetImage, nd] at h,
        fun h => by simp [St.resetImage, nd] at h,
        ⟨some b, none, rfl, by simp [St.resetImage, nd], fun x h => ?_, by simp,
          fun i => ?_, [], img_reset _⟩⟩⟩
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨live, key, by simp [St.resetImage, ro]⟩
    · have hi := acc i
      simp only [St.resetImage, latOpt_none, latOpt_some, Fin.val_sub, ← ro] at hi ⊢
      have := (latticeOut o i).isLt
      omega
  | finishNew o f hn hd hold =>
    obtain ⟨cs, ok, inc, len, fst, lst, _, cur⟩ := work_of inv f.work
    have c := cur f.active
    obtain ⟨xo, xn, so, sn, hxo, _, acc, b, ib⟩ := c.ghosts
    obtain ⟨live, key, ro⟩ := live_of ib f
    have xn0 : xn = none := by cases xn <;> simp_all
    subst xn0
    refine .inr ⟨f.work, cs, ok, inc, len, fst, lst, fun h => by simp [St.resetImage, f.active] at h,
      fun _ => ⟨c.key, c.order, c.present, c.oldDone, fun _ => hn, fun _ h => (hold h).1,
        ⟨xo, some b, so, rfl, hxo, fun x h => ?_, fun i => ?_, [], img_reset _⟩⟩⟩
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨live, key, fun y hy e => ?_⟩
      have od : s.hasOld = true := by
        cases h : s.hasOld
        · exfalso
          have nd : s.oldDone = false := by
            cases h' : s.oldDone
            · rfl
            · have := c.oldDone h'; rw [h] at this; cases this
          rw [hy, nd] at so; cases so
        · rfl
      exact (hold od).2 (by rw [ro, e, (hxo y hy).2.2])
    · have hi := acc i
      simp only [St.resetImage, latOpt_none, latOpt_some, Fin.val_add, ← ro] at hi ⊢
      have := (latticeOut o i).isLt
      omega
  | close hb ha hdo hdn =>
    obtain ⟨cs, ok, inc, len, fst, lst, _, cur⟩ := work_of inv hb
    have c := cur ha
    obtain ⟨xo, xn, so, sn, hxo, hxn, acc, _⟩ := c.ghosts
    have gok : (G.mk s.key xo xn).Ok := by
      refine ⟨c.key, fun x h => ⟨(hxo x h).1, (hxo x h).2.1⟩, fun x h => ⟨(hxn x h).1, (hxn x h).2.1⟩, ?_⟩
      intro e
      have e0 : xo = xn := e
      rcases c.present with o | n
      · have := hdo o; rw [this] at so
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 so
        have e' : xn = some y := e0 ▸ hy
        exact (hxn y e').2.2 y hy rfl
      · have := hdn n; rw [this] at sn
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 sn
        have e' : xo = some y := e0.symm ▸ hy
        exact (hxn y hy).2.2 y e' rfl
    refine .inr ⟨hb, cs ++ [⟨s.key, xo, xn⟩], ?_, ?_, by simp [len], ?_, ?_, fun _ i => ?_,
      fun h => by simp at h⟩
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact ok g hg
      · rw [List.mem_singleton] at hg; subst hg; exact gok
    · rw [List.map_append]
      exact increasing_snoc _ _ inc (fun x hx => by
        rw [List.getLast?_map] at hx
        obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hx
        exact c.order g hg)
    · intro g hg
      simp only [List.head?_append] at hg
      by_cases h0 : s.n = 0
      · have : cs = [] := List.eq_nil_of_length_eq_zero (len.trans h0)
        subst this
        simp at hg; subst hg; simp [h0]
      · cases hc : cs.head? with
        | none =>
          have := List.head?_eq_none_iff.1 hc; subst this; simp at len; omega
        | some h =>
          rw [hc] at hg; simp only [Option.some_or, Option.some.injEq] at hg; subst hg
          simp [h0, fst _ hc]
    · intro g hg
      rw [List.getLast?_concat] at hg
      simp only [Option.some.injEq] at hg; subst hg; rfl
    · have := acc i
      rw [total_append]
      simp only [total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢
      omega


theorem jact_inv {a b c : St} (ia : Inv a) (ib : Inv b) (j : JAct a b c) : Inv c ∨ Collision := by
  cases j with
  | concat ha hb aa ba ord cb ca cn cf cl cacc =>
    obtain ⟨csa, oka, inca, lena, fsta, lsta, idlea, _⟩ := work_of ia ha
    obtain ⟨csb, okb, incb, lenb, fstb, lstb, idleb, _⟩ := work_of ib hb
    refine .inl (.inr ⟨cb, csa ++ csb, fun g hg => ?_, ?_, by simp [cn, lena, lenb], fun g hg => ?_,
      fun g hg => ?_, fun _ i => ?_, fun h => by rw [ca] at h; cases h⟩)
    · rcases List.mem_append.1 hg with hg | hg
      · exact oka g hg
      · exact okb g hg
    · rw [List.map_append]
      refine increasing_append _ _ inca incb (fun x y hx hy => ?_)
      rw [List.getLast?_map] at hx
      rw [List.head?_map] at hy
      obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hx
      obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.1 hy
      rcases ord with h0 | h0 | lt
      · rw [List.eq_nil_of_length_eq_zero (lena.trans h0)] at hg; cases hg
      · rw [List.eq_nil_of_length_eq_zero (lenb.trans h0)] at hg'; cases hg'
      · rw [← lsta g hg, ← fstb g' hg']; exact lt
    · rw [List.head?_append] at hg
      rw [cf]
      by_cases h0 : a.n = 0
      · have : csa = [] := List.eq_nil_of_length_eq_zero (lena.trans h0)
        subst this
        simp only [List.head?_nil, Option.none_or] at hg
        simp [h0, fstb g hg]
      · cases hc : csa.head? with
        | none => have := List.head?_eq_none_iff.1 hc; subst this; simp at lena; omega
        | some h =>
          rw [hc] at hg; simp only [Option.some_or, Option.some.injEq] at hg; subst hg
          simp [h0, fsta _ hc]
    · rw [List.getLast?_append] at hg
      rw [cl]
      by_cases h0 : b.n = 0
      · have : csb = [] := List.eq_nil_of_length_eq_zero (lenb.trans h0)
        subst this
        simp only [List.getLast?_nil, Option.none_or] at hg
        simp [h0, lsta g hg]
      · cases hc : csb.getLast? with
        | none => have := List.getLast?_eq_none_iff.1 hc; subst this; simp at lenb; omega
        | some h =>
          rw [hc] at hg; simp only [Option.some_or, Option.some.injEq] at hg; subst hg
          simp [h0, lstb _ hc]
    · have x := idlea aa i
      have y := idleb ba i
      rw [cacc, total_append]
      simp only [plus, Fin.val_add]
      have := (a.acc i).isLt
      have := (b.acc i).isLt
      omega
  | close sig last inner raw ha hb ba bn hlast hinner hopen cb ch0 ch ck =>
    obtain ⟨s0, s, bs, len, h0, chain, hs, op⟩ := bank_of ia ha
    obtain ⟨csb, okb, incb, lenb, _, _, idleb, _⟩ := work_of ib hb
    have step : ∀ p : State, p.hash = a.h → p.raw = raw →
        Step p ⟨sig, last, csb.map toChange⟩ ⟨bankHash a.h sig last (plus raw b.acc), plus raw b.acc⟩ := by
      intro p ph pr
      refine ⟨shape_changes csb okb incb (by omega), hlast, ?_, ?_⟩
      · rw [pr]; exact advance_plus raw b.acc csb okb (idleb ba)
      · rw [ph]
    by_cases k0 : a.k = 0
    · have bs0 : bs = [] := List.eq_nil_of_length_eq_zero (len.trans k0)
      subst bs0
      have e := chain_nil chain
      subst e
      refine .inl (.inl ⟨cb, ⟨a.h0, raw⟩, ⟨bankHash a.h sig last (plus raw b.acc), plus raw b.acc⟩,
        [] ++ [⟨sig, last, csb.map toChange⟩], by simp [ck, k0],
        ch0.symm, Chain.snoc (.nil _) (step _ (h0.symm.trans hs) rfl), ch.symm, fun _ => ?_⟩)
      refine ⟨inner, hinner, ?_⟩
      rw [ch0, ← h0, hs]; exact hopen.symm
    · obtain ⟨x, xl, hx⟩ := last_opened chain (by intro e; rw [e] at len; exact k0 len.symm)
      rcases SolanaChain.open_binds (hinner.trans xl.symm) (hopen.trans (hs.symm.trans hx)) with
        ⟨_, r⟩ | col
      · refine .inl (.inl ⟨cb, s0, _, bs ++ [⟨sig, last, csb.map toChange⟩], by simp [len, ck],
          h0.trans ch0.symm, Chain.snoc chain (step s hs r.symm), ch.symm, fun _ => ch0 ▸ op k0⟩)
      · exact .inr col
  | chain ha hb hab cb ch0 ch ck =>
    obtain ⟨s0, s, bs, len, h0, chainA, hs, opA⟩ := bank_of ia ha
    obtain ⟨t0, t, bs', len', h0', chainB, ht, opB⟩ := bank_of ib hb
    by_cases kb : b.k = 0
    · have bs0 : bs' = [] := List.eq_nil_of_length_eq_zero (len'.trans kb)
      subst bs0
      have e := chain_nil chainB
      subst e
      exact .inl (.inl ⟨cb, s0, s, bs, by simp [ck, kb, len], h0.trans ch0.symm, chainA,
        by rw [hs, ch, ← ht, h0', hab], fun k => ch0 ▸ opA (by rw [ck, kb] at k; simpa using k)⟩)
    · by_cases ka : a.k = 0
      · have bs0 : bs = [] := List.eq_nil_of_length_eq_zero (len.trans ka)
        subst bs0
        have e := chain_nil chainA
        subst e
        exact .inl (.inl ⟨cb, t0, t, bs', by simp [ck, ka, len'],
          by rw [h0', ← hab, ← hs, h0, ch0], chainB, by rw [ht, ch],
          fun _ => by rw [ch0, ← h0, hs, hab]; exact opB kb⟩)
      · obtain ⟨x, xl, hx⟩ := last_opened chainA (by intro e; rw [e] at len; exact ka len.symm)
        obtain ⟨y, yl, hy⟩ := opB kb
        rcases SolanaChain.open_binds (xl.trans yl.symm) (hx.symm.trans (hs.trans (hab.trans hy))) with
          ⟨_, r⟩ | col
        · have e : s = t0 := state_eq (hs.trans (hab.trans h0'.symm)) r
          subst e
          exact .inl (.inl ⟨cb, s0, t, bs ++ bs', by simp [ck, len, len'], h0.trans ch0.symm,
            chain_append chainA chainB, by rw [ht, ch], fun _ => ch0 ▸ opA ka⟩)
        · exact .inr col

theorem acts_inv {s t : St} (inv : Inv s) (h : Acts s t) : Inv t := by
  induction h with
  | refl => exact inv
  | cons a _ ih => exact ih (act_inv inv a)

/-! ## The fold -/

/-- **A tree of fold applications reaches only states satisfying `Inv`, or exhibits a SHA-256
collision.** `R` and `J` are the relations a Step and a Join application register; every state
they produce has `n` words, as every start does. The hypotheses `hR` and `hJ` are the soundness
theorems of the fixed circuits (`stepCircuit_acts`, `joinCircuit_jact`, whose left input is a
state of `n` words); `st` holds of the starts the registration admits: for the all-zero start by
`inv_zero`. -/
theorem fold_sound {R : List Word → List Word → List Word → Prop}
    {J : List Word → List Word → List Word → List Word → Prop} {n : Nat}
    (hR : ∀ s x t, R s x t → Acts (dec s) (dec t))
    (hJ : ∀ l r x t, l.length = n → J l r x t → JAct (dec l) (dec r) (dec t))
    (lenR : ∀ s x t, R s x t → t.length = n) (lenJ : ∀ l r x t, J l r x t → t.length = n)
    {St : List Word → Prop} (st : ∀ s, St s → Inv (dec s) ∧ s.length = n)
    {log : PanZk.Zkvm.CycleSound.Log} {fin : List Word}
    (run : PanZk.Zkvm.CycleSound.Run R J St log fin) :
    fin.length = n ∧ (Inv (dec fin) ∨ Collision) := by
  induction run with
  | leaf h => exact ⟨(st _ h).2, .inl (st _ h).1⟩
  | step _ rel ih =>
    exact ⟨lenR _ _ _ rel, ih.2.elim (fun i => .inl (acts_inv i (hR _ _ _ rel))) .inr⟩
  | join _ _ rel ihl ihr =>
    refine ⟨lenJ _ _ _ _ rel, ?_⟩
    rcases ihl.2 with a | c
    · rcases ihr.2 with b | c
      · exact jact_inv a b (hJ _ _ _ _ ihl.1 rel)
      · exact .inr c
    · exact .inr c

/-- The start: all state words zero is a run of no changes. -/
theorem inv_zero (w : List Word) (hz : ∀ i, w.getD i 0 = 0) : Inv (dec w) := by
  have wz : ∀ i, wd w i = 0 := hz
  have b : (dec w).banks = false := by show (wd w tagAt).getLsbD 0 = false; rw [wz]; rfl
  have act : (dec w).active = false := by show (wd w activeAt).getLsbD 0 = false; rw [wz]; rfl
  refine .inr ⟨b, [], by simp, trivial, ?_, by simp, by simp, fun _ i => ?_, fun h => ?_⟩
  · show 0 = (wd w nAt).toNat; rw [wz]; rfl
  · show (((wd w (accAt + i.val)).toNat % 65536 : Nat) : Int) = total [] i % 65536
    rw [wz]; rfl
  · rw [act] at h; cases h

/-- **What a folded chain of banks proves.** A reached state that is a chain of `k ≥ 1` banks
from `h0` to `h` is a `SolanaChain.Receipt` from any checkpoint holding `h0` to `h`, of exactly
`k` blocks. -/
theorem receipt_of {s : St} (inv : Inv s) (hb : s.banks = true) (hk : s.k ≠ 0)
    (cp : SolanaChain.Checkpoint) (hcp : cp.bank = s.h0) :
    ∃ bs : List Block, bs.length = s.k ∧ SolanaChain.Receipt cp bs s.h := by
  obtain ⟨s0, t, bs, len, h0, chain, ht, op⟩ := bank_of inv hb
  obtain ⟨x, xl, hx⟩ := op hk
  exact ⟨bs, len, s0, t, ⟨h0.trans hcp.symm, x, xl, hcp.trans hx⟩, chain, ht⟩

#assert_std_axioms fold_sound receipt_of inv_zero

end Dreggference.Finality.SolanaFold
