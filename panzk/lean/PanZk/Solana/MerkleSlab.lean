import PanZk.Solana.Poh
import PanZk.Passkey.Sha256ArxChain
import Dsig.Compiler.SlabCallChain

/-!
# The Merkle root of an entry's signatures, in circuit

`Poh.hashTransactions` is the root of `solana-merkle-tree`'s tree over an entry's signatures: a
leaf is `sha256 (0 :: sig)`, a node `sha256 (1 :: (l ++ r))`, the last node of an odd level is
paired with itself. Both preimages are 65 bytes, a prefix byte and sixteen 32-bit words (a 64-byte
signature, or two 32-byte children), so every hash of the tree has one shape: two SHA-256
compressions whose seventeen message words are the sixteen source words shifted right by one byte,

* `M 0 = (pre << 24) ⊕ (X 0 >> 8)`, `M j = (X (j - 1) << 24) ⊕ (X j >> 8)` for `j < 16`,
* `M 16 = (X 15 << 24) ⊕ 0x00800000`, the last byte and the padding's `0x80`,

and the constant words `0, …, 0, 520` (the bit length) after them. `tmpl pre` is these seventeen
linear rows over a template's codes (sources `0 .. 15`, message words `16 .. 32`). The right shift
is the per-half `srl32`, so the rows read only the low halves of their sources, and a compression's
output words, whose high halves the add-rotate-xor relation leaves free, can be sources directly.
`tmpl_sound`: a valuation satisfying the rows holds the two blocks of `sha256 (pre :: X)`.

## The region

The region at word `b` lays the tree over `n` signatures out from word `b`: ten constant words (the initial
hash value, a zero, `520`), the signatures (`sigW`, sixteen words each), then per hash `g` of the
tree (leaves first, then each level, `off n k` the first hash of level `k`, `lvl n k` its size) its
sixteen first-block message words (`msgW`, stride 16), its seventeenth (`m16W`, stride 1), the
first compression's output (`midW`, stride 8) and the hash (`outW`, stride 8). All first-block
compressions are one strided family (`famA`), all second-block compressions another (`famB`),
whatever `n`. The rows are uniform row blocks of `tmpl`: the leaves one block reading the
signatures at stride 16, each level one block reading the previous level's hashes in pairs at
stride 16 and, when that level is odd, a one-instance block reading its last hash twice.

`region_sound`: on every trace satisfying the region's rows, blocks and families, the eight words
`rootW b n` hold `Poh.merkleRoot` of the `n` signatures the signature words spell (`sigs`); for
`n = 0` they are the zero word, `Hash::default()`. `region_rows_bounded`, `region_families_wf`:
every word the region's rows, blocks and compressions name is below `b + size n`, and `rootW_lt`
the root's. `PohSlab.segCircuit` places the region after a segment's mixin step. Counts: `tot n` hashes, `2 tot n` compressions in two families,
`1 + depth n + (odd levels)` row blocks; no signatures need neither blocks nor
families.
-/

namespace PanZk.Solana.MerkleSlab

open PanZk.Solana.Poh
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets
open Dsig.Compiler.SlabCall (CallBlock Family arxCo portWord)
open Dsig.Compiler.SlabArx (low)
open Dsig.Emit.RealCrypto (sha256Compress shaH0)
open PanZk.Passkey (sha256 digestBytes)
open PanZk.Passkey.Sha256Slab (u wd u_ofNat u_xor shr shr_u)
open PanZk.Passkey.Sha256Words
open PanZk.Passkey.Sha256ArxChain (ShaSat inst inst_sound)

set_option autoImplicit false

/-! ## Rows and instances shared with `PohSlab` -/

/-- `word = v`. -/
def pinRow (word : Nat) (v : UInt32) : SlabAndRow :=
  SlabAndRow.eqLin (wd word) (SlabLin.const (BitVec.ofNat 64 v.toNat))

theorem pinRow_u {w : Nat → BitVec 64} {i : Nat} {v : UInt32} (h : (pinRow i v).Sat w) : u (w i) = v := by
  have e := (eqLin_sat_iff w _ _).1 h
  rw [eval_word, eval_const] at e
  rw [e, u_ofNat, UInt32.ofNat_toNat]

theorem pinRow_bounded {n i : Nat} {v : UInt32} (h : i < n) : (pinRow i v).Bounded n := by
  refine ⟨fun t ht => by simp [pinRow, SlabAndRow.eqLin, SlabLin.zero] at ht,
    fun t ht => by simp [pinRow, SlabAndRow.eqLin, SlabLin.zero] at ht, fun t ht => ?_⟩
  simp [pinRow, SlabAndRow.eqLin, SlabLin.xor, SlabLin.word, SlabLin.const, wd] at ht
  rw [ht]
  exact h

theorem shaSat_of_rel {w : Nat → BitVec 64} {x : List Nat × List Nat}
    (h : (arxCo 32 Dsig.Curves.Sha256Arx.prog).Rel (x.1.map w) (x.2.map w)) : ShaSat w x := by
  have e : ∀ l : List Nat, (l.map w).map (·.setWidth 32) = l.map (low 32 w) := fun l => by
    simp [low, List.map_map, Function.comp_def]
  unfold ShaSat
  rw [← e, ← e]
  exact h

theorem inst_words {hv mw : Nat → Nat} {ob n : Nat} (hh : ∀ i, i < 8 → hv i < n)
    (hm : ∀ j, j < 16 → mw j < n) (ho : ob + 8 ≤ n) :
    ∀ i ∈ (inst hv mw ob).1 ++ (inst hv mw ob).2, i < n := by
  intro i hi
  simp only [inst, List.mem_append, List.mem_map, List.mem_range] at hi
  rcases hi with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
  · exact hh j hj
  · exact hm j hj
  · omega

/-- The 32 bytes the words `f 0 .. f 7` carry, low halves big-endian. -/
def wordBytes (w : Nat → BitVec 64) (f : Nat → Nat) : Bytes :=
  digestBytes (Vector.ofFn fun i : Fin 8 => u (w (f i.val)))

theorem wordBytes_stream (w : Nat → BitVec 64) (f : Nat → Nat) :
    wordBytes w f = stream (fun i => u (w (f i))) 8 := by
  rw [wordBytes, digestBytes_stream]
  exact stream_congr 8 fun i hi => by simp [vget, hi]

theorem wordBytes_digest (w : Nat → BitVec 64) (f : Nat → Nat) (H : Vector UInt32 8)
    (h : ∀ (i : Nat) (hi : i < 8), u (w (f i)) = H[i]) : wordBytes w f = digestBytes H := by
  rw [wordBytes]
  congr 1
  exact Vector.ext fun i hi => by simp [h i hi]

/-- A uniform row block names words below `n` when every affine reference does in every
instance. -/
theorem block_bounded {blk : UniformRowBlock} {n : Nat}
    (h : ∀ off stride, BlockRef.affine off stride ∈ blk.refs → ∀ r, r < blk.count → off + r * stride < n) :
    ∀ row ∈ blk.unrollAnd, row.Bounded n := by
  intro row hrow
  obtain ⟨r, hr, hrow⟩ := List.mem_flatMap.1 hrow
  obtain ⟨row0, -, rfl⟩ := List.mem_map.1 hrow
  have lin : ∀ l : SlabLin, (blk.instLin r l).Bounded n := by
    intro l t ht
    obtain ⟨t0, -, ht⟩ := List.mem_filterMap.1 ht
    unfold UniformRowBlock.termWord at ht
    split at ht
    · rename_i off stride e
      cases ht
      exact h off stride (List.mem_of_getElem? e) r (List.mem_range.1 hr)
    · cases ht
  exact ⟨lin _, lin _, lin _⟩

/-! ## The tree's shape -/

/-- The size of the level above a level of `m` nodes. -/
def up (m : Nat) : Nat := (m + 1) / 2

/-- Level `k` of a tree over `n` leaves has `lvl n k` nodes. -/
def lvl (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => up (lvl n k)

theorem lvl_succ (n k : Nat) : lvl n (k + 1) = (lvl n k + 1) / 2 := rfl

theorem lvl_shift (n : Nat) : ∀ k, lvl n (k + 1) = lvl (up n) k
  | 0 => rfl
  | k + 1 => by rw [lvl, lvl_shift n k]; rfl

/-- The levels above the leaves: halvings until one node is left. -/
def depth (n : Nat) : Nat := if n ≤ 1 then 0 else depth (up n) + 1
termination_by n
decreasing_by unfold up; omega

theorem depth_lvl : ∀ n, 1 ≤ n → lvl n (depth n) = 1 ∧ ∀ k, k < depth n → 2 ≤ lvl n k := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro hn
  rw [depth]
  by_cases h : n ≤ 1
  · simp only [h, ↓reduceIte]
    exact ⟨by show n = 1; omega, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  · simp only [h, ↓reduceIte]
    obtain ⟨top, below⟩ := ih (up n) (by unfold up; omega) (by unfold up; omega)
    refine ⟨by rw [lvl_shift]; exact top, fun k hk => ?_⟩
    cases k with
    | zero => show 2 ≤ n; omega
    | succ k =>
      rw [lvl_shift]
      exact below k (by omega)

/-- The first hash of level `k`: the sizes of the levels below it. -/
def off (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => off n k + lvl n k

theorem off_mono (n : Nat) {k k' : Nat} (h : k ≤ k') : off n k ≤ off n k' := by
  induction k' with
  | zero => obtain rfl := Nat.le_zero.1 h; exact Nat.le_refl _
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k' + 1) with hk | hk
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · obtain rfl : k = k' + 1 := by omega
      exact Nat.le_refl _

/-- The hashes of the tree over `n` leaves. -/
def tot (n : Nat) : Nat := off n (depth n + 1)

/-! ## The tree as the specification computes it -/

/-- `k` levels up from `l`. -/
def levels (l : List Bytes) : Nat → List Bytes
  | 0 => l
  | k + 1 => level (levels l k)

theorem levels_shift (l : List Bytes) : ∀ k, levels l (k + 1) = levels (level l) k
  | 0 => rfl
  | k + 1 => by rw [levels, levels_shift l k]; rfl

theorem length_levels (l : List Bytes) : ∀ k, (levels l k).length = lvl l.length k
  | 0 => rfl
  | k + 1 => by rw [levels, level_length, length_levels l k]; rfl

theorem root_levels : ∀ (n : Nat) (l : List Bytes), l.length = n → root l = (levels l (depth n)).headD zeroHash := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro l hl
  rw [root, depth]
  by_cases h : n ≤ 1
  · simp only [hl, h, ↓reduceDIte, ↓reduceIte]
    rfl
  · simp only [hl, h, ↓reduceDIte, ↓reduceIte, levels_shift]
    exact ih (up n) (by unfold up; omega) (level l) (by rw [level_length, hl]; rfl)

theorem level_pair : ∀ (l : List Bytes) (j : Nat), 2 * j + 1 < l.length →
    (level l).getD j [] = nodeHash (l.getD (2 * j) []) (l.getD (2 * j + 1) [])
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: rest, 0, _ => by simp [level]
  | a :: b :: rest, j + 1, h => by
    simp only [level, List.getD_cons_succ, show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
    exact level_pair rest j (by simp at h; omega)

theorem level_last : ∀ (l : List Bytes) (j : Nat), l.length = 2 * j + 1 →
    (level l).getD j [] = nodeHash (l.getD (2 * j) []) (l.getD (2 * j) [])
  | [], _, h => by simp at h
  | [a], 0, _ => by simp [level]
  | [_], _ + 1, h => by simp at h
  | _ :: _ :: _, 0, h => by simp at h
  | a :: b :: rest, j + 1, h => by
    simp only [level, List.getD_cons_succ, show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
    exact level_last rest j (by simp at h; omega)

/-! ## One hash: seventeen shifted words -/

def sll24 (i : Nat) : SlabLin := SlabLin.shift i (.sll 24)

theorem u_sll (x : BitVec 64) : u (x <<< 24) = u x <<< 24 := by
  apply UInt32.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [u, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_ofBitVec, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft]
  simp [hi, show i < 64 by omega]

theorem sll24_u (w : Nat → BitVec 64) (i : Nat) : u ((sll24 i).eval w) = u (w i) <<< 24 := by
  rw [sll24, eval_shift, eval_sll 24 _ (by decide)]
  exact u_sll (w i)

/-- **The bytes of a shifted word**: byte `0` of `(a << 24) ⊕ (b >> 8)` is the last byte of `a`,
bytes `1 .. 3` are the first three of `b`. -/
theorem beByte_shift (a b : UInt32) (k : Nat) (hk : k < 4) :
    beByte ((a <<< 24) ^^^ (b >>> 8)) k = if k = 0 then beByte a 3 else beByte b (k - 1) := by
  apply u8_ext
  intro i hi
  rw [beByte_bit _ k i hk hi]
  obtain h | h | h | h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals subst h
  all_goals simp only [Nat.reduceSub, Nat.reduceEqDiff, ↓reduceIte]
  all_goals rw [beByte_bit _ _ i (by decide) hi]
  all_goals simp only [UInt32.toBitVec_xor, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    BitVec.getLsbD_xor]
  all_goals simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  · simp [show 24 + i < 32 by omega, BitVec.getLsbD_of_ge b.toBitVec (8 + (24 + i)) (by omega)]
  · simp [show 16 + i < 24 by omega, show 8 + (16 + i) = 24 + i by omega]
  · simp [show 8 + i < 24 by omega, show 8 + (8 + i) = 16 + i by omega]
  · simp [show i < 24 by omega]

theorem beByte_pre (x : UInt8) : beByte x.toUInt32 3 = x := by
  have := x.toNat_lt
  simp only [beByte, UInt8.toNat_toUInt32]
  rw [Nat.mod_eq_of_lt (by omega), UInt8.ofNat_toNat]

/-- Message word `j < 17` of a hash with prefix byte `pre`. -/
def tmplLin (pre : UInt8) (j : Nat) : SlabLin :=
  if j = 0 then (SlabLin.const (BitVec.ofNat 64 pre.toNat <<< 24)).xor (shr 0 8)
  else if j = 16 then (sll24 15).xor (SlabLin.const 0x800000#64)
  else (sll24 (j - 1)).xor (shr j 8)

/-- **The template of one hash**: codes `0 .. 15` its sources, `16 + j` its message word `j`. -/
def tmpl (pre : UInt8) : List SlabAndRow :=
  (List.range 17).map fun j => SlabAndRow.eqLin (wd (16 + j)) (tmplLin pre j)

/-- The high part of message word `j`. -/
def hiW (pre : UInt8) (v : Nat → BitVec 64) (j : Nat) : UInt32 :=
  if j = 0 then pre.toUInt32 else u (v (j - 1))

/-- The low part of message word `j`. -/
def loW (v : Nat → BitVec 64) (j : Nat) : UInt32 := if j = 16 then 0x80000000 else u (v j)

theorem tmplLin_u (pre : UInt8) (v : Nat → BitVec 64) (j : Nat) :
    u ((tmplLin pre j).eval v) = (hiW pre v j <<< 24) ^^^ (loW v j >>> 8) := by
  unfold tmplLin hiW loW
  by_cases j0 : j = 0
  · subst j0
    simp only [↓reduceIte, eval_xor, eval_const, u_xor, u_sll, u_ofNat, shr_u _ _ _ (by decide : 8 < 32)]
    congr 2
    exact UInt32.toNat.inj (by simp)
  · by_cases j16 : j = 16
    · subst j16
      simp only [↓reduceIte, eval_xor, eval_const, u_xor, sll24_u, Nat.reduceEqDiff, Nat.reduceSub]
      rfl
    · simp only [j0, j16, ↓reduceIte, eval_xor, u_xor, sll24_u, shr_u _ _ _ (by decide : 8 < 32)]
      rfl

/-- The 32 message words of the two blocks: the seventeen at codes `16 ..`, then the padding's
zeros and bit length `520`. -/
def msg32 (v : Nat → BitVec 64) (j : Nat) : UInt32 :=
  if j < 17 then u (v (16 + j)) else if j = 31 then 520 else 0

theorem pad_tail : ∀ p, p < 128 → 68 ≤ p →
    beByte (if p / 4 = 31 then 520 else 0) (p % 4) = padByte 65 2 p := by decide

theorem pad_head : ∀ p, p < 68 → 65 ≤ p → beByte 0x80000000 (p % 4 - 1) = padByte 65 2 p := by decide

/-- **One hash in the template**: a valuation satisfying `tmpl pre` holds in its message words the
two blocks of `sha256 (pre :: X)`, `X` the sixteen source words' bytes. -/
theorem tmpl_sound (pre : UInt8) (v : Nat → BitVec 64) (h : ∀ r ∈ tmpl pre, r.Sat v) :
    sha256 (pre :: stream (fun m => u (v m)) 16) = digestBytes (iterW (msg32 v) 2 shaH0) := by
  have hw : ∀ j, j < 17 → u (v (16 + j)) = (hiW pre v j <<< 24) ^^^ (loW v j >>> 8) := by
    intro j hj
    have e := (eqLin_sat_iff v _ _).1 (h _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
    rw [eval_word] at e
    rw [e, tmplLin_u]
  have byte : ∀ q, q < 68 → (stream (msg32 v) 32).getD q 0 =
      if q % 4 = 0 then beByte (hiW pre v (q / 4)) 3 else beByte (loW v (q / 4)) (q % 4 - 1) := by
    intro q hq
    rw [stream_getD _ _ q (by omega), msg32]
    simp only [show q / 4 < 17 by omega, ↓reduceIte]
    rw [hw _ (by omega), beByte_shift _ _ _ (Nat.mod_lt _ (by decide))]
  have take : (stream (msg32 v) 32).take 65 = pre :: stream (fun m => u (v m)) 16 := by
    apply list_ext_getD (by simp [length_stream])
    intro q hq
    simp only [List.length_take, length_stream] at hq
    rw [getD_take _ _ _ (by omega), byte q (by omega)]
    rcases q with _ | q
    · simp [hiW, beByte_pre]
    · rw [List.getD_cons_succ, stream_getD _ _ q (by omega)]
      by_cases m : (q + 1) % 4 = 0
      · simp only [m, ↓reduceIte, hiW, show (q + 1) / 4 ≠ 0 by omega]
        rw [show (q + 1) / 4 - 1 = q / 4 by omega, show q % 4 = 3 by omega]
      · simp only [m, ↓reduceIte, loW, show (q + 1) / 4 ≠ 16 by omega]
        rw [show (q + 1) / 4 = q / 4 by omega, show (q + 1) % 4 - 1 = q % 4 by omega]
  have pad : ∀ p, 65 ≤ p → p < 64 * 2 → (stream (msg32 v) (16 * 2)).getD p 0 = padByte 65 2 p := by
    intro p h1 h2
    by_cases lo : p < 68
    · rw [byte p lo]
      simp only [show p % 4 ≠ 0 by omega, ↓reduceIte, loW, show p / 4 = 16 by omega]
      exact pad_head p lo h1
    · rw [stream_getD _ _ p (by omega), msg32]
      simp only [show ¬ p / 4 < 17 by omega, ↓reduceIte]
      exact pad_tail p h2 (by omega)
  rw [← take]
  exact sha256_of_stream (msg32 v) 65 2 rfl pad

theorem iterW_congr : ∀ (k : Nat) (f g : Nat → UInt32) (H : Vector UInt32 8), (∀ j, j < 16 * k → f j = g j) →
    iterW f k H = iterW g k H
  | 0, _, _, _, _ => rfl
  | k + 1, f, g, H, h => by
    simp only [iterW]
    rw [show (Vector.ofFn fun i : Fin 16 => f i.val) = Vector.ofFn fun i : Fin 16 => g i.val from
      Vector.ext fun i hi => by simp [h i (by omega)]]
    exact iterW_congr k _ _ _ fun j hj => h _ (by omega)

/-! ## The region's words -/

/-- The initial hash value. -/
def ivM (b i : Nat) : Nat := b + i
/-- A zero word: the padding's zeros, and the root of no signatures. -/
def zeroM (b : Nat) : Nat := b + 8
/-- The bit length of a 65-byte message, `520`. -/
def lenM (b : Nat) : Nat := b + 9
/-- Word `k` of signature `i`. -/
def sigW (b i k : Nat) : Nat := b + 10 + 16 * i + k
/-- First-block message word `j` of hash `g`. -/
def msgW (b n g j : Nat) : Nat := b + 10 + 16 * n + 16 * g + j
/-- Message word 16 of hash `g`. -/
def m16W (b n g : Nat) : Nat := b + 10 + 16 * n + 16 * tot n + g
/-- The first compression's output of hash `g`. -/
def midW (b n g i : Nat) : Nat := b + 10 + 16 * n + 17 * tot n + 8 * g + i
/-- Hash `g`. -/
def outW (b n g i : Nat) : Nat := b + 10 + 16 * n + 25 * tot n + 8 * g + i

/-- The words of the region. -/
def size (n : Nat) : Nat := 10 + 16 * n + 33 * tot n

/-- The root's words: the last hash, or the zero word for no signatures. -/
def rootW (b n i : Nat) : Nat := if n = 0 then zeroM b else outW b n (off n (depth n)) i

def pinRows (b : Nat) : List SlabAndRow :=
  (List.range 8).map (fun i => pinRow (ivM b i) (vget shaH0 i)) ++ [pinRow (zeroM b) 0, pinRow (lenM b) 520]

/-- Signature `i` as the trace's words spell it. -/
def sigBytes (w : Nat → BitVec 64) (b i : Nat) : Bytes := stream (fun k => u (w (sigW b i k))) 16

def sigs (w : Nat → BitVec 64) (b n : Nat) : List Bytes := (List.range n).map (sigBytes w b)

/-! ## Blocks and families -/

/-- `count` hashes with prefix `pre` from hash `g0`, instance `r`'s sources at `x m` (`r` times
its stride on). -/
def hashBlock (pre : UInt8) (count : Nat) (x : Nat → BlockRef) (b n g0 : Nat) : UniformRowBlock :=
  ⟨count, 0, (List.range 16).map x ++ (List.range 16).map (fun j => .affine (msgW b n g0 j) 16) ++
    [.affine (m16W b n g0) 1], tmpl pre, []⟩

/-- The leaves: hash `i` of signature `i`. -/
def leafBlock (b n : Nat) : UniformRowBlock := hashBlock 0 n (fun m => .affine (sigW b 0 m) 16) b n 0

/-- The pairs of level `k`: node `j` of level `k + 1` of hashes `2 j`, `2 j + 1` of level `k`. -/
def pairBlock (b n k : Nat) : UniformRowBlock :=
  hashBlock 1 (lvl n k / 2) (fun m => .affine (outW b n (off n k) 0 + m) 16) b n (off n (k + 1))

/-- The last node of level `k + 1` over an odd level `k`: its last hash twice. -/
def dupBlock (b n k : Nat) : UniformRowBlock :=
  hashBlock 1 1 (fun m => .affine (outW b n (off n k + lvl n k - 1) (m % 8)) 0) b n (off n (k + 1) + lvl n k / 2)

def levelBlocks (b n k : Nat) : List UniformRowBlock :=
  pairBlock b n k :: (if lvl n k % 2 = 1 then [dupBlock b n k] else [])

/-- The region's row blocks; none for no signatures. -/
def blocks (b n : Nat) : List UniformRowBlock :=
  if n = 0 then [] else leafBlock b n :: (List.range (depth n)).flatMap (levelBlocks b n)

/-- Message word `j` of hash `g`'s second block. -/
def bWord (b n g j : Nat) : Nat := if j = 0 then m16W b n g else if j = 15 then lenM b else zeroM b

def instA (b n g : Nat) : List Nat × List Nat := inst (ivM b) (msgW b n g) (midW b n g 0)
def instB (b n g : Nat) : List Nat × List Nat := inst (midW b n g) (bWord b n g) (outW b n g 0)

/-- Every hash's first compression. -/
def famA (b n : Nat) : Family :=
  ⟨tot n, (List.range 8).map (fun i => (ivM b i, 0)) ++ (List.range 16).map (fun j => (msgW b n 0 j, 16)),
    (List.range 8).map fun i => (midW b n 0 i, 8)⟩

/-- Every hash's second compression. -/
def famB (b n : Nat) : Family :=
  ⟨tot n, (List.range 8).map (fun i => (midW b n 0 i, 8)) ++ (List.range 16).map (fun j =>
      if j = 0 then (m16W b n 0, 1) else if j = 15 then (lenM b, 0) else (zeroM b, 0)),
    (List.range 8).map fun i => (outW b n 0 i, 8)⟩

/-- The region's compression families; none for no signatures. -/
def families (b n : Nat) : List Family := if n = 0 then [] else [famA b n, famB b n]

theorem famA_words (b n g : Nat) : (famA b n).inWords g = (instA b n g).1 ∧ (famA b n).outWords g = (instA b n g).2 := by
  constructor
  · simp only [famA, Family.inWords, instA, inst, List.map_append, List.map_map]
    congr 1
    all_goals exact List.map_congr_left fun j _ => by simp only [Function.comp_apply, portWord, msgW]; omega
  · simp only [famA, Family.outWords, instA, inst, List.map_map]
    exact List.map_congr_left fun i _ => by simp only [Function.comp_apply, portWord, midW]; omega

theorem famB_words (b n g : Nat) : (famB b n).inWords g = (instB b n g).1 ∧ (famB b n).outWords g = (instB b n g).2 := by
  constructor
  · simp only [famB, Family.inWords, instB, inst, List.map_append, List.map_map]
    congr 1
    · exact List.map_congr_left fun i _ => by simp only [Function.comp_apply, portWord, midW]; omega
    · refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, bWord]
      split
      · simp [portWord, m16W]
      · split <;> simp [portWord]
  · simp only [famB, Family.outWords, instB, inst, List.map_map]
    exact List.map_congr_left fun i _ => by simp only [Function.comp_apply, portWord, outW]; omega

/-! ## Soundness -/

/-- The region's rows, blocks and compressions hold of `w`. -/
structure Holds (w : Nat → BitVec 64) (b n : Nat) : Prop where
  pins : ∀ r ∈ pinRows b, r.Sat w
  rows : ∀ blk ∈ blocks b n, ∀ r ∈ blk.unrollAnd, r.Sat w
  comps : ∀ g, g < tot n → ShaSat w (instA b n g) ∧ ShaSat w (instB b n g)

/-- A satisfied call block over the region's families gives every compression. -/
theorem comps_of_call {w : Nat → BitVec 64} {b n : Nat} {fs : List Family}
    (h : CallBlock.Sat ⟨arxCo 32 Dsig.Curves.Sha256Arx.prog, fs⟩ w) (hf : ∀ f ∈ families b n, f ∈ fs) :
    ∀ g, g < tot n → ShaSat w (instA b n g) ∧ ShaSat w (instB b n g) := by
  intro g hg
  have n0 : n ≠ 0 := by
    rintro rfl
    have d : depth 0 = 0 := by rw [depth]; simp
    simp [tot, d, off, lvl] at hg
  have a := h (famA b n) (hf _ (by simp [families, n0])) g hg
  have c := h (famB b n) (hf _ (by simp [families, n0])) g hg
  rw [(famA_words b n g).1, (famA_words b n g).2] at a
  rw [(famB_words b n g).1, (famB_words b n g).2] at c
  exact ⟨shaSat_of_rel a, shaSat_of_rel c⟩

theorem pins_u {w : Nat → BitVec 64} {b : Nat} (h : ∀ r ∈ pinRows b, r.Sat w) :
    (∀ (i : Nat) (hi : i < 8), u (w (ivM b i)) = shaH0[i]) ∧ u (w (zeroM b)) = 0 ∧ u (w (lenM b)) = 520 := by
  refine ⟨fun i hi => ?_, pinRow_u (h _ (by simp [pinRows])), pinRow_u (h _ (by simp [pinRows]))⟩
  rw [pinRow_u (h _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)))]
  simp [vget, hi]

/-- The 32 message words of hash `g`'s two blocks. -/
def hashMsg (w : Nat → BitVec 64) (b n g j : Nat) : UInt32 :=
  if j < 16 then u (w (msgW b n g j)) else if j = 16 then u (w (m16W b n g)) else if j = 31 then 520 else 0

/-- **Hash `g`'s compressions**: its words hold the two blocks' compression of its message words. -/
theorem hash_comp {w : Nat → BitVec 64} {b n g : Nat} (pins : ∀ r ∈ pinRows b, r.Sat w)
    (hA : ShaSat w (instA b n g)) (hB : ShaSat w (instB b n g)) :
    wordBytes w (outW b n g) = digestBytes (iterW (hashMsg w b n g) 2 shaH0) := by
  obtain ⟨iv, z, l⟩ := pins_u pins
  have o1 := inst_sound w _ _ _ hA shaH0 (fun i hi => by rw [iv i hi])
  have o2 := inst_sound w _ _ _ hB (sha256Compress shaH0 (Vector.ofFn fun j : Fin 16 => u (w (msgW b n g j.val))))
    (fun i hi => by
    rw [show midW b n g i = midW b n g 0 + i by simp [midW]]; exact o1 i hi)
  have mA : (Vector.ofFn fun j : Fin 16 => u (w (msgW b n g j.val))) =
      Vector.ofFn fun j : Fin 16 => hashMsg w b n g j.val :=
    Vector.ext fun j hj => by simp [hashMsg]
  have mB : (Vector.ofFn fun j : Fin 16 => u (w (bWord b n g j.val))) =
      Vector.ofFn fun j : Fin 16 => hashMsg w b n g (16 + j.val) := by
    refine Vector.ext fun j hj => ?_
    simp only [Vector.getElem_ofFn, hashMsg, bWord, show ¬ 16 + j < 16 by omega, ↓reduceIte]
    by_cases j0 : j = 0
    · simp [j0]
    · by_cases j15 : j = 15
      · simp [j15, l]
      · simp only [j0, j15, ↓reduceIte, show 16 + j ≠ 16 by omega, show 16 + j ≠ 31 by omega, z]
  have it : iterW (hashMsg w b n g) 2 shaH0 = sha256Compress (sha256Compress shaH0
      (Vector.ofFn fun j : Fin 16 => hashMsg w b n g j.val)) (Vector.ofFn fun j : Fin 16 => hashMsg w b n g (16 + j.val)) :=
    rfl
  apply wordBytes_digest
  intro i hi
  rw [show outW b n g i = outW b n g 0 + i by simp [outW], o2 i hi, it, mA, mB]

theorem refs_x (x : Nat → BlockRef) (M : Nat → BlockRef) (c : BlockRef) (m : Nat) (hm : m < 16) :
    ((List.range 16).map x ++ (List.range 16).map M ++ [c])[m]? = some (x m) := by
  rw [List.append_assoc, List.getElem?_append_left (by simpa using hm)]
  simp [hm]

theorem refs_m (x : Nat → BlockRef) (M : Nat → BlockRef) (c : BlockRef) (j : Nat) (hj : j < 16) :
    ((List.range 16).map x ++ (List.range 16).map M ++ [c])[16 + j]? = some (M j) := by
  rw [List.append_assoc, List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
  simp [hj]

theorem refs_c (x : Nat → BlockRef) (M : Nat → BlockRef) (c : BlockRef) :
    ((List.range 16).map x ++ (List.range 16).map M ++ [c])[32]? = some c := by
  rw [List.getElem?_append_right (by simp)]
  simp

/-- **One block's hash**: instance `r` of a hash block, with its compressions, writes
`sha256 (pre :: X)` of its sources as hash `g0 + r`. -/
theorem block_hash {w : Nat → BitVec 64} {b n g0 count r : Nat} {pre : UInt8} {x : Nat → BlockRef}
    (h : ∀ row ∈ (hashBlock pre count x b n g0).unrollAnd, row.Sat w) (hr : r < count)
    (comp : wordBytes w (outW b n (g0 + r)) = digestBytes (iterW (hashMsg w b n (g0 + r)) 2 shaH0)) :
    wordBytes w (outW b n (g0 + r)) = sha256 (pre :: stream (fun m => u ((x m).value 0 r w)) 16) := by
  let blk := hashBlock pre count x b n g0
  have rows : ∀ row ∈ tmpl pre, row.Sat (blk.view r w) := fun row hrow =>
    (UniformRowBlock.instAnd_sat blk r w row).1
      (h _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨row, hrow, rfl⟩⟩))
  have t := tmpl_sound pre _ rows
  have src : stream (fun m => u (blk.view r w m)) 16 = stream (fun m => u ((x m).value 0 r w)) 16 :=
    stream_congr 16 fun m hm => by
      simp only [blk, UniformRowBlock.view, hashBlock]
      rw [refs_x _ _ _ m hm]
  have msg : msg32 (blk.view r w) = hashMsg w b n (g0 + r) := by
    funext j
    unfold msg32 hashMsg
    by_cases j16 : j < 16
    · simp only [show j < 17 by omega, j16, ↓reduceIte, blk, UniformRowBlock.view, hashBlock]
      rw [refs_m _ _ _ j j16]
      simp only [BlockRef.value, msgW]
      congr 2; omega
    · by_cases j17 : j = 16
      · subst j17
        simp only [show 16 < 17 by omega, ↓reduceIte, blk, UniformRowBlock.view, hashBlock]
        rw [refs_c]
        simp only [BlockRef.value, m16W]
        simp only [Nat.lt_irrefl, ↓reduceIte]
        congr 2; omega
      · simp only [show ¬ j < 17 by omega, j16, j17, ↓reduceIte]
  rw [comp, ← msg, ← t, src]

/-- The tree over the trace's signatures, level `k`. -/
def treeLevel (w : Nat → BitVec 64) (b n k : Nat) : List Bytes := levels ((sigs w b n).map leafHash) k

theorem treeLevel_length (w : Nat → BitVec 64) (b n k : Nat) : (treeLevel w b n k).length = lvl n k := by
  rw [treeLevel, length_levels]
  simp [sigs]

theorem depth_pos {n : Nat} (h : 0 < depth n) : n ≠ 0 := by
  rintro rfl; rw [depth] at h; simp at h

theorem mem_blocks_leaf {b n : Nat} (hn : n ≠ 0) : leafBlock b n ∈ blocks b n := by
  simp [blocks, hn]

theorem mem_blocks_pair {b n k : Nat} (hk : k < depth n) : pairBlock b n k ∈ blocks b n := by
  simp only [blocks, show ¬ n = 0 from depth_pos (by omega), ↓reduceIte]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_cons_self ..⟩)

theorem mem_blocks_dup {b n k : Nat} (hk : k < depth n) (odd : lvl n k % 2 = 1) : dupBlock b n k ∈ blocks b n := by
  simp only [blocks, show ¬ n = 0 from depth_pos (by omega), ↓reduceIte]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk,
    List.mem_cons_of_mem _ (by simp [odd])⟩)

theorem two_digests (w : Nat → BitVec 64) (b n g g' : Nat) (f : Nat → Nat) (hg : ∀ m, m < 8 → f m = outW b n g m)
    (hg' : ∀ m, m < 8 → f (8 + m) = outW b n g' m) :
    stream (fun m => u (w (f m))) 16 = wordBytes w (outW b n g) ++ wordBytes w (outW b n g') := by
  rw [show 16 = 8 + 8 from rfl, stream_add, wordBytes_stream, wordBytes_stream]
  congr 1
  · exact stream_congr 8 fun m hm => by rw [hg m hm]
  · exact stream_congr 8 fun m hm => by show u (w (f (8 + m))) = _; rw [hg' m hm]

/-- **Every level.** On a trace where the region holds, hash `j` of level `k` is node `j` of the
tree's level `k` over the trace's signatures. -/
theorem levels_sound {w : Nat → BitVec 64} {b n : Nat} (h : Holds w b n) (hn : 1 ≤ n) :
    ∀ k, k ≤ depth n → ∀ j, j < lvl n k → wordBytes w (outW b n (off n k + j)) = (treeLevel w b n k).getD j [] := by
  obtain ⟨_, below⟩ := depth_lvl n hn
  have bound : ∀ k, k ≤ depth n → ∀ j, j < lvl n k → off n k + j < tot n := fun k hk j hj =>
    Nat.lt_of_lt_of_le (by show off n k + j < off n (k + 1); simp only [off]; omega) (off_mono n (by omega))
  have comp : ∀ g, g < tot n → wordBytes w (outW b n g) = digestBytes (iterW (hashMsg w b n g) 2 shaH0) :=
    fun g hg => hash_comp h.pins (h.comps g hg).1 (h.comps g hg).2
  intro k
  induction k with
  | zero =>
    intro _ j hj
    have e := block_hash (h.rows _ (mem_blocks_leaf (by omega))) hj
      (by rw [Nat.zero_add]; exact comp j (by have := bound 0 (Nat.zero_le _) j hj; simpa [off] using this))
    simp only [off, Nat.zero_add] at e ⊢
    have g : ((sigs w b n).map leafHash).getD j [] = leafHash (sigBytes w b j) := by
      simp [sigs, List.getElem?_range (show j < n from hj), List.getD_eq_getElem?_getD]
    rw [e, treeLevel, levels, g, leafHash, sigBytes]
    congr 2
    exact stream_congr 16 fun m _ => by simp only [BlockRef.value, sigW]; congr 2; omega
  | succ k ih =>
    intro hk j hj
    have two := below k (by omega)
    have len := treeLevel_length w b n k
    have up1 : treeLevel w b n (k + 1) = level (treeLevel w b n k) := by
      rfl
    rw [lvl_succ] at hj
    rw [up1]
    by_cases pair : 2 * j + 1 < lvl n k
    · have e := block_hash (h.rows _ (mem_blocks_pair (b := b) (show k < depth n by omega)))
        (show j < lvl n k / 2 by omega) (comp _ (bound (k + 1) hk j (by rw [lvl_succ]; omega)))
      rw [e, level_pair _ j (by rw [len]; exact pair), ← ih (by omega) (2 * j) (by omega),
        ← ih (by omega) (2 * j + 1) pair]
      have d := two_digests w b n (off n k + 2 * j) (off n k + (2 * j + 1))
        (fun m => outW b n (off n k) 0 + m + j * 16)
        (fun m _ => by simp only [outW]; omega) (fun m _ => by simp only [outW]; omega)
      simp only [BlockRef.value]
      rw [d]
      rfl
    · have odd : lvl n k = 2 * j + 1 := by omega
      have e := block_hash (r := 0) (h.rows _ (mem_blocks_dup (b := b) (show k < depth n by omega) (by omega)))
        Nat.zero_lt_one (comp _ (by
          have := bound (k + 1) hk j (by rw [lvl_succ]; omega)
          rw [Nat.add_zero, show lvl n k / 2 = j by omega]; exact this))
      rw [Nat.add_zero, show lvl n k / 2 = j by omega] at e
      rw [e, level_last _ j (by rw [len]; exact odd), ← ih (by omega) (2 * j) (by omega)]
      have d := two_digests w b n (off n k + 2 * j) (off n k + 2 * j)
        (fun m => outW b n (off n k + lvl n k - 1) (m % 8) + 0 * 0)
        (fun m hm => by simp only [outW]; rw [Nat.mod_eq_of_lt hm]; omega)
        (fun m hm => by simp only [outW]; rw [show (8 + m) % 8 = m by omega]; omega)
      simp only [BlockRef.value]
      rw [d]
      rfl

theorem stream_zero : stream (fun _ => (0 : UInt32)) 8 = zeroHash := by decide

/-- **The region computes the Merkle root.** On every trace where the region's rows, blocks and
compressions hold, the root words hold `Poh.merkleRoot` of the signatures the signature words
spell. -/
theorem region_sound {w : Nat → BitVec 64} {b n : Nat} (h : Holds w b n) :
    wordBytes w (rootW b n) = merkleRoot (sigs w b n) := by
  by_cases n0 : n = 0
  · subst n0
    have z := (pins_u h.pins).2.1
    have rw' : rootW b 0 = fun _ => zeroM b := rfl
    simp only [rw', wordBytes_stream, z, sigs, List.range_zero, List.map_nil]
    rw [stream_zero, merkleRoot, List.map_nil, root]
    rfl
  · obtain ⟨one, _⟩ := depth_lvl n (by omega)
    have e := levels_sound h (by omega) (depth n) (Nat.le_refl _) 0 (by rw [one]; decide)
    have len : (treeLevel w b n (depth n)).length = 1 := by rw [treeLevel_length, one]
    have rw' : rootW b n = outW b n (off n (depth n)) := funext fun i => by simp [rootW, n0]
    rw [Nat.add_zero] at e
    rw [rw', e, merkleRoot,
      root_levels n _ (by simp [sigs])]
    unfold treeLevel at len ⊢
    generalize levels ((sigs w b n).map leafHash) (depth n) = t at len ⊢
    match t, len with
    | [x], _ => rfl


/-! ## Well-formed for every count -/

theorem n_le_tot (n : Nat) : n ≤ tot n := by
  have := off_mono n (show 1 ≤ depth n + 1 by omega)
  simpa [off, lvl, tot] using this

theorem hashBlock_bounded {pre : UInt8} {count : Nat} {x : Nat → BlockRef} {b n g0 N : Nat}
    (hx : ∀ m, m < 16 → ∀ off stride, x m = .affine off stride → ∀ r, r < count → off + r * stride < N)
    (hg : ∀ r, r < count → g0 + r < tot n) (hN : b + size n ≤ N) :
    ∀ row ∈ (hashBlock pre count x b n g0).unrollAnd, row.Bounded N := by
  apply block_bounded
  intro off stride hm r hr
  simp only [hashBlock, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hm
  have := hg r hr
  rcases hm with (⟨m, hm, e⟩ | ⟨j, hj, e⟩) | e
  · exact hx m hm off stride e r hr
  · cases e; simp only [msgW, size] at hN ⊢; omega
  · cases e; simp only [m16W, size] at hN ⊢; omega

theorem mem_blocks {b n : Nat} {blk : UniformRowBlock} (h : blk ∈ blocks b n) :
    blk = leafBlock b n ∨ ∃ k, k < depth n ∧ (blk = pairBlock b n k ∨ (lvl n k % 2 = 1 ∧ blk = dupBlock b n k)) := by
  rw [blocks] at h
  split at h
  · cases h
  rcases List.mem_cons.1 h with e | h
  · exact .inl e
  · obtain ⟨k, hk, h⟩ := List.mem_flatMap.1 h
    refine .inr ⟨k, List.mem_range.1 hk, ?_⟩
    simp only [levelBlocks, List.mem_cons] at h
    rcases h with e | h
    · exact .inl e
    · split at h
      · exact .inr ⟨by assumption, List.mem_singleton.1 h⟩
      · cases h

/-- **The region's rows name only its words.** -/
theorem region_rows_bounded {b n N : Nat} (hN : b + size n ≤ N) :
    (∀ r ∈ pinRows b, r.Bounded N) ∧ ∀ blk ∈ blocks b n, ∀ r ∈ blk.unrollAnd, r.Bounded N := by
  have sz : b + 10 ≤ N := by simp only [size] at hN; omega
  refine ⟨fun r hr => ?_, fun blk hb => ?_⟩
  · simp only [pinRows, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ⟨i, hi, rfl⟩ | rfl | rfl
    · exact pinRow_bounded (by simp only [ivM]; omega)
    · exact pinRow_bounded (by simp only [zeroM]; omega)
    · exact pinRow_bounded (by simp only [lenM]; omega)
  have tl := n_le_tot n
  rcases mem_blocks hb with rfl | ⟨k, hk, rfl | ⟨odd, rfl⟩⟩
  · refine hashBlock_bounded (fun m hm off stride e r hr => ?_) (fun r hr => by omega) hN
    cases e; simp only [sigW, size] at hN ⊢; omega
  · have n1 : 1 ≤ n := by
      rcases Nat.lt_or_ge n 1 with h | h
      · rw [show n = 0 by omega, depth] at hk; simp at hk
      · exact h
    have two := (depth_lvl n n1).2 k hk
    have o2 : off n (k + 2) ≤ tot n := off_mono n (by omega)
    have o2' : off n (k + 2) = off n k + lvl n k + lvl n (k + 1) := rfl
    have l1 : lvl n (k + 1) = (lvl n k + 1) / 2 := rfl
    have o1 : off n (k + 1) = off n k + lvl n k := rfl
    refine hashBlock_bounded (fun m hm off stride e r hr => ?_) (fun r hr => by omega) hN
    cases e; simp only [outW, size] at hN ⊢; omega
  · have n1 : 1 ≤ n := by
      rcases Nat.lt_or_ge n 1 with h | h
      · rw [show n = 0 by omega, depth] at hk; simp at hk
      · exact h
    have two := (depth_lvl n n1).2 k hk
    have o2 : off n (k + 2) ≤ tot n := off_mono n (by omega)
    have o2' : off n (k + 2) = off n k + lvl n k + lvl n (k + 1) := rfl
    have l1 : lvl n (k + 1) = (lvl n k + 1) / 2 := rfl
    have o1 : off n (k + 1) = off n k + lvl n k := rfl
    refine hashBlock_bounded (fun m hm off stride e r hr => ?_) (fun r hr => by omega) hN
    cases e; simp only [outW, size] at hN ⊢; have := Nat.mod_lt m (show 8 > 0 by decide); omega

/-- **The region's compressions name only its words**, with the coprocessor's port counts. -/
theorem region_families_wf {b n N : Nat} (hN : b + size n ≤ N) :
    ∀ f ∈ families b n, f.ins.length = 24 ∧ f.outs.length = 8 ∧
      ∀ r, r < f.count → ∀ i ∈ f.inWords r ++ f.outWords r, i < N := by
  simp only [size] at hN
  intro f hf
  simp only [families] at hf
  split at hf
  · cases hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · refine ⟨by simp [famA], by simp [famA], fun r hr => ?_⟩
    have hr' : r < tot n := hr
    rw [(famA_words b n r).1, (famA_words b n r).2]
    exact inst_words (fun i hi => by simp only [ivM]; omega) (fun j hj => by simp only [msgW]; omega)
      (by simp only [midW]; omega)
  · refine ⟨by simp [famB], by simp [famB], fun r hr => ?_⟩
    have hr' : r < tot n := hr
    rw [(famB_words b n r).1, (famB_words b n r).2]
    exact inst_words (fun i hi => by simp only [midW]; omega)
      (fun j hj => by simp only [bWord, m16W, lenM, zeroM]; split <;> (try split) <;> omega)
      (by simp only [outW]; omega)

theorem rootW_lt (b n i : Nat) (hi : i < 8) : rootW b n i < b + size n := by
  unfold rootW size
  split
  · simp only [zeroM]; omega
  · have n1 : 1 ≤ n := by omega
    have one := (depth_lvl n n1).1
    have : off n (depth n) + 1 ≤ tot n := by
      show off n (depth n) + 1 ≤ off n (depth n) + lvl n (depth n); omega
    simp only [outW]; omega

/-! ## Counts

Hashes, row blocks and words for 1, 2, 64 and 1,000 signatures: every hash is two compressions
in the two families. -/

#guard [1, 2, 64, 1000].map tot == [1, 3, 127, 2001]
#guard [1, 2, 64, 1000].map (fun n => (blocks 0 n).length) == [1, 2, 7, 13]
#guard [1, 2, 64, 1000].map size == [59, 141, 5225, 82043]


end PanZk.Solana.MerkleSlab
