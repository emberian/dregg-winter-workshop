import PanZk.Solana.Blake3Slab

/-!
# The lattice hash of one account image, and its addition to an accumulator, as AND rows

`termRows` is the circuit for one live account image of `len` bytes (`0 < len ≤ 1024`, one BLAKE3
chunk: every account up to 951 data bytes, which includes token, system and stake accounts). It
reads the image from its own words, hashes it block by block (`chunkEmit`, following
`Blake3.chunkOut`), compresses the final block 32 times with `ROOT` and output counters
`0 .. 31` (the 2048-byte extended output, `rootRows`), and adds (or subtracts) the 1024 `u16`
coordinates to an accumulator of 1024 words whose low 16 bits are the lattice vector
(`accRows`).

`termRows_sound`: for every trace satisfying the rows, the accumulator's output coordinates are
its input coordinates plus (or minus) `Blake3.lattice (imageOf ...)`, modulo `2^16`, where the
image is the byte string the trace's image words hold. That is the step `DeltaReplay.project_sound`
took as its native hypothesis, now a theorem about the rows.

Words, from base `b`: the constant words (`cb = b`: `v` for `v < 80`, then the IV), the image
words (`b + 84 + j`; the last partial word is masked by one AND row from a free word), the block
compressions, the 32 root compressions, then one carry word and one sum word per coordinate.
-/

namespace PanZk.Solana.LatticeSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Passkey.Sha256Slab (u u_xor u_add u_ofNat u_bit u32_ext wd addRow sumLin addRow_u addRow_sum andRow_eq)
open PanZk.Solana.Blake3 PanZk.Solana.Blake3Slab

set_option autoImplicit false

/-! ## Constant words -/

def constCount : Nat := 80

/-- Word `cb + v` holds `v` for `v < 80`; words `cb + 80 + k` hold the eight IV words. -/
def constRows (cb : Nat) : List SlabAndRow :=
  (List.range constCount).map (fun v => SlabAndRow.eqLin (wd (cb + v)) (SlabLin.const (BitVec.ofNat 64 v))) ++
  (List.range 8).map (fun k => SlabAndRow.eqLin (wd (cb + constCount + k))
    (SlabLin.const (BitVec.ofNat 64 (iv[k]!).toNat)))

theorem constRows_sound (cb : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ constRows cb, r.Sat w) :
    (∀ v, v < constCount → u (w (cb + v)) = UInt32.ofNat v) ∧
    ∀ k : Fin 8, u (w (cb + constCount + k.val)) = iv[k] := by
  constructor
  · intro v hv
    have e := eq_u (h _ (List.mem_append_left _ (List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩)))
    rw [e, eval_const, u_ofNat]
  · intro ⟨k, hk⟩
    have e := eq_u (h _ (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)))
    rw [e, eval_const, u_ofNat, UInt32.ofNat_toNat, getElem!_pos iv k (by omega)]
    rfl

def ivLoc (cb : Nat) (k : Fin 4) : Nat := cb + constCount + k.val

def ivCv (cb : Nat) (i : Fin 8) : Nat := cb + constCount + i.val

/-- The counter's low word `tl`, its high word `0`, block length and flags, as constant words. -/
def paramsAt (cb tl : Nat) (len flags : UInt32) (k : Fin 4) : Nat :=
  match k with
  | 0 => tl
  | 1 => cb
  | 2 => cb + len.toNat
  | 3 => cb + flags.toNat

/-- `paramsAt` with the counter `t < constCount` read from the constant words. -/
def params (cb t : Nat) (len flags : UInt32) : Fin 4 → Nat := paramsAt cb (cb + t) len flags

/-! ## One chunk -/

/-- Where an `Output` lives: its chaining value, message words and counter word; its length and
flags are constants of the shape. -/
structure OutLoc where
  cv : Fin 8 → Nat
  msg : Fin 16 → Nat
  ctr : Nat
  len : UInt32
  flags : UInt32

structure St where
  rows : List SlabAndRow
  next : Nat

def startFlag (first : Bool) : UInt32 := if first then chunkStart else 0

/-- The blocks of one chunk whose counter is the word `tl`, each given by its message word
locations and byte length, chained from `cv`, as `Blake3.chunkOut` does. -/
def chunkEmit (cb tl : Nat) (cv : Fin 8 → Nat) (first : Bool) :
    List ((Fin 16 → Nat) × Nat) → St → OutLoc × St
  | [], st => (⟨cv, fun _ => cb, tl, 0, startFlag first ||| chunkEnd⟩, st)
  | [(m, l)], st => (⟨cv, m, tl, UInt32.ofNat l, startFlag first ||| chunkEnd⟩, st)
  | (m, _) :: b' :: bs, st =>
    chunkEmit cb tl (fun i => st.next + 784 + i.val) false (b' :: bs)
      ⟨st.rows ++ compressRows ⟨cv, m, paramsAt cb tl 64 (startFlag first), ivLoc cb⟩ st.next,
       st.next + freshWords⟩

theorem chunkEmit_rows (cb tl : Nat) (cv : Fin 8 → Nat) (first : Bool)
    (bs : List ((Fin 16 → Nat) × Nat)) (st : St) :
    ∃ t, (chunkEmit cb tl cv first bs st).2.rows = st.rows ++ t := by
  induction bs generalizing cv first st with
  | nil => exact ⟨[], by simp [chunkEmit]⟩
  | cons b rest ih =>
    match rest, ih with
    | [], _ => exact ⟨[], by simp [chunkEmit]⟩
    | b' :: bs, ih =>
      obtain ⟨t, ht⟩ := ih (fun i => st.next + 784 + i.val) false _
      exact ⟨compressRows ⟨cv, b.1, paramsAt cb tl 64 (startFlag first), ivLoc cb⟩ st.next ++ t,
        by rw [chunkEmit, ht, List.append_assoc]⟩

/-- The constant words a trace must carry. -/
structure Consts (w : Nat → BitVec 64) (cb : Nat) : Prop where
  small : ∀ v, v < constCount → u (w (cb + v)) = UInt32.ofNat v
  ivw : ∀ k : Fin 4, u (w (ivLoc cb k)) = iv[k]
  ivFull : ∀ k : Fin 8, u (w (cb + constCount + k.val)) = iv[k]

theorem consts_of (cb : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ constRows cb, r.Sat w) : Consts w cb :=
  have c := constRows_sound cb w h
  ⟨c.1, fun k => by have := c.2 ⟨k.val, by omega⟩; simpa [ivLoc] using this, c.2⟩

def MsgInv (w : Nat → BitVec 64) (m : Fin 16 → Nat) (x : W16) : Prop := ∀ i : Fin 16, u (w (m i)) = x[i]
def CvInv (w : Nat → BitVec 64) (c : Fin 8 → Nat) (x : W8) : Prop := ∀ i : Fin 8, u (w (c i)) = x[i]

/-- A block: message locations carrying `blockWords` of its bytes, and its length, at most 64. -/
def BlockOk (w : Nat → BitVec 64) (x : (Fin 16 → Nat) × Nat × List UInt8) : Prop :=
  MsgInv w x.1 (blockWords x.2.2) ∧ x.2.1 = x.2.2.length ∧ x.2.1 ≤ 64

theorem paramsAt_sound {w : Nat → BitVec 64} {cb tl t : Nat} {len flags : UInt32} (k : Consts w cb)
    (ht : u (w tl) = UInt32.ofNat t) (ht' : t < 2 ^ 32) (hl : len.toNat < constCount)
    (hf : flags.toNat < constCount) :
    u (w (paramsAt cb tl len flags 0)) = UInt32.ofNat t ∧
    u (w (paramsAt cb tl len flags 1)) = UInt32.ofNat (t / 2 ^ 32) ∧
    u (w (paramsAt cb tl len flags 2)) = len ∧ u (w (paramsAt cb tl len flags 3)) = flags := by
  refine ⟨ht, ?_, ?_, ?_⟩
  · have := k.small 0 (by decide); rw [Nat.div_eq_of_lt ht']; simpa [paramsAt] using this
  · have := k.small _ hl; simpa [paramsAt, UInt32.ofNat_toNat] using this
  · have := k.small _ hf; simpa [paramsAt, UInt32.ofNat_toNat] using this

theorem params_sound {w : Nat → BitVec 64} {cb t : Nat} {len flags : UInt32} (k : Consts w cb)
    (ht : t < constCount) (hl : len.toNat < constCount) (hf : flags.toNat < constCount) :
    u (w (params cb t len flags 0)) = UInt32.ofNat t ∧
    u (w (params cb t len flags 1)) = UInt32.ofNat (t / 2 ^ 32) ∧
    u (w (params cb t len flags 2)) = len ∧ u (w (params cb t len flags 3)) = flags :=
  paramsAt_sound k (k.small t ht) (by unfold constCount at ht; omega) hl hf

theorem startFlag_lt (first : Bool) : (startFlag first ||| chunkEnd ||| rootFlag).toNat < constCount ∧
    (startFlag first).toNat < constCount ∧ (startFlag first ||| chunkEnd).toNat < constCount := by
  cases first <;> decide

theorem chunkEmit_sound (w : Nat → BitVec 64) (cb tl t : Nat) (k : Consts w cb)
    (ht : u (w tl) = UInt32.ofNat t) (ht' : t < 2 ^ 32)
    (blocks : List ((Fin 16 → Nat) × Nat × List UInt8)) (hb : ∀ x ∈ blocks, BlockOk w x)
    (cv : Fin 8 → Nat) (cvs : W8) (hcv : CvInv w cv cvs) (first : Bool) (st : St)
    (h : ∀ r ∈ (chunkEmit cb tl cv first (blocks.map fun x => (x.1, x.2.1)) st).2.rows, r.Sat w) :
    let o := chunkOut cvs first t (blocks.map fun x => x.2.2)
    let ol := (chunkEmit cb tl cv first (blocks.map fun x => (x.1, x.2.1)) st).1
    CvInv w ol.cv o.cv ∧ MsgInv w ol.msg o.block ∧ ol.len = o.len ∧ ol.flags = o.flags ∧
      o.counter = t ∧ ol.ctr = tl ∧ ol.len.toNat ≤ 64 := by
  induction blocks generalizing cv cvs first st with
  | nil =>
    refine ⟨hcv, fun i => ?_, rfl, rfl, rfl, rfl, by simp [chunkEmit]⟩
    have z := k.small 0 (by decide)
    simp only [Nat.add_zero] at z
    simp [chunkEmit, chunkOut, blockWords, z, le32]
  | cons x rest ih =>
    match rest, ih, hb, h with
    | [], _, hb, _ =>
      obtain ⟨hm, hl, hle⟩ := hb x (by simp)
      refine ⟨hcv, hm, by simp [chunkEmit, chunkOut, hl], rfl, rfl, rfl, ?_⟩
      simp only [List.map_cons, List.map_nil, chunkEmit, UInt32.toNat_ofNat']
      omega
    | y :: ys, ih, hb, h =>
      obtain ⟨hm, _, _⟩ := hb x (by simp)
      simp only [List.map_cons, chunkEmit] at h ⊢
      obtain ⟨t', ht''⟩ := chunkEmit_rows cb tl (fun i => st.next + 784 + i.val) false
        ((y :: ys).map fun x => (x.1, x.2.1)) ⟨st.rows ++ compressRows ⟨cv, x.1,
          paramsAt cb tl 64 (startFlag first), ivLoc cb⟩ st.next, st.next + freshWords⟩
      have hc : ∀ r ∈ compressRows ⟨cv, x.1, paramsAt cb tl 64 (startFlag first), ivLoc cb⟩ st.next,
          r.Sat w := fun r hr => h r (by
            simp only [List.map_cons] at ht''; rw [ht'']
            exact List.mem_append_left _ (List.mem_append_right _ hr))
      obtain ⟨p0, p1, p2, p3⟩ := paramsAt_sound (len := 64) (flags := startFlag first) k ht ht'
        (by decide) (startFlag_lt first).2.1
      have out := compressRows_sound _ st.next w cvs (blockWords x.2.2) t 64 (startFlag first) hc
        hcv hm k.ivw p0 p1 p2 p3
      have next : CvInv w (fun i => st.next + 784 + i.val)
          (first8 (compress cvs (blockWords x.2.2) t 64 (startFlag first))) := by
        intro i
        rw [out ⟨i.val, by omega⟩]
        simp [first8]
      have := ih (fun z hz => hb z (List.mem_cons_of_mem _ hz)) _ _ next false _ h
      simpa [chunkOut, startFlag] using this

theorem chunkEmit_flags (cb tl : Nat) (cv : Fin 8 → Nat) (first : Bool)
    (bs : List ((Fin 16 → Nat) × Nat)) (st : St) :
    ∃ f, (chunkEmit cb tl cv first bs st).1.flags = startFlag f ||| chunkEnd := by
  induction bs generalizing cv first st with
  | nil => exact ⟨first, rfl⟩
  | cons x rest ih =>
    match rest, ih with
    | [], _ => exact ⟨first, rfl⟩
    | y :: ys, ih => rw [chunkEmit]; exact ih _ _ _

/-! ## Outputs and their chaining compressions -/

/-- The words at `ol` carry the output `o`, with the bounds a compression of it needs. -/
structure OutInv (w : Nat → BitVec 64) (ol : OutLoc) (o : Output) : Prop where
  cv : CvInv w ol.cv o.cv
  msg : MsgInv w ol.msg o.block
  ctr : u (w ol.ctr) = UInt32.ofNat o.counter
  ctrLt : o.counter < 2 ^ 32
  len : ol.len = o.len
  flags : ol.flags = o.flags
  lenLe : ol.len.toNat ≤ 64
  flagsLt : ol.flags.toNat < constCount
  rootLt : (ol.flags ||| rootFlag).toNat < constCount

/-- The compression of an output that gives its chaining value (`Output.chain`), at `n`. -/
def chainRows (cb : Nat) (ol : OutLoc) (n : Nat) : List SlabAndRow :=
  compressRows ⟨ol.cv, ol.msg, paramsAt cb ol.ctr ol.len ol.flags, ivLoc cb⟩ n

theorem chainRows_sound (w : Nat → BitVec 64) (cb : Nat) (k : Consts w cb) (ol : OutLoc) (o : Output)
    (hi : OutInv w ol o) (n : Nat) (h : ∀ r ∈ chainRows cb ol n, r.Sat w) :
    ∀ i : Fin 8, u (w (n + 784 + i.val)) = o.chain[i] := by
  obtain ⟨p0, p1, p2, p3⟩ := paramsAt_sound (len := ol.len) (flags := ol.flags) k hi.ctr hi.ctrLt
    (by have := hi.lenLe; unfold constCount; omega) hi.flagsLt
  have out := compressRows_sound _ n w o.cv o.block o.counter ol.len ol.flags h hi.cv hi.msg k.ivw
    p0 p1 p2 p3
  intro i
  rw [out ⟨i.val, by omega⟩, Output.chain, hi.len, hi.flags]
  simp [first8]

/-! ## The extended output -/

/-- The 32 root compressions of `ol`, compression `t` at `n + freshWords * t`. -/
def rootRows (cb : Nat) (ol : OutLoc) (n : Nat) : List SlabAndRow :=
  (List.range 32).flatMap fun t =>
    compressRows ⟨ol.cv, ol.msg, params cb t ol.len (ol.flags ||| rootFlag), ivLoc cb⟩ (n + freshWords * t)

/-- Output word `i` of root block `t`. -/
def xofLoc (n t i : Nat) : Nat := n + freshWords * t + 784 + i

theorem rootRows_sound (w : Nat → BitVec 64) (cb : Nat) (k : Consts w cb) (ol : OutLoc) (o : Output)
    (n : Nat) (h : ∀ r ∈ rootRows cb ol n, r.Sat w) (hcv : CvInv w ol.cv o.cv)
    (hm : MsgInv w ol.msg o.block) (hl : ol.len = o.len) (hf : ol.flags = o.flags)
    (hlen : ol.len.toNat ≤ 64) (hfl : (ol.flags ||| rootFlag).toNat < constCount) :
    ∀ t, t < 32 → ∀ i : Fin 16, u (w (xofLoc n t i.val)) = (o.root t)[i] := by
  intro t ht i
  have rows : ∀ r ∈ compressRows ⟨ol.cv, ol.msg, params cb t ol.len (ol.flags ||| rootFlag), ivLoc cb⟩
      (n + freshWords * t), r.Sat w := fun r hr =>
    h r (List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, hr⟩)
  obtain ⟨p0, p1, p2, p3⟩ := params_sound (t := t) (len := ol.len) (flags := ol.flags ||| rootFlag) k
    (by unfold constCount; omega) (by unfold constCount; omega) hfl
  have := compressRows_sound _ _ w o.cv o.block t ol.len (ol.flags ||| rootFlag) rows hcv hm k.ivw p0
    p1 p2 p3 i
  rw [xofLoc, this, Output.root, hl, hf]

/-! ## The image words -/

/-- Image words from `ib`: word `j < len / 4` is `ib + j`; when `len % 4 ≠ 0` the last word
`ib + len / 4` is the free word `ib + len / 4 + 1` with the bytes past `len` masked off. -/
def imageWords (len : Nat) : Nat := len / 4 + 2

def maskRows (ib len : Nat) : List SlabAndRow :=
  if len % 4 = 0 then [] else
    [⟨wd (ib + len / 4 + 1), SlabLin.const (BitVec.ofNat 64 (2 ^ (8 * (len % 4)) - 1)), wd (ib + len / 4)⟩]

/-- The byte string a trace's image words hold. -/
def imageOf (w : Nat → BitVec 64) (ib len : Nat) : List UInt8 :=
  (List.range len).map fun p => UInt8.ofNat ((u (w (ib + p / 4))).toNat / 256 ^ (p % 4) % 256)

/-- Where message word `j` of the image is read: an image word, or the zero constant. -/
def wordLoc (cb ib len j : Nat) : Nat := if 4 * j < len then ib + j else cb

def blockCount (len : Nat) : Nat := (len + 63) / 64

/-- Chunks of 1024 bytes, the last possibly shorter; the empty image is one chunk. -/
def chunkCount (len : Nat) : Nat := (len + 1023) / 1024

/-- Bytes in chunk `c`. -/
def chunkLen (len c : Nat) : Nat := min 1024 (len - 1024 * c)

/-- The blocks of chunk `c`: block `j` of the chunk is block `16 c + j` of the image. -/
def chunkShape (cb ib len c : Nat) : List ((Fin 16 → Nat) × Nat) :=
  (List.range (blockCount (chunkLen len c))).map fun j =>
    (fun i => wordLoc cb ib len (16 * (16 * c + j) + i.val), min 64 (len - 64 * (16 * c + j)))

theorem pieces_eq (k : Nat) (l : List UInt8) (hl : 0 < l.length) :
    pieces k l = (List.range ((l.length + k) / (k + 1))).map fun j => (l.drop ((k + 1) * j)).take (k + 1) := by
  induction l using pieces.induct k with
  | case1 l short =>
    rw [pieces]; simp only [short, ↓reduceIte]
    rw [show (l.length + k) / (k + 1) = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
    simp [List.take_of_length_le short]
  | case2 l long ih =>
    rw [pieces]; simp only [long, ↓reduceIte]
    have e : (l.length + k) / (k + 1) = ((l.drop (k + 1)).length + k) / (k + 1) + 1 := by
      rw [List.length_drop, ← Nat.add_div_right _ (Nat.succ_pos k)]; congr 1; omega
    rw [ih (by simp; omega), e, List.range_succ_eq_map]
    simp [List.drop_drop, Nat.mul_succ, Nat.add_comm]

theorem le32_word (x : UInt32) (p : Nat) :
    le32 ((List.range' (4 * p) 4).map fun q => UInt8.ofNat (x.toNat / 256 ^ (q % 4) % 256)) = x := by
  apply UInt32.toNat_inj.1
  have hx := x.toNat_lt
  simp only [List.range', List.map_cons, List.map_nil, le32, List.foldr_cons, List.foldr_nil,
    UInt32.toNat_ofNat', UInt8.toNat_ofNat']
  rw [show (4 * p) % 4 = 0 by omega, show (4 * p + 1) % 4 = 1 by omega,
    show (4 * p + 1 + 1) % 4 = 2 by omega, show (4 * p + 1 + 1 + 1) % 4 = 3 by omega]
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one]
  omega

theorem le32_partial (x : UInt32) (p m : Nat) (hm : 0 < m) (hm4 : m < 4) (hx : x.toNat < 256 ^ m) :
    le32 ((List.range' (4 * p) m).map fun q => UInt8.ofNat (x.toNat / 256 ^ (q % 4) % 256)) = x := by
  apply UInt32.toNat_inj.1
  have cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases cases with rfl | rfl | rfl <;>
  · simp only [List.range', List.map_cons, List.map_nil, le32, List.foldr_cons, List.foldr_nil,
      UInt32.toNat_ofNat', UInt8.toNat_ofNat']
    simp only [show (4 * p) % 4 = 0 by omega, show (4 * p + 1) % 4 = 1 by omega,
      show (4 * p + 1 + 1) % 4 = 2 by omega, Nat.pow_zero, Nat.div_one, Nat.pow_one] at hx ⊢
    omega

/-- Message word `j` (bytes `4 j .. 4 j + 3`) of the image, read where `wordLoc` says. -/
theorem word_sound (w : Nat → BitVec 64) (cb ib len : Nat) (k : Consts w cb)
    (hmask : ∀ r ∈ maskRows ib len, r.Sat w) (j : Nat) :
    u (w (wordLoc cb ib len j)) = le32 (((imageOf w ib len).drop (4 * j)).take 4) := by
  have take_eq : ((imageOf w ib len).drop (4 * j)).take 4 =
      (List.range' (4 * j) (min 4 (len - 4 * j))).map
        (fun q => UInt8.ofNat ((u (w (ib + j))).toNat / 256 ^ (q % 4) % 256)) := by
    apply List.ext_getElem?
    intro r
    simp only [imageOf, List.getElem?_take, List.getElem?_drop, List.getElem?_map]
    by_cases hr : r < 4
    · by_cases hl : 4 * j + r < len
      · simp [hr, hl, show r < min 4 (len - 4 * j) by omega, show (4 * j + r) / 4 = j by omega]
      · simp [hr, hl, show ¬ r < min 4 (len - 4 * j) by omega]
    · simp [hr, show ¬ r < min 4 (len - 4 * j) by omega]
  rw [take_eq, wordLoc]
  by_cases full : 4 * j + 4 ≤ len
  · simp only [show 4 * j < len by omega, ↓reduceIte]
    rw [show min 4 (len - 4 * j) = 4 by omega, le32_word]
  · by_cases part : 4 * j < len
    · simp only [part, ↓reduceIte]
      have hj : j = len / 4 := by omega
      have nz : len % 4 ≠ 0 := by omega
      have row := hmask ⟨wd (ib + len / 4 + 1),
        SlabLin.const (BitVec.ofNat 64 (2 ^ (8 * (len % 4)) - 1)), wd (ib + len / 4)⟩
        (by simp [maskRows, nz])
      have eq := andRow_eq row
      rw [eval_word, eval_word, eval_const] at eq
      have lt : (u (w (ib + j))).toNat < 256 ^ (len % 4) := by
        rw [hj, eq]
        simp only [u, UInt32.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_and,
          BitVec.toNat_ofNat]
        have r : len % 4 < 4 := Nat.mod_lt _ (by decide)
        have p : 2 ^ (8 * (len % 4)) - 1 < 2 ^ 64 := by
          have : 2 ^ (8 * (len % 4)) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [Nat.mod_eq_of_lt p, Nat.and_two_pow_sub_one_eq_mod, show (256 : Nat) = 2 ^ 8 from rfl,
          ← Nat.pow_mul]
        have : (w (ib + len / 4 + 1)).toNat % 2 ^ (8 * (len % 4)) < 2 ^ (8 * (len % 4)) :=
          Nat.mod_lt _ (Nat.two_pow_pos _)
        have : 2 ^ (8 * (len % 4)) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [show min 4 (len - 4 * j) = len % 4 by omega]
      exact (le32_partial _ j _ (by omega) (by omega) lt).symm
    · simp only [part, ↓reduceIte]
      rw [show min 4 (len - 4 * j) = 0 by omega]
      have z := k.small 0 (by decide)
      simp only [Nat.add_zero] at z
      simp [z, le32]

theorem blocks_ok (w : Nat → BitVec 64) (cb ib len : Nat) (k : Consts w cb)
    (hmask : ∀ r ∈ maskRows ib len, r.Sat w) (kk : Nat) :
    BlockOk w (fun i => wordLoc cb ib len (16 * kk + i.val), min 64 (len - 64 * kk),
      ((imageOf w ib len).drop (64 * kk)).take 64) := by
  refine ⟨fun i => ?_, by simp [imageOf], Nat.min_le_left _ _⟩
  dsimp only
  rw [word_sound w cb ib len k hmask]
  simp only [blockWords, Fin.getElem_fin, Vector.getElem_ofFn]
  rw [List.drop_take,
    List.drop_drop, List.take_take, show 64 * kk + 4 * i.val = 4 * (16 * kk + i.val) by omega,
    show min 4 (64 - 4 * i.val) = 4 by omega]

/-! ## The chunk tree

`nodeEmit cb ib xb len a n next` hashes chunks `a .. a + n - 1` of the image as `Blake3.node`
does: one chunk with counter `a`, or the left subtree of `splitAt n` chunks and the right subtree,
each compressed once more for its chaining value, under a parent output. Its rows and fresh words
(from `next`) are returned beside the output; the rows of a subtree come before its parent's, and
the left and right rows are appended, not threaded, so emitting a tree of `c` chunks costs
`O(c log c)` list cells beyond its rows.

`nodeEmit_sound` is stated per subtree: its rows output `node` of exactly those chunks. A chunk
range is therefore a self-contained unit (the leaf of a proof tree over a long image) and the
parent compression (`chainRows` of its two children) is the join. -/

/-- The word holding chunk counter `t`: a constant word for `t < constCount`, else the extra
constant `xb + (t - constCount)` (`xconstRows`). -/
def ctrLoc (cb xb t : Nat) : Nat := if t < constCount then cb + t else xb + (t - constCount)

/-- The counters `constCount .. chunks - 1` as constant words from `xb`. -/
def xconstRows (xb chunks : Nat) : List SlabAndRow :=
  (List.range (chunks - constCount)).map fun j =>
    SlabAndRow.eqLin (wd (xb + j)) (SlabLin.const (BitVec.ofNat 64 (constCount + j)))

theorem ctrLoc_sound (w : Nat → BitVec 64) (cb xb chunks : Nat) (k : Consts w cb)
    (h : ∀ r ∈ xconstRows xb chunks, r.Sat w) (t : Nat) (ht : t < chunks) :
    u (w (ctrLoc cb xb t)) = UInt32.ofNat t := by
  unfold ctrLoc
  split
  · exact k.small t ‹_›
  · have e := eq_u (h _ (List.mem_map.2 ⟨t - constCount, List.mem_range.2 (by omega), rfl⟩))
    rw [e, eval_const, u_ofNat]
    congr 1
    omega

/-- The parent output over two children whose chaining compressions are at `m` and
`m + freshWords`. -/
def parentLoc (cb m : Nat) : OutLoc :=
  ⟨ivCv cb, fun i => if i.val < 8 then m + 784 + i.val else m + freshWords + 784 + (i.val - 8),
   cb, 64, parentFlag⟩

/-- Chunks `a .. a + n - 1`: the output, the rows, and the next free word. -/
def nodeEmit (cb ib xb len a n next : Nat) : OutLoc × List SlabAndRow × Nat :=
  if h : n ≤ 1 then
    let c := chunkEmit cb (ctrLoc cb xb a) (ivCv cb) true (chunkShape cb ib len a) ⟨[], next⟩
    (c.1, c.2.rows, c.2.next)
  else
    let l := nodeEmit cb ib xb len a (splitAt n) next
    let r := nodeEmit cb ib xb len (a + splitAt n) (n - splitAt n) l.2.2
    (parentLoc cb r.2.2,
     l.2.1 ++ r.2.1 ++ chainRows cb l.1 r.2.2 ++ chainRows cb r.1 (r.2.2 + freshWords),
     r.2.2 + 2 * freshWords)
termination_by n
decreasing_by
  all_goals (have := splitAt_lt (n := n) (by omega); have := splitAt_pos n; omega)

/-- Chunks `a .. a + n - 1` of `img`. -/
def chunkList (img : List UInt8) (a n : Nat) : List (List UInt8) :=
  (List.range n).map fun j => (img.drop (1024 * (a + j))).take 1024

theorem chunkList_length (img : List UInt8) (a n : Nat) : (chunkList img a n).length = n := by
  simp [chunkList]

theorem chunkList_take (img : List UInt8) (a n k : Nat) (hk : k ≤ n) :
    (chunkList img a n).take k = chunkList img a k := by
  apply List.ext_getElem
  · simp [chunkList]; omega
  · intro i h1 h2
    simp [chunkList]

theorem chunkList_drop (img : List UInt8) (a n k : Nat) :
    (chunkList img a n).drop k = chunkList img (a + k) (n - k) := by
  apply List.ext_getElem
  · simp [chunkList]
  · intro i h1 h2
    simp [chunkList, Nat.add_assoc]

theorem chunk_blocks (img : List UInt8) (c j : Nat) (hj : j < 16) :
    (((img.drop (1024 * c)).take 1024).drop (64 * j)).take 64 = (img.drop (64 * (16 * c + j))).take 64 := by
  rw [List.drop_take, List.drop_drop, List.take_take,
    show min 64 (1024 - 64 * j) = 64 by omega, show 1024 * c + 64 * j = 64 * (16 * c + j) by omega]

theorem imageOf_length (w : Nat → BitVec 64) (ib len : Nat) : (imageOf w ib len).length = len := by
  simp [imageOf]

theorem nodeEmit_sound (w : Nat → BitVec 64) (cb ib xb len : Nat) (k : Consts w cb)
    (hmask : ∀ r ∈ maskRows ib len, r.Sat w) (hx : ∀ r ∈ xconstRows xb (chunkCount len), r.Sat w)
    (hlen : len ≤ 2 ^ 32) :
    ∀ n a next, 1 ≤ n → a + n ≤ chunkCount len →
      (∀ r ∈ (nodeEmit cb ib xb len a n next).2.1, r.Sat w) →
      OutInv w (nodeEmit cb ib xb len a n next).1 (node (chunkList (imageOf w ib len) a n) a) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a next hn ha h
  let img := imageOf w ib len
  have himg : img.length = len := imageOf_length w ib len
  have hcount : chunkCount len ≤ 2 ^ 32 := by unfold chunkCount; omega
  rw [nodeEmit] at h ⊢
  rw [node, chunkList_length]
  by_cases one : n ≤ 1
  · have n1 : n = 1 := by omega
    subst n1
    simp only [one, ↓reduceDIte] at h ⊢
    have hd : (chunkList img a 1).headD [] = (img.drop (1024 * a)).take 1024 := by simp [chunkList]
    rw [hd, chunkOutput]
    let chunk := (img.drop (1024 * a)).take 1024
    have clen : chunk.length = chunkLen len a := by simp [chunk, chunkLen, himg]
    have cpos : 0 < chunkLen len a := by unfold chunkLen chunkCount at *; omega
    have c16 : blockCount (chunkLen len a) ≤ 16 := by unfold blockCount chunkLen; omega
    let blocks := (List.range (blockCount (chunkLen len a))).map fun j =>
      ((fun i : Fin 16 => wordLoc cb ib len (16 * (16 * a + j) + i.val)),
        min 64 (len - 64 * (16 * a + j)), (img.drop (64 * (16 * a + j))).take 64)
    have shape : chunkShape cb ib len a = blocks.map fun x => (x.1, x.2.1) := by
      simp [chunkShape, blocks, List.map_map, Function.comp_def]
    have ok : ∀ x ∈ blocks, BlockOk w x := by
      intro x hx'
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx'
      exact blocks_ok w cb ib len k hmask (16 * a + j)
    have pcs : blocks.map (fun x => x.2.2) = pieces 63 chunk := by
      rw [pieces_eq 63 chunk (by omega), clen]
      simp only [blocks, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro j hj
      have : j < 16 := by have := List.mem_range.1 hj; unfold blockCount at *; omega
      exact (chunk_blocks img a j this).symm
    have ht := ctrLoc_sound w cb xb (chunkCount len) k hx a (by omega)
    rw [shape] at h ⊢
    have hc := chunkEmit_sound w cb (ctrLoc cb xb a) a k ht (by omega) blocks ok (ivCv cb) iv
      (fun i => k.ivFull i) true ⟨[], next⟩ h
    rw [pcs] at hc
    obtain ⟨hcv, hm, hl, hf, hctr, hloc, hle⟩ := hc
    obtain ⟨f, hff⟩ := chunkEmit_flags cb (ctrLoc cb xb a) (ivCv cb) true
      (blocks.map fun x => (x.1, x.2.1)) ⟨[], next⟩
    have fl := startFlag_lt f
    refine ⟨hcv, hm, by rw [hloc, hctr]; exact ht, by rw [hctr]; omega, hl, hf, hle, ?_, ?_⟩
    · rw [hff]; exact fl.2.2
    · rw [hff]; exact fl.1
  · simp only [one, ↓reduceDIte] at h ⊢
    have two : 2 ≤ n := by omega
    have kpos := splitAt_pos n
    have klt := splitAt_lt two
    rw [chunkList_take img a n _ (by omega), chunkList_drop img a n]
    let l := nodeEmit cb ib xb len a (splitAt n) next
    let r := nodeEmit cb ib xb len (a + splitAt n) (n - splitAt n) l.2.2
    simp only [List.mem_append] at h
    have il := ih (splitAt n) klt a next (by omega) (by omega) (fun x hx => h x (.inl (.inl (.inl hx))))
    have ir := ih (n - splitAt n) (by omega) (a + splitAt n) l.2.2 (by omega) (by omega)
      (fun x hx => h x (.inl (.inl (.inr hx))))
    have cl := chainRows_sound w cb k _ _ il r.2.2 (fun x hx => h x (.inl (.inr hx)))
    have cr := chainRows_sound w cb k _ _ ir (r.2.2 + freshWords) (fun x hx => h x (.inr hx))
    have z := k.small 0 (by decide)
    simp only [Nat.add_zero] at z
    refine ⟨fun i => k.ivFull i, fun i => ?_, z, show 0 < 2 ^ 32 by decide, rfl, rfl,
      show (64 : UInt32).toNat ≤ 64 by decide, show parentFlag.toNat < constCount by decide,
      show (parentFlag ||| rootFlag).toNat < constCount by decide⟩
    simp only [parentLoc, parentOutput]
    by_cases lo : i.val < 8
    · simp only [lo, ↓reduceIte]
      rw [cl ⟨i.val, lo⟩]
      exact (Vector.getElem_append_left lo).symm
    · simp only [lo, ↓reduceIte]
      rw [cr ⟨i.val - 8, by omega⟩]
      exact (Vector.getElem_append_right (by omega) (by omega)).symm

/-! ## Accumulation -/

/-- Coordinate `i` of the extended output from root compressions at `n`: the low or high half
of 32-bit output word `(i mod 32) / 2` of block `i / 32`. -/
def coordLin (n i : Nat) : SlabLin :=
  let x := xofLoc n (i / 32) ((i % 32) / 2)
  if i % 2 = 0 then wd x else SlabLin.shift x (.srl 16)

/-- `s = a + x` or `s = a - x` (as `a + ~x + 1`), with carry word `c`. -/
def accRows (add : Bool) (a : Nat) (x : SlabLin) (c s : Nat) : List SlabAndRow :=
  if add then [addRow (wd a) x c, SlabAndRow.eqLin (wd s) (sumLin (wd a) x c)]
  else [carryRow (wd a) x.not (SlabLin.const 1) c,
    SlabAndRow.eqLin (wd s) (((wd a).xor x.not).xor ((sl1 c).xor (SlabLin.const 1)))]

theorem accRows_sound (add : Bool) (a : Nat) (x : SlabLin) (c s : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ accRows add a x c s, r.Sat w) :
    ((w s).toNat % 65536 : Int) =
      (((w a).toNat % 65536 : Int) + (if add then 1 else -1) * ((x.eval w).toNat % 65536 : Int)) % 65536 := by
  cases add with
  | true =>
    simp only [accRows, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq] at h
    have sum := addRow_sum h.1
    have e := (eqLin_sat_iff w _ _).1 h.2
    rw [eval_word] at e
    rw [e, sum, eval_word, BitVec.toNat_add]
    simp only [↓reduceIte, Int.one_mul]
    omega
  | false =>
    simp only [accRows, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false,
      forall_eq_or_imp, forall_eq] at h
    have one : (SlabLin.const 1).eval w = 1#64 := eval_const w _
    have sum := (carryRow_spec (fun i hi => by rw [one]; exact one_bits i hi) h.1).2
    have e := (eqLin_sat_iff w _ _).1 h.2
    rw [eval_word] at e
    rw [e]
    simp only [eval_xor, eval_word, eval_sl1, one, eval_not] at sum ⊢
    have hn : ((1#64).getLsbD 0).toNat = 1 := by decide
    rw [sum, hn]
    simp only [BitVec.toNat_not, Bool.false_eq_true, ↓reduceIte]
    have := (x.eval w).isLt
    omega

/-! ## One image -/

def constWords : Nat := constCount + 8

/-- Compressions of the chunk tree below the root: one image chunk chains all its blocks but the
last; a longer image compresses every block and every parent but the root. -/
def treeComps (len : Nat) : Nat :=
  if chunkCount len ≤ 1 then blockCount len - 1 else blockCount len + chunkCount len - 2

/-- Where each part of `termRows len _ _ b` lives. -/
def imageBase (b : Nat) : Nat := b + constWords
def blockBase (len b : Nat) : Nat := imageBase b + imageWords len
def rootBase (len b : Nat) : Nat := blockBase len b + freshWords * treeComps len
def accBase (len b : Nat) : Nat := rootBase len b + freshWords * 32
/-- Where coordinate `i` of the new accumulator lives. -/
def sumLoc (len b i : Nat) : Nat := accBase len b + 2 * i + 1
/-- The chunk counters from `constCount` on (`xconstRows`). -/
def xconstBase (len b : Nat) : Nat := accBase len b + 2048
/-- Words `b .. b + termWords len - 1`. -/
def termWords (len : Nat) : Nat := xconstBase len 0 + (chunkCount len - constCount)

/-- The whole chunk tree of the image of `len` bytes. -/
def treeOf (len b : Nat) : OutLoc × List SlabAndRow × Nat :=
  nodeEmit b (imageBase b) (xconstBase len b) len 0 (chunkCount len) (blockBase len b)

#guard (List.range 6).all fun c => let len := [174, 1024, 1025, 3000, 4097, 9000][c]!
  (treeOf len 0).2.2 = rootBase len 0

/-- The rows for one image of `len` bytes added (`add`) to or subtracted from the accumulator
whose coordinate `i` is word `accIn i`. -/
def termRows (len : Nat) (add : Bool) (accIn : Fin 1024 → Nat) (b : Nat) : List SlabAndRow :=
  constRows b ++ maskRows (imageBase b) len ++
    (xconstRows (xconstBase len b) (chunkCount len) ++ (treeOf len b).2.1) ++
    rootRows b (treeOf len b).1 (rootBase len b) ++
    (List.finRange 1024).flatMap fun i =>
      accRows add (accIn i) (coordLin (rootBase len b) i.val) (accBase len b + 2 * i.val) (sumLoc len b i.val)

theorem u_toNat (x : BitVec 64) : (u x).toNat = x.toNat % 2 ^ 32 := by
  simp [u, BitVec.toNat_setWidth]

theorem coord_eval (n i : Nat) (w : Nat → BitVec 64) :
    ((coordLin n i).eval w).toNat % 65536 =
      (((w (xofLoc n (i / 32) ((i % 32) / 2))).toNat % 2 ^ 32) >>> (16 * (i % 2))) % 65536 := by
  by_cases ev : i % 2 = 0
  · simp only [coordLin, ev, ↓reduceIte, eval_word, Nat.mul_zero, Nat.shiftRight_zero]
    omega
  · simp only [coordLin, ev, ↓reduceIte, eval_shift]
    rw [eval_srl _ _ (by decide), BitVec.toNat_ushiftRight, show i % 2 = 1 by omega,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, show UInt8.toNat 16 = 16 from rfl]
    omega

/-- The root output is the whole chunk tree. -/
theorem rootOutput_chunks (img : List UInt8) (h : 0 < img.length) :
    rootOutput img = node (chunkList img 0 (chunkCount img.length)) 0 := by
  rw [rootOutput, pieces_eq 1023 img h]
  simp [chunkList, chunkCount]

/-- **The lattice term of one image.** For every trace satisfying `termRows len add accIn b`,
coordinate `i` of the new accumulator is the old coordinate plus (`add`) or minus the lattice hash
coordinate `i` of the image the trace holds, modulo `2^16`. Any length up to `2^32` bytes:
Solana's largest account image is `73 + 10 MiB`. -/
theorem termRows_sound (len : Nat) (hl : 0 < len) (hl' : len ≤ 2 ^ 32) (add : Bool)
    (accIn : Fin 1024 → Nat) (b : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ termRows len add accIn b, r.Sat w) :
    ∀ i : Fin 1024, ((w (sumLoc len b i.val)).toNat % 65536 : Int) =
      (((w (accIn i)).toNat % 65536 : Int) +
        (if add then 1 else -1) * ((lattice (imageOf w (imageBase b) len) i).val : Int)) % 65536 := by
  simp only [termRows, List.mem_append] at h
  have k := consts_of b w (fun r hr => h r (.inl (.inl (.inl (.inl hr)))))
  have hmask : ∀ r ∈ maskRows (imageBase b) len, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inr hr))))
  have hx : ∀ r ∈ xconstRows (xconstBase len b) (chunkCount len), r.Sat w :=
    fun r hr => h r (.inl (.inl (.inr (.inl hr))))
  have ht : ∀ r ∈ (treeOf len b).2.1, r.Sat w := fun r hr => h r (.inl (.inl (.inr (.inr hr))))
  let img := imageOf w (imageBase b) len
  have himg : img.length = len := imageOf_length w _ len
  have tree := nodeEmit_sound w b (imageBase b) (xconstBase len b) len k hmask hx hl'
    (chunkCount len) 0 (blockBase len b) (by unfold chunkCount; omega) (by omega) ht
  have rr : rootOutput (imageOf w (imageBase b) len) =
      node (chunkList (imageOf w (imageBase b) len) 0 (chunkCount len)) 0 := by
    have := rootOutput_chunks img (by omega)
    rwa [himg] at this
  rw [← rr] at tree
  have hroot := rootRows_sound w b k (treeOf len b).1 (rootOutput img) (rootBase len b)
    (fun r hr => h r (.inl (.inr hr))) tree.cv tree.msg tree.len tree.flags tree.lenLe tree.rootLt
  intro ⟨i, hi⟩
  have acc := accRows_sound add (accIn ⟨i, hi⟩) (coordLin (rootBase len b) i) (accBase len b + 2 * i)
    (sumLoc len b i) w (fun r hr => h r (.inr (List.mem_flatMap.2 ⟨⟨i, hi⟩, List.mem_finRange _, hr⟩)))
  rw [acc]
  have word := hroot (i / 32) (by omega) ⟨(i % 32) / 2, by omega⟩
  have x := congrArg UInt32.toNat word
  rw [u_toNat] at x
  have c := coord_eval (rootBase len b) i w
  dsimp only at x
  rw [x] at c
  have lat : ((lattice img ⟨i, hi⟩).val : Int) =
      ((((coordLin (rootBase len b) i).eval w).toNat % 65536 : Nat) : Int) := by
    rw [c]; rfl
  rw [show ((lattice (imageOf w (imageBase b) len) ⟨i, hi⟩).val : Int) = _ from lat]
  rw [Int.natCast_emod]
  rfl

/-! ## The emitted circuit -/

/-- The accumulator's input coordinate `i` in `termCircuit`: after the term's own words. -/
def accInLoc (len : Nat) (i : Fin 1024) : Nat := termWords len + i.val

/-- One image of `len` bytes added to an accumulator. Public words: the 1024 input coordinates,
then the 1024 output coordinates. -/
def termCircuit (len : Nat) : SlabCircuit where
  numWords := termWords len + 1024
  pubIoWords := (List.finRange 1024).map (accInLoc len) ++ (List.range 1024).map (sumLoc len 0)
  andRows := termRows len true (accInLoc len) 0

/-- **What the emitted circuit says.** A satisfying trace of `termCircuit len` with public words
`pubIo` has, at each output coordinate, the input coordinate plus the lattice hash coordinate of
the image the trace holds, modulo `2^16`. -/
theorem termCircuit_sound (len : Nat) (hl : 0 < len) (hl' : len ≤ 2 ^ 32)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (h : (termCircuit len).Sat pubIo w) :
    ∀ i : Fin 1024, ((w (sumLoc len 0 i.val)).toNat % 65536 : Int) =
      (((w (accInLoc len i)).toNat % 65536 : Int) +
        ((lattice (imageOf w (imageBase 0) len) i).val : Int)) % 65536 := by
  intro i
  have rows : ∀ r ∈ termRows len true (accInLoc len) 0, r.Sat w :=
    fun r hr => h.2.2.1 r (List.mem_append_right _ hr)
  have := termRows_sound len hl hl' true (accInLoc len) 0 w rows i
  simp only [↓reduceIte, Int.one_mul] at this
  exact this

end PanZk.Solana.LatticeSlab
