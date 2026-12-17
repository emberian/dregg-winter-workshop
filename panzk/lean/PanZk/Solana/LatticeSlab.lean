import PanZk.Solana.Blake3Arx
import PanZk.Passkey.Sha256Slab

/-!
# The lattice hash of one account image, and its addition to an accumulator

`termRows` and `termInsts` are the circuit for one live account image of `len` bytes
(`0 < len ≤ 2^32`). The image is read from its own words and hashed as `Blake3.node` does
(`nodeEmit`, `chunkEmit`): every block of a chunk but the last is compressed and chained, and every
parent is compressed once more for its chaining value. The root output is then compressed 32 times
with `ROOT` and output counters `0 .. 31` (the 2048-byte extended output, `rootInsts`). Finally the
1024 `u16` coordinates are added to (or subtracted from) an accumulator of 1024 words whose low
16 bits are the lattice vector (`accRows`).

Every BLAKE3 compression is one instance of `Blake3Arx.prog` (`Blake3Arx.inst`: 28 input words,
16 output words), which a slab circuit runs in its add-rotate-xor block (`termCircuit`, a
`SlabArxCircuit`). The AND rows hold only the constants, the mask of the last image word and the
accumulation.

`termRows_sound`: on every trace satisfying the rows and the compression instances, the
accumulator's output coordinates are its input coordinates plus (or minus)
`Blake3.lattice (imageOf ...)`, modulo `2^16`, where the image is the byte string the trace's image
words hold. That is the step `DeltaReplay.project_sound` took as its native hypothesis.

Words, from base `b`: the constant words (`cb = b`: `v` for `v < 80`, then the IV), the image
words (`b + 88 + j`; the last partial word is masked by one AND row from a free word), the 32 root
compressions, the tree's parents level by level, the chunks' blocks (`256` words a chunk), then one
carry word and one sum word per coordinate, then the chunk counters. The compressions run as a few
strided families per image (`treeInsts`, `termInsts`): block `j` of every chunk (`j < 15`), every
chunk's last block, the complete subtrees of each level, the right edge, the root; every stride is
`0`, `1` or a power of two.
-/

namespace PanZk.Solana.LatticeSlab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabArx (SlabArxCircuit ArxBlock)
open PanZk.Passkey.Sha256Slab (u u_ofNat wd addRow sumLin addRow_sum andRow_eq)
open PanZk.Solana.Blake3
open PanZk.Solana.Blake3Arx (inst InstSat inst_sound)

set_option autoImplicit false

/-- Output words per compression. -/
def compWords : Nat := 16

theorem eq_u {w : Nat → BitVec 64} {i : Nat} {l : SlabLin}
    (h : (SlabAndRow.eqLin (wd i) l).Sat w) : u (w i) = u (l.eval w) := by
  have := (eqLin_sat_iff w _ _).1 h
  rw [eval_word] at this
  rw [this]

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

/-- Compression instances so far and the next free word. -/
structure St where
  insts : List (List Nat × List Nat)
  next : Nat

def startFlag (first : Bool) : UInt32 := if first then chunkStart else 0

/-- The blocks of one chunk whose counter is the word `tl`, each given by its message word
locations and byte length, chained from `cv`, as `Blake3.chunkOut` does. -/
def chunkEmit (cb tl : Nat) (cv : Fin 8 → Nat) (first : Bool) :
    List ((Fin 16 → Nat) × Nat) → St → OutLoc × St
  | [], st => (⟨cv, fun _ => cb, tl, 0, startFlag first ||| chunkEnd⟩, st)
  | [(m, l)], st => (⟨cv, m, tl, UInt32.ofNat l, startFlag first ||| chunkEnd⟩, st)
  | (m, _) :: b' :: bs, st =>
    chunkEmit cb tl (fun i => st.next + i.val) false (b' :: bs)
      ⟨st.insts ++ [inst cv m (paramsAt cb tl 64 (startFlag first)) st.next], st.next + compWords⟩

theorem chunkEmit_insts (cb tl : Nat) (cv : Fin 8 → Nat) (first : Bool)
    (bs : List ((Fin 16 → Nat) × Nat)) (st : St) :
    ∃ t, (chunkEmit cb tl cv first bs st).2.insts = st.insts ++ t := by
  induction bs generalizing cv first st with
  | nil => exact ⟨[], by simp [chunkEmit]⟩
  | cons b rest ih =>
    match rest, ih with
    | [], _ => exact ⟨[], by simp [chunkEmit]⟩
    | b' :: bs, ih =>
      obtain ⟨t, ht⟩ := ih (fun i => st.next + i.val) false _
      exact ⟨inst cv b.1 (paramsAt cb tl 64 (startFlag first)) st.next :: t,
        by rw [chunkEmit, ht, List.append_assoc]; rfl⟩

/-- The constant words a trace must carry. -/
structure Consts (w : Nat → BitVec 64) (cb : Nat) : Prop where
  small : ∀ v, v < constCount → u (w (cb + v)) = UInt32.ofNat v
  ivFull : ∀ k : Fin 8, u (w (cb + constCount + k.val)) = iv[k]

theorem consts_of (cb : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ constRows cb, r.Sat w) : Consts w cb :=
  have c := constRows_sound cb w h
  ⟨c.1, c.2⟩

def MsgInv (w : Nat → BitVec 64) (m : Fin 16 → Nat) (x : W16) : Prop := ∀ i : Fin 16, u (w (m i)) = x[i]
def CvInv (w : Nat → BitVec 64) (c : Fin 8 → Nat) (x : W8) : Prop := ∀ i : Fin 8, u (w (c i)) = x[i]

/-- `Blake3Arx.inst_sound` in this file's terms. -/
theorem instU (w : Nat → BitVec 64) (cv : Fin 8 → Nat) (msg : Fin 16 → Nat) (param : Fin 4 → Nat)
    (out : Nat) (h : InstSat w (inst cv msg param out)) (cvs : W8) (m : W16) (t : Nat)
    (len flags : UInt32) (hcv : CvInv w cv cvs) (hm : MsgInv w msg m)
    (h0 : u (w (param 0)) = UInt32.ofNat t) (h1 : u (w (param 1)) = UInt32.ofNat (t / 2 ^ 32))
    (h2 : u (w (param 2)) = len) (h3 : u (w (param 3)) = flags) :
    ∀ i : Fin 16, u (w (out + i.val)) = (compress cvs m t len flags)[i] :=
  inst_sound w cv msg param out h cvs m t len flags hcv hm h0 h1 h2 h3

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
    (h : ∀ x ∈ (chunkEmit cb tl cv first (blocks.map fun x => (x.1, x.2.1)) st).2.insts, InstSat w x) :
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
      obtain ⟨t', ht''⟩ := chunkEmit_insts cb tl (fun i => st.next + i.val) false
        ((y :: ys).map fun x => (x.1, x.2.1)) ⟨st.insts ++ [inst cv x.1
          (paramsAt cb tl 64 (startFlag first)) st.next], st.next + compWords⟩
      have hc : InstSat w (inst cv x.1 (paramsAt cb tl 64 (startFlag first)) st.next) := h _ (by
            simp only [List.map_cons] at ht''; rw [ht'']
            exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
      obtain ⟨p0, p1, p2, p3⟩ := paramsAt_sound (len := 64) (flags := startFlag first) k ht ht'
        (by decide) (startFlag_lt first).2.1
      have out := instU w cv x.1 _ st.next hc cvs (blockWords x.2.2) t 64 (startFlag first)
        hcv hm p0 p1 p2 p3
      have next : CvInv w (fun i => st.next + i.val)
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

/-- The compression of an output that gives its chaining value (`Output.chain`), writing `n`. -/
def chainInst (cb : Nat) (ol : OutLoc) (n : Nat) : List Nat × List Nat :=
  inst ol.cv ol.msg (paramsAt cb ol.ctr ol.len ol.flags) n

theorem chainInst_sound (w : Nat → BitVec 64) (cb : Nat) (k : Consts w cb) (ol : OutLoc) (o : Output)
    (hi : OutInv w ol o) (n : Nat) (h : InstSat w (chainInst cb ol n)) :
    ∀ i : Fin 8, u (w (n + i.val)) = o.chain[i] := by
  obtain ⟨p0, p1, p2, p3⟩ := paramsAt_sound (len := ol.len) (flags := ol.flags) k hi.ctr hi.ctrLt
    (by have := hi.lenLe; unfold constCount; omega) hi.flagsLt
  have out := instU w _ _ _ n h o.cv o.block o.counter ol.len ol.flags hi.cv hi.msg
    p0 p1 p2 p3
  intro i
  rw [out ⟨i.val, by omega⟩, Output.chain, hi.len, hi.flags]
  simp [first8]

/-! ## The extended output -/

/-- The 32 root compressions of `ol`, compression `t` writing `n + compWords * t`. -/
def rootInsts (cb : Nat) (ol : OutLoc) (n : Nat) : List (List Nat × List Nat) :=
  (List.range 32).map fun t =>
    inst ol.cv ol.msg (params cb t ol.len (ol.flags ||| rootFlag)) (n + compWords * t)

/-- Output word `i` of root block `t`. -/
def xofLoc (n t i : Nat) : Nat := n + compWords * t + i

theorem rootInsts_sound (w : Nat → BitVec 64) (cb : Nat) (k : Consts w cb) (ol : OutLoc) (o : Output)
    (n : Nat) (h : ∀ x ∈ rootInsts cb ol n, InstSat w x) (hcv : CvInv w ol.cv o.cv)
    (hm : MsgInv w ol.msg o.block) (hl : ol.len = o.len) (hf : ol.flags = o.flags)
    (hlen : ol.len.toNat ≤ 64) (hfl : (ol.flags ||| rootFlag).toNat < constCount) :
    ∀ t, t < 32 → ∀ i : Fin 16, u (w (xofLoc n t i.val)) = (o.root t)[i] := by
  intro t ht i
  have one : InstSat w (inst ol.cv ol.msg (params cb t ol.len (ol.flags ||| rootFlag))
      (n + compWords * t)) := h _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)
  obtain ⟨p0, p1, p2, p3⟩ := params_sound (t := t) (len := ol.len) (flags := ol.flags ||| rootFlag) k
    (by unfold constCount; omega) (by unfold constCount; omega) hfl
  have := instU w _ _ _ _ one o.cv o.block t ol.len (ol.flags ||| rootFlag) hcv hm p0 p1 p2 p3 i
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

`nodeEmit cb ib xb len P a n` hashes chunks `a .. a + n - 1` of the image as `Blake3.node` does:
one chunk with counter `a`, or the left subtree of `splitAt n` chunks and the right subtree, each
compressed once more for its chaining value, under a parent output. The placement `P` says where
each compression writes: block `j` of chunk `c` at `P.blk c + compWords * j`, the chaining
compression of the node of `n` chunks from chunk `a` at `P.cvAt a n`. The instances come back in
the tree's order; the circuit runs the same instances grouped by families (`treeInsts`), and
`tree_mem` says each of the tree's instances is among them.

`nodeEmit_sound` is stated per subtree and for every placement: its instances output `node` of
exactly those chunks. A chunk range is therefore a self-contained unit (the leaf of a proof tree
over a long image) and the parent compression (`chainInst` of its two children) is the join. -/

/-- The word holding chunk counter `t`: word `t` of the counter table from `xb` (`xconstRows`). -/
def ctrLoc (xb t : Nat) : Nat := xb + t

/-- The counters `0 .. chunks - 1` as constant words from `xb`. -/
def xconstRows (xb chunks : Nat) : List SlabAndRow :=
  (List.range chunks).map fun j => SlabAndRow.eqLin (wd (xb + j)) (SlabLin.const (BitVec.ofNat 64 j))

theorem ctrLoc_sound (w : Nat → BitVec 64) (xb chunks : Nat)
    (h : ∀ r ∈ xconstRows xb chunks, r.Sat w) (t : Nat) (ht : t < chunks) :
    u (w (ctrLoc xb t)) = UInt32.ofNat t := by
  have e := eq_u (h _ (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩))
  rw [ctrLoc, e, eval_const, u_ofNat]

/-- Where the chunk tree's compressions write: block `j` of chunk `c` at `blk c + compWords * j`,
the chaining compression of the node of `n` chunks from chunk `a` at `cvAt a n`. -/
structure Place where
  blk : Nat → Nat
  cvAt : Nat → Nat → Nat

/-- The parent output over two children whose chaining compressions write `l` and `r`. -/
def parentLoc (cb l r : Nat) : OutLoc :=
  ⟨ivCv cb, fun i => if i.val < 8 then l + i.val else r + (i.val - 8), cb, 64, parentFlag⟩

/-- Chunk `c` read from the image: its output and its compressions (every block but the last). -/
def leafEmit (cb ib xb len : Nat) (P : Place) (c : Nat) : OutLoc × St :=
  chunkEmit cb (ctrLoc xb c) (ivCv cb) true (chunkShape cb ib len c) ⟨[], P.blk c⟩

/-- The output of the node of `n` chunks from chunk `a`, without its compressions. -/
def nodeOut (cb ib xb len : Nat) (P : Place) (a n : Nat) : OutLoc :=
  if n ≤ 1 then (leafEmit cb ib xb len P a).1
  else parentLoc cb (P.cvAt a (splitAt n)) (P.cvAt (a + splitAt n) (n - splitAt n))

/-- Chunks `a .. a + n - 1`: the output and the compression instances, in the tree's order. -/
def nodeEmit (cb ib xb len : Nat) (P : Place) (a n : Nat) : OutLoc × List (List Nat × List Nat) :=
  if h : n ≤ 1 then
    let c := leafEmit cb ib xb len P a
    (c.1, c.2.insts)
  else
    let l := nodeEmit cb ib xb len P a (splitAt n)
    let r := nodeEmit cb ib xb len P (a + splitAt n) (n - splitAt n)
    (parentLoc cb (P.cvAt a (splitAt n)) (P.cvAt (a + splitAt n) (n - splitAt n)),
     l.2 ++ r.2 ++ [chainInst cb l.1 (P.cvAt a (splitAt n)),
       chainInst cb r.1 (P.cvAt (a + splitAt n) (n - splitAt n))])
termination_by n
decreasing_by
  all_goals (have := splitAt_lt (n := n) (by omega); have := splitAt_pos n; omega)

theorem nodeEmit_fst (cb ib xb len : Nat) (P : Place) (a n : Nat) :
    (nodeEmit cb ib xb len P a n).1 = nodeOut cb ib xb len P a n := by
  rw [nodeEmit]; unfold nodeOut
  by_cases h : n ≤ 1 <;> simp only [h, ↓reduceDIte, ↓reduceIte]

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

theorem nodeEmit_sound (w : Nat → BitVec 64) (cb ib xb len : Nat) (P : Place) (k : Consts w cb)
    (hmask : ∀ r ∈ maskRows ib len, r.Sat w) (hx : ∀ r ∈ xconstRows xb (chunkCount len), r.Sat w)
    (hlen : len ≤ 2 ^ 32) :
    ∀ n a, 1 ≤ n → a + n ≤ chunkCount len →
      (∀ x ∈ (nodeEmit cb ib xb len P a n).2, InstSat w x) →
      OutInv w (nodeEmit cb ib xb len P a n).1 (node (chunkList (imageOf w ib len) a n) a) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a hn ha h
  let img := imageOf w ib len
  have himg : img.length = len := imageOf_length w ib len
  have hcount : chunkCount len ≤ 2 ^ 32 := by unfold chunkCount; omega
  rw [nodeEmit] at h ⊢
  rw [node, chunkList_length]
  by_cases one : n ≤ 1
  · have n1 : n = 1 := by omega
    subst n1
    simp only [one, ↓reduceDIte, leafEmit] at h ⊢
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
    have ht := ctrLoc_sound w xb (chunkCount len) hx a (by omega)
    rw [shape] at h ⊢
    have hc := chunkEmit_sound w cb (ctrLoc xb a) a k ht (by omega) blocks ok (ivCv cb) iv
      (fun i => k.ivFull i) true ⟨[], P.blk a⟩ h
    rw [pcs] at hc
    obtain ⟨hcv, hm, hl, hf, hctr, hloc, hle⟩ := hc
    obtain ⟨f, hff⟩ := chunkEmit_flags cb (ctrLoc xb a) (ivCv cb) true
      (blocks.map fun x => (x.1, x.2.1)) ⟨[], P.blk a⟩
    have fl := startFlag_lt f
    refine ⟨hcv, hm, by rw [hloc, hctr]; exact ht, by rw [hctr]; omega, hl, hf, hle, ?_, ?_⟩
    · rw [hff]; exact fl.2.2
    · rw [hff]; exact fl.1
  · simp only [one, ↓reduceDIte] at h ⊢
    have two : 2 ≤ n := by omega
    have kpos := splitAt_pos n
    have klt := splitAt_lt two
    rw [chunkList_take img a n _ (by omega), chunkList_drop img a n]
    simp only [List.mem_append] at h
    have il := ih (splitAt n) klt a (by omega) (by omega) (fun x hx => h x (.inl (.inl hx)))
    have ir := ih (n - splitAt n) (by omega) (a + splitAt n) (by omega) (by omega)
      (fun x hx => h x (.inl (.inr hx)))
    have cl := chainInst_sound w cb k _ _ il _ (h _ (.inr (List.mem_cons_self ..)))
    have cr := chainInst_sound w cb k _ _ ir _
      (h _ (.inr (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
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

/-! ## The tree's compressions by families

`treeInsts` lists the tree's compressions grouped so that each group is one strided family under
a placement whose words advance by a fixed stride per instance (`flatPlace`): block `j` of every
chunk where it is not the last block (`blockFamily j`, chunks in order, `j < 15`), every chunk's
last block compressed for its chaining value (`finalInsts`: the full chunks, then a shorter last
chunk), the complete subtrees of `2^m` chunks below the root for `m = 1 .. levels C`
(`levelFamily m`, in chunk order), and the nodes of the right edge that are not complete subtrees,
below the root, bottom up (`spineInsts`). Each group only reads words its predecessors wrote.
`tree_mem`: every compression of `nodeEmit` over the whole image is in `treeInsts`. -/

/-- Levels of the tree over `C` chunks: subtrees of `2 ^ m` chunks for `1 ≤ m ≤ levels C`, and
`2 ^ levels n` is the least power of two not below `n` (`n ≥ 2`). -/
def levels (C : Nat) : Nat := if C ≤ 1 then 0 else (C - 1).log2 + 1

/-- The node of `n` chunks from chunk `a` is a complete subtree in place: `n` is a power of two
dividing `a`. -/
def aligned (a n : Nat) : Bool := 2 ^ n.log2 == n && a % n == 0

/-- The nodes along the right edge of the node of `n` chunks from chunk `a`, top down. -/
def rightSpine (a n : Nat) : List (Nat × Nat) :=
  if h : n ≤ 1 then [] else (a, n) :: rightSpine (a + splitAt n) (n - splitAt n)
termination_by n
decreasing_by have := splitAt_lt (n := n) (by omega); have := splitAt_pos n; omega

/-- The chaining compression of the node of `n` chunks from chunk `a`. -/
def chainOfNode (cb ib xb len : Nat) (P : Place) (a n : Nat) : List Nat × List Nat :=
  chainInst cb (nodeOut cb ib xb len P a n) (P.cvAt a n)

/-- Block `j` of every chunk whose last block it is not, in chunk order. -/
def blockFamily (cb ib xb len : Nat) (P : Place) (j : Nat) : List (List Nat × List Nat) :=
  (List.range (chunkCount len)).filterMap fun c => (leafEmit cb ib xb len P c).2.insts[j]?

/-- Every chunk's last block, compressed for the chunk's chaining value when the image has two or
more chunks: the chunks of 1024 bytes, then a shorter last chunk. -/
def finalInsts (cb ib xb len : Nat) (P : Place) : List (List Nat × List Nat) :=
  ((List.range (chunkCount len)).filter fun c => 2 ≤ chunkCount len && chunkLen len c == 1024).map
      (fun c => chainOfNode cb ib xb len P c 1) ++
    ((List.range (chunkCount len)).filter fun c => 2 ≤ chunkCount len && chunkLen len c != 1024).map
      (fun c => chainOfNode cb ib xb len P c 1)

/-- The `q`-th complete subtree of `2 ^ m` chunks reads its children where the others of its
level do: all but a pair of chunks ending in a last chunk shorter than 1024 bytes, whose
chaining compression is placed after the last block (`flatPlace`). -/
def regular (len m q : Nat) : Bool :=
  !(m == 1 && 2 * q + 2 == chunkCount len && chunkLen len (chunkCount len - 1) != 1024)

/-- The complete subtrees of `2 ^ m` chunks below the root, the `q`-th over chunks `q 2^m ..`,
in order, the one that is not `regular` last. -/
def levelFamily (cb ib xb len : Nat) (P : Place) (m : Nat) : List (List Nat × List Nat) :=
  ((List.range (chunkCount len / 2 ^ m)).filter fun q => 2 ^ m != chunkCount len && regular len m q).map
      (fun q => chainOfNode cb ib xb len P (q * 2 ^ m) (2 ^ m)) ++
    ((List.range (chunkCount len / 2 ^ m)).filter fun q => 2 ^ m != chunkCount len && !regular len m q).map
      (fun q => chainOfNode cb ib xb len P (q * 2 ^ m) (2 ^ m))

/-- The right edge's nodes below the root that are not complete subtrees, bottom up. -/
def spineInsts (cb ib xb len : Nat) (P : Place) : List (List Nat × List Nat) :=
  (((rightSpine 0 (chunkCount len)).filter fun p => p.2 != chunkCount len && !aligned p.1 p.2).reverse).map
    fun p => chainOfNode cb ib xb len P p.1 p.2

/-- The tree's compressions by families. -/
def treeInsts (cb ib xb len : Nat) (P : Place) : List (List Nat × List Nat) :=
  (List.range 15).flatMap (blockFamily cb ib xb len P) ++ finalInsts cb ib xb len P ++
    (List.range' 1 (levels (chunkCount len))).flatMap (levelFamily cb ib xb len P) ++
    spineInsts cb ib xb len P

theorem chunkEmit_length (cb tl : Nat) (cv : Fin 8 → Nat) (first : Bool)
    (bs : List ((Fin 16 → Nat) × Nat)) (st : St) :
    (chunkEmit cb tl cv first bs st).2.insts.length = st.insts.length + (bs.length - 1) := by
  induction bs generalizing cv first st with
  | nil => simp [chunkEmit]
  | cons b rest ih =>
    match rest, ih with
    | [], _ => simp [chunkEmit]
    | b' :: bs, ih =>
      rw [chunkEmit, ih]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem log2_pred_pow {m : Nat} (hm : 1 ≤ m) : (2 ^ m - 1).log2 = m - 1 := by
  have p : 2 ^ (m - 1) * 2 = 2 ^ m := by rw [← Nat.pow_succ]; congr 1; omega
  have pos := Nat.two_pow_pos (m - 1)
  apply Nat.le_antisymm
  · have := (Nat.log2_lt (n := 2 ^ m - 1) (k := m) (by omega)).2 (by omega)
    omega
  · exact (Nat.le_log2 (by omega)).2 (by omega)

theorem aligned_iff (a n : Nat) : aligned a n = true ↔ ∃ m, n = 2 ^ m ∧ 2 ^ m ∣ a := by
  unfold aligned
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, d⟩
    exact ⟨n.log2, e.symm, by rw [e]; exact Nat.dvd_of_mod_eq_zero d⟩
  · rintro ⟨m, rfl, d⟩
    exact ⟨by rw [Nat.log2_two_pow], Nat.mod_eq_zero_of_dvd d⟩

/-- A complete subtree of two or more chunks splits into two complete halves. -/
theorem aligned_split {a n : Nat} (h : aligned a n = true) (two : 2 ≤ n) :
    splitAt n + splitAt n = n ∧ aligned a (splitAt n) = true ∧
      aligned (a + splitAt n) (splitAt n) = true := by
  obtain ⟨m, rfl, d⟩ := (aligned_iff a n).1 h
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with e | e
    · subst e; simp at two
    · exact e
  have hs : splitAt (2 ^ m) = 2 ^ (m - 1) := by unfold splitAt; rw [log2_pred_pow hm]
  have p : 2 ^ (m - 1) * 2 = 2 ^ m := by rw [← Nat.pow_succ]; congr 1; omega
  have half : 2 ^ (m - 1) ∣ 2 ^ m := ⟨2, by omega⟩
  rw [hs]
  refine ⟨by omega, (aligned_iff _ _).2 ⟨m - 1, rfl, Nat.dvd_trans half d⟩,
    (aligned_iff _ _).2 ⟨m - 1, rfl, Nat.dvd_add (Nat.dvd_trans half d) (Nat.dvd_refl _)⟩⟩

theorem splitAt_pow (n : Nat) : splitAt n = 2 ^ (n - 1).log2 := rfl

/-- Along the right edge, each node of `m` chunks from `a` ends where the edge ends, and
`2 splitAt m` divides `a` when it does at the top. -/
theorem rightSpine_mem : ∀ n a0 a m, (a, m) ∈ rightSpine a0 n →
    2 ≤ m ∧ a + m = a0 + n ∧ (2 * splitAt n ∣ a0 → 2 * splitAt m ∣ a) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a0 a m h
  rw [rightSpine] at h
  by_cases one : n ≤ 1
  · simp [one] at h
  simp only [one, ↓reduceDIte, List.mem_cons, Prod.mk.injEq] at h
  have klt := splitAt_lt (n := n) (by omega)
  have kpos := splitAt_pos n
  rcases h with ⟨rfl, rfl⟩ | h
  · exact ⟨by omega, rfl, id⟩
  · obtain ⟨two, e, d⟩ := ih (n - splitAt n) (by omega) _ _ _ h
    -- `2 splitAt (n - k)` is a power of two at most `k = splitAt n`.
    have r2 : 2 ≤ n - splitAt n := rightSpine_two h
    have lt' : n - 1 < 2 * splitAt n := by
      have := Nat.lt_log2_self (n := n - 1); rw [Nat.pow_succ] at this; unfold splitAt; omega
    have lo : (n - splitAt n - 1).log2 < (n - 1).log2 :=
      (Nat.log2_lt (by omega)).2 (by unfold splitAt at lt' ⊢; omega)
    have e2 : 2 * splitAt (n - splitAt n) = 2 ^ ((n - splitAt n - 1).log2 + 1) := by
      rw [Nat.pow_succ']; rfl
    have hk : 2 * splitAt (n - splitAt n) ∣ splitAt n := by rw [e2]; exact Nat.pow_dvd_pow 2 lo
    exact ⟨two, by omega, fun d0 => d (Nat.dvd_add
      (Nat.dvd_trans hk (Nat.dvd_trans ⟨2, Nat.mul_comm _ _⟩ d0)) hk)⟩
where
  rightSpine_two {a0 n a m : Nat} (h : (a, m) ∈ rightSpine a0 n) : 2 ≤ n := by
    rw [rightSpine] at h
    by_cases one : n ≤ 1
    · simp [one] at h
    · omega

theorem rightSpine_next : ∀ n a0 a m, (a, m) ∈ rightSpine a0 n → 2 ≤ m - splitAt m →
    (a + splitAt m, m - splitAt m) ∈ rightSpine a0 n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a0 a m h two
  rw [rightSpine] at h ⊢
  by_cases one : n ≤ 1
  · simp [one] at h
  simp only [one, ↓reduceDIte, List.mem_cons, Prod.mk.injEq] at h ⊢
  have klt := splitAt_lt (n := n) (by omega)
  rcases h with ⟨rfl, rfl⟩ | h
  · refine .inr ?_
    rw [rightSpine]
    simp [show ¬ (m - splitAt m ≤ 1) by omega]
  · exact .inr (ih (n - splitAt n) (by have := splitAt_pos n; omega) _ _ _ h two)

/-- A node of the tree over `C` chunks: one chunk, a complete subtree in place, or a node of the
right edge. -/
def TreeNode (C a n : Nat) : Prop :=
  1 ≤ n ∧ a + n ≤ C ∧ (n = 1 ∨ aligned a n = true ∨ (a, n) ∈ rightSpine 0 C)

theorem treeNode_children {C a n : Nat} (h : TreeNode C a n) (two : 2 ≤ n) :
    TreeNode C a (splitAt n) ∧ TreeNode C (a + splitAt n) (n - splitAt n) := by
  obtain ⟨_, le, kind⟩ := h
  have klt := splitAt_lt two
  have kpos := splitAt_pos n
  rcases kind with one | al | sp
  · omega
  · obtain ⟨e, l, r⟩ := aligned_split al two
    exact ⟨⟨kpos, by omega, .inr (.inl l)⟩, ⟨by omega, by omega, .inr (.inl (by rw [show n - splitAt n = splitAt n by omega]; exact r))⟩⟩
  · obtain ⟨_, _, d⟩ := rightSpine_mem C 0 a n sp
    have da : 2 * splitAt n ∣ a := d (Nat.dvd_zero _)
    refine ⟨⟨kpos, by omega, .inr (.inl ((aligned_iff _ _).2 ⟨(n - 1).log2, rfl,
      Nat.dvd_trans ⟨2, Nat.mul_comm _ _⟩ da⟩))⟩, ⟨by omega, by omega, ?_⟩⟩
    by_cases r1 : n - splitAt n = 1
    · exact .inl r1
    · exact .inr (.inr (rightSpine_next C 0 a n sp (by omega)))

theorem mem_treeInsts {cb ib xb len : Nat} {P : Place} {x : List Nat × List Nat} :
    x ∈ treeInsts cb ib xb len P ↔
      (∃ j ∈ List.range 15, x ∈ blockFamily cb ib xb len P j) ∨ x ∈ finalInsts cb ib xb len P ∨
      (∃ m ∈ List.range' 1 (levels (chunkCount len)), x ∈ levelFamily cb ib xb len P m) ∨
      x ∈ spineInsts cb ib xb len P := by
  simp only [treeInsts, List.mem_append, List.mem_flatMap, or_assoc]

/-- The chaining compression of every node below the root is in `treeInsts`. -/
theorem chain_mem (cb ib xb len : Nat) (P : Place) {a n : Nat} (h : TreeNode (chunkCount len) a n)
    (lt : n < chunkCount len) : chainOfNode cb ib xb len P a n ∈ treeInsts cb ib xb len P := by
  obtain ⟨pos, le, kind⟩ := h
  rw [mem_treeInsts]
  by_cases one : n = 1
  · subst one
    refine .inr (.inl ?_)
    unfold finalInsts
    rw [List.mem_append]
    by_cases full : chunkLen len a = 1024
    · exact .inl (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨List.mem_range.2 (by omega),
        by simp [full]; omega⟩, rfl⟩)
    · exact .inr (List.mem_map.2 ⟨a, List.mem_filter.2 ⟨List.mem_range.2 (by omega),
        by simp [full]; omega⟩, rfl⟩)
  by_cases al : aligned a n = true
  · obtain ⟨m, rfl, d⟩ := (aligned_iff a _).1 al
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with e | e
      · subst e; simp at one
      · exact e
    have C2 : 2 ≤ chunkCount len := by have := Nat.one_lt_two_pow (n := m) (by omega); omega
    have mle : m ≤ (chunkCount len - 1).log2 := (Nat.le_log2 (by omega)).2 (by omega)
    have lv : levels (chunkCount len) = (chunkCount len - 1).log2 + 1 := by
      unfold levels; simp only [show ¬ chunkCount len ≤ 1 by omega, ↓reduceIte]
    refine .inr (.inr (.inl ⟨m, List.mem_range'_1.2 ⟨hm, by omega⟩, ?_⟩))
    obtain ⟨q, rfl⟩ := d
    have pos2 := Nat.two_pow_pos m
    have hq : q + 1 ≤ chunkCount len / 2 ^ m :=
      (Nat.le_div_iff_mul_le pos2).2 (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega)
    unfold levelFamily
    rw [List.mem_append]
    by_cases rg : regular len m q = true
    · exact .inl (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨List.mem_range.2 hq, by simp [rg]; omega⟩, by
        rw [Nat.mul_comm]⟩)
    · exact .inr (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨List.mem_range.2 hq, by simp [rg]; omega⟩, by
        rw [Nat.mul_comm]⟩)
  · rcases kind with e | e | sp
    · exact absurd e one
    · exact absurd e al
    refine .inr (.inr (.inr (List.mem_map.2 ⟨(a, n), List.mem_reverse.2 (List.mem_filter.2 ⟨sp, ?_⟩), rfl⟩)))
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
    exact ⟨by omega, by simpa using al⟩

/-- **Every compression of the tree is among `treeInsts`.** -/
theorem tree_mem (cb ib xb len : Nat) (P : Place) :
    ∀ n a, TreeNode (chunkCount len) a n →
      ∀ x ∈ (nodeEmit cb ib xb len P a n).2, x ∈ treeInsts cb ib xb len P := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro a hn x hx
  rw [nodeEmit] at hx
  by_cases one : n ≤ 1
  · simp only [one, ↓reduceDIte] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have len16 : (leafEmit cb ib xb len P a).2.insts.length ≤ 15 := by
      unfold leafEmit
      rw [chunkEmit_length]
      simp only [chunkShape, List.length_map, List.length_range, List.length_nil]
      unfold blockCount chunkLen; omega
    rw [mem_treeInsts]
    refine .inl ⟨j, List.mem_range.2 (by omega), List.mem_filterMap.2 ⟨a,
      List.mem_range.2 (by have := hn.2.1; have := hn.1; omega), List.getElem?_eq_getElem hj⟩⟩
  · simp only [one, ↓reduceDIte, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    have two : 2 ≤ n := by omega
    have klt := splitAt_lt two
    have kpos := splitAt_pos n
    obtain ⟨hl, hr⟩ := treeNode_children hn two
    have le := hn.2.1
    rcases hx with (hx | hx) | hx | hx
    · exact ih _ klt _ hl x hx
    · exact ih _ (by omega) _ hr x hx
    · rw [hx, nodeEmit_fst]; exact chain_mem cb ib xb len P hl (by omega)
    · rw [hx, nodeEmit_fst]; exact chain_mem cb ib xb len P hr (by omega)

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

/-! ## The accumulation as one uniform row block

The 1024 coordinate updates are one template over two coordinates (`accTemplate`: coordinate
`2 r` reads the low half of root output word `r`, coordinate `2 r + 1` its high half) at 512
strided positions (`accBlock`): the accumulator words advance by `2 A.2` per instance, the root
output word by `1`, the carry and sum words by `4`. -/

/-- Accumulator word `i` when the accumulator's words advance by `A.2` from `A.1`. -/
def accAt (A : Nat × Nat) (i : Fin 1024) : Nat := A.1 + A.2 * i.val

/-- Two coordinates over word codes: accumulator words `0`, `1`, root output word `2`, carry and
sum words `3`, `4` and `5`, `6`. -/
def accTemplate (add : Bool) : List SlabAndRow :=
  accRows add 0 (wd 2) 3 4 ++ accRows add 1 (SlabLin.shift 2 (.srl 16)) 5 6

/-- The 1024 coordinates added (`add`) to or subtracted from the accumulator `A`, from the root
output words at `n`, carry and sum words from `c`. -/
def accBlock (add : Bool) (A : Nat × Nat) (n c : Nat) : UniformRowBlock :=
  ⟨512, 0, [.affine A.1 (2 * A.2), .affine (A.1 + A.2) (2 * A.2), .affine n 1, .affine c 4,
    .affine (c + 1) 4, .affine (c + 2) 4, .affine (c + 3) 4], accTemplate add, []⟩

/-- **The block computes every coordinate.** On a trace satisfying the block's rows, the sum
word of coordinate `i` is its accumulator word plus (or minus) coordinate `i` of the root output,
modulo `2^16`. -/
theorem accBlock_sound (add : Bool) (A : Nat × Nat) (n c : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ (accBlock add A n c).unrollAnd, r.Sat w) (i : Fin 1024) :
    ((w (c + 2 * i.val + 1)).toNat % 65536 : Int) =
      (((w (accAt A i)).toNat % 65536 : Int) +
        (if add then 1 else -1) * (((coordLin n i.val).eval w).toNat % 65536 : Int)) % 65536 := by
  obtain ⟨i, hi⟩ := i
  let r := i / 2
  have hr : r < 512 := by omega
  have tm : ∀ row ∈ accTemplate add, row.Sat ((accBlock add A n c).view r w) := fun row hrow =>
    (Dsig.Compiler.SlabGadgets.UniformRowBlock.instAnd_sat _ r w row).1
      (h _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, List.mem_map.2 ⟨row, hrow, rfl⟩⟩))
  have v : ∀ k off st, (accBlock add A n c).refs[k]? = some (.affine off st) →
      (accBlock add A n c).view r w k = w (off + r * st) := by
    intro k off st e
    simp [UniformRowBlock.view, e, BlockRef.value]
  have xw : xofLoc n (i / 32) ((i % 32) / 2) = n + r * 1 := by unfold xofLoc compWords; omega
  by_cases ev : i % 2 = 0
  · have s := accRows_sound add 0 (wd 2) 3 4 _ (fun row hr => tm row (List.mem_append_left _ hr))
    rw [v 4 (c + 1) 4 rfl, v 0 A.1 (2 * A.2) rfl, eval_word, v 2 n 1 rfl] at s
    have cl : (coordLin n i).eval w = w (n + r * 1) := by
      simp only [coordLin, ev, ↓reduceIte, eval_word, xw]
    rw [cl, show c + 2 * i + 1 = c + 1 + r * 4 by omega,
      show accAt A ⟨i, hi⟩ = A.1 + r * (2 * A.2) by
        simp only [accAt]; rw [show i = 2 * r by omega]; ac_rfl]
    exact s
  · have s := accRows_sound add 1 (SlabLin.shift 2 (.srl 16)) 5 6 _
      (fun row hr => tm row (List.mem_append_right _ hr))
    rw [v 6 (c + 3) 4 rfl, v 1 (A.1 + A.2) (2 * A.2) rfl, eval_shift, v 2 n 1 rfl] at s
    have cl : (coordLin n i).eval w = SlabShiftOp.eval (.srl 16) (w (n + r * 1)) := by
      simp only [coordLin, ev, ↓reduceIte, eval_shift, xw]
    rw [cl, show c + 2 * i + 1 = c + 3 + r * 4 by omega,
      show accAt A ⟨i, hi⟩ = A.1 + A.2 + r * (2 * A.2) by
        simp only [accAt]; rw [show i = 2 * r + 1 by omega, Nat.mul_add, Nat.mul_one]; ac_rfl]
    exact s

/-! ## One image -/

def constWords : Nat := constCount + 8

/-- Compressions of the chunk tree below the root: one image chunk chains all its blocks but the
last; a longer image compresses every block and every parent but the root. -/
def treeComps (len : Nat) : Nat :=
  if chunkCount len ≤ 1 then blockCount len - 1 else blockCount len + chunkCount len - 2

/-- Level `m ≥ 1` of the tree over `C` chunks holds a node of the right edge that is not a
complete subtree and not the root: bit `m - 1` of `C` is set, with a lower bit and a higher one. -/
def spineAt (C m : Nat) : Bool := C / 2 ^ (m - 1) % 2 == 1 && C % 2 ^ (m - 1) != 0 && 2 ^ m < C

/-- The level-`m` nodes below the root that are compressed for their chaining value: the complete
subtrees of `2 ^ m` chunks (none when that is the root), then the right edge's node there. -/
def slotCount (C m : Nat) : Nat := (if 2 ^ m = C then 0 else C / 2 ^ m) + (if spineAt C m then 1 else 0)

/-- Slots of the levels below level `m` (`m ≥ 1`). -/
def levelOff (C m : Nat) : Nat := ((List.range' 1 (m - 1)).map (slotCount C)).sum

/-- Blocks in chunk `c`. -/
def blocksIn (len c : Nat) : Nat := blockCount (chunkLen len c)

/-- Words of the chunk blocks: one chunk's blocks but the last; or `256` words per chunk (block
`j` of chunk `c` at `256 c + 16 j`, the last block's chaining compression at `256 c + 240`) and
the last chunk's blocks, the chaining compression after them. -/
def blockWords (len : Nat) : Nat :=
  if chunkCount len ≤ 1 then compWords * (blockCount len - 1)
  else 256 * (chunkCount len - 1) + compWords * blocksIn len (chunkCount len - 1)

/-- Where each part of `termRows len _ _ b` lives: constants, image words, the 32 root
compressions, the level slots, the chunk blocks, the accumulator, the counter table. The
compressions are placed in the reverse of their order in `termInsts`, so consecutive families
never continue one another's strides. -/
def imageBase (b : Nat) : Nat := b + constWords
def rootBase (len b : Nat) : Nat := imageBase b + imageWords len
def levelBase (len b : Nat) : Nat := rootBase len b + compWords * 32
def chunkBase (len b : Nat) : Nat :=
  levelBase len b + compWords * levelOff (chunkCount len) (levels (chunkCount len) + 1)
def accBase (len b : Nat) : Nat := chunkBase len b + blockWords len
/-- Where coordinate `i` of the new accumulator lives. -/
def sumLoc (len b i : Nat) : Nat := accBase len b + 2 * i + 1
/-- The chunk counters (`xconstRows`). -/
def xconstBase (len b : Nat) : Nat := accBase len b + 2048
/-- Words `b .. b + termWords len - 1`. -/
def termWords (len : Nat) : Nat := xconstBase len 0 + chunkCount len

/-- The placement of a whole image: block `j` of chunk `c` at `chunkBase + 256 c + 16 j`, a
chunk's chaining compression after its blocks (`+ 240` for a chunk of 1024 bytes), and the node of
`n ≥ 2` chunks from chunk `a` at slot `a / 2^m` of level `m = levels n`: a complete subtree at its
index, a node of the right edge one past them. Every word from `rootBase` to `accBase` is written
by exactly one compression (checked below). -/
def flatPlace (len b : Nat) : Place where
  blk c := chunkBase len b + 256 * c
  cvAt a n := if n ≤ 1 then chunkBase len b + 256 * a + compWords * (blocksIn len a - 1) else
    levelBase len b + compWords * (levelOff (chunkCount len) (levels n) + a / 2 ^ levels n)

/-- The whole chunk tree of the image of `len` bytes, in the tree's order. -/
def treeOf (len b : Nat) : OutLoc × List (List Nat × List Nat) :=
  nodeEmit b (imageBase b) (xconstBase len b) len (flatPlace len b) 0 (chunkCount len)

/-- The new accumulator of a term: coordinate `i` at `sumLoc len b i`. -/
def sumAcc (len b : Nat) : Nat × Nat := (accBase len b + 1, 2)

theorem accAt_sumAcc (len b : Nat) (i : Fin 1024) : accAt (sumAcc len b) i = sumLoc len b i.val := by
  simp only [accAt, sumAcc, sumLoc]; omega

/-- The AND rows of one image of `len` bytes that are not the accumulation: constants, the last
image word's mask, the chunk counters. -/
def termFixed (len b : Nat) : List SlabAndRow :=
  constRows b ++ maskRows (imageBase b) len ++ xconstRows (xconstBase len b) (chunkCount len)

/-- Its accumulation into the accumulator `A` as one block. -/
def termBlock (len : Nat) (add : Bool) (A : Nat × Nat) (b : Nat) : UniformRowBlock :=
  accBlock add A (rootBase len b) (accBase len b)

/-- The AND rows for one image of `len` bytes added (`add`) to or subtracted from the accumulator
whose coordinate `i` is word `accAt A i`: the fixed rows and the block's rows. -/
def termRows (len : Nat) (add : Bool) (A : Nat × Nat) (b : Nat) : List SlabAndRow :=
  termFixed len b ++ (termBlock len add A b).unrollAnd

/-- Its BLAKE3 compressions by families (`treeInsts`), then the 32 root compressions. -/
def termInsts (len b : Nat) : List (List Nat × List Nat) :=
  treeInsts b (imageBase b) (xconstBase len b) len (flatPlace len b) ++
    rootInsts b (nodeOut b (imageBase b) (xconstBase len b) len (flatPlace len b) 0 (chunkCount len))
      (rootBase len b)

/-- Every input word of each compression in `lo .. hi - 1` is written by an earlier one: the order
in which `fill_arx` computes them. -/
def readsWritten (insts : List (List Nat × List Nat)) (lo hi : Nat) : Bool :=
  (insts.foldl (fun (acc : Bool × Array Bool) x =>
    (acc.1 && x.1.all (fun i => i < lo || hi ≤ i || acc.2.getD (i - lo) false),
      x.2.foldl (fun a o => a.set! (o - lo) true) acc.2)) (true, Array.replicate (hi - lo) false)).1

-- The circuit runs exactly the tree's compressions and the root's, regrouped; each reads only
-- words an earlier one wrote; and they write every word from `rootBase` to `accBase` once.
#guard [73, 174, 1024, 1025, 1100, 2048, 3000, 4097, 6081, 9000, 13000, 20561, 23553].all fun len =>
  (termInsts len 0).isPerm ((treeOf len 0).2 ++ rootInsts 0 (treeOf len 0).1 (rootBase len 0)) &&
    (termInsts len 0).length == treeComps len + 32 &&
    readsWritten (termInsts len 0) (rootBase len 0) (accBase len 0) &&
    ((termInsts len 0).flatMap (·.2)).mergeSort (· ≤ ·) == List.range' (rootBase len 0) (accBase len 0 - rootBase len 0)

/-- A row is among the fixed rows `F` or the rows of a block of `B`: how a circuit with uniform
row blocks holds the rows a soundness proof reads. -/
def Cov (F : List SlabAndRow) (B : List UniformRowBlock) (r : SlabAndRow) : Prop :=
  r ∈ F ∨ ∃ blk ∈ B, r ∈ blk.unrollAnd

theorem Cov.mono {F F' : List SlabAndRow} {B B' : List UniformRowBlock} {r : SlabAndRow}
    (hF : ∀ x ∈ F, x ∈ F') (hB : ∀ blk ∈ B, blk ∈ B') (h : Cov F B r) : Cov F' B' r := by
  rcases h with h | ⟨blk, hb, h⟩
  · exact .inl (hF _ h)
  · exact .inr ⟨blk, hB _ hb, h⟩

theorem Cov.sat {F : List SlabAndRow} {B : List UniformRowBlock} {w : Nat → BitVec 64}
    (hF : ∀ r ∈ F, r.Sat w) (hB : ∀ blk ∈ B, ∀ r ∈ blk.unrollAnd, r.Sat w) {r : SlabAndRow}
    (h : Cov F B r) : r.Sat w := by
  rcases h with h | ⟨blk, hb, h⟩
  · exact hF r h
  · exact hB blk hb r h

/-- A circuit's rows are covered by its fixed rows and blocks. -/
theorem SlabCircuit.sat_cov {c : SlabCircuit} {w : Nat → BitVec 64} (h : ∀ r ∈ c.allAndRows, r.Sat w)
    {F : List SlabAndRow} {B : List UniformRowBlock} (hF : ∀ x ∈ F, x ∈ c.andRows)
    (hB : ∀ blk ∈ B, blk ∈ c.blocks) {r : SlabAndRow} (hr : Cov F B r) : r.Sat w := by
  rcases hr with hr | ⟨blk, hb, hr⟩
  · exact h r (List.mem_append_right _ (hF r hr))
  · exact h r (List.mem_append_left _ (List.mem_flatMap.2 ⟨blk, hB blk hb, hr⟩))

theorem termRows_cov (len : Nat) (add : Bool) (A : Nat × Nat) (b : Nat) :
    ∀ r ∈ termRows len add A b, Cov (termFixed len b) [termBlock len add A b] r := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact .inl hr
  · exact .inr ⟨_, List.mem_singleton_self _, hr⟩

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
Solana's largest account image is `73 + 10 MiB`. The compression instances are discharged by the
circuit's add-rotate-xor block (`termCircuit_sound`) or by any other gadget computing them. -/
theorem termRows_sound (len : Nat) (hl : 0 < len) (hl' : len ≤ 2 ^ 32) (add : Bool)
    (A : Nat × Nat) (b : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ termRows len add A b, r.Sat w)
    (hb : ∀ x ∈ termInsts len b, InstSat w x) :
    ∀ i : Fin 1024, ((w (sumLoc len b i.val)).toNat % 65536 : Int) =
      (((w (accAt A i)).toNat % 65536 : Int) +
        (if add then 1 else -1) * ((lattice (imageOf w (imageBase b) len) i).val : Int)) % 65536 := by
  simp only [termRows, termFixed, List.mem_append] at h
  have k := consts_of b w (fun r hr => h r (.inl (.inl (.inl hr))))
  have hmask : ∀ r ∈ maskRows (imageBase b) len, r.Sat w := fun r hr => h r (.inl (.inl (.inr hr)))
  have hx : ∀ r ∈ xconstRows (xconstBase len b) (chunkCount len), r.Sat w :=
    fun r hr => h r (.inl (.inr hr))
  have hC : 1 ≤ chunkCount len := by unfold chunkCount; omega
  have ht : ∀ x ∈ (treeOf len b).2, InstSat w x := fun x hx => hb x (List.mem_append_left _
    (tree_mem _ _ _ _ _ _ _ ⟨hC, by omega, by
      by_cases one : chunkCount len = 1
      · exact .inl one
      · refine .inr (.inr ?_); rw [rightSpine]; simp [show ¬ chunkCount len ≤ 1 by omega]⟩ x hx))
  let img := imageOf w (imageBase b) len
  have himg : img.length = len := imageOf_length w _ len
  have tree := nodeEmit_sound w b (imageBase b) (xconstBase len b) len (flatPlace len b) k hmask hx hl'
    (chunkCount len) 0 hC (by omega) ht
  have rr : rootOutput (imageOf w (imageBase b) len) =
      node (chunkList (imageOf w (imageBase b) len) 0 (chunkCount len)) 0 := by
    have := rootOutput_chunks img (by omega)
    rwa [himg] at this
  rw [← rr] at tree
  rw [nodeEmit_fst] at tree
  have hroot := rootInsts_sound w b k _ (rootOutput img) (rootBase len b)
    (fun x hx => hb x (List.mem_append_right _ hx)) tree.cv tree.msg tree.len tree.flags tree.lenLe tree.rootLt
  intro ⟨i, hi⟩
  have acc := accBlock_sound add A (rootBase len b) (accBase len b) w (fun r hr => h r (.inr hr)) ⟨i, hi⟩
  rw [show sumLoc len b i = accBase len b + 2 * i + 1 from rfl, acc]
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

/-! ## Every compression is an instance of `Blake3Arx.inst` -/

/-- `x` reads 28 words and writes 16: one compression. -/
def IsInst (x : List Nat × List Nat) : Prop := ∃ cv msg param out, x = inst cv msg param out

theorem IsInst.shape {x : List Nat × List Nat} (h : IsInst x) : x.1.length = 28 ∧ x.2.length = 16 := by
  obtain ⟨cv, msg, param, out, rfl⟩ := h
  simp [inst]

theorem chunkEmit_isInst (cb tl : Nat) (cv : Fin 8 → Nat) (first : Bool)
    (bs : List ((Fin 16 → Nat) × Nat)) (st : St) (h : ∀ x ∈ st.insts, IsInst x) :
    ∀ x ∈ (chunkEmit cb tl cv first bs st).2.insts, IsInst x := by
  induction bs generalizing cv first st with
  | nil => simpa [chunkEmit] using h
  | cons b rest ih =>
    match rest, ih with
    | [], _ => simpa [chunkEmit] using h
    | b' :: bs, ih =>
      rw [chunkEmit]
      apply ih
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h x hx
      · rw [List.mem_singleton.1 hx]; exact ⟨_, _, _, _, rfl⟩

theorem treeInsts_isInst (cb ib xb len : Nat) (P : Place) :
    ∀ x ∈ treeInsts cb ib xb len P, IsInst x := by
  intro x hx
  rcases mem_treeInsts.1 hx with ⟨j, _, hx⟩ | hx | ⟨m, _, hx⟩ | hx
  · obtain ⟨c, _, e⟩ := List.mem_filterMap.1 hx
    exact chunkEmit_isInst _ _ _ _ _ _ (by simp) x (List.mem_of_getElem? e)
  · unfold finalInsts at hx
    rcases List.mem_append.1 hx with hx | hx <;>
    · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨_, _, _, _, rfl⟩
  · unfold levelFamily at hx
    rcases List.mem_append.1 hx with hx | hx <;>
    · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨_, _, _, _, rfl⟩
  · obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, _, _, _, rfl⟩

theorem termInsts_isInst (len b : Nat) : ∀ x ∈ termInsts len b, IsInst x := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact treeInsts_isInst _ _ _ _ _ x hx
  · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, _, _, _, rfl⟩

/-! ## The emitted circuit -/

/-- The accumulator's input coordinate `i` in `termCircuit`: after the term's own words. -/
def accInLoc (len : Nat) (i : Fin 1024) : Nat := termWords len + i.val

/-- One image of `len` bytes added to an accumulator: the AND rows, and one add-rotate-xor block
of `Blake3Arx.prog` running every compression. Public words: the 1024 input coordinates, then the
1024 output coordinates. -/
def termCircuit (len : Nat) : SlabArxCircuit where
  base :=
    { numWords := termWords len + 1024
      pubIoWords := (List.finRange 1024).map (accInLoc len) ++ (List.range 1024).map (sumLoc len 0)
      andRows := termFixed len 0
      blocks := [termBlock len true (termWords len, 1) 0] }
  arx := [⟨32, Blake3Arx.prog, termInsts len 0⟩]

/-- **What the emitted circuit says.** A satisfying trace of `termCircuit len` with public words
`pubIo` has, at each output coordinate, the input coordinate plus the lattice hash coordinate of
the image the trace holds, modulo `2^16`. -/
theorem termCircuit_sound (len : Nat) (hl : 0 < len) (hl' : len ≤ 2 ^ 32)
    (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) (h : (termCircuit len).Sat pubIo w) :
    ∀ i : Fin 1024, ((w (sumLoc len 0 i.val)).toNat % 65536 : Int) =
      (((w (accInLoc len i)).toNat % 65536 : Int) +
        ((lattice (imageOf w (imageBase 0) len) i).val : Int)) % 65536 := by
  intro i
  have rows : ∀ r ∈ termRows len true (termWords len, 1) 0, r.Sat w := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact h.1.2.2.1 r (List.mem_append_right _ hr)
    · exact h.1.2.2.1 r (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_singleton_self _, hr⟩))
  have insts : ∀ x ∈ termInsts len 0, InstSat w x := h.2 _ (List.mem_singleton_self _)
  have := termRows_sound len hl hl' true (termWords len, 1) 0 w rows insts i
  rw [show accAt (termWords len, 1) i = accInLoc len i by simp [accAt, accInLoc]] at this
  simp only [↓reduceIte, Int.one_mul] at this
  exact this

/-- The emitted 174-byte term loads: one width-32 block of a well-formed program, every instance
with 28 input and 16 output words inside the circuit. -/
example : (termCircuit 174).WF := by
  unfold SlabArxCircuit.WF ArxBlock.WF; decide +kernel

end PanZk.Solana.LatticeSlab
