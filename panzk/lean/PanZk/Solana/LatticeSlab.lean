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

/-- Counter `t`, counter high word `0`, block length and flags, as constant words. -/
def params (cb t : Nat) (len flags : UInt32) (k : Fin 4) : Nat :=
  match k with
  | 0 => cb + t
  | 1 => cb
  | 2 => cb + len.toNat
  | 3 => cb + flags.toNat

/-! ## One chunk -/

/-- Where an `Output` lives: its chaining value and message words; its length and flags are
constants of the shape. Its counter is `0` (one chunk). -/
structure OutLoc where
  cv : Fin 8 → Nat
  msg : Fin 16 → Nat
  len : UInt32
  flags : UInt32

structure St where
  rows : List SlabAndRow
  next : Nat

def startFlag (first : Bool) : UInt32 := if first then chunkStart else 0

/-- The blocks of one chunk, each given by its message word locations and byte length,
chained from `cv`, as `Blake3.chunkOut` does. -/
def chunkEmit (cb : Nat) (cv : Fin 8 → Nat) (first : Bool) :
    List ((Fin 16 → Nat) × Nat) → St → OutLoc × St
  | [], st => (⟨cv, fun _ => cb, 0, startFlag first ||| chunkEnd⟩, st)
  | [(m, l)], st => (⟨cv, m, UInt32.ofNat l, startFlag first ||| chunkEnd⟩, st)
  | (m, _) :: b' :: bs, st =>
    chunkEmit cb (fun i => st.next + 784 + i.val) false (b' :: bs)
      ⟨st.rows ++ compressRows ⟨cv, m, params cb 0 64 (startFlag first), ivLoc cb⟩ st.next,
       st.next + freshWords⟩

theorem chunkEmit_rows (cb : Nat) (cv : Fin 8 → Nat) (first : Bool)
    (bs : List ((Fin 16 → Nat) × Nat)) (st : St) :
    ∃ t, (chunkEmit cb cv first bs st).2.rows = st.rows ++ t := by
  induction bs generalizing cv first st with
  | nil => exact ⟨[], by simp [chunkEmit]⟩
  | cons b rest ih =>
    match rest, ih with
    | [], _ => exact ⟨[], by simp [chunkEmit]⟩
    | b' :: bs, ih =>
      obtain ⟨t, ht⟩ := ih (fun i => st.next + 784 + i.val) false _
      exact ⟨compressRows ⟨cv, b.1, params cb 0 64 (startFlag first), ivLoc cb⟩ st.next ++ t,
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

theorem params_sound {w : Nat → BitVec 64} {cb t : Nat} {len flags : UInt32} (k : Consts w cb)
    (ht : t < constCount) (hl : len.toNat < constCount) (hf : flags.toNat < constCount) :
    u (w (params cb t len flags 0)) = UInt32.ofNat t ∧
    u (w (params cb t len flags 1)) = UInt32.ofNat (0 / 2 ^ 32) ∧
    u (w (params cb t len flags 2)) = len ∧ u (w (params cb t len flags 3)) = flags := by
  refine ⟨k.small t ht, ?_, ?_, ?_⟩
  · have := k.small 0 (by decide); simpa [params] using this
  · have := k.small _ hl; simpa [params, UInt32.ofNat_toNat] using this
  · have := k.small _ hf; simpa [params, UInt32.ofNat_toNat] using this

theorem startFlag_lt (first : Bool) : (startFlag first ||| chunkEnd ||| rootFlag).toNat < constCount ∧
    (startFlag first).toNat < constCount ∧ (startFlag first ||| chunkEnd).toNat < constCount := by
  cases first <;> decide

theorem chunkEmit_sound (w : Nat → BitVec 64) (cb : Nat) (k : Consts w cb)
    (blocks : List ((Fin 16 → Nat) × Nat × List UInt8)) (hb : ∀ x ∈ blocks, BlockOk w x)
    (cv : Fin 8 → Nat) (cvs : W8) (hcv : CvInv w cv cvs) (first : Bool) (st : St)
    (h : ∀ r ∈ (chunkEmit cb cv first (blocks.map fun x => (x.1, x.2.1)) st).2.rows, r.Sat w) :
    let o := chunkOut cvs first 0 (blocks.map fun x => x.2.2)
    let ol := (chunkEmit cb cv first (blocks.map fun x => (x.1, x.2.1)) st).1
    CvInv w ol.cv o.cv ∧ MsgInv w ol.msg o.block ∧ ol.len = o.len ∧ ol.flags = o.flags ∧
      o.counter = 0 ∧ ol.len.toNat ≤ 64 := by
  induction blocks generalizing cv cvs first st with
  | nil =>
    refine ⟨hcv, fun i => ?_, rfl, rfl, rfl, by simp [chunkEmit]⟩
    have z := k.small 0 (by decide)
    simp only [Nat.add_zero] at z
    simp [chunkEmit, chunkOut, blockWords, z, le32]
  | cons x rest ih =>
    match rest, ih, hb, h with
    | [], _, hb, _ =>
      obtain ⟨hm, hl, hle⟩ := hb x (by simp)
      refine ⟨hcv, hm, by simp [chunkEmit, chunkOut, hl], rfl, rfl, ?_⟩
      simp only [List.map_cons, List.map_nil, chunkEmit, UInt32.toNat_ofNat']
      omega
    | y :: ys, ih, hb, h =>
      obtain ⟨hm, _, _⟩ := hb x (by simp)
      simp only [List.map_cons, chunkEmit] at h ⊢
      obtain ⟨t, ht⟩ := chunkEmit_rows cb (fun i => st.next + 784 + i.val) false
        ((y :: ys).map fun x => (x.1, x.2.1)) ⟨st.rows ++ compressRows ⟨cv, x.1,
          params cb 0 64 (startFlag first), ivLoc cb⟩ st.next, st.next + freshWords⟩
      have hc : ∀ r ∈ compressRows ⟨cv, x.1, params cb 0 64 (startFlag first), ivLoc cb⟩ st.next,
          r.Sat w := fun r hr => h r (by
            simp only [List.map_cons] at ht; rw [ht]
            exact List.mem_append_left _ (List.mem_append_right _ hr))
      obtain ⟨p0, p1, p2, p3⟩ := params_sound (t := 0) (len := 64) (flags := startFlag first) k
        (by decide) (by decide) (startFlag_lt first).2.1
      have out := compressRows_sound _ st.next w cvs (blockWords x.2.2) 0 64 (startFlag first) hc
        hcv hm k.ivw p0 p1 p2 p3
      have next : CvInv w (fun i => st.next + 784 + i.val)
          (first8 (compress cvs (blockWords x.2.2) 0 64 (startFlag first))) := by
        intro i
        rw [out ⟨i.val, by omega⟩]
        simp [first8]
      have := ih (fun z hz => hb z (List.mem_cons_of_mem _ hz)) _ _ next false _ h
      simpa [chunkOut, startFlag] using this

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
  have p1' : u (w (params cb t ol.len (ol.flags ||| rootFlag) 1)) = UInt32.ofNat (t / 2 ^ 32) := by
    rw [Nat.div_eq_of_lt (by omega)]; simpa using p1
  have := compressRows_sound _ _ w o.cv o.block t ol.len (ol.flags ||| rootFlag) rows hcv hm k.ivw p0
    p1' p2 p3 i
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

def blockShape (cb ib len : Nat) : List ((Fin 16 → Nat) × Nat) :=
  (List.range (blockCount len)).map fun k => (fun i => wordLoc cb ib len (16 * k + i.val), min 64 (len - 64 * k))

theorem pieces_eq (l : List UInt8) (hl : 0 < l.length) :
    pieces 63 l = (List.range ((l.length + 63) / 64)).map fun k => (l.drop (64 * k)).take 64 := by
  induction l using pieces.induct 63 with
  | case1 l short =>
    rw [pieces]; simp only [short, ↓reduceIte]
    rw [show (l.length + 63) / 64 = 1 by omega]
    simp [List.take_of_length_le short]
  | case2 l long ih =>
    rw [pieces]; simp only [long, ↓reduceIte]
    rw [ih (by simp; omega), show (l.length + 63) / 64 = ((l.drop 64).length + 63) / 64 + 1 by
      simp; omega, List.range_succ_eq_map]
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

/-- Where each part of `termRows len _ _ b` lives. -/
def imageBase (b : Nat) : Nat := b + constWords
def blockBase (len b : Nat) : Nat := imageBase b + imageWords len
def rootBase (len b : Nat) : Nat := blockBase len b + freshWords * (blockCount len - 1)
def accBase (len b : Nat) : Nat := rootBase len b + freshWords * 32
/-- Where coordinate `i` of the new accumulator lives. -/
def sumLoc (len b i : Nat) : Nat := accBase len b + 2 * i + 1
/-- Words `b .. b + termWords len - 1`. -/
def termWords (len : Nat) : Nat := accBase len 0 + 2048

def ivCv (cb : Nat) (i : Fin 8) : Nat := cb + constCount + i.val

def chunkOf (len b : Nat) : OutLoc × St :=
  chunkEmit b (ivCv b) true (blockShape b (imageBase b) len) ⟨[], blockBase len b⟩

/-- The rows for one image of `len` bytes added (`add`) to or subtracted from the accumulator
whose coordinate `i` is word `accIn i`. -/
def termRows (len : Nat) (add : Bool) (accIn : Fin 1024 → Nat) (b : Nat) : List SlabAndRow :=
  constRows b ++ maskRows (imageBase b) len ++ (chunkOf len b).2.rows ++
    rootRows b (chunkOf len b).1 (rootBase len b) ++
    (List.finRange 1024).flatMap fun i =>
      accRows add (accIn i) (coordLin (rootBase len b) i.val) (accBase len b + 2 * i.val) (sumLoc len b i.val)

theorem chunkEmit_flags (cb : Nat) (cv : Fin 8 → Nat) (first : Bool) (bs : List ((Fin 16 → Nat) × Nat))
    (st : St) : ∃ f, (chunkEmit cb cv first bs st).1.flags = startFlag f ||| chunkEnd := by
  induction bs generalizing cv first st with
  | nil => exact ⟨first, rfl⟩
  | cons x rest ih =>
    match rest, ih with
    | [], _ => exact ⟨first, rfl⟩
    | y :: ys, ih => rw [chunkEmit]; exact ih _ _ _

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

theorem rootOutput_short (img : List UInt8) (h : img.length ≤ 1024) :
    rootOutput img = chunkOut iv true 0 (pieces 63 img) := by
  have p : pieces 1023 img = [img] := by rw [pieces]; simp [h]
  rw [rootOutput, p, node]
  simp [chunkOutput]

/-- **The lattice term of one image.** For every trace satisfying `termRows len add accIn b`,
coordinate `i` of the new accumulator is the old coordinate plus (`add`) or minus the lattice hash
coordinate `i` of the image the trace holds, modulo `2^16`. -/
theorem termRows_sound (len : Nat) (hl : 0 < len) (hl' : len ≤ 1024) (add : Bool)
    (accIn : Fin 1024 → Nat) (b : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ termRows len add accIn b, r.Sat w) :
    ∀ i : Fin 1024, ((w (sumLoc len b i.val)).toNat % 65536 : Int) =
      (((w (accIn i)).toNat % 65536 : Int) +
        (if add then 1 else -1) * ((lattice (imageOf w (imageBase b) len) i).val : Int)) % 65536 := by
  simp only [termRows, List.mem_append] at h
  have k := consts_of b w (fun r hr => h r (.inl (.inl (.inl (.inl hr)))))
  have hmask : ∀ r ∈ maskRows (imageBase b) len, r.Sat w := fun r hr => h r (.inl (.inl (.inl (.inr hr))))
  let img := imageOf w (imageBase b) len
  have himg : img.length = len := by simp [img, imageOf]
  let blocks := (List.range (blockCount len)).map fun kk =>
    ((fun i : Fin 16 => wordLoc b (imageBase b) len (16 * kk + i.val)), min 64 (len - 64 * kk),
      (img.drop (64 * kk)).take 64)
  have shape : blockShape b (imageBase b) len = blocks.map fun x => (x.1, x.2.1) := by
    simp [blockShape, blocks, List.map_map, Function.comp_def]
  have ok : ∀ x ∈ blocks, BlockOk w x := by
    intro x hx
    obtain ⟨kk, _, rfl⟩ := List.mem_map.1 hx
    exact blocks_ok w b (imageBase b) len k hmask kk
  have cvOk : CvInv w (ivCv b) iv := fun i => k.ivFull i
  have hc := chunkEmit_sound w b k blocks ok (ivCv b) iv cvOk true ⟨[], blockBase len b⟩
    (by rw [← shape]; exact fun r hr => h r (.inl (.inl (.inr hr))))
  have pcs : blocks.map (fun x => x.2.2) = pieces 63 img := by
    rw [pieces_eq img (by omega), himg]
    simp [blocks, List.map_map, Function.comp_def, blockCount]
  rw [pcs, ← rootOutput_short img (by omega)] at hc
  simp only [← shape] at hc
  obtain ⟨hcv, hm, hlen, hflags, _, hle⟩ := hc
  obtain ⟨f, hf⟩ := chunkEmit_flags b (ivCv b) true (blockShape b (imageBase b) len) ⟨[], blockBase len b⟩
  have hroot := rootRows_sound w b k (chunkOf len b).1 (rootOutput img) (rootBase len b)
    (fun r hr => h r (.inl (.inr hr))) hcv hm hlen hflags hle
    (by rw [chunkOf, hf]; exact (startFlag_lt f).1)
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
theorem termCircuit_sound (len : Nat) (hl : 0 < len) (hl' : len ≤ 1024)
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
