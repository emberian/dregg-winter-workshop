import SolanaLift.Path.ShapeBuffer
import SolanaLift.Path.RunDump

/-!
# The runtime's mapped input is windows of the aligned layout

Current mainnet serializes an instruction's input with `virtual_address_space_adjustments`
and `account_data_direct_mapping` on: per first reference, a metadata region of the
serialization buffer and a region that maps the account's data itself, and a last metadata
region for the instruction data, the program id and the tail. This file proves what those
regions are, for every instruction, without the loop of `Svm.serializeParameters`:

* `serialize_mapped`: when the instruction has at most 255 accounts, its program key exists
  and every first reference resolves, the mapped serialization succeeds, and so does the
  aligned serialization with copied data (`legacyCfg`, closed form `serialize_legacy`). Every
  mapped region is a window of the aligned buffer at the region's own offset (each account's
  data where the aligned layout puts it, the metadata regions the bytes between); each region's
  bytes fit its reserved range; the reserved ranges are consecutive from offset 0 and the first
  region is writable; the regions' offsets, sizes and writability are `Shape.mapped` of the
  instruction's shape and of which accounts the program may change (`canChange`); the
  instruction data sits where the aligned layout puts it.
* `mapped_laid`, `mapped_space`, `mapped_shape`: the facts `Path.Bridge` takes about the
  serialized regions (`Laid`, `SpaceHolds`, the shape), on the aligned buffer as the input
  space, for every input of a shape whose buffer fits the input region's 4 GiB.

So the space a lifted path reads is the aligned layout's buffer (`ShapeBuffer`: `shape_bytes`,
`shape_known`, `shape_words` name its bytes as account fields), whatever regions the runtime
cuts it into.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile SolanaLift.Refine

set_option autoImplicit false

/-- The shape of one of the runtime's input regions: its offset, size and writability. -/
def regionShape (r : Svm.InputRegion) : RegionShape := ⟨r.vaddrOffset, r.data.size, r.writable⟩

/-- The runtime's input regions lie as `MemRel` relates them: a writable first region at
    offset 0, each region's bytes inside its reserved range and below the input region's
    4 GiB, and the reserved ranges in order. -/
structure Laid (rs : Array Svm.InputRegion) : Prop where
  nonempty : 0 < rs.size
  first : (rs[0]'nonempty).vaddrOffset = 0
  firstWritable : (rs[0]'nonempty).writable = true
  reserved : ∀ i (h : i < rs.size), rs[i].data.size ≤ rs[i].addressSpaceReserved
  small : ∀ i (h : i < rs.size), rs[i].vaddrOffset + rs[i].data.size ≤ 2 ^ 32
  ordered : ∀ i k (hik : i < k) (hk : k < rs.size),
    (rs[i]'(Nat.lt_trans hik hk)).vaddrOffset + (rs[i]'(Nat.lt_trans hik hk)).addressSpaceReserved ≤
      rs[k].vaddrOffset

/-- The input space holds each region's bytes at the region's offset. -/
def SpaceHolds (space : ByteArray) (rs : Array Svm.InputRegion) : Prop :=
  ∀ i (h : i < rs.size),
    space.extract rs[i].vaddrOffset (rs[i].vaddrOffset + rs[i].data.size) = rs[i].data

/-! ## Bytes -/

theorem extract_append_left {a b : ByteArray} {i j : Nat} (h : j ≤ a.size) :
    (a ++ b).extract i j = a.extract i j := by
  rw [ByteArray.extract_append]
  have : b.extract (i - a.size) (j - a.size) = ByteArray.empty := by
    ext1
    simp
    omega
  rw [this, ByteArray.append_empty]

theorem extract_append_tail {a b : ByteArray} {i : Nat} (h : i ≤ a.size) :
    (a ++ b).extract i (a ++ b).size = a.extract i a.size ++ b := by
  rw [ByteArray.size_append, ByteArray.extract_eq_extract_append_extract a.size h (by omega),
    ByteArray.extract_append_size_left, ByteArray.extract_append_eq_right rfl rfl]

theorem _root_.SolanaLift.Refine.Seg.app {L x : ByteArray} {off : Nat} (h : Seg L off x) (y : ByteArray) :
    Seg (L ++ y) off x :=
  ⟨by rw [ByteArray.size_append]; have := h.fits; omega, fun i hi => by
    rw [get!_append, ite_eq_left (by have := h.fits; omega)]; exact h.get i hi⟩

theorem _root_.SolanaLift.Refine.Seg.snoc {L x : ByteArray} {off : Nat} (h : Seg L off x) (e : off + x.size = L.size)
    (y : ByteArray) : Seg (L ++ y) off (x ++ y) :=
  ⟨by simp only [ByteArray.size_append]; omega, fun i hi => by
    rw [get!_append, get!_append]
    simp only [ByteArray.size_append] at hi
    by_cases c : i < x.size
    · rw [ite_eq_left (by omega), ite_eq_left c]; exact h.get i c
    · rw [ite_eq_right (by omega), ite_eq_right c]; congr 1; omega⟩

theorem _root_.SolanaLift.Refine.Seg.tail (L y : ByteArray) : Seg (L ++ y) L.size y :=
  ⟨by simp only [ByteArray.size_append]; omega, fun i hi => by
    rw [get!_append, ite_eq_right (by omega)]; congr 1; omega⟩

theorem _root_.SolanaLift.Refine.Seg.empty (L : ByteArray) {off : Nat} (h : off ≤ L.size) : Seg L off ByteArray.empty :=
  ⟨by simp only [ByteArray.size_empty]; omega, fun i hi => absurd hi (by simp)⟩

theorem zeros_size (n : Nat) : (Svm.Bytes.zeros n).size = n := by
  simp [Svm.Bytes.zeros, Svm.Bytes.size_mk]

/-! ## The regions of a shape -/

/-- Where the walk over a shape's positions is: the position, the aligned offset of its record,
    the offset where the open metadata region starts, and the regions so far. -/
structure MSt where
  k : Nat
  h : Nat
  o : Nat
  rs : Array RegionShape

/-- A position of the walk: a repeated reference adds nothing; a first reference closes the
    metadata region with its header and maps its data, writable as `W` says, with 10 KiB of
    reserved growth after it. -/
def mstep (W : Nat → Bool) (m : MSt) : Pos → MSt
  | .dup _ => { m with k := m.k + 1, h := m.h + 8 }
  | .acct _ _ _ len =>
    { k := m.k + 1, h := m.h + (Layout.aligned len + 10336), o := m.h + 88 + len + 10240,
      rs := (m.rs.push ⟨m.o, m.h + 88 - m.o, true⟩).push ⟨m.h + 88, len, W m.k⟩ }

def mfold (W : Nat → Bool) (l : List Pos) : MSt := l.foldl (mstep W) ⟨0, 8, 0, #[]⟩

/-- **The mapped regions of a shape**: the regions the runtime maps for an input of shape `s`
    when it may change the data of position `k` iff `W k`. -/
def Shape.mapped (s : Shape) (W : Nat → Bool) : Array RegionShape :=
  let m := mfold W s.accounts
  m.rs.push ⟨m.o, s.size - m.o, true⟩

/-- Whether the program may change the data of position `k` (its data region is writable). -/
def canChange (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (k : Nat) : Bool :=
  (t.canDataBeChanged instr k).isOk

/-- The aligned layout with copied data of the same feature set. -/
def legacyCfg (cfg : Svm.SerializeCfg) : Svm.SerializeCfg := { cfg with vasAdjust := false }

/-- The aligned buffer up to position `i`. -/
def legacyPre (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (i : Nat) : ByteArray :=
  Svm.Bytes.u64le instr.accounts.size ++ legacyRecords t instr i

theorem mfold_snoc (W : Nat → Bool) (l : List Pos) (p : Pos) :
    mfold W (l ++ [p]) = mstep W (mfold W l) p := by
  simp [mfold, List.foldl_append]

theorem mfold_congr {W W' : Nat → Bool} :
    ∀ (l : List Pos) (m : MSt), (∀ k, m.k ≤ k → k < m.k + l.length → W k = W' k) →
      l.foldl (mstep W) m = l.foldl (mstep W') m
  | [], _, _ => rfl
  | p :: ps, m, h => by
    have e : mstep W m p = mstep W' m p := by
      cases p with
      | dup _ => rfl
      | acct _ _ _ _ => simp only [mstep, h m.k (Nat.le_refl _) (by simp)]
    simp only [List.foldl_cons, e]
    exact mfold_congr ps _ (fun k h1 h2 => h k (by cases p <;> simp [mstep] at h1 <;> omega)
      (by cases p <;> simp [mstep] at h2 <;> simp <;> omega))

/-- `Shape.mapped` reads `W` only at the shape's positions. -/
theorem Shape.mapped_congr (s : Shape) {W W' : Nat → Bool}
    (h : ∀ k, k < s.accounts.length → W k = W' k) : s.mapped W = s.mapped W' := by
  unfold Shape.mapped mfold
  rw [mfold_congr s.accounts _ (fun k _ hk => h k (by simpa using hk))]

/-! ## The serializer's regions -/

/-- The bytes of the input region a descriptor gives, as `Svm.Serialized.inputRegions` reads
    them. -/
def view (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (buf : ByteArray) (r : Svm.RegionDesc) :
    ByteArray :=
  if r.direct then
    match r.account.bind (t.instrAccount? instr) with
    | some acc => acc.data
    | none => ByteArray.empty
  else buf.extract r.bufOff (r.bufOff + r.regionSz)

theorem inputRegions_get (sr : Svm.Serialized) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (k : Nat)
    (h : k < (sr.inputRegions t instr).size) :
    (sr.inputRegions t instr)[k].vaddrOffset = (sr.regions[k]'(by simpa [Svm.Serialized.inputRegions] using h)).vaddrOffset ∧
    (sr.inputRegions t instr)[k].data = view t instr sr.buffer (sr.regions[k]'(by simpa [Svm.Serialized.inputRegions] using h)) ∧
    (sr.inputRegions t instr)[k].addressSpaceReserved =
      (sr.regions[k]'(by simpa [Svm.Serialized.inputRegions] using h)).addressSpaceReserved ∧
    (sr.inputRegions t instr)[k].writable = (sr.regions[k]'(by simpa [Svm.Serialized.inputRegions] using h)).writable := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Svm.Serialized.inputRegions, Array.getElem_map] <;> rfl

/-- What a region descriptor satisfies against the serializer's buffer `buf` and the aligned
    buffer `L` it stands for. -/
structure RegOk (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (buf L : ByteArray) (r : Svm.RegionDesc) :
    Prop where
  seg : Seg L r.vaddrOffset (view t instr buf r)
  size : (view t instr buf r).size = r.regionSz
  le : r.regionSz ≤ r.addressSpaceReserved
  inbuf : r.direct = false → r.bufOff + r.regionSz ≤ buf.size

theorem view_app (t : Svm.TxnCtx) (instr : Svm.InstrInfo) {buf : ByteArray} {r : Svm.RegionDesc}
    (h : r.direct = false → r.bufOff + r.regionSz ≤ buf.size) (x : ByteArray) :
    view t instr (buf ++ x) r = view t instr buf r := by
  unfold view
  cases hd : r.direct
  · simp only [Bool.false_eq_true, ite_false]
    exact extract_append_left (h hd)
  · rfl

theorem RegOk.app {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {buf L : ByteArray} {r : Svm.RegionDesc}
    (h : RegOk t instr buf L r) (x y : ByteArray) : RegOk t instr (buf ++ x) (L ++ y) r := by
  have hv := view_app t instr h.inbuf x
  exact ⟨by rw [hv]; exact h.seg.app y, by rw [hv]; exact h.size, h.le,
    fun hd => by rw [ByteArray.size_append]; have := h.inbuf hd; omega⟩

theorem forall_push {α : Type} {P : α → Prop} {rs : Array α} {a : α}
    (h : ∀ k (hk : k < rs.size), P rs[k]) (ha : P a) :
    ∀ k (hk : k < (rs.push a).size), P (rs.push a)[k] := by
  intro k hk
  rw [Array.getElem_push]
  split
  · exact h k ‹_›
  · exact ha

theorem RegOk.appL {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {buf L : ByteArray} {r : Svm.RegionDesc}
    (h : RegOk t instr buf L r) (y : ByteArray) : RegOk t instr buf (L ++ y) r :=
  ⟨h.seg.app y, h.size, h.le, h.inbuf⟩

/-- Region descriptors whose reserved ranges are consecutive from offset 0, the first writable. -/
structure Chained (rs : Array Svm.RegionDesc) : Prop where
  next : ∀ k (h : k + 1 < rs.size),
    rs[k + 1].vaddrOffset = rs[k].vaddrOffset + rs[k].addressSpaceReserved
  zero : ∀ h : 0 < rs.size, rs[0].vaddrOffset = 0 ∧ rs[0].writable = true

theorem regionsEnd_eq (s : Svm.Serialize.St) :
    s.regionsEnd = if h : 0 < s.regions.size then
      s.regions[s.regions.size - 1].vaddrOffset + s.regions[s.regions.size - 1].addressSpaceReserved
      else 0 := by
  unfold Svm.Serialize.St.regionsEnd
  rw [Array.back?_eq_getElem?]
  by_cases h : 0 < s.regions.size
  · rw [Array.getElem?_eq_getElem (by omega), dite_eq_left h]
  · rw [Array.getElem?_eq_none (by omega), dite_eq_right h]

theorem pushRegion_regions (s : Svm.Serialize.St) (b z r : Nat) (w : Bool) (a : Option Nat) (d : Bool) :
    (s.pushRegion b z r w a d).regions = s.regions.push
      { bufOff := b, regionSz := z, addressSpaceReserved := r, writable := w,
        vaddrOffset := s.regionsEnd, account := a, direct := d } := rfl

theorem regionsEnd_pushRegion (s : Svm.Serialize.St) (b z r : Nat) (w : Bool) (a : Option Nat)
    (d : Bool) : (s.pushRegion b z r w a d).regionsEnd = s.regionsEnd + r := by
  simp [Svm.Serialize.St.regionsEnd, Svm.Serialize.St.pushRegion, Array.back?_push]

theorem Chained.push {s : Svm.Serialize.St} (h : Chained s.regions) (b z r : Nat) (w : Bool)
    (a : Option Nat) (d : Bool) (hw : s.regions.size = 0 → w = true) :
    Chained (s.pushRegion b z r w a d).regions := by
  rw [pushRegion_regions]
  refine ⟨fun k hk => ?_, fun hk => ?_⟩
  · simp only [Array.size_push] at hk
    simp only [Array.getElem_push]
    by_cases e : k + 1 < s.regions.size
    · rw [dite_eq_left_of_eq_true (eq_true e), dite_eq_left_of_eq_true (eq_true (by omega))]
      exact h.next k e
    · rw [dite_eq_right_of_eq_false (eq_false e), dite_eq_left_of_eq_true (eq_true (by omega))]
      show s.regionsEnd = _
      rw [regionsEnd_eq, dite_eq_left_of_eq_true (eq_true (by omega))]
      simp only [show s.regions.size - 1 = k by omega]
  · simp only [Array.getElem_push]
    by_cases e : 0 < s.regions.size
    · rw [dite_eq_left_of_eq_true (eq_true e)]; exact h.zero e
    · rw [dite_eq_right_of_eq_false (eq_false e)]
      refine ⟨?_, hw (by omega)⟩
      show s.regionsEnd = 0
      rw [regionsEnd_eq, dite_eq_right_of_eq_false (eq_false e)]

theorem Chained.ordered {rs : Array Svm.RegionDesc} (h : Chained rs) :
    ∀ i k (hik : i < k) (hk : k < rs.size),
      (rs[i]'(Nat.lt_trans hik hk)).vaddrOffset + (rs[i]'(Nat.lt_trans hik hk)).addressSpaceReserved ≤
        rs[k].vaddrOffset := by
  intro i k hik hk
  induction k with
  | zero => omega
  | succ k ih =>
    rw [h.next k hk]
    by_cases e : i = k
    · subst e; omega
    · have := ih (by omega) (by omega); omega

/-- The serializer's state stands for the aligned buffer `L`: the bytes since the open region
    started are `L`'s from the end of the pushed regions, and every pushed region is a window
    of `L`. -/
structure Good (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (s : Svm.Serialize.St) (L : ByteArray) :
    Prop where
  start : s.regionStart ≤ s.buf.size
  pos : s.regionsEnd + (s.buf.size - s.regionStart) = L.size
  win : Seg L s.regionsEnd (s.buf.extract s.regionStart s.buf.size)
  regs : ∀ k (h : k < s.regions.size), RegOk t instr s.buf L s.regions[k]
  chained : Chained s.regions

theorem Good.push {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {s : Svm.Serialize.St} {L : ByteArray}
    (g : Good t instr s L) (x : ByteArray) : Good t instr (s.push x) (L ++ x) := by
  have ws := g.win
  have wfit : s.regionsEnd + (s.buf.extract s.regionStart s.buf.size).size = L.size := by
    rw [ByteArray.size_extract]; have := g.pos; have := g.start; omega
  refine ⟨?_, ?_, ?_, fun k hk => (g.regs k hk).app x x, g.chained⟩
  · show s.regionStart ≤ (s.buf ++ x).size
    rw [ByteArray.size_append]; have := g.start; omega
  · show s.regionsEnd + ((s.buf ++ x).size - s.regionStart) = (L ++ x).size
    simp only [ByteArray.size_append]; have := g.pos; have := g.start; omega
  · show Seg (L ++ x) s.regionsEnd ((s.buf ++ x).extract s.regionStart (s.buf ++ x).size)
    rw [extract_append_tail g.start]
    exact ws.snoc wfit x

/-- The state `Svm.Serialize.writeAccount` leaves for an account of the aligned layout with
    its data mapped directly. -/
def mappedAcc (s : Svm.Serialize.St) (i : Nat) (data : ByteArray) (cc : Bool) : Svm.Serialize.St :=
  let s1 := s.pushRegion s.regionStart (s.buf.size - s.regionStart) (s.buf.size - s.regionStart) true
    none false
  let s2 := s1.pushRegion (s1.buf.size - (data.size + 10240)) data.size (data.size + 10240) cc
    (some i) true
  let s3 := ({ s2 with regionStart := s2.buf.size } : Svm.Serialize.St).push (Svm.Bytes.zeros 8)
  { s3 with regionStart := s3.regionStart + (8 - (Svm.Bytes.alignUp data.size 8 - data.size)) }

theorem writeAccount_mapped (cfg : Svm.SerializeCfg) (hv : cfg.vasAdjust = true)
    (hd : cfg.directMapping = true) (s : Svm.Serialize.St) (i : Nat) (data : ByteArray) (cc : Bool) :
    Svm.Serialize.writeAccount cfg s i data false cc = (mappedAcc s i data cc, some s.regions.size) := by
  have h0 : ¬ (data.size + Svm.maxPermittedDataIncrease = 0) := by
    unfold Svm.maxPermittedDataIncrease; omega
  simp only [Svm.Serialize.writeAccount, hv, hd, Bool.not_true, Bool.false_eq_true, h0, ↓reduceIte]
  rfl

theorem alignPad_lt (n : Nat) : Svm.Bytes.alignUp n 8 - n < 8 ∧ n ≤ Svm.Bytes.alignUp n 8 := by
  unfold Svm.Bytes.alignUp; omega

/-- **One first reference.** From a state that stands for `L`, the header `H`, the mapped account
    and `rent_epoch` `R` give a state that stands for `L` followed by the aligned record. -/
theorem Good.acct {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {s : Svm.Serialize.St} {L : ByteArray}
    (g : Good t instr s L) (H R : ByteArray) {i : Nat} {acc : Svm.Account}
    (hacc : t.instrAccount? instr i = some acc) (cc : Bool) :
    Good t instr ((mappedAcc (s.push H) i acc.data cc).push R)
      (L ++ H ++ acc.data ++ Svm.Bytes.zeros (Svm.maxPermittedDataIncrease +
        (Svm.Bytes.alignUp acc.data.size Svm.bpfAlignOfU128 - acc.data.size)) ++ R) := by
  apply Good.push
  have g1 := g.push H
  generalize hs1 : s.push H = s1 at g1 ⊢
  have e1 : s1.regionsEnd = s.regionsEnd := by rw [← hs1]; rfl
  have b1 : s1.buf = s.buf ++ H := by rw [← hs1]; rfl
  have rS : s1.regionStart = s.regionStart := by rw [← hs1]; rfl
  obtain ⟨pl, ple⟩ := alignPad_lt acc.data.size
  have hpad : Svm.Bytes.alignUp acc.data.size Svm.bpfAlignOfU128 = Svm.Bytes.alignUp acc.data.size 8 := rfl
  rw [hpad]
  generalize hp : Svm.Bytes.alignUp acc.data.size 8 - acc.data.size = pad at pl ple ⊢
  have hmi : Svm.maxPermittedDataIncrease = 10240 := rfl
  rw [hmi]
  -- The two regions.
  let M : Svm.RegionDesc :=
    { bufOff := s1.regionStart, regionSz := s1.buf.size - s1.regionStart,
      addressSpaceReserved := s1.buf.size - s1.regionStart, writable := true,
      vaddrOffset := s1.regionsEnd, account := none, direct := false }
  let sM := s1.pushRegion s1.regionStart (s1.buf.size - s1.regionStart)
    (s1.buf.size - s1.regionStart) true none false
  let D : Svm.RegionDesc :=
    { bufOff := sM.buf.size - (acc.data.size + 10240), regionSz := acc.data.size,
      addressSpaceReserved := acc.data.size + 10240, writable := cc,
      vaddrOffset := sM.regionsEnd, account := some i, direct := true }
  have pos1 := g1.pos
  have st1 := g1.start
  have eM : sM.regionsEnd = s1.regionsEnd + (s1.buf.size - s1.regionStart) := regionsEnd_pushRegion _ _ _ _ _ _ _
  have endM : sM.regionsEnd = (L ++ H).size := by rw [eM]; exact pos1
  have hregs : (mappedAcc s1 i acc.data cc).regions = (s1.regions.push M).push D := rfl
  have hbuf : (mappedAcc s1 i acc.data cc).buf = s1.buf ++ Svm.Bytes.zeros 8 := rfl
  have hstart : (mappedAcc s1 i acc.data cc).regionStart = s1.buf.size + (8 - pad) := by
    show s1.buf.size + (8 - (Svm.Bytes.alignUp acc.data.size 8 - acc.data.size)) = _
    rw [hp]
  have hend : (mappedAcc s1 i acc.data cc).regionsEnd = (L ++ H).size + (acc.data.size + 10240) := by
    show (sM.pushRegion _ _ _ _ _ _).regionsEnd = _
    rw [regionsEnd_pushRegion, endM]
  let L' := L ++ H ++ acc.data ++ Svm.Bytes.zeros (10240 + pad)
  have szL' : L'.size = (L ++ H).size + acc.data.size + 10240 + pad := by
    simp only [L', ByteArray.size_append, zeros_size]; omega
  have hview : view t instr (s1.buf ++ Svm.Bytes.zeros 8) D = acc.data := by
    simp only [view, D, ite_true, Option.bind_some, hacc]
  have hviewM : view t instr (s1.buf ++ Svm.Bytes.zeros 8) M = s1.buf.extract s1.regionStart s1.buf.size := by
    simp only [view, M, Bool.false_eq_true, ite_false]
    rw [extract_append_left (by omega), show s1.regionStart + (s1.buf.size - s1.regionStart) = s1.buf.size by omega]
  have z : (s1.buf ++ Svm.Bytes.zeros 8).extract (s1.buf.size + (8 - pad)) (s1.buf ++ Svm.Bytes.zeros 8).size =
      Svm.Bytes.zeros pad := by
    rw [ByteArray.size_append, zeros_size,
      ByteArray.extract_append_size_add (a := s1.buf) (b := Svm.Bytes.zeros 8) (i := 8 - pad) (j := 8)]
    ext1
    simp [Svm.Bytes.zeros, Array.extract_replicate]
    omega
  have hb : (mappedAcc s1 i acc.data cc).buf.size = s1.buf.size + 8 := by
    rw [hbuf, ByteArray.size_append, zeros_size]
  have szL'' : (L ++ H ++ acc.data ++ Svm.Bytes.zeros (10240 + pad)).size =
      (L ++ H).size + acc.data.size + 10240 + pad := szL'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hstart, hb]; omega
  · rw [hend, hstart, hb, szL'']; omega
  · rw [hend, hstart, hbuf, z]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [zeros_size, szL'']; omega
    · rw [zeros_get]
      rw [zeros_size] at hj
      have e : (L ++ H).size + (acc.data.size + 10240) + j = (L ++ H ++ acc.data).size + (10240 + j) := by
        simp only [ByteArray.size_append]; omega
      rw [e, get!_append, ite_eq_right (by omega), Nat.add_sub_cancel_left, zeros_get]
  · show ∀ k (hk : k < ((s1.regions.push M).push D).size),
      RegOk t instr (s1.buf ++ Svm.Bytes.zeros 8) L' ((s1.regions.push M).push D)[k]
    refine forall_push (forall_push (fun k k0 => ((g1.regs k k0).app (Svm.Bytes.zeros 8) acc.data).appL _) ?_) ?_
    · refine ⟨?_, ?_, Nat.le_refl _, fun _ => ?_⟩
      · rw [hviewM]; exact (g1.win.app acc.data).app _
      · rw [hviewM, ByteArray.size_extract]; show _ = s1.buf.size - s1.regionStart; omega
      · show s1.regionStart + (s1.buf.size - s1.regionStart) ≤ (s1.buf ++ _).size
        rw [ByteArray.size_append]; omega
    · refine ⟨?_, ?_, ?_, fun h => nomatch h⟩
      · rw [hview]
        show Seg L' sM.regionsEnd acc.data
        rw [endM]
        exact (Seg.tail (L ++ H) acc.data).app _
      · rw [hview]
      · show acc.data.size ≤ acc.data.size + 10240; omega
  · rw [hregs]
    have c1 := g1.chained.push s1.regionStart (s1.buf.size - s1.regionStart)
      (s1.buf.size - s1.regionStart) true none false (fun _ => rfl)
    exact c1.push (sM.buf.size - (acc.data.size + 10240)) acc.data.size (acc.data.size + 10240) cc
      (some i) true (fun h => by simp [pushRegion_regions] at h)

/-- A descriptor's offset, size and writability. -/
def descShape (r : Svm.RegionDesc) : RegionShape := ⟨r.vaddrOffset, r.regionSz, r.writable⟩

private structure MInv (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (i : Nat)
    (st : Svm.Serialize.St × Array Svm.AccMeta × Array Nat) : Prop where
  good : Good t instr st.1 (legacyPre t instr i)
  shapes : st.1.regions.map descShape = (mfold (canChange t instr) (posList t instr i)).rs
  oEq : st.1.regionsEnd = (mfold (canChange t instr) (posList t instr i)).o
  hEq : (legacyPre t instr i).size = (mfold (canChange t instr) (posList t instr i)).h
  kEq : (mfold (canChange t instr) (posList t instr i)).k = i
  size : st.2.2.size = instr.accounts.size
  pre : ∀ j, j < i → st.2.2.getD j 0 = legacyPreLen t instr j
  rest : ∀ j, i ≤ j → st.2.2.getD j 0 = 0
  msize : st.2.1.size = instr.accounts.size
  addr : ∀ j, j < i → (st.2.1.getD j default).vmAddr = legacyAddr t instr j

theorem getD_set' {α : Type} (xs : Array α) (i j : Nat) (v d : α) (hi : i < xs.size) :
    (xs.set! i v).getD j d = if i = j then v else xs.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    hi, ite_true]
  split <;> rfl

theorem legacyPre_succ (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (i : Nat) :
    legacyPre t instr (i + 1) = legacyPre t instr i ++ legacyRecord t instr i := by
  simp only [legacyPre, legacyRecords, ByteArray.append_assoc]

theorem legacyPre_size (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (i : Nat) :
    (legacyPre t instr i).size = 8 + (legacyRecords t instr i).size := by
  simp only [legacyPre, ByteArray.size_append, u64le_size]

theorem vaddr_good {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {s : Svm.Serialize.St} {L : ByteArray}
    (g : Good t instr s L) : s.vaddr = Svm.inputRegionStart.toNat + L.size := by
  unfold Svm.Serialize.St.vaddr; have := g.pos; omega

theorem St.regionsEnd_push (s : Svm.Serialize.St) (x : ByteArray) :
    (s.push x).regionsEnd = s.regionsEnd := rfl

theorem St.push_buf (s : Svm.Serialize.St) (x : ByteArray) : (s.push x).buf = s.buf ++ x := rfl

theorem St.push_start (s : Svm.Serialize.St) (x : ByteArray) :
    (s.push x).regionStart = s.regionStart := rfl

theorem mappedAcc_regionsEnd (s : Svm.Serialize.St) (i : Nat) (data : ByteArray) (cc : Bool) :
    (mappedAcc s i data cc).regionsEnd =
      s.regionsEnd + (s.buf.size - s.regionStart) + (data.size + 10240) := by
  show ((s.pushRegion _ _ _ _ _ _).pushRegion _ _ _ _ _ _).regionsEnd = _
  rw [regionsEnd_pushRegion, regionsEnd_pushRegion]

theorem instrAccount_of {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {i : Nat} {acc : Svm.Account}
    (hi : i < instr.accounts.size)
    (ha : t.accounts[(instr.accounts.getD i default).indexInTxn]? = some acc) :
    t.instrAccount? instr i = some acc := by
  unfold Svm.TxnCtx.instrAccount?
  rw [Array.getElem?_eq_getElem hi, Option.bind_some]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at ha
  exact ha

/-- The aligned layout's buffer of an instruction (`serialize_legacy`). -/
def legacyBuf (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (pk : Svm.Pubkey) :
    ByteArray :=
  Svm.Bytes.u64le instr.accounts.size ++ legacyRecords t instr instr.accounts.size ++
    Svm.Bytes.u64le instr.data.size ++ instr.data ++ pk.bytes ++
    legacyTail cfg.directAccountPointers t instr

/-- What a mapped serialization's regions are against the aligned buffer `L` of shape `S`:
    every region a window of `L` whose bytes fit its reserved range, consecutive reserved
    ranges from offset 0 with the first writable, and the shape's mapped regions. -/
structure MappedOk (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (L : ByteArray) (S : Shape)
    (sr : Svm.Serialized) : Prop where
  regs : ∀ k (h : k < sr.regions.size), RegOk t instr sr.buffer L sr.regions[k]
  chained : Chained sr.regions
  nonempty : 0 < sr.regions.size
  shapes : sr.regions.map descShape = S.mapped (canChange t instr)

/-- Closing the open region: the descriptor `Svm.Serialize.writeParameters` pushes last. -/
theorem Good.close {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {s : Svm.Serialize.St} {L : ByteArray}
    (g : Good t instr s L) :
    let s' := s.pushRegion s.regionStart (s.buf.size - s.regionStart) (s.buf.size - s.regionStart)
      true none false
    (∀ k (h : k < s'.regions.size), RegOk t instr s'.buf L s'.regions[k]) ∧ Chained s'.regions ∧
      s'.regions.map descShape =
        (s.regions.map descShape).push ⟨s.regionsEnd, L.size - s.regionsEnd, true⟩ := by
  intro s'
  have gp := g.pos
  have gs := g.start
  refine ⟨?_, g.chained.push _ _ _ _ _ _ (fun _ => rfl), ?_⟩
  · show ∀ k (h : k < (s.regions.push _).size), RegOk t instr s.buf L (s.regions.push _)[k]
    refine forall_push g.regs ⟨?_, ?_, Nat.le_refl _, fun _ => ?_⟩
    · show Seg L s.regionsEnd (s.buf.extract s.regionStart (s.regionStart + (s.buf.size - s.regionStart)))
      rw [show s.regionStart + (s.buf.size - s.regionStart) = s.buf.size by omega]
      exact g.win
    · show (s.buf.extract s.regionStart (s.regionStart + (s.buf.size - s.regionStart))).size =
        s.buf.size - s.regionStart
      rw [ByteArray.size_extract]; omega
    · show s.regionStart + (s.buf.size - s.regionStart) ≤ s.buf.size; omega
  · show (s.regions.push _).map descShape = _
    rw [Array.map_push]
    simp only [descShape]
    congr 2
    omega

theorem Good.init (t : Svm.TxnCtx) (instr : Svm.InstrInfo) :
    Good t instr ({} : Svm.Serialize.St) ByteArray.empty :=
  ⟨Nat.le_refl _, rfl, ⟨by simp [Svm.Serialize.St.regionsEnd], fun i hi => absurd hi (by simp)⟩,
    fun k h => absurd h (by simp), ⟨fun k h => absurd h (by simp), fun h => absurd h (by simp)⟩⟩

/-- **The mapped serialization's loop, in closed form.** -/
theorem writeParameters_mapped (cfg : Svm.SerializeCfg) (hv : cfg.vasAdjust = true)
    (hd : cfg.directMapping = true) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (pk : Svm.Pubkey)
    (res : Resolves t instr) :
    ∃ sr, Svm.Serialize.writeParameters cfg t instr false pk = .ok sr ∧
      MappedOk t instr (legacyBuf cfg t instr pk) (Shape.of cfg t instr) sr ∧
      sr.instrDataAddr = Svm.inputRegionStart.toNat +
        (8 + (legacyRecords t instr instr.accounts.size).size + 8) ∧
      sr.preLens.size = instr.accounts.size ∧
      ∀ j, j < instr.accounts.size → sr.preLens.getD j 0 = legacyPreLen t instr j := by
  unfold Svm.Serialize.writeParameters
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, writeAccount_mapped cfg hv hd]
  refine forIn_range_bind (MInv t instr) _ _ _ _ _ ?step ?init ?cont
  case step =>
    rintro i ⟨s, metas, pre⟩ hi inv
    have hms : i < metas.size := by have := inv.msize; simp only at this; omega
    have hps : i < pre.size := by have := inv.size; simp only at this; omega
    have gd := inv.good
    have shp := inv.shapes
    have oE := inv.oEq
    have hE := inv.hEq
    have kE := inv.kEq
    simp only at gd shp oE hE kE
    have hpl := posList_succ t instr i
    cases hdu : Svm.Serialize.duplicateOf instr.accounts i (instr.accounts.getD i default) with
    | some first =>
      obtain ⟨hfi, -, hff⟩ := duplicateOf_first instr.accounts i first hdu
      have hpos : posOf t instr i = .dup first := by simp only [posOf, hdu]
      have hrec : legacyRecord t instr i =
          ByteArray.mk #[UInt8.ofNat first] ++ Svm.Bytes.zeros (Svm.AlignedRecord.duplicateSize - 1) := by
        simp only [legacyRecord, hdu]
      have hrs := legacyRecord_size t instr i
      rw [hpos] at hrs
      refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_, ?_, inv.size, ?_, fun j hj => inv.rest j (by omega), ?_, ?_⟩⟩
      · rw [legacyPre_succ, hrec]; exact gd.push _
      · rw [hpl, mfold_snoc, hpos]; exact shp
      · rw [hpl, mfold_snoc, hpos]; exact oE
      · rw [hpl, mfold_snoc, hpos, legacyPre_succ, ByteArray.size_append, hrs, hE]; rfl
      · rw [hpl, mfold_snoc, hpos]; show _ + 1 = _; rw [kE]
      · intro j hj
        by_cases e : j = i
        · subst e
          rw [inv.rest j (Nat.le_refl j)]
          simp only [legacyPreLen, hdu]
        · exact inv.pre j (by omega)
      · show (metas.set! i _).size = _
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
        exact inv.msize
      · intro j hj
        show ((metas.set! i (metas.getD first default)).getD j default).vmAddr = _
        rw [getD_set' _ _ _ _ _ hms]
        by_cases e : i = j
        · subst e
          rw [ite_eq_left rfl]
          have := inv.addr first hfi
          simp only at this
          rw [this]
          simp only [legacyAddr, hdu, hff, Option.getD_some, Option.getD_none]
        · rw [ite_eq_right e]
          exact inv.addr j (by omega)
    | none =>
      obtain ⟨ha, hk⟩ := res i hi hdu
      obtain ⟨acc, ha⟩ := Option.isSome_iff_exists.1 ha
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hk
      simp only [ha, hk]
      have hacc := instrAccount_of hi ha
      have hacctOf : acctOf t instr i = acc := by
        simp only [acctOf, idxOf, ha, Option.getD_some]
      have hpos : posOf t instr i = .acct (instr.accounts.getD i default).isSigner
          (instr.accounts.getD i default).isWritable acc.executable acc.data.size := by
        simp only [posOf, hdu, hacctOf]
      have hrec : legacyRecord t instr i =
          Svm.AlignedRecord.header (instr.accounts.getD i default).isSigner
            (instr.accounts.getD i default).isWritable acc.executable k acc.owner acc.lamports
            acc.data.size ++ acc.data ++
          Svm.Bytes.zeros (Svm.maxPermittedDataIncrease +
            (Svm.Bytes.alignUp acc.data.size Svm.bpfAlignOfU128 - acc.data.size)) ++
          Svm.Bytes.u64le (2 ^ 64 - 1) := by
        simp only [legacyRecord, hdu, ha, hk, Option.getD_some]
      have hrs := legacyRecord_size t instr i
      rw [hpos] at hrs
      have hH := Svm.AlignedRecord.header_size (instr.accounts.getD i default).isSigner
        (instr.accounts.getD i default).isWritable acc.executable k acc.owner acc.lamports acc.data.size
      have gpos := gd.pos
      have gst := gd.start
      refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [legacyPre_succ, hrec]
        simpa only [ByteArray.append_assoc] using gd.acct _ (Svm.Bytes.u64le (2 ^ 64 - 1)) hacc
          (t.canDataBeChanged instr i).isOk
      · rw [hpl, mfold_snoc, hpos]
        show (((s.regions.push _).push _).map descShape) = _
        rw [Array.map_push, Array.map_push, shp]
        simp only [mstep]
        congr 2
        · simp only [descShape, RegionShape.mk.injEq]
          refine ⟨?_, ?_, trivial⟩
          · show (s.push _).regionsEnd = _; exact oE
          · show (s.buf ++ _).size - s.regionStart = _
            rw [ByteArray.size_append, hH, ← oE, ← hE]
            show _ = _ + Svm.AlignedRecord.dataOff - _
            omega
        · simp only [descShape, RegionShape.mk.injEq]
          refine ⟨?_, trivial, ?_⟩
          · show (Svm.Serialize.St.pushRegion _ _ _ _ _ _ _).regionsEnd = _
            rw [regionsEnd_pushRegion]
            show s.regionsEnd + ((s.buf ++ _).size - s.regionStart) = _
            rw [ByteArray.size_append, hH, ← hE]
            show _ = _ + Svm.AlignedRecord.dataOff
            omega
          · rw [kE]; rfl
      · rw [hpl, mfold_snoc, hpos]
        dsimp only
        rw [St.regionsEnd_push, mappedAcc_regionsEnd, St.regionsEnd_push, St.push_buf, St.push_start]
        simp only [mstep]
        rw [ByteArray.size_append, hH, ← hE]
        show _ = _ + Svm.AlignedRecord.dataOff + _ + _
        omega
      · rw [hpl, mfold_snoc, hpos, legacyPre_succ, ByteArray.size_append, hrs, hE]; rfl
      · rw [hpl, mfold_snoc, hpos]; show _ + 1 = _; rw [kE]
      · show (pre.set! i _).size = _
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
        exact inv.size
      · intro j hj
        show (pre.set! i _).getD j 0 = _
        rw [getD_set' _ _ _ _ _ hps]
        by_cases e : i = j
        · subst e
          simp only [ite_true, legacyPreLen, hdu, ha, Option.getD_some]
        · rw [ite_eq_right e]
          exact inv.pre j (by omega)
      · intro j hj
        show (pre.set! i _).getD j 0 = _
        rw [getD_set' _ _ _ _ _ hps, ite_eq_right (by omega)]
        exact inv.rest j (by omega)
      · show (metas.set! i _).size = _
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
        exact inv.msize
      · intro j hj
        show ((metas.set! i _).getD j default).vmAddr = _
        rw [getD_set' _ _ _ _ _ hms]
        by_cases e : i = j
        · subst e
          rw [ite_eq_left rfl]
          show s.vaddr = _
          rw [vaddr_good gd, legacyPre_size]
          simp only [legacyAddr, hdu, Option.getD_none]
          omega
        · rw [ite_eq_right e]
          exact inv.addr j (by omega)
  case init =>
    have g0 := (Good.init t instr).push (Svm.Bytes.u64le instr.accounts.size)
    refine ⟨?_, by simp [posList, mfold, Svm.Serialize.St.push],
      by simp [posList, mfold, Svm.Serialize.St.push, Svm.Serialize.St.regionsEnd], ?_, rfl, by simp, fun j hj => absurd hj (Nat.not_lt_zero j), fun j _ => by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl,
      by simp, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    · show Good t instr (Svm.Serialize.St.push {} (Svm.Bytes.u64le instr.accounts.size)) (legacyPre t instr 0)
      have e : legacyPre t instr 0 = ByteArray.empty ++ Svm.Bytes.u64le instr.accounts.size := by
        simp only [legacyPre, legacyRecords, ByteArray.append_empty, ByteArray.empty_append]
      rw [e]; exact g0
    · simp only [legacyPre, legacyRecords, ByteArray.append_empty, u64le_size, posList, mfold]
      rfl
  case cont =>
    rintro ⟨s, metas, pre⟩ inv
    have gd := inv.good
    have shp := inv.shapes
    have oE := inv.oEq
    have addr := inv.addr
    simp only at gd shp oE addr
    have hS : (Shape.of cfg t instr).accounts = posList t instr instr.accounts.size := rfl
    have hsize : (legacyBuf cfg t instr pk).size = (Shape.of cfg t instr).size := by
      rw [Shape.size, baseSize_of, ← legacyTail_size cfg t instr, legacyBuf]
      simp only [ByteArray.size_append, u64le_size, Svm.Pubkey.size_eq]
    -- What any state standing for the whole aligned buffer finishes with.
    have finish : ∀ s₂ : Svm.Serialize.St, Good t instr s₂ (legacyBuf cfg t instr pk) →
        s₂.regions = s.regions → ∀ (ms : Array Svm.AccMeta) (ps : Array Nat) (ad : Nat),
        MappedOk t instr (legacyBuf cfg t instr pk) (Shape.of cfg t instr)
          { buffer := (s₂.pushRegion s₂.regionStart (s₂.buf.size - s₂.regionStart)
              (s₂.buf.size - s₂.regionStart) true none false).buf, regions := (s₂.pushRegion s₂.regionStart (s₂.buf.size - s₂.regionStart)
              (s₂.buf.size - s₂.regionStart) true none false).regions, metas := ms, preLens := ps,
            instrDataAddr := ad } := by
      intro s₂ g₂ hr ms ps ad
      obtain ⟨regs, ch, shapes⟩ := g₂.close
      refine ⟨regs, ch, by simp [pushRegion_regions], ?_⟩
      show (s₂.pushRegion _ _ _ _ _ _).regions.map descShape = _
      rw [shapes, hr, shp, Shape.mapped, hS, hsize]
      have hend : s₂.regionsEnd = s.regionsEnd := by
        unfold Svm.Serialize.St.regionsEnd; rw [hr]
      rw [hend, oE]
    have base : Good t instr (((s.push (Svm.Bytes.u64le instr.data.size)).push instr.data).push pk.bytes)
        (legacyPre t instr instr.accounts.size ++ Svm.Bytes.u64le instr.data.size ++ instr.data ++
          pk.bytes) := ((gd.push _).push _).push _
    have addrIx : (s.push (Svm.Bytes.u64le instr.data.size)).vaddr = Svm.inputRegionStart.toNat +
        (8 + (legacyRecords t instr instr.accounts.size).size + 8) := by
      rw [vaddr_good (gd.push _), ByteArray.size_append, legacyPre_size, u64le_size]
    have cur : (((s.push (Svm.Bytes.u64le instr.data.size)).push instr.data).push pk.bytes).vaddr =
        Svm.inputRegionStart.toNat +
          (8 + (legacyRecords t instr instr.accounts.size).size + 8 + instr.data.size + 32) := by
      rw [vaddr_good base]
      simp only [ByteArray.size_append, legacyPre_size, u64le_size, Svm.Pubkey.size_eq]
    by_cases hp : cfg.directAccountPointers = true
    · simp only [hp, ite_true, cur]
      let B := legacyPre t instr instr.accounts.size ++ Svm.Bytes.u64le instr.data.size ++ instr.data ++
        pk.bytes ++ Svm.Bytes.zeros (Svm.Bytes.alignUp (Svm.inputRegionStart.toNat +
          (8 + (legacyRecords t instr instr.accounts.size).size + 8 + instr.data.size + 32))
          Svm.bpfAlignOfU128 - (Svm.inputRegionStart.toNat +
          (8 + (legacyRecords t instr instr.accounts.size).size + 8 + instr.data.size + 32)))
      refine forIn_range_bind (fun i s' => Good t instr s' (B ++ legacyPtrs t instr i) ∧
        s'.regions = s.regions) _ _ _ _ _ ?_ ?_ ?_
      · rintro i s' hi ⟨g', r'⟩
        refine ⟨_, rfl, ?_, r'⟩
        have e := addr i hi
        rw [e]
        simpa only [legacyPtrs, ByteArray.append_assoc] using g'.push (Svm.Bytes.u64le (legacyAddr t instr i))
      · refine ⟨?_, rfl⟩
        simpa only [legacyPtrs, ByteArray.append_empty] using base.push _
      rintro s₂ ⟨g₂, r₂⟩
      refine ⟨_, rfl, ?_, addrIx, inv.size, inv.pre⟩
      have e : B ++ legacyPtrs t instr instr.accounts.size = legacyBuf cfg t instr pk := by
        simp only [B, legacyBuf, legacyPre, legacyTail, hp, ite_true, ByteArray.append_assoc]
      rw [e] at g₂
      exact finish s₂ g₂ r₂ _ _ _
    · simp only [hp]
      refine ⟨_, rfl, ?_, addrIx, inv.size, inv.pre⟩
      have e : legacyPre t instr instr.accounts.size ++ Svm.Bytes.u64le instr.data.size ++ instr.data ++
          pk.bytes = legacyBuf cfg t instr pk := by
        simp only [legacyBuf, legacyPre, legacyTail, hp, Bool.false_eq_true, ite_false,
          ByteArray.append_empty]
      rw [e] at base
      exact finish _ base rfl _ _ _

/-- **The runtime's mapped input, in closed form.** For the feature set of current mainnet
    (`virtual_address_space_adjustments` and `account_data_direct_mapping` on), when the
    instruction has at most 255 accounts, its program key exists and every first reference
    resolves (`count`, `prog`, `res`: transaction loading), `Svm.serializeParameters` succeeds,
    and its regions are `MappedOk` against the aligned buffer `legacyBuf`: windows of it at their
    own offsets, consecutive from 0, of shape `Shape.mapped` of the instruction's shape and of
    which accounts the program may change. The instruction data is where the aligned layout puts
    it, and the recorded data lengths are the aligned layout's. -/
theorem serialize_mapped (cfg : Svm.SerializeCfg) (hv : cfg.vasAdjust = true)
    (hd : cfg.directMapping = true) (t : Svm.TxnCtx) (instr : Svm.InstrInfo) (pk : Svm.Pubkey)
    (count : instr.accounts.size ≤ Svm.maxInstrAccounts) (prog : t.programKey? instr = some pk)
    (res : Resolves t instr) :
    ∃ sr, Svm.serializeParameters cfg t instr false = .ok sr ∧
      MappedOk t instr (legacyBuf cfg t instr pk) (Shape.of cfg t instr) sr ∧
      sr.instrDataAddr = Svm.inputRegionStart.toNat +
        (8 + (legacyRecords t instr instr.accounts.size).size + 8) ∧
      sr.preLens.size = instr.accounts.size ∧
      ∀ j, j < instr.accounts.size → sr.preLens.getD j 0 = legacyPreLen t instr j := by
  obtain ⟨sr, ok, rest⟩ := writeParameters_mapped cfg hv hd t instr pk res
  refine ⟨sr, ?_, rest⟩
  simp only [Svm.serializeParameters, Svm.Serialize.run, prog, Nat.not_lt.2 count, ite_false]
  exact ok

/-- The aligned buffer is what the aligned layout with copied data serializes. -/
theorem legacyBuf_serialized (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx) (instr : Svm.InstrInfo)
    (pk : Svm.Pubkey) (count : instr.accounts.size ≤ Svm.maxInstrAccounts)
    (prog : t.programKey? instr = some pk) (res : Resolves t instr) :
    ∃ sr, Svm.serializeParameters (legacyCfg cfg) t instr false = .ok sr ∧
      sr.buffer = legacyBuf cfg t instr pk := by
  obtain ⟨sr, ok, -, -, buf, -⟩ := serialize_legacy (legacyCfg cfg) rfl t instr pk count prog res
  exact ⟨sr, ok, buf⟩

/-- **The aligned buffer holds the shape's known bytes**: the `hknown` of a path lifted on the
    shape's `known` (`solana-lift-mixed lift` takes `Shape.known` of the record's layout). -/
theorem legacyBuf_known (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx) (instr : Svm.InstrInfo)
    (pk : Svm.Pubkey) (count : instr.accounts.size ≤ Svm.maxInstrAccounts)
    (prog : t.programKey? instr = some pk) (res : Resolves t instr) :
    ∀ j v, Sym.lookup (Shape.of cfg t instr).known j = some v → (legacyBuf cfg t instr pk).get! j = v := by
  obtain ⟨sr, ok, buf⟩ := legacyBuf_serialized cfg t instr pk count prog res
  intro j v h
  rw [← buf]
  exact shape_known (cfg := legacyCfg cfg) rfl count prog res ok j v h

/-- The aligned buffer's size is its shape's. -/
theorem legacyBuf_size (cfg : Svm.SerializeCfg) (t : Svm.TxnCtx) (instr : Svm.InstrInfo)
    (pk : Svm.Pubkey) : (legacyBuf cfg t instr pk).size = (Shape.of cfg t instr).size := by
  rw [Shape.size, baseSize_of, ← legacyTail_size cfg t instr, legacyBuf]
  simp only [ByteArray.size_append, u64le_size, Svm.Pubkey.size_eq]

theorem MappedOk.region {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {L : ByteArray} {S : Shape}
    {sr : Svm.Serialized} (h : MappedOk t instr L S sr) (k : Nat)
    (hk : k < (sr.inputRegions t instr).size) :
    Seg L (sr.inputRegions t instr)[k].vaddrOffset (sr.inputRegions t instr)[k].data ∧
      (sr.inputRegions t instr)[k].data.size ≤ (sr.inputRegions t instr)[k].addressSpaceReserved ∧
      regionShape (sr.inputRegions t instr)[k] =
        descShape (sr.regions[k]'(by simpa [Svm.Serialized.inputRegions] using hk)) := by
  obtain ⟨o, d, r, w⟩ := inputRegions_get sr t instr k hk
  have g := h.regs k (by simpa [Svm.Serialized.inputRegions] using hk)
  refine ⟨by rw [o, d]; exact g.seg, by rw [d, r, g.size]; exact g.le, ?_⟩
  simp only [regionShape, descShape, o, d, w, g.size]

/-- **`Laid`** of the mapped regions, when the aligned buffer fits the input region's 4 GiB. -/
theorem MappedOk.laid {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {L : ByteArray} {S : Shape}
    {sr : Svm.Serialized} (h : MappedOk t instr L S sr) (small : L.size ≤ 2 ^ 32) :
    Laid (sr.inputRegions t instr) := by
  have hsz : (sr.inputRegions t instr).size = sr.regions.size := by
    simp [Svm.Serialized.inputRegions]
  have ne : 0 < (sr.inputRegions t instr).size := by rw [hsz]; exact h.nonempty
  refine ⟨ne, ?_, ?_, fun i hi => (h.region i hi).2.1, fun i hi => ?_, fun i k hik hk => ?_⟩
  · rw [(inputRegions_get sr t instr 0 ne).1]; exact (h.chained.zero h.nonempty).1
  · rw [(inputRegions_get sr t instr 0 ne).2.2.2]; exact (h.chained.zero h.nonempty).2
  · have := (h.region i hi).1.fits; omega
  · rw [(inputRegions_get sr t instr i (by omega)).1, (inputRegions_get sr t instr i (by omega)).2.2.1,
      (inputRegions_get sr t instr k hk).1]
    exact h.chained.ordered i k hik (by omega)

/-- **The aligned buffer holds every mapped region's bytes** (`SpaceHolds`). -/
theorem MappedOk.space {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {L : ByteArray} {S : Shape}
    {sr : Svm.Serialized} (h : MappedOk t instr L S sr) : SpaceHolds L (sr.inputRegions t instr) :=
  fun i hi => (h.region i hi).1.extract

/-- **The mapped regions' shapes are the shape's** (`Shape.mapped`). -/
theorem MappedOk.shape {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {L : ByteArray} {S : Shape}
    {sr : Svm.Serialized} (h : MappedOk t instr L S sr) :
    (sr.inputRegions t instr).map regionShape = S.mapped (canChange t instr) := by
  rw [← h.shapes]
  apply Array.ext (by simp [Svm.Serialized.inputRegions])
  intro i h1 h2
  simp only [Array.getElem_map]
  exact (h.region i (by simpa using h1)).2.2

end SolanaLift.Path
