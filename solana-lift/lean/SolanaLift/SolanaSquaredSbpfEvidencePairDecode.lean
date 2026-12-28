-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairOrdered
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputKeyBytes
import SolanaLift.SolanaSquaredSbpfEvidencePairReceiver
import Svm.Proof.Codec
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairJoinBody

/-! The two invocation cursors against the SVM codec. Use the packed
words of the net pass to recover bytes. Neither decoder success nor a
proposed cut is needed to identify the two instruction slices. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Pair

open Svm Svm.Bincode PanZk.Zkvm PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book (Word Dg D50 Comp Asked IsComp w64 w64_of w64_toNat headD50)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook
open SolanaLift.SolanaSquared.SbpfEvidence (get!_append_ba)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {H : Comp} {Q : Asked}
  {p msg program pos nacc len dataAt next changes : Word} {f : Frame} {vault inst ptx claim : Dg}
  {b : ByteArray}

private theorem loadByte (b : ByteArray) (off n k : Nat) (hk : k < n) :
    loadLE b off n / 256^k % 256 = (b.get! (off+k)).toNat := by
  induction k generalizing off n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [loadLE,Nat.pow_zero,Nat.div_one,Nat.add_zero]
      have := (b.get! off).toNat_lt
      omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h : loadLE b off (n+1) / 256 = loadLE b (off+1) n := by
        rw [loadLE]
        have := (b.get! off).toNat_lt
        omega
      rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,h,ih _ _ (by omega),
        show off+1+k = off+(k+1) by omega]

def MessageBytes (mem : Heap) (msg : Word) (b : ByteArray) :=
  ∀ i, 8 ≤ i → i < b.size + 8 →
    (byteAtSpec mem msg (w64 i)).toNat = (b.get! (i-8)).toNat

theorem Net.messageBytes (net : Net H Q mem sponge f vault inst ptx claim p changes)
    (bound : f.msg.size ≤ 3584) : MessageBytes mem (inputMsg mem p) f.msg := by
  intro i lo hi
  let full := "SSQPLD01".toUTF8 ++ f.msg
  let n := min 8 (f.msg.size + 8 - 8*(i/8))
  have range : i%8 < n := by unfold n; omega
  have fits : loadLE full (8*(i/8)) n < 2^64 :=
    Nat.lt_of_lt_of_le (loadLE_lt _ _ _) (Nat.pow_le_pow_right (by decide : 0 < 256)
      (show n ≤ 8 by unfold n; omega))
  have idx : (w64 i >>> 3).toNat = i/8 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,w64_toNat (by omega)]
  have word : wordAtSpec mem (inputMsg mem p) (w64 i >>> 3) =
      MlDsaBook.wd mem (inputMsg mem p) (i/8) := by
    rw [wordAtSpec_cell,idx,MlDsaBook.wd]
    rcases Nat.mod_two_eq_zero_or_one (i/8) with h | h <;> simp [h]
  have eq : MlDsaBook.wd mem (inputMsg mem p) (i/8) = w64 (loadLE full (8*(i/8)) n) :=
    net.packed _ (by omega)
  rw [byteAtSpec,byteShrSpec,word,eq,BitVec.toNat_and,BitVec.toNat_ushiftRight,
    show (255#64).toNat = 2^8-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    w64_toNat fits,w64_toNat (by omega),Nat.shiftRight_eq_div_pow,Nat.mul_comm (i%8),
    Nat.pow_mul,loadByte _ _ _ _ range,show 8*(i/8)+i%8=i by omega]
  unfold full
  rw [get!_append_ba,show "SSQPLD01".toUTF8.size = 8 by decide,ite_eq_right (by omega)]

private theorem u8At (h : MessageBytes mem msg b) (i : Nat) (lo : 8 ≤ i) (hi : i < b.size + 8) :
    Rd.u8 ⟨b,i-8⟩ = some ((byteAtSpec mem msg (w64 i)).toNat,⟨b,i-8+1⟩) := by
  simp only [Rd.u8,Rd.uint,loadLE,Nat.mul_zero,Nat.add_zero,h i lo hi,ite_eq_right (by omega : ¬ i-8+1 > b.size)]

private theorem shortAt {i a : Nat} (ha : Rd.u8 ⟨b,i⟩ = some (a,⟨b,i+1⟩)) (small : a < 128) :
    Rd.compactU16 ⟨b,i⟩ = some (a,⟨b,i+1⟩) := by
  simp only [Rd.compactU16,Read.bind_apply,ha,Option.bind_some,ite_eq_left small,Read.pure_apply]

private theorem longAt {i a c : Nat} (ha : Rd.u8 ⟨b,i⟩ = some (a,⟨b,i+1⟩))
    (hc : Rd.u8 ⟨b,i+1⟩ = some (c,⟨b,i+1+1⟩)) (long : 128 ≤ a) (nz : c ≠ 0) (small : c < 128) :
    Rd.compactU16 ⟨b,i⟩ = some (a%128+128*c,⟨b,i+2⟩) := by
  simp only [Rd.compactU16,Read.bind_apply,ha,Option.bind_some,ite_eq_right (Nat.not_lt.2 long),
    hc,Read.guard_apply,ite_eq_left nz,ite_eq_left small,Read.pure_apply]

private theorem instrAt {i a k l d : Nat}
    (hp : Rd.u8 ⟨b,i⟩ = some (a,⟨b,i+1⟩))
    (ha : Rd.compactU16 ⟨b,i+1⟩ = some (k,⟨b,i+2⟩))
    (hd : Rd.compactU16 ⟨b,i+2+k⟩ = some (l,⟨b,d⟩))
    (small : k < 128) (acc : i+2+k ≤ d) (end_ : d+l ≤ b.size) :
    Svm.Wire.instr.dec ⟨b,i⟩ = some (⟨a,(b.extract (i+2) (i+2+k)).data.map UInt8.toNat,
      b.extract d (d+l)⟩,⟨b,d+l⟩) := by
  have size : (b.extract (i+2) (i+2+k)).data.size ≤ 255 := by
    change (b.extract (i+2) (i+2+k)).size ≤ 255
    rw [ByteArray.size_extract]
    omega
  have read (start n : Nat) (fit : start+n ≤ b.size) :
      Rd.take ⟨b,start⟩ n = some (b.extract start (start+n),⟨b,start+n⟩) := by
    simp only [Rd.take,ite_eq_right (Nat.not_lt.2 fit)]
  open Codec in
    simp only [Svm.Wire.instr,record_dec,Fields.bind_dec,Fields.field_dec,Fields.pure_dec,
      Svm.Wire.indices,filter_dec,map_dec,u8_dec,hp,Option.bind_some,sized,
      show compactU16.dec = Rd.compactU16 from rfl,Read.bind_apply,ha,Nat.mul_one,
      read (i+2) k (by omega),Option.map_some,Array.size_map,size,decide_true,↓reduceIte,hd,read d l end_]

def instruction (b : ByteArray) (program pos nacc len dataAt : Word) : CompiledInstr :=
  let i := pos.toNat - 8 + 2
  let d := dataAt.toNat - 8
  ⟨program.toNat,(b.extract i (i+nacc.toNat)).data.map UInt8.toNat,b.extract d (d+len.toNat)⟩

set_option maxHeartbeats 600000 in
theorem decodeCursor (read : MessageBytes mem msg b)
    (c : Cursor mem msg program pos nacc len dataAt next)
    (lo : 8 ≤ pos.toNat) (small : pos.toNat ≤ 4141) (stop : next.toNat ≤ b.size + 8) :
    Svm.Wire.instr.dec ⟨b,pos.toNat-8⟩ =
      some (instruction b program pos nacc len dataAt,⟨b,next.toNat-8⟩) ∧
    (instruction b program pos nacc len dataAt).accounts.size = nacc.toNat ∧
    (instruction b program pos nacc len dataAt).data.size = len.toNat := by
  obtain ⟨_,low,_,end_⟩ := c.bounds small
  have hp := u8At read pos.toNat lo (by omega)
  rw [w64_of,c.index] at hp
  have ha := u8At read (pos.toNat+1) (by omega) (by omega)
  rw [MlDsaBook.w64_add,w64_of,show w64 1 = 1#64 from rfl,← c.accounts,show pos.toNat+1-8=pos.toNat-8+1 by omega] at ha
  let at_ := pos + 2#64 + nacc
  have accSmall := c.small
  have width : at_.toNat = pos.toNat + 2 + nacc.toNat := by
    simp only [at_,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have hd : Rd.compactU16 ⟨b,pos.toNat-8+2+nacc.toNat⟩ = some (len.toNat,⟨b,dataAt.toNat-8⟩) := by
    rw [show pos.toNat-8+2+nacc.toNat = at_.toNat-8 by omega]
    have first := u8At read at_.toNat (by omega) (by omega)
    rw [w64_of] at first
    obtain ⟨valid,length,data⟩ := c.size
    by_cases long : 128 ≤ (byteAtSpec mem msg at_).toNat
    · obtain ⟨nz,bound⟩ := valid long
      rw [ite_eq_left long] at data length
      have nextPos : dataAt.toNat = at_.toNat+2 := by
        change dataAt = at_ + 2#64 at data
        rw [data,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
      have second := u8At read (at_.toNat+1) (by omega) (by omega)
      rw [MlDsaBook.w64_add,w64_of,show w64 1 = 1#64 from rfl,show at_.toNat+1-8=at_.toNat-8+1 by omega] at second
      rw [length,longLength _ _ bound,show dataAt.toNat-8=at_.toNat-8+2 by omega]
      exact longAt first second long (fun h => nz (BitVec.eq_of_toNat_eq h)) bound
    · rw [ite_eq_right long] at data length
      have nextPos : dataAt.toNat = at_.toNat+1 := by
        change dataAt = at_ + 1#64 at data
        rw [data,BitVec.toNat_add,BitVec.toNat_ofNat]; omega
      rw [length,show dataAt.toNat-8=at_.toNat-8+1 by omega]
      exact shortAt first (Nat.lt_of_not_le long)
  constructor
  · rw [show next.toNat-8 = dataAt.toNat-8+len.toNat by omega]
    exact instrAt hp (shortAt ha c.small) hd c.small (by omega) (by omega)
  · simp only [instruction,Array.size_map,show ∀ z : ByteArray, z.data.size = z.size from fun _ => rfl,
      ByteArray.size_extract]
    <;> omega

/-- All the bytes named by one local instruction, with its concrete
input table, cursor (in the bare message) and meter. -/
structure ReadAt (mem : Heap) (p msg : Word) (b : ByteArray) (start stop : Nat)
    (x : CompiledInstr) : Prop where
  message : inputMsg mem p = msg
  positions : (mem (p+1#64)).2 = w64 start + 10#64
  decoded : Svm.Wire.instr.dec ⟨b,start⟩ = some (x,⟨b,stop⟩)
  progress : start < stop
  accounts : x.accounts.size < 128
  size : x.data.size < 16384
  length : (mem (tailPtr mem p)).1 = w64 x.data.size
  data : ∀ i < x.data.size, tailByte mem p i = (x.data.get! i).toBitVec
  units : (mem p).2.toNat ≤ 200000

set_option maxHeartbeats 600000 in
theorem readAtInvocation (r : Invocation H Q mem sponge p msg program pos next changes)
    (read : MessageBytes mem msg b)
    (lo : 8 ≤ pos.toNat) (small : pos.toNat ≤ 4141) (stop : next.toNat ≤ b.size+8) :
    ReadAt mem p msg b (pos.toNat-8) (next.toNat-8)
      (instruction b program pos r.nacc r.len r.dataAt) := by
  obtain ⟨dec,count,size⟩ := decodeCursor read r.cursor lo small stop
  obtain ⟨cap,low,_,eof⟩ := r.cursor.bounds small
  have shift : pos = w64 (pos.toNat-8) + 8#64 := by
    rw [show (8#64 : Word) = w64 8 from rfl,← MlDsaBook.w64_add,Nat.sub_add_cancel lo,w64_of]
  refine ⟨r.message,?_,dec,by omega,by rw [count]; exact r.cursor.small,by omega,?_,?_,r.meter⟩
  · exact r.indices.trans ((congrArg (· + 2#64) shift).trans (BitVec.add_assoc _ _ _))
  · rw [size,w64_of]; exact r.layout.length
  · intro i hi
    have fit : i < r.len.toNat := by omega
    have val := read (r.dataAt.toNat+i) (by omega) (by omega)
    rw [r.data small i fit]
    unfold instruction at hi ⊢
    try dsimp only at hi ⊢
    rw [getByte_extract _ _ _ _ hi,show r.dataAt.toNat-8+i=r.dataAt.toNat+i-8 by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,val,Nat.mod_eq_of_lt (UInt8.toNat_lt _)]
    rfl

structure BothRead (mem : Heap) (p : Word) (b : ByteArray) (start cut : Nat)
    (x y : CompiledInstr) : Prop where
  first : ReadAt mem (leftPtr mem p) (inputMsg mem p) b start cut x
  second : ReadAt mem (rightPtr mem p) (inputMsg mem p) b cut b.size y
  same : x.programIdx = y.programIdx
  total : (mem (leftPtr mem p)).2.toNat + (mem (rightPtr mem p)).2.toNat ≤ 400000

theorem Net.decoded (net : Net H Q mem sponge f vault inst ptx claim p changes)
    (r : Paired H Q mem sponge p) (bsize : f.msg.size < 2^64)
    (ksize : f.tx.staticKeys.size < 2^64) :
    ∃ x y, BothRead mem p f.msg f.start (r.mid.toNat-8) x y ∧ x.programIdx = r.program.toNat := by
  have count : (keysOf mem p).toNat = f.tx.staticKeys.size :=
    (congrArg BitVec.toNat net.count).trans (w64_toNat ksize)
  have byteSize : (byteCount mem p).toNat = f.msg.size :=
    (congrArg BitVec.toNat net.bytes).trans (w64_toNat bsize)
  have cap := r.bound
  have up := r.upper
  have s := startAt_nat up
  have end_ : (byteCount mem p+8#64).toNat = f.msg.size+8 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
  obtain ⟨lo,hi,_,_,_,_,units⟩ := r.ordered
  have read := net.messageBytes (by omega)
  have a := readAtInvocation r.first read (by omega) (by omega) (by omega)
  have b := readAtInvocation r.second read (by omega) (by omega) (by omega)
  rw [show (startAt (keysOf mem p)).toNat-8=f.start by unfold Frame.start; omega] at a
  rw [end_,Nat.add_sub_cancel] at b
  exact ⟨_,_,⟨a,b,rfl,units.2.2⟩,rfl⟩

/-- The receiver's chosen cut and its named instruction data are now
fixed by the actual two calls, by determinism of the same SVM reader. -/
theorem Net.agrees {life : ByteArray} {entry : InboxRecord}
    (net : Net H Q mem sponge f vault inst ptx claim p changes)
    (r : Paired H Q mem sponge p) (par : Parsed f life entry)
    (ksize : f.tx.staticKeys.size < 2^64) :
    f.cut = r.mid.toNat-8 ∧ BothRead mem p f.msg f.start f.cut f.x f.y ∧
    f.x.programIdx = r.program.toNat := by
  obtain ⟨x,y,rd,eq⟩ := net.decoded r (by have := par.bound; omega) ksize
  obtain ⟨ex,ey,cut⟩ := par.ordered rd.first.decoded rd.second.decoded
  rw [ex,ey,cut] at rd
  exact ⟨cut.symm,rd,ex ▸ eq⟩

theorem BothRead.notSwapped {start cut : Nat} {x y : CompiledInstr}
    (read : BothRead mem p b start cut x y) (diff : x.data ≠ y.data)
    (t : Nat) : ¬ BothRead mem p b start t y x := by
  intro bad
  exact diff (congrArg (fun w : CompiledInstr × Rd => w.1.data)
    (Option.some.inj (read.first.decoded.symm.trans bad.first.decoded)))

theorem BothRead.noPrefix {start cut : Nat} {x y : CompiledInstr}
    (read : BothRead mem p b start cut x y) (z : CompiledInstr) :
    Svm.Wire.instr.dec ⟨b,start⟩ ≠ some (z,⟨b,b.size⟩) := by
  intro bad
  exact (Nat.ne_of_lt read.second.progress) (congrArg (fun w : CompiledInstr × Rd => w.2.pos)
    (Option.some.inj (read.first.decoded.symm.trans bad)))

/- The tagged heap retains the duplicate index of the second call. This
fixture tests the cursor, codec, advice and data projections. It does not
supply an execution proof. -/
namespace CounterRead

local instance : DecidableEq Rd := fun x y =>
  decidable_of_iff (x.b = y.b ∧ x.pos = y.pos) (by cases x; cases y; simp)

private def bytes : ByteArray := ⟨(#[1,0,1,3] ++ Array.replicate 32 0x61 ++
  Array.replicate 32 0xc1 ++ Array.replicate 32 0xc0 ++ Array.replicate 24 0x42 ++
  #[101,0,0,0,0,0,0,0,2, 2,2,1,0,1,0, 2,3,1,0,1,1,7])⟩

private def x : CompiledInstr := ⟨2,#[1,0],⟨#[0]⟩⟩
private def y : CompiledInstr := ⟨2,#[1,0,1],⟨#[7]⟩⟩

private def heap : Heap := fun j =>
  match j.toNat with
  | 8 => (0#64,0x0102020200000000#64)
  | 9 => (0x0100010302000100#64,0x0701#64)
  | 20 => (100#64,200000#64)
  | 21 => (0#64,143#64)
  | 22 => (0#64,40#64)
  | 30 => (200#64,500#64)
  | 31 => (0#64,149#64)
  | 32 => (0#64,50#64)
  | 40 | 50 => (1#64,0#64)
  | 51 => (7#64,0#64)
  | 60 => (20#64,0#64)
  | 61 => (0#64,30#64)
  | 62 => (0#64,146#64)
  | _ => (0#64,0#64)

set_option maxRecDepth 4096 in
theorem counterRead :
    Cursor heap 0#64 2#64 141#64 2#64 1#64 146#64 147#64 ∧
    Cursor heap 0#64 2#64 147#64 3#64 1#64 153#64 154#64 ∧
    BothRead heap 60#64 bytes 133 139 x y := by
  refine ⟨?_,?_,⟨?_,?_,rfl,by decide +kernel⟩⟩
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel
  · refine ⟨rfl,rfl,by decide +kernel,by decide,by decide,by decide,rfl,?_,by decide⟩
    intro i hi
    change i < 1 at hi
    rw [show i = 0 by omega]; rfl
  · refine ⟨rfl,rfl,by decide +kernel,by decide,by decide,by decide,rfl,?_,by decide⟩
    intro i hi
    change i < 1 at hi
    rw [show i = 0 by omega]; rfl

set_option maxRecDepth 4096 in
theorem counterRefusals :
    (∀ t, ¬ BothRead heap 60#64 bytes 133 t y x) ∧
    (∀ t, ¬ BothRead heap 60#64 (bytes.extract 0 145) 133 t x y) ∧
    ¬ Cursor heap 0#64 2#64 147#64 3#64 1#64 153#64 153#64 ∧
    ¬ ReadAt (fun j => if j = 30#64 then (200#64,200001#64) else heap j)
      30#64 0#64 bytes 139 bytes.size y := by
  refine ⟨counterRead.2.2.notSwapped (by decide +kernel),?_,?_,?_⟩
  · intro t bad
    have first : Svm.Wire.instr.dec ⟨bytes.extract 0 145,133⟩ =
        some (x,⟨bytes.extract 0 145,139⟩) := by decide +kernel
    have cut : t = 139 := congrArg (fun v : CompiledInstr × Rd => v.2.pos)
      (Option.some.inj (bad.first.decoded.symm.trans first))
    subst t
    exact absurd bad.second.decoded (by decide +kernel)
  · intro bad; exact absurd bad.stop (by decide)
  · intro bad; exact absurd bad.units (by decide)

end CounterRead

open PanZk.Zkvm.SemVmRefine

/-- From a successful region-45 node, recover the ordered physical
counts and the two calls decoded at the posted offsets. Only the byte
packing and array sizes are used from the separate net pass. -/
theorem readPair (hs : IsComp H Q sponge) {r : SRec}
    (run : BookSem book mem sponge r) (ok : r.status = 0#64)
    (rid : r.region = 45#64) (arity : r.carry.length = 4)
    (net : Net H Q mem sponge f vault inst ptx claim r.arg0 changes)
    (bsize : f.msg.size < 2^64) (ksize : f.tx.staticKeys.size < 2^64) :
    ∃ (q : Paired H Q mem sponge r.arg0) (x y : CompiledInstr),
      Ordered q ∧ BothRead mem r.arg0 f.msg f.start (q.mid.toNat-8) x y ∧
      x.programIdx = q.program.toNat ∧
      Accounting mem r.arg0 q.invoked q.ca q.cb q.changes ∧
      q.ca.toNat = (differences mem (leftPtr mem r.arg0)).length ∧
      q.cb.toNat = (differences mem (rightPtr mem r.arg0)).length ∧
      q.changes.toNat = (differences mem r.arg0).length := by
  obtain ⟨q,ordered⟩ := ordered_of_runPair hs run ok rid arity
  obtain ⟨x,y,read,index⟩ := net.decoded q bsize ksize
  have counted := (q.checked join_provides).accounting
    (Nat.lt_trans (by decide) q.lower) q.first.message q.second.message
  exact ⟨q,x,y,ordered,read,index,counted,counted.exact q.first.message q.second.message⟩

open Instructions (Opened)

/-- To use the original sparse receipt reader, replay only the shared
machine, dictionary (if present), walk and hash at their actual arguments.
These are bounded child derivations in the original book. No position
walk is replayed there. The one-cell check forces the empty tape. -/
theorem openInvocation {env : ExecEnv} {directory : Dg → Option D50}
    (d : DeployedSparse env) (hs : IsComp H Q sponge)
    (tabs : OpTabBothOk mem (mem 14#64).1 (mem 14#64).2)
    (r : Invocation H Q mem sponge p msg program pos next changes)
    (machine : Child mem sponge 0 23#64 9#64 [(mem p).1] r.machine.ret →
      Called mem sponge 0 23#64 9#64 [(mem p).1] r.machine.ret)
    (touch : let n := r.machine.hdr.getD 18 0#64
      let cs := [r.machine.dict,(mem (p+3#64)).2] ++ Dg.zero.words ++ [0#64]
      ∀ v, Child mem sponge 26 0#64 n cs v → Called mem sponge 26 0#64 n cs v)
    (walk : let a := (mem p).1 + r.machine.hdr.getD 44 0#64
      ∀ v, Child mem sponge 38 a a [] v → Called mem sponge 38 a a [] v)
    (hash : let cs := [r.machine.hdr.getD 44 0#64,SbpfChiplets.domSbpfCalls,0#64,0#64,0#64,(mem p).1]
      ∀ v, Child mem sponge 7 0#64 1#64 cs v → Called mem sponge 7 0#64 1#64 cs v)
    (known : directory d.key = some (d.name H)) (named : headD50 (programNameSpec r.image) = d.name H) :
    TouchResult H Q mem r.machine.dict (mem (p+3#64)).2 (r.machine.hdr.getD 18 0#64) changes ∧
    ∃ o : Opened env H mem sponge directory,
      AtCursor mem p (pos-8#64) msg o ∧ o.program = d ∧ o.receipt.ret = r.machine.ret ∧
      o.receipt.img = r.image ∧
      o.call = callAt mem r.machine.dict r.machine.hdr r.inputLen (mem p).2 [] := by
  have sparse : SparseRan mem sponge (mem p).1 r.machine.ret := by
    obtain ⟨fi,fo,der,fuel⟩ := machine r.machine.ran
    exact ⟨fi,fo,fuel,der⟩
  have rows : RowsRead mem sponge (r.machine.hdr.getD 18 0#64) r.machine.dict
      (mem (p+3#64)).2 r.machine.rows changes := by
    have checked := r.machine.touched
    unfold PairRows at checked
    unfold RowsRead
    split at checked <;> rename_i h
    · rw [ite_eq_left h]; exact checked
    · rw [ite_eq_right h]
      obtain ⟨v,call,eq⟩ := checked
      exact ⟨v,touch v call,eq⟩
  have tape : TapeRead H Q mem sponge (mem p).1 (r.machine.hdr.getD 44 0#64)
      (r.machine.hdr.getD 45 0#64) r.machine.calls := by
    have t := r.machine.tape
    rw [r.single] at t ⊢
    obtain ⟨v,hv⟩ := t.walk
    obtain ⟨u,hu,eq⟩ := t.hash
    simp only [BitVec.sub_self,BitVec.add_zero] at hv
    refine ⟨t.positive,⟨v,?_⟩,u,hash u hu,eq⟩
    simp only [BitVec.sub_self,BitVec.add_zero]
    exact walk v hv
  let m : MachineRun H Q mem sponge (mem p).1 (mem (p+3#64)).2 r.inputLen (mem p).2 r.image changes :=
    ⟨r.machine.hdr,r.machine.dict,r.machine.program,r.machine.checked,r.machine.ret,sparse,
      r.machine.rows,rows,r.machine.calls,tape,r.machine.root⟩
  obtain ⟨t,read⟩ := records hs asks_provides r.machine.checked.even tape
  have empty : t = [] := by
    have size := read.length
    rw [r.single] at size
    cases t with
    | nil => rfl
    | cons a rest =>
      simp only [SbpfWordSem.tapeCells,List.flatMap_cons,List.length_append,List.length_cons,
        List.length_nil,SbpfWordSem.CallRecord.cells,BitVec.toNat_ofNat] at size
      omega
  subst t
  have length : r.image.length = 18 := by rw [r.layout.selected,heapWords_length]
  obtain ⟨touched,o,prog,base,ret,image,call⟩ :=
    openMachine d hs tabs m length known named read.cells
  refine ⟨touched,o,⟨base.symm,?_,?_,r.message⟩,prog,ret,image,call⟩
  · rw [call]; rfl
  · rw [r.indices,show (10#64 : Word) = 8#64 + 2#64 from rfl,
      ← BitVec.add_assoc,BitVec.sub_add_cancel]

#assert_std_axioms Net.messageBytes decodeCursor readAtInvocation Net.decoded Net.agrees
  BothRead.notSwapped BothRead.noPrefix CounterRead.counterRead CounterRead.counterRefusals
  readPair openInvocation

end SolanaLift.SolanaSquared.SbpfGeneral.Pair
