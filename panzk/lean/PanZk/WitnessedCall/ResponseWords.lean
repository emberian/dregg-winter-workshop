import PanZk.WitnessedCall.TextRegions
import PanZk.WitnessedCall.Statement

/-! # `PanZk.WitnessedCall.ResponseWords` — reading a stream at a hidden position

The response of a witnessed call has no public layout: where its lines, chunks, events and JSON
values lie is the prover's, so the regions that check it read the plaintext stream at positions
held in words. This file has the two word programs they are built from, with what each computes
on every heap:

* `byteAtW base pos` is the byte `streamByte mem base pos` (one arena read, the byte selected by
  the low four bits of `pos`), `bwp_byteAtW`;
* `matchW ci base pos cs acc` is the mask of "`acc`, and the `cs.length` bytes from `pos` are
  `cs`" (`ci`: after ASCII lowercasing, for constants without capitals), `bwp_matchW`. -/

namespace PanZk.WitnessedCall.Resp

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text

set_option autoImplicit false

/-! ## Words -/

theorem iteT {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]
theorem iteF {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem toNat_add_lt (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem toNat_addK (a : BitVec 64) (k : Nat) (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt h]

theorem toNat_ofNat_lt (k : Nat) (h : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat_toNat_eq (a : BitVec 64) : BitVec.ofNat 64 a.toNat = a := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt a.isLt]

theorem bit_k (x : BitVec 64) (k : Nat) : x.getLsbD k = decide (x.toNat / 2 ^ k % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]

theorem byteOf_and (x : BitVec 64) (j : Nat) :
    byteOf x j = ((x >>> (8 * j)) &&& 0xff#64).toNat := by
  rw [BitVec.toNat_and, show (0xff#64).toNat = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

/-- The byte of a cell's two words that the low four bits of a position select. -/
theorem byteSel (w0 w1 pos : BitVec 64) :
    (let w := if (pos >>> 3).getLsbD 0 then w1 else w0
     let y1 := if pos.getLsbD 0 then w >>> 8 else w
     let y2 := if (pos >>> 1).getLsbD 0 then y1 >>> 16 else y1
     let y3 := if (pos >>> 2).getLsbD 0 then y2 >>> 32 else y2
     y3 &&& 0xff#64) =
      BitVec.ofNat 64 (byteOf (if pos.toNat % 16 < 8 then w0 else w1) (pos.toNat % 8)) := by
  have hs : ∀ (b : Bool) (x : BitVec 64) (k : Nat),
      (if b = true then x >>> k else x) = x >>> (if b = true then k else 0) := by
    intro b x k; cases b <;> simp
  have hw : (if (pos >>> 3).getLsbD 0 = true then w1 else w0) =
      (if pos.toNat % 16 < 8 then w0 else w1) := by
    rw [BitVec.getLsbD_ushiftRight, bit_k]
    by_cases h : pos.toNat % 16 < 8
    · rw [iteT h, iteF (by simp; omega)]
    · rw [iteF h, iteT (by simp; omega)]
  dsimp only
  rw [hw, hs, hs, hs, ← BitVec.shiftRight_add, ← BitVec.shiftRight_add]
  have hsum : (if pos.getLsbD 0 = true then 8 else 0) + (if (pos >>> 1).getLsbD 0 = true then 16 else 0) +
      (if (pos >>> 2).getLsbD 0 = true then 32 else 0) = 8 * (pos.toNat % 8) := by
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, bit_k, bit_k, bit_k]
    simp only [decide_eq_true_eq, Nat.pow_zero, Nat.div_one, Nat.reducePow, Nat.add_zero]
    split <;> split <;> split <;> omega
  rw [← Nat.add_assoc, hsum]
  apply BitVec.eq_of_toNat_eq
  rw [← byteOf_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (byteOf_lt _ _) (by decide))]

theorem shr4_eq (x : BitVec 64) : x >>> 4 = BitVec.ofNat 64 (x.toNat / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := x.isLt; omega)]

theorem streamByte_lt (mem : Heap) (base : BitVec 64) (i : Nat) : streamByte mem base i < 256 :=
  byteOf_lt _ _

theorem streamBytes_succ (mem : Heap) (base : BitVec 64) (off k : Nat) :
    streamBytes mem base off (k + 1) = streamByte mem base off :: streamBytes mem base (off + 1) k := by
  rw [Nat.add_comm k 1, streamBytes_add]
  simp [streamBytes]

theorem streamBytes_zero (mem : Heap) (base : BitVec 64) (off : Nat) :
    streamBytes mem base off 0 = [] := rfl

theorem streamBytes_length (mem : Heap) (base : BitVec 64) (off k : Nat) :
    (streamBytes mem base off k).length = k := by simp [streamBytes]

/-! ## One byte at a position -/

/-- Byte `pos` of the stream at cell `base`. -/
def byteAtW (base pos : W .u64) : SemM (W .u64) := do
  let q ← shrW pos 4
  let a ← addW base q
  let (w0, w1) ← consReadW a.toConsPtr
  let p3 ← shrW pos 3
  let m3 ← bit0W p3
  let w ← muxW m3 w1 w0
  let m0 ← bit0W pos
  let x1 ← shrW w 8
  let y1 ← muxW m0 x1 w
  let p1 ← shrW pos 1
  let m1 ← bit0W p1
  let x2 ← shrW y1 16
  let y2 ← muxW m1 x2 y1
  let p2 ← shrW pos 2
  let m2 ← bit0W p2
  let x3 ← shrW y2 32
  let y3 ← muxW m2 x3 y2
  let ff ← constW 0xff#64
  andW y3 ff

theorem bwp_byteAtW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {base pos : W .u64} (hb : base.id < n) (hp : pos.id < n) :
    SemBWP mem sponge CallOk V g true n es (byteAtW base pos) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧
      V out.id = BitVec.ofNat 64 (streamByte mem (V base.id) (V pos.id).toNat)) := by
  unfold byteAtW
  refine (SemBWP.of_semWP (wp_shrW hp)).step ?_
  intro q n1 _ _ ⟨hn1, hq, _, hqv⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro a n2 _ _ ⟨hn2, ha, _, hav⟩
  refine (bwp_consReadW (p := a.toConsPtr) (by exact ha)).step ?_
  intro w n3 _ _ ⟨hn3, hw0, hw1, hwT, _⟩
  obtain ⟨hw0v, hw1v⟩ := hwT rfl
  change V w.1.id = (mem (V a.id)).1 at hw0v
  change V w.2.id = (mem (V a.id)).2 at hw1v
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro p3 n4 _ _ ⟨hn4, hp3, _, hp3v⟩
  refine (SemBWP.of_semWP (wp_bit0W (by omega))).step ?_
  intro m3 n5 _ _ ⟨hn5, hm3, _, hm3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro ww n6 _ _ ⟨hn6, hww, _, hwwv⟩
  refine (SemBWP.of_semWP (wp_bit0W (by omega))).step ?_
  intro m0 n7 _ _ ⟨hn7, hm0, _, hm0v⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro x1 n8 _ _ ⟨hn8, hx1, _, hx1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro y1 n9 _ _ ⟨hn9, hy1, _, hy1v⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro p1 n10 _ _ ⟨hn10, hp1, _, hp1v⟩
  refine (SemBWP.of_semWP (wp_bit0W (by omega))).step ?_
  intro m1 n11 _ _ ⟨hn11, hm1, _, hm1v⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro x2 n12 _ _ ⟨hn12, hx2, _, hx2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro y2 n13 _ _ ⟨hn13, hy2, _, hy2v⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro p2 n14 _ _ ⟨hn14, hp2, _, hp2v⟩
  refine (SemBWP.of_semWP (wp_bit0W (by omega))).step ?_
  intro m2 n15 _ _ ⟨hn15, hm2, _, hm2v⟩
  refine (SemBWP.of_semWP (wp_shrW (by omega))).step ?_
  intro x3 n16 _ _ ⟨hn16, hx3, _, hx3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro y3 n17 _ _ ⟨hn17, hy3, _, hy3v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro ff n18 _ _ ⟨hn18, hff, _, hffv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).weaken ?_
  intro out n' _ _ ⟨hn', hout, _, hov⟩
  refine ⟨by omega, hout, ?_⟩
  have hsel := byteSel (mem (V a.id)).1 (mem (V a.id)).2 (V pos.id)
  dsimp only at hsel
  rw [hov, hffv, hy3v, hm2v, hx3v, hy2v, hm1v, hx2v, hy1v, hm0v, hx1v, hwwv, hm3v, hp3v, hp1v, hp2v,
    hw0v, hw1v]
  simp only [maskOf_getLsbD_zero, show (3 : UInt8).toNat = 3 from rfl,
    show (1 : UInt8).toNat = 1 from rfl, show (2 : UInt8).toNat = 2 from rfl,
    show (8 : UInt8).toNat = 8 from rfl, show (16 : UInt8).toNat = 16 from rfl,
    show (32 : UInt8).toNat = 32 from rfl]
  rw [hsel]
  have haE : V a.id = V base.id + BitVec.ofNat 64 ((V pos.id).toNat / 16) := by
    rw [hav, hqv, show (4 : UInt8).toNat = 4 from rfl, shr4_eq]
  rw [haE]
  rfl

/-! ## A run of constant bytes at a position -/

/-- ASCII lowercase of a byte. -/
def lowerByte (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c

theorem lower_eq_map (l : Bytes) : lower l = l.map lowerByte := rfl

/-- The bytes as a comparison reads them: lowercased when `ci`. -/
def normBytes (ci : Bool) (l : Bytes) : Bytes := if ci then lower l else l

/-- A constant a case-insensitive comparison may be made with: bytes, none a capital letter. -/
def ConstOk (ci : Bool) (cs : List Nat) : Prop := ∀ c ∈ cs, c < 256 ∧ (ci = true → ¬ (65 ≤ c ∧ c ≤ 90))

instance (ci : Bool) (cs : List Nat) : Decidable (ConstOk ci cs) := by unfold ConstOk; infer_instance

/-- Does a lowercase letter get compared through bit 5? -/
def foldCase (ci : Bool) (c : Nat) : Bool := ci && (97 ≤ c && c ≤ 122)

/-- The mask of `acc` and "the `cs.length` bytes from `pos` of the stream at `base` are `cs`"
(as `normBytes ci` reads them). -/
def matchW (ci : Bool) (base pos : W .u64) : List Nat → W .mask → SemM (W .mask)
  | [], acc => pure acc
  | c :: cs, acc => do
    let b ← byteAtW base pos
    let k ← constW (if foldCase ci c then 0x20#64 else 0#64)
    let x ← orW b k
    let cw ← constW (BitVec.ofNat 64 c)
    let e ← eqW x cw
    let acc' ← andW acc e
    let p1 ← addKW pos 1#64
    matchW ci base p1 cs acc'

theorem or20_iff : ∀ c < 256, 97 ≤ c → c ≤ 122 → ∀ b < 256,
    ((b ||| 32 = c) ↔ lowerByte b = c) := by decide +kernel

theorem lowerByte_eq_iff (c b : Nat) (hc : ¬ (65 ≤ c ∧ c ≤ 90)) (hl : ¬ (97 ≤ c ∧ c ≤ 122)) :
    lowerByte b = c ↔ b = c := by
  unfold lowerByte; split <;> omega

theorem bwp_matchW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} (ci : Bool) {base : W .u64} :
    ∀ (cs : List Nat) (pos : W .u64) (acc : W .mask) (n : Nat) (es : ESt),
      base.id < n → pos.id < n → acc.id < n → ConstOk ci cs →
      SemBWP mem sponge CallOk V g true n es (matchW ci base pos cs acc) (fun out n' _ =>
        n ≤ n' ∧ out.id < n' ∧ ((V pos.id).toNat + cs.length < 2 ^ 64 →
        (V out.id).getLsbD 0 = ((V acc.id).getLsbD 0 &&
          decide (normBytes ci (streamBytes mem (V base.id) (V pos.id).toNat cs.length) = cs))))
  | [], pos, acc, n, es, _, _, hacc, _ => by
    refine SemBWP.pure (fun _ _ _ => ⟨Nat.le_refl _, hacc, fun _ => ?_⟩)
    simp [streamBytes, normBytes, lower]
  | c :: cs, pos, acc, n, es, hb, hp, hacc, hok => by
    simp only [matchW]
    obtain ⟨hc256, hcap⟩ := hok c (by simp)
    refine (bwp_byteAtW hb hp).step ?_
    intro b n1 _ _ ⟨hn1, hbid, hbv⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro k n2 _ _ ⟨hn2, hk, _, hkv⟩
    refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
    intro x n3 _ _ ⟨hn3, hx, _, hxv⟩
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro cw n4 _ _ ⟨hn4, hcw, _, hcwv⟩
    refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
    intro e n5 _ _ ⟨hn5, he, _, hev⟩
    refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
    intro acc' n6 _ _ ⟨hn6, hacc', _, hacc'v⟩
    refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
    intro p1 n7 es7 _ ⟨hn7, hp1, _, hp1v⟩
    refine (bwp_matchW ci cs p1 acc' n7 es7 (by omega) hp1 (by omega)
      (fun c' hc' => hok c' (by simp [hc']))).weaken ?_
    intro out n' _ _ ⟨hn', hout, hov⟩
    refine ⟨by omega, hout, fun hlen => ?_⟩
    simp only [List.length_cons] at hlen
    have hp1N : (V p1.id).toNat = (V pos.id).toNat + 1 := by
      rw [hp1v]; exact toNat_addK _ 1 (by omega)
    have hov := hov (by rw [hp1N]; omega)
    have hsb := streamByte_lt mem (V base.id) (V pos.id).toNat
    obtain ⟨sbv, hsbv⟩ : ∃ sbv, sbv = streamByte mem (V base.id) (V pos.id).toNat := ⟨_, rfl⟩
    rw [← hsbv] at hsb hbv
    have hnorm : ∀ rest : Bytes, normBytes ci (sbv :: rest) =
        (if ci = true then lowerByte sbv else sbv) :: normBytes ci rest := by
      intro rest; cases ci <;> simp [normBytes, lower, lowerByte]
    have hx : (V x.id = V cw.id) ↔ (if ci = true then lowerByte sbv else sbv) = c := by
      rw [hxv, hbv, hkv, hcwv]
      by_cases hf : foldCase ci c = true
      · have hci : ci = true := by simp [foldCase] at hf; exact hf.1
        have hr : 97 ≤ c ∧ c ≤ 122 := by simp [foldCase] at hf; exact hf.2
        rw [iteT hf, hci, iteT rfl, ← or20_iff c hc256 hr.1 hr.2 _ hsb]
        constructor
        · intro h
          have := congrArg BitVec.toNat h
          rw [BitVec.toNat_or, toNat_ofNat_lt sbv (by omega), toNat_ofNat_lt c (by omega)] at this
          exact this
        · intro h
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_or, toNat_ofNat_lt sbv (by omega), toNat_ofNat_lt c (by omega)]
          exact h
      · rw [iteF hf, BitVec.or_zero]
        have hsame : (if ci = true then lowerByte sbv else sbv) = c ↔ sbv = c := by
          cases ci with
          | false => simp
          | true =>
            simp only [ite_true]
            exact lowerByte_eq_iff c _ (hcap rfl) (by simpa [foldCase] using hf)
        rw [hsame]
        constructor
        · intro h
          have := congrArg BitVec.toNat h
          rwa [toNat_ofNat_lt _ (by omega), toNat_ofNat_lt _ (by omega)] at this
        · intro h; rw [h]
    have hd : decide (V x.id = V cw.id) = decide ((if ci = true then lowerByte sbv else sbv) = c) :=
      decide_eq_decide.mpr hx
    rw [hov, hacc'v, BitVec.getLsbD_and, hev, maskOf_getLsbD_zero, hp1N, List.length_cons, streamBytes_succ,
      ← hsbv, hnorm, hd, Bool.and_assoc]
    simp only [List.cons.injEq, Bool.decide_and]
termination_by cs => cs.length

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.bwp_byteAtW PanZk.WitnessedCall.Resp.bwp_matchW
