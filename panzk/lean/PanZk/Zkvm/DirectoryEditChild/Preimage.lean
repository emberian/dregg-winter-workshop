-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryIndex
import PanZk.Zkvm.MlDsa44Book.Sound

/-!
# Byte-Exact TurboSHAKE12 Hashing, 397-Byte State Opening, and PK Stream Regions

Shared primitives for `DirectoryEditChild`:
1. `PackSt` / `SegW` / `ts12Hash50M` / `ts12Hash32M`: one proved byte-stream packer and
   12-round TurboSHAKE256 sponge over `permW` (`IsPerm P sponge`), instantiated for all
   10 fixed-size directory hashes (`DRGDIR/{REC,FORCE,QUEUE,RECEIPT,REGISTER,UPDATE,CLOCK,EDIT}`,
   `DRGNAME/SPUB/KEY/v3`, `bushel.id.principal.v1`).
2. `hash397M` & `extractStateFieldsM`: authenticates a 397-byte `DRGDIR/STATE/v3` preimage
   and extracts `gapRoot`, `recRoot`, `wheel` (required `= 0`), `queueHead`, `toprfKey`,
   `nfRoot` (low 32 bytes, high 18 bytes required `= 0`), `receiptsRoot`, and `window` (`> 0`)
   directly from the hashed preimage words.
3. Region 17 (`ts12SpongeSrc`) and Region 18 (`pkShiftMatchSrc`): constant-size recursive
   regions verifying 10-block and 11-block 12-round TurboSHAKE256 hashes over the exact
   1312-byte ML-DSA-44 public key `arrBytes mem mlDsaBase 1312` (`principal_pin`,
   `DRGNAME/SSEC/KEY/v3`, `DRGNAME/GLOBAL/LOCATOR/v1`).
-/
namespace PanZk.Zkvm.SolanaSquared.DirectoryEditChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex
  (Canonical Node d50Zero d50Max400 checkCanonicalM checkCanonicalM_bwp
   zeroNodeM zeroNodeM_bwp max400NodeM max400NodeM_bwp canonical_and_ffff canonical_iff_shr16)
open PanZk.Zkvm.MlDsaBook (wd arrBytes wordByte cellsW bwp_cellsW sameL bwp_sameL fromW bwp_fromW
  xorL bwp_xorL loopW bwp_loopW lanes_left vs vs_length vs_take vs_drop vs_append
  below_carried vs_carried getD_append_l getD_append_r w64_add wd_shift)
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false
set_option exponentiation.threshold 512

/-! ## Bridge between `Book.IsPerm` and `MlDsaBook.IsPerm` -/

/-- Concrete 12-round Keccak-p[1600,12] permutation as a `Book.Permutation`. -/
def keccakP12Perm : Permutation :=
  fun a => (List.range 25).map (Dsig.Compiler.SlabKeccak.keccakP12 fun j => a.getD j 0#64)

theorem mlDsaIsPerm_of_bookIsPerm {sponge : SpongeRel} (hp : Book.IsPerm keccakP12Perm sponge) :
    MlDsaBook.IsPerm sponge := by
  intro ins outs hi ho hs i hi25
  rw [hp ins outs hi ho hs]
  simp [keccakP12Perm, List.getD_eq_getElem?_getD, hi25]

/-! ## Pure Byte-Packing and 12-Round TurboSHAKE256 Specification -/

/-- Little-endian encoding of the low `n` bytes of a 64-bit word. -/
def leBytesN (n : Nat) (w : Word) : List UInt8 :=
  (List.range n).map fun k => UInt8.ofNat ((w.toNat / 2 ^ (8 * k)) % 256)

/-- Little-endian natural value of a byte list. -/
def bytesNat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesNat bs

theorem bytesNat_lt : ∀ bs : List UInt8, bytesNat bs < 2 ^ (8 * bs.length)
  | [] => by decide
  | b :: bs => by
    have hb : b.toNat < 256 := b.toNat_lt
    have ih := bytesNat_lt bs
    simp only [bytesNat, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have h8 : 2 ^ 8 = 256 := by decide
    omega

theorem bytesNat_append : ∀ a b : List UInt8,
    bytesNat (a ++ b) = bytesNat a + 2 ^ (8 * a.length) * bytesNat b
  | [], b => by simp [bytesNat]
  | x :: xs, b => by
    simp only [List.cons_append, bytesNat, bytesNat_append xs b, List.length_cons,
      Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have h8 : 2 ^ 8 = 256 := by decide
    rw [h8, ← Nat.add_assoc, ← Nat.mul_assoc 256, Nat.mul_comm 256 (2 ^ (8 * xs.length))]

theorem leBytesN_length (n : Nat) (w : Word) : (leBytesN n w).length = n := by
  simp [leBytesN]

theorem bytesNat_leBytesN (n : Nat) (w : Word) :
    bytesNat (leBytesN n w) = w.toNat % 2 ^ (8 * n) := by
  induction n generalizing w with
  | zero => simp [leBytesN, bytesNat, Nat.mod_one]
  | succ n ih =>
    have hstep : leBytesN (n + 1) w = UInt8.ofNat (w.toNat % 256) :: leBytesN n (w >>> 8) := by
      apply List.ext_getElem (by simp [leBytesN])
      intro i hi1 hi2
      cases i with
      | zero => simp [leBytesN]
      | succ j =>
        simp only [leBytesN, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
          BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add, show 8 + 8 * j = 8 * (j + 1) by omega]
    rw [hstep, bytesNat, ih, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat', Nat.mod_mod]
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add, show (2 : Nat) ^ 8 = 256 by decide]
    have hmod : w.toNat % (256 * 2 ^ (8 * n)) = w.toNat % 256 + 256 * ((w.toNat / 256) % 2 ^ (8 * n)) := by
      have hr1 : w.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
      have hr2 : (w.toNat / 256) % 2 ^ (8 * n) < 2 ^ (8 * n) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hlt : w.toNat % 256 + 256 * ((w.toNat / 256) % 2 ^ (8 * n)) < 256 * 2 ^ (8 * n) := by
        have h1 : (w.toNat / 256) % 2 ^ (8 * n) + 1 ≤ 2 ^ (8 * n) := hr2
        have h2 := Nat.mul_le_mul_left 256 h1
        rw [Nat.mul_add, Nat.mul_one] at h2; omega
      have heq : w.toNat = (256 * 2 ^ (8 * n)) * ((w.toNat / 256) / 2 ^ (8 * n)) +
          (w.toNat % 256 + 256 * ((w.toNat / 256) % 2 ^ (8 * n))) := by
        have h1 := Nat.div_add_mod w.toNat 256
        have h2 := Nat.div_add_mod (w.toNat / 256) (2 ^ (8 * n))
        have h3 : 256 * (w.toNat / 256) =
            256 * (2 ^ (8 * n) * ((w.toNat / 256) / 2 ^ (8 * n)) + (w.toNat / 256) % 2 ^ (8 * n)) :=
          congrArg (256 * ·) h2.symm
        rw [Nat.mul_add, ← Nat.mul_assoc] at h3; omega
      have h2 : ((256 * 2 ^ (8 * n)) * ((w.toNat / 256) / 2 ^ (8 * n)) +
          (w.toNat % 256 + 256 * ((w.toNat / 256) % 2 ^ (8 * n)))) % (256 * 2 ^ (8 * n)) =
          w.toNat % 256 + 256 * ((w.toNat / 256) % 2 ^ (8 * n)) := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rwa [← heq] at h2
    exact hmod.symm

theorem leBytesN_split {a b : Nat} (w : Word) :
    leBytesN (a + b) w = leBytesN a w ++ leBytesN b (w >>> (8 * a)) := by
  apply List.ext_getElem (by simp [leBytesN])
  intro i hi1 hi2
  have hi : i < a + b := by simpa [leBytesN] using hi1
  by_cases hia : i < a
  · simp only [leBytesN, List.getElem_map, List.getElem_range,
      List.getElem_append_left (by simp [hia] : i < (List.map _ (List.range a)).length)]
  · simp only [leBytesN, List.getElem_map, List.getElem_range,
      List.getElem_append_right (by simp; omega : (List.map _ (List.range a)).length ≤ i),
      List.length_map, List.length_range,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      ← Nat.pow_add, show 8 * a + 8 * (i - a) = 8 * i by omega]

/-- Canonical 50-byte encoding of a `D50`. -/
def d50Bytes (x : D50) : List UInt8 :=
  leBytesN 8 x.a ++ leBytesN 8 x.b ++ leBytesN 8 x.c ++ leBytesN 8 x.d ++
  leBytesN 8 x.e ++ leBytesN 8 x.f ++ leBytesN 2 x.g

/-- Canonical 32-byte encoding of a `Dg`. -/
def dgBytes (d : Dg) : List UInt8 :=
  leBytesN 8 d.a ++ leBytesN 8 d.b ++ leBytesN 8 d.c ++ leBytesN 8 d.d

@[simp] theorem d50Bytes_length (x : D50) : (d50Bytes x).length = 50 := by simp [d50Bytes, leBytesN]
@[simp] theorem dgBytes_length (d : Dg) : (dgBytes d).length = 32 := by simp [dgBytes, leBytesN]

/-- Encode bytes into 64-bit little-endian words (exact multiple of 8 bytes). -/
def bytesToWords : List UInt8 → List Word
  | [] => []
  | b :: bs => BitVec.ofNat 64 (bytesNat ((b :: bs).take 8)) :: bytesToWords ((b :: bs).drop 8)
termination_by l => l.length
decreasing_by
  simp_wf; omega

@[simp] theorem bytesToWords_nil : bytesToWords [] = [] := by unfold bytesToWords; rfl
theorem bytesToWords_cons (b : UInt8) (bs : List UInt8) :
    bytesToWords (b :: bs) = BitVec.ofNat 64 (bytesNat ((b :: bs).take 8)) :: bytesToWords ((b :: bs).drop 8) := by
  conv => lhs; unfold bytesToWords

/-- Keccak multi-rate padding (`rate = 136`, domain separator `dom`, final `0x80`). -/
def ts12Pad (dom : UInt8) (msg : List UInt8) : List UInt8 :=
  let rem := msg.length % 136
  if rem = 135 then msg ++ [dom ||| 0x80]
  else msg ++ [dom] ++ List.replicate (134 - rem) 0 ++ [0x80]

/-- Absorb chunks of 17 rate words through `P : Permutation`. -/
def ts12AbsorbLoop (P : Permutation) (st : List Word) : List Word → List Word
  | [] => st
  | w :: ws =>
    let xs := w :: ws
    let blk := xs.take 17
    let next := P (List.zipWith (· ^^^ ·) blk (st.take 17) ++ st.drop 17)
    ts12AbsorbLoop P next (xs.drop 17)
termination_by l => l.length
decreasing_by
  simp_wf; omega

@[simp] theorem ts12AbsorbLoop_nil (P : Permutation) (st : List Word) :
    ts12AbsorbLoop P st [] = st := by unfold ts12AbsorbLoop; rfl
theorem ts12AbsorbLoop_cons (P : Permutation) (st : List Word) (w : Word) (ws : List Word) :
    ts12AbsorbLoop P st (w :: ws) =
      ts12AbsorbLoop P (P (List.zipWith (· ^^^ ·) ((w :: ws).take 17) (st.take 17) ++ st.drop 17)) ((w :: ws).drop 17) := by
  conv => lhs; unfold ts12AbsorbLoop

/-- Full 25-word state after absorbing `ts12Pad dom msg` through `P`. -/
def ts12State (P : Permutation) (dom : UInt8) (msg : List UInt8) : List Word :=
  ts12AbsorbLoop P (List.replicate 25 0#64) (bytesToWords (ts12Pad dom msg))

/-- 50-byte `D50` output of 12-round TurboSHAKE256 under permutation `P`. -/
def ts12Perm50 (P : Permutation) (dom : UInt8) (msg : List UInt8) : D50 :=
  let st := ts12State P dom msg
  ⟨st.getD 0 0#64, st.getD 1 0#64, st.getD 2 0#64, st.getD 3 0#64,
   st.getD 4 0#64, st.getD 5 0#64, st.getD 6 0#64 &&& 0xffff#64⟩

/-- 32-byte `Dg` output of 12-round TurboSHAKE256 under permutation `P`. -/
def ts12Perm32 (P : Permutation) (dom : UInt8) (msg : List UInt8) : Dg :=
  let st := ts12State P dom msg
  ⟨st.getD 0 0#64, st.getD 1 0#64, st.getD 2 0#64, st.getD 3 0#64⟩

theorem ts12Perm50_canonical (P : Permutation) (dom : UInt8) (msg : List UInt8) :
    Canonical (ts12Perm50 P dom msg) :=
  canonical_and_ffff _

/-- Length-framed bytes matching `dsig_field::keccak::digest50_framed`. -/
def framedBytes (label : List UInt8) (parts : List (List UInt8)) : List UInt8 :=
  leBytesN 8 (BitVec.ofNat 64 label.length) ++ label ++
    parts.flatMap (fun p => leBytesN 8 (BitVec.ofNat 64 p.length) ++ p)

/-- Clamp a 400-bit digest into the open domain `(0, 2^400 - 1)`, matching
`oblivious_naming::clamp_digest50_open_domain` (`if 0 then byte49=1; if MAX then byte49=0xFE`). -/
def clampOpenDomain (x : D50) : D50 :=
  if x.a == 0#64 && x.b == 0#64 && x.c == 0#64 && x.d == 0#64 &&
     x.e == 0#64 && x.f == 0#64 && x.g == 0#64 then
    { x with g := 0x0100#64 }
  else if x.a == 0xffffffffffffffff#64 && x.b == 0xffffffffffffffff#64 &&
          x.c == 0xffffffffffffffff#64 && x.d == 0xffffffffffffffff#64 &&
          x.e == 0xffffffffffffffff#64 && x.f == 0xffffffffffffffff#64 &&
          x.g == 0xffff#64 then
    { x with g := 0xfeff#64 }
  else x

theorem clampOpenDomain_canonical {x : D50} (hx : Canonical x) : Canonical (clampOpenDomain x) := by
  unfold clampOpenDomain
  split
  · simp only [Canonical]; decide
  · split
    · simp only [Canonical]; decide
    · exact hx

/-! ## Unified `SemM` Byte-Stream Packer (`PackSt` / `SegW`) -/

/-- Incremental 64-bit word packing state (`len < 8` buffered low bytes in `acc`). -/
structure PackSt where
  done : List Wire
  acc : Wire
  len : Nat

def PackSt.Lt (st : PackSt) (n : Nat) : Prop :=
  (∀ w ∈ st.done, w.id < n) ∧ st.acc.id < n

theorem PackSt.Lt.mono {st : PackSt} {a b : Nat} (h : st.Lt a) (hle : a ≤ b) : st.Lt b :=
  ⟨fun w hw => Nat.lt_of_lt_of_le (h.1 w hw) hle, Nat.lt_of_lt_of_le h.2 hle⟩

/-- Semantic invariant of `PackSt`: `done` holds full 8-byte words and `acc` holds the `len < 8`
trailing bytes of `bs` in little-endian order. -/
def PackStOk (V : Nat → Word) (st : PackSt) (bs : List UInt8) : Prop :=
  st.len < 8 ∧
  bs.length = 8 * st.done.length + st.len ∧
  st.done.map (fun w => V w.id) = bytesToWords (bs.take (8 * st.done.length)) ∧
  (V st.acc.id).toNat = bytesNat (bs.drop (8 * st.done.length))

private theorem bytesToWords_append_word (a b : List UInt8)
    (ha : a.length % 8 = 0) (hb : b.length = 8) :
    bytesToWords (a ++ b) = bytesToWords a ++ [BitVec.ofNat 64 (bytesNat b)] := by
  suffices ∀ k (a : List UInt8), a.length = 8 * k →
      bytesToWords (a ++ b) = bytesToWords a ++ [BitVec.ofNat 64 (bytesNat b)] by
    exact this (a.length / 8) a (by omega)
  intro k
  induction k with
  | zero =>
    intro a hlen
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero hlen
    subst ha0
    simp only [List.nil_append]
    cases hb_eq : b with
    | nil => simp [hb_eq] at hb
    | cons x xs =>
      rw [bytesToWords_cons]
      have ht : (x :: xs).take 8 = x :: xs := by rw [← hb_eq, ← hb, List.take_length]
      have hd : (x :: xs).drop 8 = [] := by rw [← hb_eq, ← hb, List.drop_length]
      rw [ht, hd, bytesToWords_nil]
      rfl
  | succ k ih =>
    intro a hlen
    cases ha_eq : a with
    | nil => simp [ha_eq] at hlen
    | cons x xs =>
      have hge8 : 8 ≤ (x :: xs).length := by rw [← ha_eq]; omega
      simp only [List.cons_append]
      rw [bytesToWords_cons, bytesToWords_cons]
      simp only [List.cons_append, List.cons.injEq]
      refine ⟨?_, ?_⟩
      · rw [show x :: (xs ++ b) = (x :: xs) ++ b from rfl, List.take_append_of_le_length hge8]
      · rw [show x :: (xs ++ b) = (x :: xs) ++ b from rfl, List.drop_append_of_le_length hge8]
        exact ih ((x :: xs).drop 8) (by simp only [List.length_drop, ← ha_eq]; omega)

private theorem or_disjoint_toNat {x y : Word} {k : Nat} (hk : k < 64)
    (hx : x.toNat < 2 ^ k) (hy : y.toNat < 2 ^ (64 - k)) :
    (x ||| (y <<< k)).toNat = x.toNat + 2 ^ k * y.toNat := by
  have hshl : (y <<< k).toNat = y.toNat * 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hpow : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
    have hlt : y.toNat * 2 ^ k < 2 ^ 64 := by
      calc y.toNat * 2 ^ k < 2 ^ (64 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hy (Nat.two_pow_pos k)
      _ = 2 ^ 64 := hpow
    exact Nat.mod_eq_of_lt hlt
  have hdis : ∀ i, i < 64 → (x.getLsbD i && (y <<< k).getLsbD i) = false := by
    intro i hi
    by_cases hik : i < k
    · rw [BitVec.getLsbD_shiftLeft]; simp [hik]
    · have hxf : x.getLsbD i = false := by
        rw [← BitVec.testBit_toNat]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hxf]
  have hor : x ||| (y <<< k) = x + (y <<< k) := by
    have hand : x &&& (y <<< k) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, hdis i hi, BitVec.getLsbD_zero]
    have hxor : x ^^^ (y <<< k) = x + (y <<< k) :=
      MlDsaBook.xor_disjoint x (y <<< k) hand
    rw [← hxor]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hd := hdis i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor]
    revert hd; cases x.getLsbD i <;> cases (y <<< k).getLsbD i <;> decide
  rw [hor, BitVec.toNat_add, hshl]
  have hpow : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hsum : x.toNat + y.toNat * 2 ^ k < 2 ^ 64 := by
    have hle : y.toNat + 1 ≤ 2 ^ (64 - k) := hy
    have hmul : (y.toNat + 1) * 2 ^ k ≤ 2 ^ 64 := by
      calc (y.toNat + 1) * 2 ^ k ≤ 2 ^ (64 - k) * 2 ^ k := Nat.mul_le_mul_right _ hle
      _ = 2 ^ 64 := hpow
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  rw [Nat.mod_eq_of_lt hsum, Nat.mul_comm]

/-- Append `len` bytes (`1 ≤ len ≤ 8`) from `w` (whose upper bits above `8 * len` must be zero)
into `PackSt`. -/
def pushSliceM (st : PackSt) (w : Wire) (len : Nat) (zero : Wire) : SemM PackSt := do
  if st.len = 0 then
    if len = 8 then
      return ⟨st.done ++ [w], zero, 0⟩
    else
      return ⟨st.done, w, len⟩
  else if st.len + len < 8 then
    let sh ← shlW w (UInt8.ofNat (8 * st.len))
    let acc' ← orW st.acc sh
    return ⟨st.done, acc', st.len + len⟩
  else if st.len + len = 8 then
    let sh ← shlW w (UInt8.ofNat (8 * st.len))
    let full ← orW st.acc sh
    return ⟨st.done ++ [full], zero, 0⟩
  else
    let sh ← shlW w (UInt8.ofNat (8 * st.len))
    let full ← orW st.acc sh
    let rem ← shrW w (UInt8.ofNat (8 * (8 - st.len)))
    return ⟨st.done ++ [full], rem, st.len + len - 8⟩

theorem pushSliceM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    {st : PackSt} {w zero : Wire} {bs : List UInt8} {len : Nat}
    (hlen1 : 1 ≤ len) (hlen8 : len ≤ 8)
    (hst : st.Lt n) (hw : w.id < n) (hz : zero.id < n)
    (e0 : V zero.id = 0#64)
    (hbound : (V w.id).toNat < 2 ^ (8 * len))
    (hok : PackStOk V st bs) :
    SemBWP mem sponge C V g true n es (pushSliceM st w len zero) (fun st' m _ =>
      n ≤ m ∧ st'.Lt m ∧ PackStOk V st' (bs ++ leBytesN len (V w.id))) := by
  obtain ⟨hsk, hbsLen, hdoneEq, haccEq⟩ := hok
  have hstAcc : st.acc.id < n := hst.2
  have hTakeLen : (bs.take (8 * st.done.length)).length = 8 * st.done.length := by
    rw [List.length_take]; omega
  have hDropLen : (bs.drop (8 * st.done.length)).length = st.len := by
    rw [List.length_drop]; omega
  have hAccLt : (V st.acc.id).toNat < 2 ^ (8 * st.len) := by
    rw [haccEq, ← hDropLen]; exact bytesNat_lt _
  have hWBytes : bytesNat (leBytesN len (V w.id)) = (V w.id).toNat := by
    rw [bytesNat_leBytesN, Nat.mod_eq_of_lt hbound]
  unfold pushSliceM
  by_cases hs0 : st.len = 0
  · simp only [hs0, ↓reduceIte]
    have hdropNil : bs.drop (8 * st.done.length) = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [hDropLen, hs0]
    have htakeFull : bs.take (8 * st.done.length) = bs := by
      rw [show 8 * st.done.length = bs.length by omega, List.take_length]
    by_cases hl8 : len = 8
    · simp only [hl8, ↓reduceIte]
      refine .pure fun _ _ _ => ⟨Nat.le_refl n, ⟨fun u hu => by
        rcases List.mem_append.mp hu with h1 | h2
        · exact hst.1 u h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hw, hz⟩, ?_⟩
      dsimp only [PackStOk]
      refine ⟨by omega, by simp [leBytesN_length]; omega, ?_, ?_⟩
      · have htot : 8 * (st.done.length + 1) = (bs ++ leBytesN 8 (V w.id)).length := by
          simp [leBytesN_length]; omega
        simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
        rw [htot, List.take_length]
        rw [bytesToWords_append_word bs (leBytesN 8 (V w.id)) (by omega) (leBytesN_length 8 _),
          ← htakeFull, ← hdoneEq, show bytesNat (leBytesN 8 (V w.id)) = (V w.id).toNat from hl8 ▸ hWBytes,
          BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · have htot : 8 * (st.done.length + 1) = (bs ++ leBytesN 8 (V w.id)).length := by
          simp [leBytesN_length]; omega
        simp only [List.length_append, List.length_singleton]
        rw [htot, List.drop_length]; simp [bytesNat, e0]
    · simp only [hl8, ↓reduceIte]
      refine .pure fun _ _ _ => ⟨Nat.le_refl n, ⟨hst.1, hw⟩, ?_⟩
      dsimp only [PackStOk]
      refine ⟨by omega, by simp [leBytesN_length]; omega, ?_, ?_⟩
      · rw [List.take_append_of_le_length (by omega), hdoneEq]
      · rw [List.drop_append_of_le_length (by omega), hdropNil, List.nil_append, hWBytes]
  · simp only [hs0, ↓reduceIte]
    have hk256 : (UInt8.ofNat (8 * st.len)).toNat = 8 * st.len := by
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 8 * st.len < 256)]
    by_cases hlt8 : st.len + len < 8
    · simp only [hlt8, ↓reduceIte]
      bstep sh hsh
      bstep acc' hacc'
      refine .pure fun _ _ _ => ⟨by omega, ⟨fun u hu => Nat.lt_of_lt_of_le (hst.1 u hu) (by omega), by omega⟩, ?_⟩
      dsimp only [PackStOk]
      refine ⟨by omega, by simp [leBytesN_length]; omega, ?_, ?_⟩
      · rw [List.take_append_of_le_length (by omega), hdoneEq]
      · rw [List.drop_append_of_le_length (by omega), bytesNat_append, hDropLen, ← haccEq, hWBytes]
        rw [hacc', hsh, hk256]
        exact or_disjoint_toNat (by omega) hAccLt (Nat.lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by decide) (by omega)))
    · simp only [hlt8, ↓reduceIte]
      by_cases heq8 : st.len + len = 8
      · simp only [heq8, ↓reduceIte]
        bstep sh hsh
        bstep full hfull
        refine .pure fun _ _ _ => ⟨by omega, ⟨fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · exact Nat.lt_of_lt_of_le (hst.1 u h1) (by omega)
          · simp only [List.mem_singleton] at h2; subst h2; omega, Nat.lt_of_lt_of_le hz (by omega)⟩, ?_⟩
        dsimp only [PackStOk]
        refine ⟨by omega, by simp [leBytesN_length]; omega, ?_, ?_⟩
        · have htot : 8 * (st.done.length + 1) = (bs ++ leBytesN len (V w.id)).length := by
            simp [leBytesN_length]; omega
          simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
          rw [htot, List.take_length]
          have hsplit : bs ++ leBytesN len (V w.id) =
              bs.take (8 * st.done.length) ++ (bs.drop (8 * st.done.length) ++ leBytesN len (V w.id)) := by
            rw [← List.append_assoc, List.take_append_drop]
          rw [hsplit, bytesToWords_append_word _ _ (by rw [hTakeLen]; omega) (by simp [hDropLen, leBytesN_length]; omega),
            ← hdoneEq, bytesNat_append, hDropLen, ← haccEq, hWBytes]
          congr 1; congr 1
          apply BitVec.eq_of_toNat_eq
          rw [hfull, hsh, hk256, or_disjoint_toNat (by omega) hAccLt
            (Nat.lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by decide) (by omega))),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
          have hpow : 2 ^ (8 * len) * 2 ^ (8 * st.len) = 2 ^ 64 := by
            rw [← Nat.pow_add]; congr 1; omega
          have hle : (V w.id).toNat + 1 ≤ 2 ^ (8 * len) := hbound
          have hmul : ((V w.id).toNat + 1) * 2 ^ (8 * st.len) ≤ 2 ^ 64 := by
            calc ((V w.id).toNat + 1) * 2 ^ (8 * st.len) ≤ 2 ^ (8 * len) * 2 ^ (8 * st.len) := Nat.mul_le_mul_right _ hle
            _ = 2 ^ 64 := hpow
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ (8 * st.len))] at hmul; omega
        · have htot : 8 * (st.done.length + 1) = (bs ++ leBytesN len (V w.id)).length := by
            simp [leBytesN_length]; omega
          simp only [List.length_append, List.length_singleton]
          rw [htot, List.drop_length]; simp [bytesNat, e0]
      · simp only [heq8, ↓reduceIte]
        bstep sh hsh
        bstep full hfull
        bstep rem hrem
        have hneed : 8 - st.len < len := by omega
        have hremLen : st.len + len - 8 < 8 := by omega
        have hsplitW : leBytesN len (V w.id) =
            leBytesN (8 - st.len) (V w.id) ++ leBytesN (st.len + len - 8) (V w.id >>> (8 * (8 - st.len))) := by
          have := leBytesN_split (a := 8 - st.len) (b := st.len + len - 8) (V w.id)
          simpa [show 8 - st.len + (st.len + len - 8) = len by omega] using this
        refine .pure fun _ _ _ => ⟨by omega, ⟨fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · exact Nat.lt_of_lt_of_le (hst.1 u h1) (by omega)
          · simp only [List.mem_singleton] at h2; subst h2; omega, by omega⟩, ?_⟩
        dsimp only [PackStOk]
        refine ⟨by omega, by simp [leBytesN_length]; omega, ?_, ?_⟩
        · have htake8 : (bs ++ leBytesN len (V w.id)).take (8 * (st.done.length + 1)) =
              bs.take (8 * st.done.length) ++ (bs.drop (8 * st.done.length) ++ leBytesN (8 - st.len) (V w.id)) := by
            rw [hsplitW, ← List.append_assoc,
              List.take_append_of_le_length (by simp [leBytesN_length]; omega),
              show 8 * (st.done.length + 1) = (bs ++ leBytesN (8 - st.len) (V w.id)).length by simp [leBytesN_length]; omega,
              List.take_length, ← List.append_assoc, List.take_append_drop]
          simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_singleton]
          rw [htake8]
          rw [bytesToWords_append_word _ _ (by rw [hTakeLen]; omega) (by simp [hDropLen, leBytesN_length]; omega),
            ← hdoneEq, bytesNat_append, hDropLen, ← haccEq, bytesNat_leBytesN]
          congr 1; congr 1
          apply BitVec.eq_of_toNat_eq
          have hlo : ((V w.id) &&& BitVec.ofNat 64 (2 ^ (8 * (8 - st.len)) - 1)).toNat =
              (V w.id).toNat % 2 ^ (8 * (8 - st.len)) := by
            have hlt64 : 2 ^ (8 * (8 - st.len)) - 1 < 2 ^ 64 :=
              Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
                (Nat.pow_le_pow_right (by decide) (by omega))
            rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
            exact Nat.and_two_pow_sub_one_eq_mod _ _
          have hshEq : (V w.id <<< (8 * st.len)) =
              ((V w.id &&& BitVec.ofNat 64 (2 ^ (8 * (8 - st.len)) - 1)) <<< (8 * st.len)) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hlo]
            have hpow : 2 ^ 64 = 2 ^ (8 * (8 - st.len)) * 2 ^ (8 * st.len) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [hpow, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]
          have hpow : 2 ^ (8 * (8 - st.len)) * 2 ^ (8 * st.len) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
          have hlt := Nat.mod_lt (V w.id).toNat (Nat.two_pow_pos (8 * (8 - st.len)))
          have hmul : ((V w.id).toNat % 2 ^ (8 * (8 - st.len)) + 1) * 2 ^ (8 * st.len) ≤ 2 ^ 64 := by
            calc _ ≤ 2 ^ (8 * (8 - st.len)) * 2 ^ (8 * st.len) := Nat.mul_le_mul_right _ hlt
            _ = 2 ^ 64 := hpow
          have hsumLt : (V st.acc.id).toNat + 2 ^ (8 * st.len) * ((V w.id).toNat % 2 ^ (8 * (8 - st.len))) < 2 ^ 64 := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ (8 * st.len))] at hmul; omega
          rw [hfull, hsh, hk256, hshEq, or_disjoint_toNat (by omega) hAccLt
            (by rw [hlo, show 64 - 8 * st.len = 8 * (8 - st.len) by omega]; exact Nat.mod_lt _ (Nat.two_pow_pos _)),
            hlo, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsumLt]
        · have hdrop8 : (bs ++ leBytesN len (V w.id)).drop (8 * (st.done.length + 1)) =
              leBytesN (st.len + len - 8) (V w.id >>> (8 * (8 - st.len))) := by
            rw [hsplitW, ← List.append_assoc,
              List.drop_append_of_le_length (by simp [leBytesN_length]; omega),
              show 8 * (st.done.length + 1) = (bs ++ leBytesN (8 - st.len) (V w.id)).length by simp [leBytesN_length]; omega,
              List.drop_length, List.nil_append]
          have hrem256 : (UInt8.ofNat (8 * (8 - st.len))).toNat = 8 * (8 - st.len) := by
            simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 8 * (8 - st.len) < 256)]
          simp only [List.length_append, List.length_singleton]
          rw [hdrop8, bytesNat_leBytesN, hrem, hrem256, Nat.mod_eq_of_lt]
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ (8 * len) = 2 ^ (8 * (8 - st.len)) * 2 ^ (8 * (st.len + len - 8)) := by
            rw [← Nat.pow_add]; congr 1; omega
          exact Nat.div_lt_of_lt_mul (hpow ▸ hbound)

/-- Push a compile-time constant byte list into `PackSt`. -/
def pushBytesM (st : PackSt) (bs : List UInt8) (zero : Wire) : SemM PackSt :=
  match bs with
  | [] => pure st
  | b :: rest => do
    let chunk := (b :: rest).take 8
    let c ← constW (BitVec.ofNat 64 (bytesNat chunk))
    let st' ← pushSliceM st c chunk.length zero
    pushBytesM st' ((b :: rest).drop 8) zero
termination_by bs.length
decreasing_by
  simp_wf; omega

theorem pushBytesM_nil (st : PackSt) (zero : Wire) : pushBytesM st [] zero = pure st := by
  unfold pushBytesM; rfl

theorem pushBytesM_cons (st : PackSt) (b : UInt8) (rest : List UInt8) (zero : Wire) :
    pushBytesM st (b :: rest) zero = (do
      let chunk := (b :: rest).take 8
      let c ← constW (BitVec.ofNat 64 (bytesNat chunk))
      let st' ← pushSliceM st c chunk.length zero
      pushBytesM st' ((b :: rest).drop 8) zero) := by
  conv => lhs; unfold pushBytesM

theorem pushBytesM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    {st : PackSt} {zero : Wire} {pre : List UInt8} (bs : List UInt8)
    (hst : st.Lt n) (hz : zero.id < n) (e0 : V zero.id = 0#64)
    (hok : PackStOk V st pre) :
    SemBWP mem sponge C V g true n es (pushBytesM st bs zero) (fun st' m _ =>
      n ≤ m ∧ st'.Lt m ∧ PackStOk V st' (pre ++ bs)) := by
  suffices ∀ k (bs : List UInt8), bs.length ≤ k →
      ∀ {st : PackSt} {n : Nat} {es : ESt} {pre : List UInt8},
        st.Lt n → zero.id < n → PackStOk V st pre →
        SemBWP mem sponge C V g true n es (pushBytesM st bs zero) (fun st' m _ =>
          n ≤ m ∧ st'.Lt m ∧ PackStOk V st' (pre ++ bs)) by
    exact this bs.length bs (Nat.le_refl _) hst hz hok
  intro k
  induction k with
  | zero =>
    intro bs hlen st n es pre hst hz hok
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    rw [pushBytesM_nil]
    refine .pure fun _ _ _ => ⟨Nat.le_refl n, hst, by simpa using hok⟩
  | succ k ih =>
    intro bs hlen st n es pre hst hz hok
    cases bs with
    | nil =>
      rw [pushBytesM_nil]
      refine .pure fun _ _ _ => ⟨Nat.le_refl n, hst, by simpa using hok⟩
    | cons x xs =>
      rw [pushBytesM_cons]
      dsimp only
      bstep c hc
      have hclen1 : 1 ≤ ((x :: xs).take 8).length := by simp
      have hclen8 : ((x :: xs).take 8).length ≤ 8 := by simp; omega
      have hcLt : (V c.id).toNat < 2 ^ (8 * ((x :: xs).take 8).length) := by
        rw [hc, BitVec.toNat_ofNat]
        have hlt := bytesNat_lt ((x :: xs).take 8)
        rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
        exact hlt
      have hleBytes : leBytesN ((x :: xs).take 8).length (V c.id) = (x :: xs).take 8 := by
        have hlt := bytesNat_lt ((x :: xs).take 8)
        have hcv : (V c.id).toNat = bytesNat ((x :: xs).take 8) := by
          rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
        apply List.ext_getElem (by simp [leBytesN_length])
        intro i hi1 hi2
        have hi : i < ((x :: xs).take 8).length := by simpa [leBytesN_length] using hi1
        have hbyteAt : ∀ (l : List UInt8) (j : Nat) (hj : j < l.length),
            UInt8.ofNat ((bytesNat l / 2 ^ (8 * j)) % 256) = l[j] := by
          intro l; induction l with
          | nil => intro _ h; cases h
          | cons a as ihl =>
            intro j hj
            cases j with
            | zero =>
              simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, bytesNat, Nat.add_mul_mod_self_left,
                Nat.mod_eq_of_lt a.toNat_lt, UInt8.ofNat_toNat]; rfl
            | succ j' =>
              simp only [List.getElem_cons_succ, bytesNat, show 8 * (j' + 1) = 8 + 8 * j' by omega,
                Nat.pow_add, show (2 : Nat) ^ 8 = 256 by decide, ← Nat.div_div_eq_div_mul,
                Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt a.toNat_lt, Nat.zero_add]
              exact ihl j' (by simp at hj; omega)
        simp only [leBytesN, List.getElem_map, List.getElem_range, hcv]
        exact hbyteAt ((x :: xs).take 8) i hi
      refine (pushSliceM_bwp hclen1 hclen8 (hst.mono (by omega)) (by omega) (by omega) e0 hcLt hok).step ?_
      intro st' _ _ _ ⟨hle1, hst', hok'⟩
      rw [hleBytes] at hok'
      refine (ih ((x :: xs).drop 8) (by simp only [List.length_drop, List.length_cons] at hlen ⊢; omega) hst' (by omega) hok').weaken ?_
      intro st'' _ _ _ ⟨hle2, hst'', hok''⟩
      rw [List.append_assoc, List.take_append_drop] at hok''
      exact ⟨by omega, hst'', hok''⟩

/-- One typed segment of a fixed-layout TurboSHAKE12 preimage. -/
inductive SegW where
  | bytes (bs : List UInt8)
  | byte (w : Wire)
  | u64 (w : Wire)
  | dw (d : DW)
  | node (x : Node)

def SegW.Lt (n : Nat) : SegW → Prop
  | .bytes _ => True
  | .byte w => w.id < n
  | .u64 w => w.id < n
  | .dw d => d.Lt n
  | .node x => x.Lt n

def SegW.bytesOf (V : Nat → Word) : SegW → List UInt8
  | .bytes bs => bs
  | .byte w => leBytesN 1 (V w.id)
  | .u64 w => leBytesN 8 (V w.id)
  | .dw d => dgBytes (d.v V)
  | .node x => d50Bytes (x.val V)

def packOneSegM (st : PackSt) (s : SegW) (zero : Wire) : SemM PackSt :=
  match s with
  | .bytes bs => pushBytesM st bs zero
  | .byte w => do
    requireEqW (← shrW w 8) zero
    pushSliceM st w 1 zero
  | .u64 w => pushSliceM st w 8 zero
  | .dw d => do
    let s1 ← pushSliceM st d.a 8 zero
    let s2 ← pushSliceM s1 d.b 8 zero
    let s3 ← pushSliceM s2 d.c 8 zero
    pushSliceM s3 d.d 8 zero
  | .node x => do
    checkCanonicalM x
    let s1 ← pushSliceM st x.lo.a 8 zero
    let s2 ← pushSliceM s1 x.lo.b 8 zero
    let s3 ← pushSliceM s2 x.lo.c 8 zero
    let s4 ← pushSliceM s3 x.lo.d 8 zero
    let s5 ← pushSliceM s4 x.e 8 zero
    let s6 ← pushSliceM s5 x.f 8 zero
    pushSliceM s6 x.g 2 zero

def packSegsM (segs : List SegW) (zero : Wire) : SemM PackSt :=
  segs.foldlM (fun st s => packOneSegM st s zero) ⟨[], zero, 0⟩

theorem packOneSegM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    {st : PackSt} {s : SegW} {zero : Wire} {pre : List UInt8}
    (hst : st.Lt n) (hs : s.Lt n) (hz : zero.id < n) (e0 : V zero.id = 0#64)
    (hok : PackStOk V st pre) :
    SemBWP mem sponge C V g true n es (packOneSegM st s zero) (fun st' m _ =>
      n ≤ m ∧ st'.Lt m ∧ PackStOk V st' (pre ++ s.bytesOf V)) := by
  cases s with
  | bytes bs => exact pushBytesM_bwp bs hst hz e0 hok
  | byte w =>
    dsimp only [packOneSegM]
    have hw : w.id < n := hs
    bstep hi hhi
    refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
    intro _ _ _ _ ⟨hle1, _, heq⟩
    have hlt256 : (V w.id).toNat < 2 ^ (8 * 1) := by
      have h0 := congrArg BitVec.toNat ((heq rfl).trans e0)
      rw [hhi, BitVec.toNat_ushiftRight, show (8 : UInt8).toNat = 8 from rfl, Nat.shiftRight_eq_div_pow] at h0
      have : (0#64 : Word).toNat = 0 := rfl; omega
    refine (pushSliceM_bwp (by decide) (by decide) (hst.mono (by omega)) (by omega) (by omega) e0 hlt256 hok).weaken ?_
    intro st' _ _ _ ⟨hle2, hst', hok'⟩
    exact ⟨by omega, hst', hok'⟩
  | u64 w =>
    exact pushSliceM_bwp (by decide) (by decide) hst hs hz e0 (BitVec.isLt _) hok
  | dw d =>
    dsimp only [packOneSegM]
    obtain ⟨ha, hb, hc, hd⟩ := hs
    refine (pushSliceM_bwp (by decide) (by decide) hst ha hz e0 (BitVec.isLt _) hok).step ?_
    intro s1 _ _ _ ⟨hle1, hs1, hok1⟩
    refine (pushSliceM_bwp (by decide) (by decide) hs1 (by omega) (by omega) e0 (BitVec.isLt _) hok1).step ?_
    intro s2 _ _ _ ⟨hle2, hs2, hok2⟩
    refine (pushSliceM_bwp (by decide) (by decide) hs2 (by omega) (by omega) e0 (BitVec.isLt _) hok2).step ?_
    intro s3 _ _ _ ⟨hle3, hs3, hok3⟩
    refine (pushSliceM_bwp (by decide) (by decide) hs3 (by omega) (by omega) e0 (BitVec.isLt _) hok3).weaken ?_
    intro s4 _ _ _ ⟨hle4, hs4, hok4⟩
    simp only [SegW.bytesOf, dgBytes, DW.v, List.append_assoc] at hok4 ⊢
    exact ⟨by omega, hs4, hok4⟩
  | node x =>
    dsimp only [packOneSegM]
    obtain ⟨⟨ha, hb, hc, hd⟩, he, hf, hg⟩ := hs
    refine (checkCanonicalM_bwp ⟨⟨ha, hb, hc, hd⟩, he, hf, hg⟩).step ?_
    intro _ _ _ _ ⟨hle0, hcan⟩
    refine (pushSliceM_bwp (by decide) (by decide) (hst.mono (by omega)) (by omega) (by omega) e0 (BitVec.isLt _) hok).step ?_
    intro s1 _ _ _ ⟨hle1, hs1, hok1⟩
    refine (pushSliceM_bwp (by decide) (by decide) hs1 (by omega) (by omega) e0 (BitVec.isLt _) hok1).step ?_
    intro s2 _ _ _ ⟨hle2, hs2, hok2⟩
    refine (pushSliceM_bwp (by decide) (by decide) hs2 (by omega) (by omega) e0 (BitVec.isLt _) hok2).step ?_
    intro s3 _ _ _ ⟨hle3, hs3, hok3⟩
    refine (pushSliceM_bwp (by decide) (by decide) hs3 (by omega) (by omega) e0 (BitVec.isLt _) hok3).step ?_
    intro s4 _ _ _ ⟨hle4, hs4, hok4⟩
    refine (pushSliceM_bwp (by decide) (by decide) hs4 (by omega) (by omega) e0 (BitVec.isLt _) hok4).step ?_
    intro s5 _ _ _ ⟨hle5, hs5, hok5⟩
    refine (pushSliceM_bwp (by decide) (by decide) hs5 (by omega) (by omega) e0 (BitVec.isLt _) hok5).step ?_
    intro s6 _ _ _ ⟨hle6, hs6, hok6⟩
    refine (pushSliceM_bwp (by decide) (by decide) hs6 (by omega) (by omega) e0 hcan hok6).weaken ?_
    intro s7 _ _ _ ⟨hle7, hs7, hok7⟩
    simp only [SegW.bytesOf, d50Bytes, Node.val, List.append_assoc] at hok7 ⊢
    exact ⟨by omega, hs7, hok7⟩

/-- Empty packer state satisfies `PackStOk` for the empty byte list. -/
theorem packStOk_empty {V : Nat → Word} {zero : Wire} (e0 : V zero.id = 0#64) :
    PackStOk V ⟨[], zero, 0⟩ [] :=
  ⟨by dsimp only; omega, rfl, by simp [bytesToWords_nil], by simp [e0, bytesNat]⟩

theorem packSegsM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    (segs : List SegW) {zero : Wire}
    (hsegs : ∀ s ∈ segs, s.Lt n) (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (packSegsM segs zero) (fun st m _ =>
      n ≤ m ∧ st.Lt m ∧ PackStOk V st (segs.flatMap (SegW.bytesOf V))) := by
  have hfold : ∀ (ls : List SegW) {st : PackSt} {n' : Nat} {es' : ESt} {pre : List UInt8},
      (∀ s ∈ ls, s.Lt n') → st.Lt n' → zero.id < n' → PackStOk V st pre →
      SemBWP mem sponge C V g true n' es' (ls.foldlM (fun st s => packOneSegM st s zero) st) (fun st' m _ =>
        n' ≤ m ∧ st'.Lt m ∧ PackStOk V st' (pre ++ ls.flatMap (SegW.bytesOf V))) := by
    intro ls
    induction ls with
    | nil =>
      intro st n' es' pre _ hst _ hok
      refine .pure fun _ _ _ => ⟨Nat.le_refl n', hst, by simpa using hok⟩
    | cons s rest ih =>
      intro st n' es' pre hls hst hz' hok
      obtain ⟨hs, hrest⟩ := List.forall_mem_cons.mp hls
      simp only [List.foldlM_cons]
      refine (packOneSegM_bwp hst hs hz' e0 hok).step ?_
      intro st1 _ _ _ ⟨hle1, hst1, hok1⟩
      refine (ih (fun u hu => by
        cases u with
        | bytes _ => trivial
        | byte w => exact Nat.lt_of_lt_of_le (hrest _ hu) (by omega)
        | u64 w => exact Nat.lt_of_lt_of_le (hrest _ hu) (by omega)
        | dw d => exact (hrest _ hu).mono (by omega)
        | node x => exact (hrest _ hu).mono (by omega)) hst1 (by omega) hok1).weaken ?_
      intro st2 _ _ _ ⟨hle2, hst2, hok2⟩
      simp only [List.flatMap_cons, ← List.append_assoc] at hok2 ⊢
      exact ⟨by omega, hst2, hok2⟩
  simpa [packSegsM] using hfold segs hsegs ⟨(fun _ h => by cases h), hz⟩ hz (packStOk_empty e0)

/-- Elementwise XOR of two wire lists of equal length. -/
def xorListM : List Wire → List Wire → SemM (List Wire)
  | [], _ => return []
  | _, [] => return []
  | a :: as, b :: bs => do
    let x ← xorW a b
    let rest ← xorListM as bs
    return x :: rest

/-- Absorb 17 rate words into a 25-word Keccak state and permute (`permW`). -/
def absorbPermM (rate st : List Wire) : SemM (List Wire) := do
  let x ← xorListM rate (st.take 17)
  Book.permW (x ++ st.drop 17)

/-- Absorb a padded list of words (`17 * k` words) into a 25-word Keccak state. -/
def absorbAllM (st : List Wire) : List Wire → SemM (List Wire)
  | [] => pure st
  | w :: ws => do
    let xs := w :: ws
    let st' ← absorbPermM (xs.take 17) st
    absorbAllM st' (xs.drop 17)
termination_by l => l.length
decreasing_by
  simp_wf; omega

theorem absorbAllM_nil (st : List Wire) : absorbAllM st [] = pure st := by unfold absorbAllM; rfl
theorem absorbAllM_cons (st : List Wire) (w : Wire) (ws : List Wire) :
    absorbAllM st (w :: ws) = (do
      let st' ← absorbPermM ((w :: ws).take 17) st
      absorbAllM st' ((w :: ws).drop 17)) := by
  conv => lhs; unfold absorbAllM

/-- Pad `PackSt` with Keccak multi-rate `dom || 0* || 0x80` (assuming `totalBytes % 136 ≠ 135`,
true for all fixed-size directory hashes) and absorb all 17-word blocks via `Book.permW`. -/
def ts12AbsorbSegsM (dom : UInt8) (segs : List SegW) (zero : Wire) : SemM (List Wire) := do
  let st ← packSegsM segs zero
  let st' ← pushBytesM st [dom] zero
  let rem := st'.done.length % 17
  let padWords := if st'.len = 0 then (if rem = 0 then 0 else 17 - rem) else 17 - rem - 1
  let tail := if st'.len = 0 then List.replicate padWords zero else st'.acc :: List.replicate padWords zero
  let all := st'.done ++ tail
  let lastIdx := all.length - 1
  let stop ← constW 0x8000000000000000#64
  let lastW ← xorW (all.getD lastIdx zero) stop
  let padded := all.take lastIdx ++ [lastW]
  absorbAllM (List.replicate 25 zero) padded

/-- Compute 50-byte canonical `Node` via 12-round TurboSHAKE256 (`0x1F`) over `segs`. -/
def ts12Hash50M (segs : List SegW) (zero : Wire) : SemM Node := do
  let s ← ts12AbsorbSegsM 0x1F segs zero
  let get := fun i => s.getD i zero
  let mask ← constW 0xffff#64
  let top ← andW (get 6) mask
  return ⟨⟨get 0, get 1, get 2, get 3⟩, get 4, get 5, top⟩

/-- Compute 32-byte `DW` via 12-round TurboSHAKE256 (`0x1F`) over `segs`. -/
def ts12Hash32M (segs : List SegW) (zero : Wire) : SemM DW := do
  let s ← ts12AbsorbSegsM 0x1F segs zero
  let get := fun i => s.getD i zero
  return ⟨get 0, get 1, get 2, get 3⟩

/-- Clamp a canonical 400-bit `Node` into `(0, 2^400 - 1)`. -/
def clampOpenDomainM (x : Node) : SemM Node := do
  let zN ← zeroNodeM
  let mN ← max400NodeM
  let isZ ← andW (← andW (← eqD x.lo zN.lo) (← eqW x.e zN.e)) (← andW (← eqW x.f zN.f) (← eqW x.g zN.g))
  let isM ← andW (← andW (← eqD x.lo mN.lo) (← eqW x.e mN.e)) (← andW (← eqW x.f mN.f) (← eqW x.g mN.g))
  let g1 ← muxW isZ (← constW 0x0100#64) x.g
  let g2 ← muxW isM (← constW 0xfeff#64) g1
  return { x with g := g2 }

theorem xorListM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} (as bs : List Wire)
    (ha : ∀ w ∈ as, w.id < n) (hb : ∀ w ∈ bs, w.id < n) :
    SemBWP mem sponge C V g true n es (xorListM as bs) (fun out m _ =>
      n ≤ m ∧ (∀ w ∈ out, w.id < m) ∧
      out.map (fun w => V w.id) = List.zipWith (· ^^^ ·) (as.map fun w => V w.id) (bs.map fun w => V w.id)) := by
  induction as generalizing bs n es with
  | nil =>
    unfold xorListM; refine .pure fun _ _ _ => ⟨Nat.le_refl n, (fun _ h => by cases h), rfl⟩
  | cons a as ih =>
    cases bs with
    | nil =>
      unfold xorListM; refine .pure fun _ _ _ => ⟨Nat.le_refl n, (fun _ h => by cases h), rfl⟩
    | cons b bs =>
      obtain ⟨ha1, ha2⟩ := List.forall_mem_cons.mp ha
      obtain ⟨hb1, hb2⟩ := List.forall_mem_cons.mp hb
      unfold xorListM
      refine (SemBWP.of_semWP (wp_xorW ha1 hb1)).step ?_
      intro x _ _ _ ⟨hle1, bx, _, hx⟩
      refine (ih bs (fun u hu => Nat.lt_of_lt_of_le (ha2 u hu) (by omega))
        (fun u hu => Nat.lt_of_lt_of_le (hb2 u hu) (by omega))).step ?_
      intro rest _ _ _ ⟨hle2, brest, hrest⟩
      refine .pure fun _ _ _ => ⟨by omega, ?_, ?_⟩
      · intro u hu; rcases List.mem_cons.mp hu with rfl | hr
        · exact Nat.lt_of_lt_of_le bx (by omega)
        · exact brest u hr
      · simp [hx, hrest]

theorem absorbPermM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}
    (hp : Book.IsPerm P sponge) (_hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    (rate st : List Wire) (hrLen : rate.length = 17) (hsLen : st.length = 25)
    (hr : ∀ w ∈ rate, w.id < n) (hs : ∀ w ∈ st, w.id < n) :
    SemBWP mem sponge C V g true n es (absorbPermM rate st) (fun out m _ =>
      n ≤ m ∧ out.length = 25 ∧ (∀ w ∈ out, w.id < m) ∧
      out.map (fun w => V w.id) =
        P (List.zipWith (· ^^^ ·) (rate.map fun w => V w.id) ((st.map fun w => V w.id).take 17) ++
           (st.map fun w => V w.id).drop 17)) := by
  unfold absorbPermM
  refine (xorListM_bwp rate (st.take 17) hr (fun u hu => hs u (List.mem_of_mem_take hu))).step ?_
  intro x _ _ _ ⟨hle1, bx, hx⟩
  have hxLen : x.length = 17 := by
    have := congrArg List.length hx; simp [hrLen, hsLen] at this; exact this
  refine (permW_bwp hp (by simp [hxLen, hsLen]) (fun u hu => by
    rcases List.mem_append.mp hu with h1 | h2
    · exact bx u h1
    · exact Nat.lt_of_lt_of_le (hs u (List.mem_of_mem_drop h2)) (by omega))).weaken ?_
  intro out _ _ _ ⟨hle2, ⟨houtLen, bout⟩, hout⟩
  refine ⟨by omega, houtLen, bout, ?_⟩
  rw [hout]
  simp only [List.map_append, hx, List.map_take, List.map_drop]

theorem absorbAllM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}
    (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    (st ws : List Wire) (hsLen : st.length = 25) (hws17 : ws.length % 17 = 0)
    (hs : ∀ w ∈ st, w.id < n) (hws : ∀ w ∈ ws, w.id < n) :
    SemBWP mem sponge C V g true n es (absorbAllM st ws) (fun out m _ =>
      n ≤ m ∧ out.length = 25 ∧ (∀ w ∈ out, w.id < m) ∧
      out.map (fun w => V w.id) = ts12AbsorbLoop P (st.map fun w => V w.id) (ws.map fun w => V w.id)) := by
  suffices ∀ k (ws : List Wire), ws.length = 17 * k →
      ∀ {st : List Wire} {n' : Nat} {es' : ESt}, st.length = 25 →
        (∀ w ∈ st, w.id < n') → (∀ w ∈ ws, w.id < n') →
        SemBWP mem sponge C V g true n' es' (absorbAllM st ws) (fun out m _ =>
          n' ≤ m ∧ out.length = 25 ∧ (∀ w ∈ out, w.id < m) ∧
          out.map (fun w => V w.id) = ts12AbsorbLoop P (st.map fun w => V w.id) (ws.map fun w => V w.id)) by
    exact this (ws.length / 17) ws (by omega) hsLen hs hws
  intro k
  induction k with
  | zero =>
    intro ws hlen st n' es' hsLen hs _
    have hnil : ws = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil; rw [absorbAllM_nil]
    refine .pure fun _ _ _ => ⟨Nat.le_refl n', hsLen, hs, by simp [ts12AbsorbLoop_nil]⟩
  | succ k ih =>
    intro ws hlen st n' es' hsLen hs hws
    cases hws' : ws with
    | nil => simp [hws'] at hlen
    | cons x xs =>
      rw [absorbAllM_cons]
      have htake17 : ((x :: xs).take 17).length = 17 := by
        rw [List.length_take]; simp only [← hws', hlen]; omega
      refine (absorbPermM_bwp hp hPlen ((x :: xs).take 17) st htake17 hsLen
        (fun u hu => hws u (by rw [hws']; exact List.mem_of_mem_take hu)) hs).step ?_
      intro st1 _ _ _ ⟨hle1, hst1Len, bst1, hst1⟩
      refine (ih ((x :: xs).drop 17) (by simp only [List.length_drop, ← hws', hlen]; omega) hst1Len bst1
        (fun u hu => Nat.lt_of_lt_of_le (hws u (by rw [hws']; exact List.mem_of_mem_drop hu)) (by omega))).weaken ?_
      intro out _ _ _ ⟨hle2, houtLen, bout, hout⟩
      refine ⟨by omega, houtLen, bout, ?_⟩
      simp only [List.map_cons]
      rw [ts12AbsorbLoop_cons]
      simpa only [List.map_cons, List.map_take, List.map_drop, hst1] using hout

private theorem pad_words_eq (dom : UInt8) (msg : List UInt8) (hnot135 : msg.length % 136 ≠ 135)
    (done : List Word) (acc : Word) (len : Nat)
    (hlen : len < 8)
    (hmsgLen : msg.length + 1 = 8 * done.length + len)
    (hdone : done = bytesToWords ((msg ++ [dom]).take (8 * done.length)))
    (hacc : acc.toNat = bytesNat ((msg ++ [dom]).drop (8 * done.length))) :
    let rem := done.length % 17
    let padWords := if len = 0 then (if rem = 0 then 0 else 17 - rem) else 17 - rem - 1
    let tail := if len = 0 then List.replicate padWords 0#64 else acc :: List.replicate padWords 0#64
    let all := done ++ tail
    let lastIdx := all.length - 1
    let padded := all.take lastIdx ++ [all.getD lastIdx 0#64 ^^^ 0x8000000000000000#64]
    padded.length % 17 = 0 ∧ padded = bytesToWords (ts12Pad dom msg) := by
  intro rem padWords tail all lastIdx padded
  have h136 : (msg ++ [dom]).length = 8 * done.length + len := by simp; omega
  have hblocks : (ts12Pad dom msg).length = 136 * (msg.length / 136 + 1) := by
    unfold ts12Pad; simp only [hnot135, ↓reduceIte, List.length_append, List.length_singleton, List.length_replicate]; omega
  have hallLen : all.length = 17 * (msg.length / 136 + 1) := by
    dsimp only [all, tail, padWords, rem]
    by_cases h0 : len = 0
    · simp only [h0, ↓reduceIte, List.length_append, List.length_replicate]
      by_cases hr : done.length % 17 = 0 <;> simp only [hr, ↓reduceIte] <;> omega
    · simp only [h0, ↓reduceIte, List.length_append, List.length_cons, List.length_replicate]; omega
  have hallPos : 0 < all.length := by omega
  have hlastDef : lastIdx = all.length - 1 := rfl
  have hdoneLtAll : done.length < all.length := by omega
  have hdoneLeLast : done.length ≤ lastIdx := by omega
  have hpadLen : padded.length = all.length := by
    dsimp only [padded, lastIdx]; simp; omega
  have hpwEq : padWords = all.length - done.length - if len = 0 then 0 else 1 := by
    dsimp only [all, tail] at hallLen ⊢
    by_cases h0 : len = 0 <;>
      simp only [h0, ↓reduceIte, List.length_append, List.length_cons, List.length_replicate] at hallLen ⊢ <;> omega
  refine ⟨by omega, ?_⟩
  have hbwLen : ∀ (bs : List UInt8), bs.length % 8 = 0 → (bytesToWords bs).length = bs.length / 8 := by
    intro bs
    suffices ∀ k (l : List UInt8), l.length = 8 * k → (bytesToWords l).length = k by
      intro h; simpa using this (bs.length / 8) bs (by omega)
    intro k; induction k with
    | zero => intro l hl; have := List.eq_nil_of_length_eq_zero hl; subst this; simp [bytesToWords_nil]
    | succ k ih =>
      intro l hl
      cases hl' : l with
      | nil => simp [hl'] at hl
      | cons x xs =>
        rw [bytesToWords_cons]; simp only [List.length_cons]
        rw [ih ((x :: xs).drop 8) (by simp only [List.length_drop, ← hl', hl]; omega)]
  have hbwGet : ∀ (bs : List UInt8) (i : Nat), bs.length % 8 = 0 → i < bs.length / 8 →
      (bytesToWords bs).getD i 0#64 = BitVec.ofNat 64 (bytesNat ((bs.drop (8 * i)).take 8)) := by
    intro bs i
    suffices ∀ k (l : List UInt8) (j : Nat), l.length = 8 * k → j < k →
        (bytesToWords l).getD j 0#64 = BitVec.ofNat 64 (bytesNat ((l.drop (8 * j)).take 8)) by
      intro h1 h2; exact this (bs.length / 8) bs i (by omega) h2
    intro k; induction k with
    | zero => intro _ _ _ h; omega
    | succ k ih =>
      intro l j hl hj
      cases hl' : l with
      | nil => simp [hl'] at hl
      | cons x xs =>
        rw [bytesToWords_cons]
        cases j with
        | zero => simp
        | succ j' =>
          simp only [List.getD_cons_succ, ih ((x :: xs).drop 8) j' (by simp only [List.length_drop, ← hl', hl]; omega) (by omega),
            List.drop_drop, show 8 + 8 * j' = 8 * (j' + 1) by omega]
  have hlenEq : padded.length = (bytesToWords (ts12Pad dom msg)).length := by
    rw [hpadLen, hallLen, hbwLen (ts12Pad dom msg) (by omega), hblocks]; omega
  apply List.ext_getElem hlenEq
  intro i hi1 hi2
  have hiAll : i < all.length := by omega
  have hgetL : padded[i]'hi1 = padded.getD i 0#64 := by simp [List.getD_eq_getElem?_getD, hi1]
  have hgetR : (bytesToWords (ts12Pad dom msg))[i]'hi2 = (bytesToWords (ts12Pad dom msg)).getD i 0#64 := by
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [hgetL, hgetR, hbwGet (ts12Pad dom msg) i (by omega) (by omega)]
  have hpadForm : ts12Pad dom msg = (msg ++ [dom]) ++ (List.replicate (134 - msg.length % 136) 0 ++ [0x80]) := by
    unfold ts12Pad; simp [hnot135, List.append_assoc]
  have hrepLen : 134 - msg.length % 136 = 8 * (all.length - done.length) - len - 1 := by omega
  have hzerosNat : ∀ k, bytesNat (List.replicate k 0) = 0 := by
    intro k; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, bytesNat, ih]
  let md := msg ++ [dom]
  have hmdLen : md.length = 8 * done.length + len := h136
  have hpadForm' : ts12Pad dom msg = md ++ (List.replicate (134 - msg.length % 136) 0 ++ [0x80]) := hpadForm
  by_cases hiDone : i < done.length
  · have hiNotLast : i < lastIdx := by omega
    have hpadI : padded.getD i 0#64 = done.getD i 0#64 := by
      dsimp only [padded]
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [List.length_take]; omega),
        List.getElem?_take_of_lt hiNotLast]
      dsimp only [all]
      rw [List.getElem?_append_left hiDone, ← List.getD_eq_getElem?_getD]
    rw [hpadI, hdone, hbwGet _ i (by rw [List.length_take, h136]; omega) (by rw [List.length_take, h136]; omega)]
    congr 2
    change ((md.take (8 * done.length)).drop (8 * i)).take 8 = ((ts12Pad dom msg).drop (8 * i)).take 8
    rw [hpadForm', List.drop_append_of_le_length (l₁ := md) (by omega : 8 * i ≤ md.length),
      List.take_append_of_le_length (l₁ := md.drop (8 * i)) (by rw [List.length_drop]; omega),
      List.drop_take, List.take_take, show min 8 (8 * done.length - 8 * i) = 8 by omega]
  · by_cases hiAcc : i = done.length ∧ len ≠ 0
    · obtain ⟨rfl, hlenNe⟩ := hiAcc
      have hdrop8 : ((ts12Pad dom msg).drop (8 * done.length)).take 8 =
          if done.length = lastIdx then
            md.drop (8 * done.length) ++ List.replicate (7 - len) 0 ++ [0x80]
          else
            md.drop (8 * done.length) ++ List.replicate (8 - len) 0 := by
        rw [hpadForm', List.drop_append_of_le_length (l₁ := md) (by omega : 8 * done.length ≤ md.length)]
        by_cases hlast : done.length = lastIdx
        · simp only [hlast, ↓reduceIte]
          have hlenRem : 134 - msg.length % 136 = 7 - len := by omega
          rw [hlenRem, List.take_of_length_le (by simp [hmdLen]; omega), List.append_assoc]
        · simp only [hlast, ↓reduceIte]
          have hlenRem : 8 - len ≤ 134 - msg.length % 136 := by omega
          rw [List.take_append, List.length_drop, hmdLen, show 8 * done.length + len - 8 * done.length = len by omega,
            List.take_of_length_le (by rw [List.length_drop, hmdLen]; omega),
            List.take_append_of_le_length (by simp; omega), List.take_replicate,
            show min (8 - len) (134 - msg.length % 136) = 8 - len by omega]
      rw [hdrop8]
      by_cases hlast : done.length = lastIdx
      · simp only [hlast, ↓reduceIte]
        have hpadLast : padded.getD lastIdx 0#64 = acc ^^^ 0x8000000000000000#64 := by
          dsimp only [padded]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_take]; omega)]
          simp only [List.length_take, show min lastIdx all.length = lastIdx by omega, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          congr 1
          dsimp only [all, tail]
          rw [← hlast, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          simp [hlenNe]
        rw [hpadLast]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, bytesNat_append, bytesNat_append, hzerosNat, Nat.mul_zero, Nat.add_zero]
        have hdl : (md.drop (8 * lastIdx)).length = len := by rw [← hlast, List.length_drop, hmdLen]; omega
        rw [List.length_append, hdl, List.length_replicate, show len + (7 - len) = 7 by omega]
        have hacc' : acc.toNat = bytesNat (md.drop (8 * lastIdx)) := by rw [← hlast]; exact hacc
        rw [← hacc']
        have haccLt : acc.toNat < 2 ^ 56 := by
          rw [hacc']; exact Nat.lt_of_lt_of_le (bytesNat_lt _) (Nat.pow_le_pow_right (by decide) (by rw [hdl]; omega))
        have hxor : (acc ^^^ 0x8000000000000000#64).toNat = acc.toNat + 2 ^ 63 := by
          have hand : acc &&& 0x8000000000000000#64 = 0#64 := by
            apply BitVec.eq_of_getLsbD_eq; intro j hj
            rw [BitVec.getLsbD_and]
            by_cases hj63 : j < 63
            · have : (0x8000000000000000#64 : Word).getLsbD j = false := by
                revert hj63; revert j; decide
              rw [this, Bool.and_false, BitVec.getLsbD_zero]
            · have hj63' : j = 63 := by omega
              subst hj63'
              have : acc.getLsbD 63 = false := by
                rw [← BitVec.testBit_toNat]
                exact Nat.testBit_lt_two_pow (Nat.lt_trans haccLt (by decide))
              rw [this, Bool.false_and, BitVec.getLsbD_zero]
          rw [MlDsaBook.xor_disjoint _ _ hand, BitVec.toNat_add]
          have : (0x8000000000000000#64 : Word).toNat = 2 ^ 63 := by decide
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hxor, show bytesNat [0x80] = 128 by decide, show 2 ^ (8 * 7) * 128 = 2 ^ 63 by decide,
          Nat.mod_eq_of_lt (by omega)]
      · simp only [hlast, ↓reduceIte]
        have hiNotLast : done.length < lastIdx := by omega
        have hpadMid : padded.getD done.length 0#64 = acc := by
          dsimp only [padded]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [List.length_take]; omega),
            List.getElem?_take_of_lt hiNotLast]
          dsimp only [all, tail]
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          simp [hlenNe]
        rw [hpadMid]
        apply BitVec.eq_of_toNat_eq
        change acc.toNat = bytesNat (md.drop (8 * done.length) ++ List.replicate (8 - len) 0) % 2 ^ 64
        rw [bytesNat_append, hzerosNat, Nat.mul_zero, Nat.add_zero]
        have hacc' : acc.toNat = bytesNat (md.drop (8 * done.length)) := hacc
        rw [← hacc', Nat.mod_eq_of_lt acc.isLt]
    · -- Pure zero word (or final `0x8000000000000000` word).
      have hgeMsg : md.length ≤ 8 * i := by omega
      by_cases hlast : i = lastIdx
      · subst hlast
        have hpadLast : padded.getD lastIdx 0#64 = 0x8000000000000000#64 := by
          have hallZ : all.getD lastIdx 0#64 = 0#64 := by
            dsimp only [all, tail]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
            by_cases h0 : len = 0
            · have hpw0 : padWords = all.length - done.length := by simpa [h0] using hpwEq
              simp only [h0, ↓reduceIte, List.getElem?_replicate, show lastIdx - done.length < padWords by omega,
                ↓reduceIte, Option.getD_some]
            · have hpw1 : padWords = all.length - done.length - 1 := by simpa [h0] using hpwEq
              have hgt : done.length < lastIdx := by omega
              rw [show lastIdx - done.length = (lastIdx - done.length - 1) + 1 by omega]
              simp only [h0, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_replicate,
                show lastIdx - done.length - 1 < padWords by omega, ↓reduceIte, Option.getD_some]
          dsimp only [padded]
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [List.length_take]; omega)]
          simp only [List.length_take, show min lastIdx all.length = lastIdx by omega, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some, hallZ]
          decide
        rw [hpadLast]
        have hdropLast : ((ts12Pad dom msg).drop (8 * lastIdx)).take 8 = List.replicate 7 0 ++ [0x80] := by
          rw [hpadForm', List.drop_append,
            List.drop_eq_nil_of_le hgeMsg, List.nil_append,
            List.drop_append_of_le_length (by simp; omega), List.drop_replicate,
            show 134 - msg.length % 136 - (8 * lastIdx - md.length) = 7 by omega,
            List.take_of_length_le (by simp)]
        rw [hdropLast]; decide
      · have hiNotLast : i < lastIdx := by omega
        have hpadZ : padded.getD i 0#64 = 0#64 := by
          dsimp only [padded]
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by rw [List.length_take]; omega),
            List.getElem?_take_of_lt hiNotLast]
          dsimp only [all, tail]
          rw [List.getElem?_append_right (by omega)]
          by_cases h0 : len = 0
          · have hpw0 : padWords = all.length - done.length := by simpa [h0] using hpwEq
            simp only [h0, ↓reduceIte, List.getElem?_replicate, show i - done.length < padWords by omega,
              ↓reduceIte, Option.getD_some]
          · have hpw1 : padWords = all.length - done.length - 1 := by simpa [h0] using hpwEq
            have hgt : done.length < i := by omega
            rw [show i - done.length = (i - done.length - 1) + 1 by omega]
            simp only [h0, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_replicate,
              show i - done.length - 1 < padWords by omega, ↓reduceIte, Option.getD_some]
        rw [hpadZ]
        have hdropZ : ((ts12Pad dom msg).drop (8 * i)).take 8 = List.replicate 8 0 := by
          rw [hpadForm', List.drop_append,
            List.drop_eq_nil_of_le hgeMsg, List.nil_append,
            List.drop_append_of_le_length (by simp; omega), List.drop_replicate,
            List.take_append_of_le_length (by simp; omega), List.take_replicate,
            show min 8 (134 - msg.length % 136 - (8 * i - md.length)) = 8 by omega]
        rw [hdropZ]; decide

theorem ts12AbsorbSegsM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}
    (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    (dom : UInt8) (segs : List SegW) {zero : Wire}
    (hsegs : ∀ s ∈ segs, s.Lt n) (hz : zero.id < n) (e0 : V zero.id = 0#64)
    (hnot135 : (segs.flatMap (SegW.bytesOf V)).length % 136 ≠ 135) :
    SemBWP mem sponge C V g true n es (ts12AbsorbSegsM dom segs zero) (fun out m _ =>
      n ≤ m ∧ out.length = 25 ∧ (∀ w ∈ out, w.id < m) ∧
      out.map (fun w => V w.id) = ts12State P dom (segs.flatMap (SegW.bytesOf V))) := by
  unfold ts12AbsorbSegsM
  refine (packSegsM_bwp segs hsegs hz e0).step ?_
  intro st m1 _ _ ⟨hle1, hst, hok⟩
  refine (pushBytesM_bwp [dom] hst (by omega) e0 hok).step ?_
  intro st' m2 _ _ ⟨hle2, hst', hok'⟩
  dsimp only
  refine (SemBWP.of_semWP (wp_constW 0x8000000000000000#64)).step ?_
  intro stop m3 _ _ ⟨hle3, bstop, _, hstop⟩
  let rem := st'.done.length % 17
  let padWords := if st'.len = 0 then (if rem = 0 then 0 else 17 - rem) else 17 - rem - 1
  let tail := if st'.len = 0 then List.replicate padWords zero else st'.acc :: List.replicate padWords zero
  let all := st'.done ++ tail
  let lastIdx := all.length - 1
  have hallLt : ∀ u ∈ all, u.id < m3 := by
    intro u hu
    rcases List.mem_append.mp hu with h1 | h2
    · exact Nat.lt_of_lt_of_le (hst'.1 u h1) (by omega)
    · dsimp only [tail] at h2
      by_cases h0 : st'.len = 0
      · simp only [h0, ↓reduceIte, List.mem_replicate] at h2; rcases h2 with ⟨_, rfl⟩; omega
      · simp only [h0, ↓reduceIte, List.mem_cons, List.mem_replicate] at h2
        rcases h2 with rfl | ⟨_, rfl⟩
        · exact Nat.lt_of_lt_of_le hst'.2 (by omega)
        · omega
  have hlastLt : (all.getD lastIdx zero).id < m3 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : all[lastIdx]? with
    | none => dsimp only [Option.getD]; omega
    | some u => exact hallLt u (List.mem_of_getElem? h)
  refine (SemBWP.of_semWP (wp_xorW hlastLt bstop)).step ?_
  intro lastW m4 _ _ ⟨hle4, blastW, _, hlastW⟩
  let padded := all.take lastIdx ++ [lastW]
  have hpaddedMap : padded.map (fun w => V w.id) =
      (all.map fun w => V w.id).take lastIdx ++ [(all.map fun w => V w.id).getD lastIdx 0#64 ^^^ 0x8000000000000000#64] := by
    simp only [padded, List.map_append, List.map_take, List.map_cons, List.map_nil, hlastW, hstop]
    congr 1; congr 1; congr 1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases all[lastIdx]? <;> simp [e0]
  have hallMap : all.map (fun w => V w.id) =
      st'.done.map (fun w => V w.id) ++
        if st'.len = 0 then List.replicate padWords 0#64 else V st'.acc.id :: List.replicate padWords 0#64 := by
    dsimp only [all, tail]
    by_cases h0 : st'.len = 0 <;> simp [h0, e0]
  obtain ⟨hplen, hpEq⟩ := pad_words_eq dom (segs.flatMap (SegW.bytesOf V)) hnot135
    (st'.done.map fun w => V w.id) (V st'.acc.id) st'.len hok'.1
    (by simpa [List.length_map] using hok'.2.1)
    (by simpa [List.length_map] using hok'.2.2.1)
    (by simpa [List.length_map] using hok'.2.2.2)
  have hallLenEq : all.length = (st'.done.map fun w => V w.id).length +
      (if st'.len = 0 then List.replicate padWords 0#64 else V st'.acc.id :: List.replicate padWords 0#64).length := by
    rw [← List.length_map (f := fun w => V w.id), hallMap, List.length_append]
  have hpad17 : padded.length % 17 = 0 := by
    have hlenM : (padded.map fun w => V w.id).length = padded.length := List.length_map _
    rw [← hlenM, hpaddedMap, hallMap]
    simpa [hallLenEq, List.length_map, rem, padWords, lastIdx] using hplen
  refine (absorbAllM_bwp hp hPlen (List.replicate 25 zero) padded (by simp) hpad17
    (fun u hu => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp hu; omega)
    (fun u hu => by
      rcases List.mem_append.mp hu with h1 | h2
      · exact Nat.lt_of_lt_of_le (hallLt u (List.mem_of_mem_take h1)) (by omega)
      · simp only [List.mem_singleton] at h2; subst h2; exact blastW)).weaken ?_
  intro out _ _ _ ⟨hle5, houtLen, bout, hout⟩
  refine ⟨by omega, houtLen, bout, ?_⟩
  rw [hout, List.map_replicate, e0, hpaddedMap, hallMap]
  unfold ts12State
  congr 1
  simpa [hallLenEq, List.length_map, rem, padWords, lastIdx] using hpEq

theorem ts12Hash50M_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}
    (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    (segs : List SegW) {zero : Wire}
    (hsegs : ∀ s ∈ segs, s.Lt n) (hz : zero.id < n) (e0 : V zero.id = 0#64)
    (hnot135 : (segs.flatMap (SegW.bytesOf V)).length % 136 ≠ 135) :
    SemBWP mem sponge C V g true n es (ts12Hash50M segs zero) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧
      out.val V = ts12Perm50 P 0x1F (segs.flatMap (SegW.bytesOf V)) ∧
      Canonical (out.val V)) := by
  unfold ts12Hash50M
  refine (ts12AbsorbSegsM_bwp hp hPlen 0x1F segs hsegs hz e0 hnot135).step ?_
  intro s m1 _ _ ⟨hle1, hsLen, bs, hs⟩
  dsimp only
  refine (SemBWP.of_semWP (wp_constW 0xffff#64)).step ?_
  intro mask m2 _ _ ⟨hle2, bmask, _, hmask⟩
  have hgetLt : ∀ i, (s.getD i zero).id < m2 := fun i => by
    rw [List.getD_eq_getElem?_getD]; cases h : s[i]? with
    | none => dsimp only [Option.getD]; omega
    | some u => exact Nat.lt_of_lt_of_le (bs u (List.mem_of_getElem? h)) (by omega)
  refine (SemBWP.of_semWP (wp_andW (hgetLt 6) bmask)).step ?_
  intro top m3 _ _ ⟨hle3, btop, _, htop⟩
  refine .pure fun _ _ _ => ?_
  have hgetV : ∀ i, V (s.getD i zero).id = (ts12State P 0x1F (segs.flatMap (SegW.bytesOf V))).getD i 0#64 := fun i => by
    rw [← hs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases s[i]? <;> simp [e0]
  refine ⟨by omega, ⟨⟨Nat.lt_of_lt_of_le (hgetLt 0) (by omega), Nat.lt_of_lt_of_le (hgetLt 1) (by omega),
    Nat.lt_of_lt_of_le (hgetLt 2) (by omega), Nat.lt_of_lt_of_le (hgetLt 3) (by omega)⟩,
    Nat.lt_of_lt_of_le (hgetLt 4) (by omega), Nat.lt_of_lt_of_le (hgetLt 5) (by omega), btop⟩, ?_, ?_⟩
  · simp only [Node.val, htop, hmask, hgetV, ts12Perm50]
  · simp only [Node.val, htop, hmask]; exact canonical_and_ffff _

theorem ts12Hash32M_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}
    (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    (segs : List SegW) {zero : Wire}
    (hsegs : ∀ s ∈ segs, s.Lt n) (hz : zero.id < n) (e0 : V zero.id = 0#64)
    (hnot135 : (segs.flatMap (SegW.bytesOf V)).length % 136 ≠ 135) :
    SemBWP mem sponge C V g true n es (ts12Hash32M segs zero) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧ out.v V = ts12Perm32 P 0x1F (segs.flatMap (SegW.bytesOf V))) := by
  unfold ts12Hash32M
  refine (ts12AbsorbSegsM_bwp hp hPlen 0x1F segs hsegs hz e0 hnot135).step ?_
  intro s m1 _ _ ⟨hle1, _, bs, hs⟩
  refine .pure fun _ _ _ => ?_
  have hgetLt : ∀ i, (s.getD i zero).id < m1 := fun i => by
    rw [List.getD_eq_getElem?_getD]; cases h : s[i]? with
    | none => dsimp only [Option.getD]; omega
    | some u => exact bs u (List.mem_of_getElem? h)
  have hgetV : ∀ i, V (s.getD i zero).id = (ts12State P 0x1F (segs.flatMap (SegW.bytesOf V))).getD i 0#64 := fun i => by
    rw [← hs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases s[i]? <;> simp [e0]
  exact ⟨by omega, ⟨hgetLt 0, hgetLt 1, hgetLt 2, hgetLt 3⟩,
    by dsimp only [DW.v, ts12Perm32]; rw [hgetV 0, hgetV 1, hgetV 2, hgetV 3]⟩

theorem clampOpenDomainM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {x : Node} (hx : x.Lt n) (hcan : Canonical (x.val V)) :
    SemBWP mem sponge C V g true n es (clampOpenDomainM x) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧ out.val V = clampOpenDomain (x.val V) ∧ Canonical (out.val V)) := by
  obtain ⟨⟨hxa, hxb, hxc, hxd⟩, hxe, hxf, hxg⟩ := hx
  unfold clampOpenDomainM
  refine (zeroNodeM_bwp (n := n)).step ?_
  intro zN m1 _ _ ⟨hle1, bzN, ezN⟩
  obtain ⟨⟨hza, hzb, hzc, hzd⟩, hze, hzf, hzg⟩ := bzN
  refine (max400NodeM_bwp).step ?_
  intro mN m2 _ _ ⟨hle2, bmN, emN⟩
  obtain ⟨⟨hma, hmb, hmc, hmd⟩, hme, hmf, hmg⟩ := bmN
  refine (eqD_bwp (by dlt) (by dlt)).step ?_
  intro ez0 m3 _ _ ⟨hle3, bez0, hez0⟩
  bstep eze heze; bstep ez1 hez1; bstep ezf hezf; bstep ezg hezg; bstep ez2 hez2; bstep isZ hisZ
  refine (eqD_bwp (by dlt) (by dlt)).step ?_
  intro em0 m4 _ _ ⟨hle4, bem0, hem0⟩
  bstep eme heme; bstep em1 hem1; bstep emf hemf; bstep emg hemg; bstep em2 hem2; bstep isM hisM
  bstep c1 hc1; bstep g1 hg1; bstep c2 hc2; bstep g2 hg2
  refine .pure fun _ _ _ => ⟨by omega, ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, ?_, ?_⟩
  · have hzv : zN.lo.v V = Dg.zero ∧ V zN.e.id = 0#64 ∧ V zN.f.id = 0#64 ∧ V zN.g.id = 0#64 := by
      simp only [Node.val, d50Zero, D50.mk.injEq] at ezN
      rcases ezN with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨Dg.ext h1 h2 h3 h4, h5, h6, h7⟩
    have hmv : mN.lo.v V = ⟨0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64, 0xffffffffffffffff#64⟩ ∧
        V mN.e.id = 0xffffffffffffffff#64 ∧ V mN.f.id = 0xffffffffffffffff#64 ∧ V mN.g.id = 0xffff#64 := by
      simp only [Node.val, d50Max400, D50.mk.injEq] at emN
      rcases emN with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨Dg.ext h1 h2 h3 h4, h5, h6, h7⟩
    have hzB : (V isZ.id).getLsbD 0 =
        ((x.val V).a == 0#64 && (x.val V).b == 0#64 && (x.val V).c == 0#64 && (x.val V).d == 0#64 &&
         (x.val V).e == 0#64 && (x.val V).f == 0#64 && (x.val V).g == 0#64) := by
      rw [hisZ, BitVec.getLsbD_and, hez1, BitVec.getLsbD_and, hez2, BitVec.getLsbD_and,
        hez0, heze, hezf, hezg, maskOf_getLsbD_zero, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hzv.1]
      apply Bool.eq_iff_iff.mpr
      simp [Node.val, DW.v, hzv.2.1, hzv.2.2.1, hzv.2.2.2, Dg.zero, Dg.mk.injEq, and_assoc]
    have hmB : (V isM.id).getLsbD 0 =
        ((x.val V).a == 0xffffffffffffffff#64 && (x.val V).b == 0xffffffffffffffff#64 &&
         (x.val V).c == 0xffffffffffffffff#64 && (x.val V).d == 0xffffffffffffffff#64 &&
         (x.val V).e == 0xffffffffffffffff#64 && (x.val V).f == 0xffffffffffffffff#64 &&
         (x.val V).g == 0xffff#64) := by
      rw [hisM, BitVec.getLsbD_and, hem1, BitVec.getLsbD_and, hem2, BitVec.getLsbD_and,
        hem0, heme, hemf, hemg, maskOf_getLsbD_zero, maskOf_getLsbD_zero, maskOf_getLsbD_zero, hmv.1]
      apply Bool.eq_iff_iff.mpr
      simp [Node.val, DW.v, hmv.2.1, hmv.2.2.1, hmv.2.2.2, Dg.mk.injEq, and_assoc]
    unfold clampOpenDomain
    rw [← hzB, ← hmB]
    simp only [Node.val, hg2, hg1, hc1, hc2]
    cases h1 : (V isZ.id).getLsbD 0
    · cases h2 : (V isM.id).getLsbD 0 <;> simp
    · have h2 : (V isM.id).getLsbD 0 = false := by
        rw [h1] at hzB
        have ha0 : (x.val V).a = 0#64 := by
          have := hzB.symm; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.1.1
        rw [hmB, ha0]; rfl
      rw [h2]; simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [Node.val, hg2, hg1, hc1, hc2]
    cases (V isM.id).getLsbD 0
    · cases (V isZ.id).getLsbD 0
      · exact hcan
      · simp only [Canonical, ↓reduceIte, Bool.false_eq_true]; decide
    · simp only [Canonical, ↓reduceIte]; decide

/-! ## 397-Byte `DRGDIR/STATE/v3` Preimage Opening & Direct Field Extraction (E3) -/

/-- Valid 397-byte `"DRGDIR/STATE/v3"` word layout with clock bytes `381..389` and tail bytes `397..400` zeroed. -/
def ValidPreimage397 (ws : Nat → Word) : Prop :=
  ws 0 = 0x532f524944475244#64 ∧
  (ws 1 &&& 0x00ffffffffffffff#64) = 0x0033762f45544154#64 ∧
  ws 47 >>> 40 = 0#64 ∧
  (ws 48 &&& 0x000000ffffffffff#64) = 0#64 ∧
  ws 49 >>> 40 = 0#64

/-- Pure 3-block TurboSHAKE12 digest (first 32 bytes) of a 397-byte `Directory::preimage()`. -/
def hash397 (P : Permutation) (ws : Nat → Word) (clock : Word) : Dg :=
  let r0 := (List.range 17).map ws
  let r1 := (List.range 17).map (fun i => ws (17 + i))
  let r2 := (List.range 13).map (fun i => ws (34 + i)) ++
    [ws 47 ^^^ (clock <<< 40),
     ws 48 ^^^ (clock >>> 24),
     ws 49 ^^^ 0x00001f0000000000#64,
     0x8000000000000000#64]
  let s1 := P (r0 ++ List.replicate 8 0#64)
  let s2 := P (List.zipWith (· ^^^ ·) r1 (s1.take 17) ++ s1.drop 17)
  let s3 := P (List.zipWith (· ^^^ ·) r2 (s2.take 17) ++ s2.drop 17)
  ⟨s3.getD 0 0#64, s3.getD 1 0#64, s3.getD 2 0#64, s3.getD 3 0#64⟩

/-- Extract a 64-bit word starting at byte offset `off` from little-endian words `ws`. -/
def extractWord (ws : Nat → Word) (off : Nat) : Word :=
  let w := off / 8
  let r := off % 8
  if r = 0 then ws w
  else (ws w >>> (8 * r)) ||| (ws (w + 1) <<< (64 - 8 * r))

/-- Extract a canonical 50-byte `D50` starting at byte offset `off` from `ws`. -/
def extractNode (ws : Nat → Word) (off : Nat) : D50 :=
  ⟨extractWord ws off, extractWord ws (off + 8), extractWord ws (off + 16),
   extractWord ws (off + 24), extractWord ws (off + 32), extractWord ws (off + 40),
   extractWord ws (off + 48) &&& 0xffff#64⟩

/-- Extract a 32-byte `Dg` starting at byte offset `off` from `ws`. -/
def extractDg (ws : Nat → Word) (off : Nat) : Dg :=
  ⟨extractWord ws off, extractWord ws (off + 8), extractWord ws (off + 16), extractWord ws (off + 24)⟩

/-- All directory state roots extracted directly from the 397-byte `DRGDIR/STATE/v3` preimage. -/
structure StateFields where
  gapRoot : D50
  recRoot : D50
  wheel : D50
  queueHead : D50
  toprfKey : D50
  nfRoot : Dg
  receiptsRoot : D50
  window : Word

def extractStateFields (ws : Nat → Word) : StateFields where
  gapRoot := extractNode ws 15
  recRoot := extractNode ws 65
  wheel := extractNode ws 115
  queueHead := extractNode ws 165
  toprfKey := extractNode ws 215
  nfRoot := extractDg ws 281
  receiptsRoot := extractNode ws 331
  window := extractWord ws 389

def extractWordM (ws : Nat → Wire) (off : Nat) : SemM Wire := do
  let w := off / 8
  let r := off % 8
  if r = 0 then pure (ws w)
  else orW (← shrW (ws w) (UInt8.ofNat (8 * r))) (← shlW (ws (w + 1)) (UInt8.ofNat (64 - 8 * r)))

def extractNodeM (ws : Nat → Wire) (off : Nat) : SemM Node := do
  let w0 ← extractWordM ws off
  let w1 ← extractWordM ws (off + 8)
  let w2 ← extractWordM ws (off + 16)
  let w3 ← extractWordM ws (off + 24)
  let w4 ← extractWordM ws (off + 32)
  let w5 ← extractWordM ws (off + 40)
  let w6Raw ← extractWordM ws (off + 48)
  let w6 ← andW w6Raw (← constW 0xffff#64)
  return ⟨⟨w0, w1, w2, w3⟩, w4, w5, w6⟩

def extractDgM (ws : Nat → Wire) (off : Nat) : SemM DW := do
  return ⟨← extractWordM ws off, ← extractWordM ws (off + 8),
          ← extractWordM ws (off + 16), ← extractWordM ws (off + 24)⟩

/-- Wire bundle holding all fields extracted from one 397-byte `DRGDIR/STATE/v3` preimage. -/
structure StateFieldsW where
  gapRoot : Node
  recRoot : Node
  queueHead : Node
  toprfKey : Node
  nfRoot : DW
  receiptsRoot : Node
  window : Wire

def StateFieldsW.Lt (s : StateFieldsW) (n : Nat) : Prop :=
  s.gapRoot.Lt n ∧ s.recRoot.Lt n ∧ s.queueHead.Lt n ∧ s.toprfKey.Lt n ∧
  s.nfRoot.Lt n ∧ s.receiptsRoot.Lt n ∧ s.window.id < n

theorem StateFieldsW.Lt.mono {s : StateFieldsW} {a b : Nat} (h : s.Lt a) (hle : a ≤ b) : s.Lt b :=
  ⟨h.1.mono hle, h.2.1.mono hle, h.2.2.1.mono hle, h.2.2.2.1.mono hle,
   h.2.2.2.2.1.mono hle, h.2.2.2.2.2.1.mono hle, Nat.lt_of_lt_of_le h.2.2.2.2.2.2 hle⟩

/-- Verify `DRGDIR/STATE/v3` header/padding invariants on `ws 0..49` and compute
the 3-block TurboSHAKE12 commitment with `clock` spliced into bytes `381..389`. -/
def hash397M (ws : Nat → Wire) (clock zero : Wire) : SemM DW := do
  requireEqW (ws 0) (← constW 0x532f524944475244#64)
  requireEqW (← andW (ws 1) (← constW 0x00ffffffffffffff#64)) (← constW 0x0033762f45544154#64)
  requireEqW (← shrW (ws 47) 40) zero
  requireEqW (← andW (ws 48) (← constW 0x000000ffffffffff#64)) zero
  requireEqW (← shrW (ws 49) 40) zero
  let w47 ← xorW (ws 47) (← shlW clock 40)
  let w48 ← xorW (ws 48) (← shrW clock 24)
  let w49 ← xorW (ws 49) (← constW 0x00001f0000000000#64)
  let w50 ← constW 0x8000000000000000#64
  let r0 := (List.range 17).map ws
  let r1 := (List.range 17).map (fun i => ws (17 + i))
  let r2 := (List.range 13).map (fun i => ws (34 + i)) ++ [w47, w48, w49, w50]
  let s1 ← Book.permW (r0 ++ List.replicate 8 zero)
  let s2 ← absorbPermM r1 s1
  let s3 ← absorbPermM r2 s2
  return ⟨s3.getD 0 zero, s3.getD 1 zero, s3.getD 2 zero, s3.getD 3 zero⟩

/-- Extract all fields directly from `ws 0..49`, enforcing E3/E4 structural invariants:
`wheel == 0^50`, `nullifier_root[32..50] == 0^18`, and `window > 0`. -/
def extractStateFieldsM (ws : Nat → Wire) (zero : Wire) : SemM StateFieldsW := do
  let gapRoot ← extractNodeM ws 15
  let recRoot ← extractNodeM ws 65
  let wheel ← extractNodeM ws 115
  let zN ← zeroNodeM
  requireEqW wheel.lo.a zN.lo.a; requireEqW wheel.lo.b zN.lo.b
  requireEqW wheel.lo.c zN.lo.c; requireEqW wheel.lo.d zN.lo.d
  requireEqW wheel.e zN.e; requireEqW wheel.f zN.f; requireEqW wheel.g zN.g
  let queueHead ← extractNodeM ws 165
  let toprfKey ← extractNodeM ws 215
  let nfRoot ← extractDgM ws 281
  -- High 18 bytes of `nullifier_root` (`bytes 313..331`) must be zero:
  -- `ws 39 >>> 8 = 0` (7 B), `ws 40 = 0` (8 B), `ws 41 &&& 0xffffff = 0` (3 B).
  requireEqW (← shrW (ws 39) 8) zero
  requireEqW (ws 40) zero
  requireEqW (← andW (ws 41) (← constW 0x0000000000ffffff#64)) zero
  let receiptsRoot ← extractNodeM ws 331
  let window ← extractWordM ws 389
  requireLtW zero window
  return { gapRoot, recRoot, queueHead, toprfKey, nfRoot, receiptsRoot, window }

/-- Commit a 50-byte `Node` into a 256-bit `DW` using `hashD` (`H ⟨a,b,c,d⟩ ⟨e,f,g,0⟩`). -/
def commitD50 (H : Comp) (x : D50) : Dg :=
  H ⟨x.a, x.b, x.c, x.d⟩ ⟨x.e, x.f, x.g, 0#64⟩

def commitD50M (x : Node) (zero : Wire) : SemM DW :=
  hashD x.lo ⟨x.e, x.f, x.g, zero⟩

theorem extractWordM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {ws : Nat → Wire} (hws : ∀ i, (ws i).id < n) (off : Nat) :
    SemBWP mem sponge C V g true n es (extractWordM ws off) (fun out m _ =>
      n ≤ m ∧ out.id < m ∧ V out.id = extractWord (fun i => V (ws i).id) off) := by
  unfold extractWordM extractWord
  by_cases hr : off % 8 = 0
  · simp only [hr, ↓reduceIte]
    exact .pure fun _ _ _ => ⟨Nat.le_refl n, hws _, rfl⟩
  · simp only [hr, ↓reduceIte]
    have hlt8 : off % 8 < 8 := Nat.mod_lt _ (by decide)
    have hw0 : (ws (off / 8)).id < n := hws (off / 8)
    have hw1 : (ws (off / 8 + 1)).id < n := hws (off / 8 + 1)
    bstep a ha
    bstep b hb
    refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).weaken ?_
    intro out _ _ _ ⟨hle, bout, _, hout⟩
    refine ⟨by omega, bout, ?_⟩
    rw [hout, ha, hb, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : 8 * (off % 8) < 256),
      Nat.mod_eq_of_lt (by omega : 64 - 8 * (off % 8) < 256)]

theorem extractNodeM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {ws : Nat → Wire} (hws : ∀ i, (ws i).id < n) (off : Nat) :
    SemBWP mem sponge C V g true n es (extractNodeM ws off) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧ out.val V = extractNode (fun i => V (ws i).id) off ∧ Canonical (out.val V)) := by
  unfold extractNodeM
  refine (extractWordM_bwp hws off).step ?_; intro w0 _ _ _ ⟨hle0, bw0, ew0⟩
  refine (extractWordM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) (off + 8)).step ?_; intro w1 _ _ _ ⟨hle1, bw1, ew1⟩
  refine (extractWordM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) (off + 16)).step ?_; intro w2 _ _ _ ⟨hle2, bw2, ew2⟩
  refine (extractWordM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) (off + 24)).step ?_; intro w3 _ _ _ ⟨hle3, bw3, ew3⟩
  refine (extractWordM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) (off + 32)).step ?_; intro w4 _ _ _ ⟨hle4, bw4, ew4⟩
  refine (extractWordM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) (off + 40)).step ?_; intro w5 _ _ _ ⟨hle5, bw5, ew5⟩
  refine (extractWordM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) (off + 48)).step ?_; intro w6r _ _ _ ⟨hle6, bw6r, ew6r⟩
  bstep mask hmask
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro w6 _ _ _ ⟨hle7, bw6, _, ew6⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega, by dsimp; omega, bw6⟩, ?_, ?_⟩
  · simp [Node.val, extractNode, ew0, ew1, ew2, ew3, ew4, ew5, ew6, ew6r, hmask]
  · simp only [Node.val, ew6, hmask]; exact canonical_and_ffff _

theorem extractDgM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {ws : Nat → Wire} (hws : ∀ i, (ws i).id < n) (off : Nat) :
    SemBWP mem sponge C V g true n es (extractDgM ws off) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧ out.v V = extractDg (fun i => V (ws i).id) off) := by
  unfold extractDgM
  refine (extractWordM_bwp hws off).step ?_; intro w0 _ _ _ ⟨hle0, bw0, ew0⟩
  refine (extractWordM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) (off + 8)).step ?_; intro w1 _ _ _ ⟨hle1, bw1, ew1⟩
  refine (extractWordM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) (off + 16)).step ?_; intro w2 _ _ _ ⟨hle2, bw2, ew2⟩
  refine (extractWordM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) (off + 24)).step ?_; intro w3 _ _ _ ⟨hle3, bw3, ew3⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, by simp [DW.v, extractDg, ew0, ew1, ew2, ew3]⟩

theorem hash397M_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {P : Permutation}
    (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    {ws : Nat → Wire} {clock zero : Wire}
    (hws : ∀ i, (ws i).id < n) (hclk : clock.id < n) (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (hash397M ws clock zero) (fun out m _ =>
      n ≤ m ∧ out.Lt m ∧
      ValidPreimage397 (fun i => V (ws i).id) ∧
      out.v V = hash397 P (fun i => V (ws i).id) (V clock.id)) := by
  have hw0 := hws 0; have hw1 := hws 1; have hw47 := hws 47; have hw48 := hws 48; have hw49 := hws 49
  unfold hash397M
  bstep c0 hc0
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle0, _, hr0⟩
  bstep m1 hm1; bstep a1 ha1; bstep c1 hc1
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle1, _, hr1⟩
  bstep s47 hs47
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle2, _, hr47⟩
  bstep m48 hm48; bstep a48 ha48
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle3, _, hr48⟩
  bstep s49 hs49
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle4, _, hr49⟩
  bstep sh47 hsh47
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_; intro w47 _ _ _ ⟨hle5, bw47, _, hw47'⟩
  bstep sh48 hsh48
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_; intro w48 _ _ _ ⟨hle6, bw48, _, hw48'⟩
  bstep p49 hp49
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_; intro w49 _ _ _ ⟨hle7, bw49, _, hw49'⟩
  bstep w50 hw50
  refine (permW_bwp hp (by simp) (fun u hu => by
    rcases List.mem_append.mp hu with h1 | h2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1; exact Nat.lt_of_lt_of_le (hws i) (by omega)
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h2; omega)).step ?_
  intro s1 _ _ _ ⟨hle8, ⟨hs1Len, bs1⟩, hs1⟩
  refine (absorbPermM_bwp hp hPlen ((List.range 17).map fun i => ws (17 + i)) s1 (by simp) hs1Len
    (fun u hu => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact Nat.lt_of_lt_of_le (hws _) (by omega)) bs1).step ?_
  intro s2 _ _ _ ⟨hle9, hs2Len, bs2, hs2⟩
  refine (absorbPermM_bwp hp hPlen (((List.range 13).map fun i => ws (34 + i)) ++ [w47, w48, w49, w50]) s2
    (by simp) hs2Len
    (fun u hu => by
      rcases List.mem_append.mp hu with h1 | h2
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1; exact Nat.lt_of_lt_of_le (hws _) (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl | rfl <;> omega) bs2).step ?_
  intro s3 m3 _ _ ⟨hle10, _, bs3, hs3⟩
  refine .pure fun _ _ _ => ?_
  have hgetLt : ∀ i, (s3.getD i zero).id < m3 := fun i => by
    rw [List.getD_eq_getElem?_getD]; cases h : s3[i]? with
    | none => dsimp only [Option.getD]; omega
    | some u => exact bs3 u (List.mem_of_getElem? h)
  have hgetV : ∀ i, V (s3.getD i zero).id = (s3.map fun w => V w.id).getD i 0#64 := fun i => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases s3[i]? <;> simp [e0]
  refine ⟨by omega, ⟨hgetLt 0, hgetLt 1, hgetLt 2, hgetLt 3⟩,
    ⟨(hr0 rfl).trans hc0, by simpa [ha1, hm1, hc1] using hr1 rfl,
     by simpa [hs47, e0] using hr47 rfl, by simpa [ha48, hm48, e0] using hr48 rfl,
     by simpa [hs49, e0] using hr49 rfl⟩, ?_⟩
  simp only [DW.v, hgetV, hs3, hs2, hs1, List.map_append, List.map_map, List.map_cons, List.map_nil,
    List.map_replicate, e0, hw47', hsh47, hw48', hsh48, hw49', hp49, hw50, hash397]
  rfl

theorem extractStateFieldsM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt} {ws : Nat → Wire} {zero : Wire}
    (hws : ∀ i, (ws i).id < n) (hz : zero.id < n) (e0 : V zero.id = 0#64) :
    SemBWP mem sponge C V g true n es (extractStateFieldsM ws zero) (fun sf m _ =>
      n ≤ m ∧ sf.Lt m ∧
      let f := extractStateFields (fun i => V (ws i).id)
      sf.gapRoot.val V = f.gapRoot ∧ Canonical (sf.gapRoot.val V) ∧
      sf.recRoot.val V = f.recRoot ∧ Canonical (sf.recRoot.val V) ∧
      f.wheel = d50Zero ∧
      sf.queueHead.val V = f.queueHead ∧ Canonical (sf.queueHead.val V) ∧
      sf.toprfKey.val V = f.toprfKey ∧ Canonical (sf.toprfKey.val V) ∧
      sf.nfRoot.v V = f.nfRoot ∧
      V (ws 39).id >>> 8 = 0#64 ∧ V (ws 40).id = 0#64 ∧ (V (ws 41).id &&& 0xffffff#64) = 0#64 ∧
      sf.receiptsRoot.val V = f.receiptsRoot ∧ Canonical (sf.receiptsRoot.val V) ∧
      V sf.window.id = f.window ∧ 0 < f.window.toNat) := by
  have hw39 := hws 39; have hw40 := hws 40; have hw41 := hws 41
  unfold extractStateFieldsM
  refine (extractNodeM_bwp hws 15).step ?_; intro gapRoot _ _ _ ⟨hle1, bgap, egap, cgap⟩
  refine (extractNodeM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) 65).step ?_; intro recRoot _ _ _ ⟨hle2, brec, erec, crec⟩
  refine (extractNodeM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) 115).step ?_; intro wheel _ _ _ ⟨hle3, bwhl, ewhl, _⟩
  refine zeroNodeM_bwp.step ?_; intro zN _ _ _ ⟨hle4, bzN, ezN⟩
  have ⟨⟨_,_,_,_⟩,_,_,_⟩ := bwhl; have ⟨⟨_,_,_,_⟩,_,_,_⟩ := bzN
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle5, _, hwa⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle6, _, hwb⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle7, _, hwc⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle8, _, hwd⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle9, _, hwe⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle10, _, hwf⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle11, _, hwg⟩
  refine (extractNodeM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) 165).step ?_; intro queueHead _ _ _ ⟨hle12, bq, eq_, cq⟩
  refine (extractNodeM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) 215).step ?_; intro toprfKey _ _ _ ⟨hle13, btop, etop, ctop⟩
  refine (extractDgM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) 281).step ?_; intro nfRoot _ _ _ ⟨hle14, bnf, enf⟩
  bstep s39 hs39
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle15, _, hn39⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle16, _, hn40⟩
  bstep m41 hm41; bstep a41 ha41
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle17, _, hn41⟩
  refine (extractNodeM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) 331).step ?_; intro receiptsRoot _ _ _ ⟨hle18, brc, erc, crc⟩
  refine (extractWordM_bwp (fun i => Nat.lt_of_lt_of_le (hws i) (by omega)) 389).step ?_; intro window _ _ _ ⟨hle19, bwin, ewin⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by omega) (by omega))).step ?_; intro _ _ _ _ ⟨hle20, _, hwinPos⟩
  refine .pure fun _ _ _ => ?_
  have hwhlZero : wheel.val V = d50Zero := by
    rw [← ezN]; simp only [Node.val, D50.mk.injEq]
    exact ⟨hwa rfl, hwb rfl, hwc rfl, hwd rfl, hwe rfl, hwf rfl, hwg rfl⟩
  refine ⟨by omega,
    ⟨bgap.mono (by omega), brec.mono (by omega), bq.mono (by omega), btop.mono (by omega),
     bnf.mono (by omega), brc.mono (by omega), Nat.lt_of_lt_of_le bwin (by omega)⟩,
    egap, cgap, erec, crec, ewhl.symm.trans hwhlZero, eq_, cq, etop, ctop, enf,
    by simpa [hs39, e0] using hn39 rfl, (hn40 rfl).trans e0, by simpa [ha41, hm41, e0] using hn41 rfl,
    erc, crc, ewin, ?_⟩
  have hlt := hwinPos rfl
  rw [e0, ewin] at hlt
  exact hlt

/-! ## Region 17 (`ts12SpongeSrc`) and Region 18 (`pkShiftMatchSrc`) for 1312-Byte `pk` Hashes -/

/-- Region ID for the recursive 12-round TurboSHAKE256 sponge over contiguous 17-word blocks. -/
def cTs12 : Word := 17#64

/-- Region ID for verifying 1312-byte `pk` shifted into a contiguous buffer (`2`- or `3`-byte shift). -/
def cPkMatch : Word := 18#64

/-- Region 17 (`ts12SpongeSrc`): exact 12-round TurboSHAKE256 twin of `MlDsaBook.spongeProg`.
Reads `n` contiguous 17-word (136-byte) blocks from `p` (tracking half-cell parity `half`),
runs `Book.permW` on each block, and stores words `0..20` of each block's output state at `o`. -/
def ts12SpongeProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let half ← carryInW 25 .mask
  let o ← carryInW 26
  let zero ← constW 0#64
  let one ← constW 1#64
  let m ← cellsW p 0 9
  let w ← fromW half m 17
  let x ← xorL w (MlDsaBook.carried 0 25)
  let y ← Book.permW x
  let out ← cellsW o 0 11
  sameL (out.take 21) y
  let up ← muxW half one zero
  let p₁ ← addKW p 8#64
  let p' ← p₁ +w up
  let half' ← ~w half
  let o' ← addKW o 11#64
  let n' ← n -w one
  let more ← neZeroW n'
  loopW cTs12 more p' n' (y ++ [(⟨half'.id⟩ : W .u64), o']) zero

def ts12SpongeSrc : SemSrc := SemM.regionC 17 "dir_ts12_sponge" 1 27 ts12SpongeProg

/-- Multi-block 12-round TurboSHAKE256 sponge execution relation over heap memory. -/
def Ts12SpongeRuns (P : Permutation) (mem : Heap) : Nat → List Word → Word → Bool → Word → Prop
  | 0, _, _, _, _ => True
  | k + 1, st, p, half, o =>
    st.length = 25 ∧
    let blk := (List.range 17).map fun j => wd mem p (j + if half then 1 else 0)
    let y := P (List.zipWith (· ^^^ ·) blk (st.take 17) ++ st.drop 17)
    (∀ j, j < 21 → wd mem o j = y.getD j 0#64) ∧
    Ts12SpongeRuns P mem k y (p + (if half then 9#64 else 8#64)) (!half) (o + 11#64)

def ts12SpongeC (P : Permutation) : RegionContract := fun mem p n cs _ =>
  n ≠ 0#64 →
    Ts12SpongeRuns P mem n.toNat ((List.range 25).map fun i => cs.getD i 0#64)
      p ((cs.getD 25 0#64).getLsbD 0) (cs.getD 26 0#64)

theorem ts12Sponge_region {book : SemBook} {sponge : SpongeRel} {P : Permutation}
    (hp : Book.IsPerm P sponge) (hPlen : ∀ l, l.length = 25 → (P l).length = 25)
    (K : BookContracts book) (h₁₇ : K 17 = ts12SpongeC P) :
    RegionSatisfiesContract book sponge K ts12SpongeSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₇]
  unfold ts12SpongeProg
  mstep p hpp; mstep n hn; mstep half hhalf; mstep o ho
  mstep zero h0; mstep one h1
  refine (bwp_cellsW (by widx) 9 0 (Nat.le_refl _)).step ?_
  intro m _ _ _ ⟨hle1, bm, lm, hm⟩
  refine (bwp_fromW (by widx) m 17 (Nat.le_refl _) bm (by omega)).step ?_
  intro w _ _ _ ⟨hle2, bw, lw, hw⟩
  refine (bwp_xorL w (MlDsaBook.carried 0 25) bw (below_carried (by omega)) (by simp [lw, MlDsaBook.carried])).step ?_
  intro x _ _ _ ⟨hle3, bx, lx, hx⟩
  refine (permW_bwp hp (by rw [lx]; simp [MlDsaBook.carried]) bx).step ?_
  intro y _ _ _ ⟨hle4, ⟨ly, by_⟩, hy⟩
  refine (bwp_cellsW (by widx) 11 0 (Nat.le_refl _)).step ?_
  intro out _ _ _ ⟨hle5, bout, lout, hout⟩
  refine (bwp_sameL rfl (out.take 21) y
    (fun u hu => bout u (List.mem_of_mem_take hu)) (fun u hu => Nat.lt_of_lt_of_le (by_ u hu) (by omega))).step ?_
  intro _ _ _ _ ⟨hle6, hsame⟩
  mstep up hup; mstep p₁ hp₁; mstep p' hp'; mstep half' hhalf'; mstep o' ho'
  mstep n' hn'; mstep more hmore
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun u hu => by
    rcases List.mem_append.mp hu with hy' | hr
    · exact Nat.lt_of_lt_of_le (by_ u hy') (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> widx) rfl).weaken ?_
  intro _ _ _ _ ⟨_, hnext⟩ nz
  have ep : V p.id = a0 := hpp.trans e0
  have en : V n.id = a1 := hn.trans e1
  have ehalf : V half.id = cs.getD 25 0#64 := hhalf.trans (hvc 25 (by decide))
  have eo : V o.id = cs.getD 26 0#64 := ho.trans (hvc 26 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  have hstEq : vs V (MlDsaBook.carried 0 25) = (List.range 25).map (fun i => cs.getD i 0#64) := by
    apply List.ext_getElem (by simp [vs_length, MlDsaBook.carried])
    intro i hi1 hi2
    have hi25 : i < 25 := by simpa using hi2
    simp [vs, MlDsaBook.carried, hvc i (by omega)]
  have hwEq : vs V w = (List.range 17).map (fun j => wd mem a0 (j + if (cs.getD 25 0#64).getLsbD 0 then 1 else 0)) := by
    apply List.ext_getElem (by simp [vs_length, lw])
    intro j hj1 hj2
    have hj17 : j < 17 := by simpa using hj2
    have hget : (vs V w)[j]'hj1 = (vs V w).getD j 0#64 := by simp [List.getD_eq_getElem?_getD, hj1]
    rw [hget, hw j hj17, ehalf]
    simp only [List.getElem_map, List.getElem_range]
    have hmj := hm (j + if (cs.getD 25 0#64).getLsbD 0 then 1 else 0) (by cases (cs.getD 25 0#64).getLsbD 0 <;> simp <;> omega)
    simpa [ep, Nat.mul_zero, Nat.zero_add] using hmj
  have hxEq : vs V x =
      List.zipWith (· ^^^ ·) ((List.range 17).map fun j => wd mem a0 (j + if (cs.getD 25 0#64).getLsbD 0 then 1 else 0))
        (((List.range 25).map fun i => cs.getD i 0#64).take 17) ++
      ((List.range 25).map fun i => cs.getD i 0#64).drop 17 := by
    apply List.ext_getElem (by simp [vs_length, lx, MlDsaBook.carried])
    intro j hj1 hj2
    have hj25 : j < 25 := by simpa [vs_length, lx, MlDsaBook.carried] using hj1
    have hget : (vs V x)[j]'hj1 = (vs V x).getD j 0#64 := by simp [List.getD_eq_getElem?_getD, hj1]
    rw [hget, hx j, hwEq, hstEq]
    by_cases hj17 : j < 17
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj17, List.getElem?_range hj25,
        Option.map_some, Option.getD_some, List.getElem_zipWith, List.getElem_map, List.getElem_take, List.getElem_range]
    · have hnone : ((List.range 17).map fun k => wd mem a0 (k + if (cs.getD 25 0#64).getLsbD 0 then 1 else 0)).getD j 0#64 = 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
      rw [hnone, BitVec.zero_xor, List.getElem_append_right (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj25, Option.map_some, Option.getD_some,
        List.getElem_drop, List.getElem_map, List.getElem_range, List.length_zipWith, List.length_map, List.length_range,
        List.length_take, show min 17 (min 17 25) = 17 by decide, show 17 + (j - 17) = j by omega]
  have hyEq : y.map (fun w => V w.id) = P (vs V x) := by simpa [vs] using hy
  have hyLen : (P (vs V x)).length = 25 := hPlen _ (by rw [vs_length, lx]; simp [MlDsaBook.carried])
  have hout21 : ∀ j, j < 21 → wd mem (cs.getD 26 0#64) j = (P (vs V x)).getD j 0#64 := by
    intro j hj
    have hs := hsame j (by simp [lout]; omega) (by rw [ly]; omega)
    rw [vs_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getD_eq_getElem?_getD,
      hout j (by omega), eo] at hs
    have hyj : (vs V y).getD j 0#64 = (P (vs V x)).getD j 0#64 := by
      change (y.map fun w => V w.id).getD j 0#64 = _; rw [hyEq]
    simpa [Nat.mul_zero, Nat.zero_add] using hs.trans hyj
  rw [hl]
  refine ⟨by simp, ?_, ?_⟩
  · simpa [hxEq] using hout21
  · cases hk : (V n'.id).toNat with
    | zero => trivial
    | succ k =>
      have hne0 : V n'.id ≠ 0#64 := by intro hz0; have := hz_iff.1 hz0; omega
      have hmT : (V more.id).getLsbD 0 = true := by rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact hne0
      obtain ⟨_, _, hcall⟩ := hnext hmT
      have hrec := hcall rfl
      have hr17 : cTs12.toNat = 17 := rfl
      rw [hr17, h₁₇] at hrec
      have hrec' := hrec hne0
      rw [hk] at hrec'
      have hp'Eq : V p'.id = a0 + (if (cs.getD 25 0#64).getLsbD 0 then 9#64 else 8#64) := by
        rw [hp', hp₁, ep, hup, ehalf, h1, h0]
        cases (cs.getD 25 0#64).getLsbD 0 <;> simp [BitVec.add_assoc]
      have hhalf'Eq : ((vs V (y ++ [(⟨half'.id⟩ : W .u64), o'])).getD 25 0#64).getLsbD 0 = !((cs.getD 25 0#64).getLsbD 0) := by
        rw [vs_append, getD_append_r (by rw [vs_length, ly]; exact Nat.le_refl 25), vs_length, ly, Nat.sub_self]
        simp [vs, hhalf', ehalf]
      have ho'Eq : (vs V (y ++ [(⟨half'.id⟩ : W .u64), o'])).getD 26 0#64 = cs.getD 26 0#64 + 11#64 := by
        rw [vs_append, getD_append_r (by rw [vs_length, ly]; decide), vs_length, ly]
        simp [vs, ho', eo]
      have hst'Eq : (List.range 25).map (fun i => (vs V (y ++ [(⟨half'.id⟩ : W .u64), o'])).getD i 0#64) = P (vs V x) := by
        apply List.ext_getElem (by simp [hyLen])
        intro i hi1 hi2
        have hi25 : i < 25 := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range]
        rw [vs_append, getD_append_l (by rw [vs_length, ly]; omega)]
        change (y.map fun w => V w.id).getD i 0#64 = _
        rw [hyEq, List.getD_eq_getElem?_getD]; simp [hi2]
      dsimp only at hrec'
      rw [hp'Eq, hhalf'Eq, ho'Eq, hst'Eq, hxEq] at hrec'
      exact hrec'

/-- Collapse `Ts12SpongeRuns` into `ts12AbsorbLoop` over the exact contiguous rate words in heap. -/
theorem ts12SpongeRuns_eq_absorb {P : Permutation} {mem : Heap}
    (n : Nat) (st : List Word) (p : Word) (half : Bool) (o : Word)
    (hrun : Ts12SpongeRuns P mem n st p half o) :
    n > 0 →
      ∀ j, j < 21 →
        wd mem (o + BitVec.ofNat 64 (11 * (n - 1))) j =
          (ts12AbsorbLoop P st ((List.range (17 * n)).map fun i => wd mem p (i + if half then 1 else 0))).getD j 0#64 := by
  induction n generalizing st p half o with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    obtain ⟨_, h21, hrest⟩ := hrun
    cases k with
    | zero =>
      intro j hj
      simp only [Nat.sub_self, Nat.mul_zero, BitVec.add_zero]
      rw [h21 j hj]
      have hne : ((List.range 17).map fun i => wd mem p (i + if half then 1 else 0)) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      cases hl : ((List.range 17).map fun i => wd mem p (i + if half then 1 else 0)) with
      | nil => exact absurd hl hne
      | cons w ws =>
        rw [ts12AbsorbLoop_cons, ← hl,
          List.take_of_length_le (by simp : ((List.range 17).map _).length ≤ 17),
          List.drop_of_length_le (by simp : ((List.range 17).map _).length ≤ 17),
          ts12AbsorbLoop_nil]
    | succ k' =>
      intro j hj
      have hrec := ih _ _ _ _ hrest (by omega) j hj
      simp only [Nat.add_sub_cancel] at hrec ⊢
      have hout : o + 11#64 + BitVec.ofNat 64 (11 * k') = o + BitVec.ofNat 64 (11 * (k' + 1)) := by
        rw [show (11#64 : Word) = BitVec.ofNat 64 11 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2; omega
      rw [hout] at hrec
      rw [hrec]
      have hne : ((List.range (17 * (k' + 2))).map fun i => wd mem p (i + if half then 1 else 0)) ≠ [] := by
        intro h; have := congrArg List.length h; simp at this
      cases hl : ((List.range (17 * (k' + 2))).map fun i => wd mem p (i + if half then 1 else 0)) with
      | nil => exact absurd hl hne
      | cons w ws =>
        rw [ts12AbsorbLoop_cons, ← hl]
        have htake : (((List.range (17 * (k' + 2))).map fun i => wd mem p (i + if half then 1 else 0)).take 17) =
            (List.range 17).map fun i => wd mem p (i + if half then 1 else 0) := by
          apply List.ext_getElem (by simp; omega); intro i hi1 hi2; simp
        have hdrop : (((List.range (17 * (k' + 2))).map fun i => wd mem p (i + if half then 1 else 0)).drop 17) =
            (List.range (17 * (k' + 1))).map fun i =>
              wd mem (p + if half then 9#64 else 8#64) (i + if (!half) then 1 else 0) := by
          apply List.ext_getElem (by simp; omega)
          intro i hi1 hi2
          simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
          cases half
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.add_zero]
            rw [show (8#64 : Word) = w64 8 from rfl, wd_shift]; congr 1; omega
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Nat.add_zero]
            rw [show (9#64 : Word) = w64 9 from rfl, wd_shift]; congr 1; omega
        rw [htake, hdrop]

/-- Region 18 (`pkShiftMatchSrc`): verify `n` pairs of words (`2 * n` words) from `pkPtr` sit
verbatim inside contiguous heap buffer `(dstPtr, half)` either word-aligned (`shift0 = true`)
or shifted left by `shiftBytes ∈ {2, 3}` (`shift0 = false`), given initial low carry `prev`
(high `shiftBytes` of `prev` are the low bytes of `dst[0]`). Returns `0` when `shift0 = true`,
otherwise the trailing `shiftBytes` of the last `pk` word in low bits (`lastPk >>> (64 - 8*shift)`). -/
def pkShiftMatchProg : SemM (W .u64) := do
  let pkPtr ← arg0W
  let n ← arg1W
  let dstPtr ← carryInW 0
  let prev ← carryInW 1
  let half ← carryInW 2 .mask
  let shift3 ← carryInW 3 .mask
  let shift0 ← carryInW 4 .mask
  let zero ← constW 0#64
  let one ← constW 1#64
  let pkCell ← consReadW pkPtr.toConsPtr
  let d0 ← consReadW dstPtr.toConsPtr
  let d1 ← consReadW (← addKW dstPtr 1#64).toConsPtr
  let got0 ← muxW half d0.2 d0.1
  let got1 ← muxW half d1.1 d0.2
  let exp0_2 ← orW (← shrW prev 48) (← shlW pkCell.1 16)
  let exp1_2 ← orW (← shrW pkCell.1 48) (← shlW pkCell.2 16)
  let tail_2 ← shrW pkCell.2 48
  let exp0_3 ← orW (← shrW prev 40) (← shlW pkCell.1 24)
  let exp1_3 ← orW (← shrW pkCell.1 40) (← shlW pkCell.2 24)
  let tail_3 ← shrW pkCell.2 40
  let exp0_s ← muxW shift3 exp0_3 exp0_2
  let exp1_s ← muxW shift3 exp1_3 exp1_2
  let tail_s ← muxW shift3 tail_3 tail_2
  requireEqW got0 (← muxW shift0 pkCell.1 exp0_s)
  requireEqW got1 (← muxW shift0 pkCell.2 exp1_s)
  let tail ← muxW shift0 zero tail_s
  let n' ← n -w one
  let more ← neZeroW n'
  let pk' ← addKW pkPtr 1#64
  let dst' ← addKW dstPtr 1#64
  loopW cPkMatch more pk' n' [dst', pkCell.2, ⟨half.id⟩, ⟨shift3.id⟩, ⟨shift0.id⟩] tail

def pkShiftMatchSrc : SemSrc := SemM.regionC 18 "dir_pk_shift_match" 1 5 pkShiftMatchProg

def pkShiftMatchC : RegionContract := fun mem pkPtr n cs ret =>
  n ≠ 0#64 →
    let dstPtr := cs.getD 0 0#64
    let prev := cs.getD 1 0#64
    let half := (cs.getD 2 0#64).getLsbD 0
    let shift3 := (cs.getD 3 0#64).getLsbD 0
    let shift0 := (cs.getD 4 0#64).getLsbD 0
    let lo : Nat := if shift3 then 24 else 16
    let hi : Nat := if shift3 then 40 else 48
    (∀ i, i < 2 * n.toNat →
      if shift0 then
        wd mem dstPtr (i + if half then 1 else 0) = wd mem pkPtr i
      else
        let prevW := if i = 0 then prev else wd mem pkPtr (i - 1)
        wd mem dstPtr (i + if half then 1 else 0) = (prevW >>> hi) ||| (wd mem pkPtr i <<< lo)) ∧
    ret = if shift0 then 0#64 else wd mem pkPtr (2 * n.toNat - 1) >>> hi

theorem pkShiftMatch_region {book : SemBook} {sponge : SpongeRel}
    (K : BookContracts book) (h₁₈ : K 18 = pkShiftMatchC) :
    RegionSatisfiesContract book sponge K pkShiftMatchSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h₁₈]
  unfold pkShiftMatchProg
  mstep pkPtr hpk; mstep n hn; mstep dstPtr hdst; mstep prev hprev; mstep half hhalf
  mstep shift3 hshift3; mstep shift0 hshift0
  mstep zero h0; mstep one h1
  mstep pkCell hpkCell
  mstep d0 hd0; mstep dst1 hdst1; mstep d1 hd1
  mstep got0 hgot0; mstep got1 hgot1
  mstep p48 hp48; mstep k0_16 hk0_16; mstep exp0_2 hexp0_2
  mstep k0_48 hk0_48; mstep k1_16 hk1_16; mstep exp1_2 hexp1_2; mstep tail_2 htail_2
  mstep p40 hp40; mstep k0_24 hk0_24; mstep exp0_3 hexp0_3
  mstep k0_40 hk0_40; mstep k1_24 hk1_24; mstep exp1_3 hexp1_3; mstep tail_3 htail_3
  mstep exp0_s hexp0_s; mstep exp1_s hexp1_s; mstep tail_s htail_s
  mstep exp0 hexp0
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).step ?_; intro _ _ _ _ ⟨hle0, _, heq0⟩
  mstep exp1 hexp1
  refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).step ?_; intro _ _ _ _ ⟨hle1, _, heq1⟩
  mstep tail htail; mstep n' hn'; mstep more hmore; mstep pk' hpk'; mstep dst' hdst'
  refine (bwp_loopW (by widx) (by widx) (by widx) (by widx) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> widx) rfl).weaken ?_
  intro ret _ _ _ ⟨hretDone, hnext⟩ nz
  have epk : V pkPtr.id = a0 := hpk.trans e0
  have en : V n.id = a1 := hn.trans e1
  have edst : V dstPtr.id = cs.getD 0 0#64 := hdst.trans (hvc 0 (by decide))
  have eprev : V prev.id = cs.getD 1 0#64 := hprev.trans (hvc 1 (by decide))
  have ehalf : V half.id = cs.getD 2 0#64 := hhalf.trans (hvc 2 (by decide))
  have eshift3 : V shift3.id = cs.getD 3 0#64 := hshift3.trans (hvc 3 (by decide))
  have eshift0 : V shift0.id = cs.getD 4 0#64 := hshift0.trans (hvc 4 (by decide))
  have en' : V n'.id = a1 - 1#64 := by rw [hn', en, h1]
  obtain ⟨hl, hz_iff⟩ := lanes_left nz en'
  dsimp only [W.toConsPtr] at hpkCell hd0 hd1
  rw [epk] at hpkCell; rw [edst] at hd0; rw [hdst1, edst] at hd1
  have hwd0 : wd mem a0 0 = (mem a0).1 := by simp [wd, w64]
  have hwd1 : wd mem a0 1 = (mem a0).2 := by simp [wd, w64]
  have hd0w : V got0.id = wd mem (cs.getD 0 0#64) (0 + if (cs.getD 2 0#64).getLsbD 0 then 1 else 0) := by
    rw [hgot0, ehalf, hd0.1, hd0.2]; cases (cs.getD 2 0#64).getLsbD 0 <;> simp [wd, w64]
  have hd1w : V got1.id = wd mem (cs.getD 0 0#64) (1 + if (cs.getD 2 0#64).getLsbD 0 then 1 else 0) := by
    rw [hgot1, ehalf, hd0.2, hd1.1]; cases (cs.getD 2 0#64).getLsbD 0 <;> simp [wd, w64]
  have h0eq : if (cs.getD 4 0#64).getLsbD 0 then
        wd mem (cs.getD 0 0#64) (0 + if (cs.getD 2 0#64).getLsbD 0 then 1 else 0) = wd mem a0 0
      else
        wd mem (cs.getD 0 0#64) (0 + if (cs.getD 2 0#64).getLsbD 0 then 1 else 0) =
          (cs.getD 1 0#64 >>> if (cs.getD 3 0#64).getLsbD 0 then 40 else 48) |||
          (wd mem a0 0 <<< if (cs.getD 3 0#64).getLsbD 0 then 24 else 16) := by
    have h := (hd0w.symm.trans (heq0 rfl)).trans hexp0
    rw [eshift0, hexp0_s, eshift3, hexp0_3, hexp0_2, hp40, hp48, hk0_24, hk0_16, eprev, hpkCell.1, ← hwd0] at h
    cases hS4 : (cs.getD 4 0#64).getLsbD 0
    · cases hS3 : (cs.getD 3 0#64).getLsbD 0 <;> (rw [hS4, hS3] at h; simpa using h)
    · rw [hS4] at h; simpa using h
  have h1eq : if (cs.getD 4 0#64).getLsbD 0 then
        wd mem (cs.getD 0 0#64) (1 + if (cs.getD 2 0#64).getLsbD 0 then 1 else 0) = wd mem a0 1
      else
        wd mem (cs.getD 0 0#64) (1 + if (cs.getD 2 0#64).getLsbD 0 then 1 else 0) =
          (wd mem a0 0 >>> if (cs.getD 3 0#64).getLsbD 0 then 40 else 48) |||
          (wd mem a0 1 <<< if (cs.getD 3 0#64).getLsbD 0 then 24 else 16) := by
    have h := (hd1w.symm.trans (heq1 rfl)).trans hexp1
    rw [eshift0, hexp1_s, eshift3, hexp1_3, hexp1_2, hk0_40, hk0_48, hk1_24, hk1_16, hpkCell.1, hpkCell.2, ← hwd0, ← hwd1] at h
    cases hS4 : (cs.getD 4 0#64).getLsbD 0
    · cases hS3 : (cs.getD 3 0#64).getLsbD 0 <;> (rw [hS4, hS3] at h; simpa using h)
    · rw [hS4] at h; simpa using h
  have htailEq : V tail.id = if (cs.getD 4 0#64).getLsbD 0 then 0#64 else
      wd mem a0 1 >>> if (cs.getD 3 0#64).getLsbD 0 then 40 else 48 := by
    rw [htail, eshift0, h0, htail_s, eshift3, htail_3, htail_2, hpkCell.2, ← hwd1]
    cases (cs.getD 4 0#64).getLsbD 0
    · cases (cs.getD 3 0#64).getLsbD 0 <;> rfl
    · rfl
  by_cases h0' : V n'.id = 0#64
  · have hzero : (V n'.id).toNat = 0 := hz_iff.1 h0'
    have hn1 : a1.toNat = 1 := by omega
    have hmF : (V more.id).getLsbD 0 = false := by rw [hmore, maskOf_getLsbD_zero, h0']; rfl
    refine ⟨fun i hi => ?_, by rw [hretDone hmF, htailEq, hn1]⟩
    have hi01 : i = 0 ∨ i = 1 := by omega
    rcases hi01 with rfl | rfl
    · simpa using h0eq
    · simpa using h1eq
  · have hn'Pos : 0 < (V n'.id).toNat := by have := mt hz_iff.2 h0'; omega
    have hmT : (V more.id).getLsbD 0 = true := by rw [hmore, maskOf_getLsbD_zero, decide_eq_true_eq]; exact h0'
    obtain ⟨_, _, hcall⟩ := hnext hmT
    have hrec := hcall rfl
    have hr18 : cPkMatch.toNat = 18 := rfl
    rw [hr18, h₁₈] at hrec
    obtain ⟨hrecAll, hrecRet⟩ := hrec h0'
    simp only [vs, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      hdst', edst, hpkCell.2, ehalf, eshift3, eshift0, hpk', epk] at hrecAll hrecRet
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases hi2 : i < 2
      · have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · simpa using h0eq
        · simpa using h1eq
      · have hri := hrecAll (i - 2) (by omega)
        cases hS0 : (cs.getD 4 0#64).getLsbD 0
        · simp only [hS0, Bool.false_eq_true, ↓reduceIte] at hri ⊢
          simp only [show (1#64 : Word) = w64 1 from rfl, wd_shift] at hri
          have hdstIdx : 2 * 1 + (i - 2 + if (cs.getD 2 0#64).getLsbD 0 then 1 else 0) =
              i + if (cs.getD 2 0#64).getLsbD 0 then 1 else 0 := by omega
          rw [hdstIdx, show 2 * 1 + (i - 2) = i by omega] at hri
          by_cases hi2eq : i = 2
          · subst hi2eq; simpa [← hwd1] using hri
          · simp only [show i ≠ 0 by omega, show i - 2 ≠ 0 by omega, ↓reduceIte] at hri ⊢
            rw [show 2 * 1 + (i - 2 - 1) = i - 1 by omega] at hri
            exact hri
        · simp only [hS0, ↓reduceIte] at hri ⊢
          simp only [show (1#64 : Word) = w64 1 from rfl, wd_shift] at hri
          have hdstIdx : 2 * 1 + (i - 2 + if (cs.getD 2 0#64).getLsbD 0 then 1 else 0) =
              i + if (cs.getD 2 0#64).getLsbD 0 then 1 else 0 := by omega
          rw [hdstIdx, show 2 * 1 + (i - 2) = i by omega] at hri
          exact hri
    · cases hS0 : (cs.getD 4 0#64).getLsbD 0
      · rw [hS0] at hrecRet
        simp only [Bool.false_eq_true, ↓reduceIte] at hrecRet ⊢
        rw [hrecRet, show (1#64 : Word) = w64 1 from rfl, wd_shift,
          show 2 * 1 + (2 * (V n'.id).toNat - 1) = 2 * a1.toNat - 1 by omega]
      · rw [hS0] at hrecRet
        simpa using hrecRet

/-! ## The 10 Fixed-Size Directory TurboSHAKE12 Hash Wrappers -/

def strBytes (s : String) : List UInt8 := s.toUTF8.data.toList

def framedSegs (label : String) (parts : List (Nat × List SegW)) : List SegW :=
  let lb := strBytes label
  SegW.bytes (leBytesN 8 (BitVec.ofNat 64 lb.length) ++ lb) ::
    parts.flatMap (fun (len, segs) => SegW.bytes (leBytesN 8 (BitVec.ofNat 64 len)) :: segs)

/-- 1. `ScopedPublic` key derivation: `clamp(H("DRGNAME/SPUB/KEY/v3" || ownerPin || path))` (101 B). -/
def hashSpubKeyM (ownerPin : DW) (path : Node) (zero : Wire) : SemM Node := do
  let raw ← ts12Hash50M [.bytes (strBytes "DRGNAME/SPUB/KEY/v3"), .dw ownerPin, .node path] zero
  clampOpenDomainM raw

/-- 2. Outer `principal_pin(pk)`: `digest50_framed("bushel.id.principal.v1", [inner_50])[..32]` (88 B). -/
def hashPrincipalOuterM (inner : Node) (zero : Wire) : SemM DW :=
  ts12Hash32M (framedSegs "bushel.id.principal.v1" [(50, [.node inner])]) zero

/-- 3. Non-empty queue commitment: `H("DRGDIR/QUEUE/v3" || root || head || tail || oldestSlot)` (89 B). -/
def hashQueueHeadM (treeRoot : Node) (head tail oldestSlot zero : Wire) : SemM Node :=
  ts12Hash50M [.bytes (strBytes "DRGDIR/QUEUE/v3"), .node treeRoot, .u64 head, .u64 tail, .u64 oldestSlot] zero

/-- 4. Clock statement: `digest50_framed("DRGDIR/CLOCK/v1", [slot_8])` (39 B). -/
def hashClockM (slot zero : Wire) : SemM Node :=
  ts12Hash50M (framedSegs "DRGDIR/CLOCK/v1" [(8, [.u64 slot])]) zero

/-- 5. Record leaf: `H("DRGDIR/REC/v3" || nameKey || mode || seq || ownerPin || ctDig || blobDig || leaseExp)` (176 B). -/
def hashRecLeafM (nameKey : Node) (mode seq : Wire) (ownerPin ctDig blobDig : DW)
    (leaseExp zero : Wire) : SemM Node :=
  ts12Hash50M [.bytes (strBytes "DRGDIR/REC/v3"), .node nameKey, .byte mode, .u64 seq,
    .dw ownerPin, .dw ctDig, .dw blobDig, .u64 leaseExp] zero

/-- 6. Queue leaf: `H("DRGDIR/FORCE/v3" || enqSlot || nameKey || mode || feeNf || ownerPin || ctDig || blobDig || leaseExp || payDig)` (242 B). -/
def hashForceLeafM (enqSlot : Wire) (nameKey : Node) (mode : Wire)
    (feeNf ownerPin ctDig blobDig : DW) (leaseExp : Wire) (payDig : DW) (zero : Wire) : SemM Node :=
  ts12Hash50M [.bytes (strBytes "DRGDIR/FORCE/v3"), .u64 enqSlot, .node nameKey, .byte mode,
    .dw feeNf, .dw ownerPin, .dw ctDig, .dw blobDig, .u64 leaseExp, .dw payDig] zero

/-- 7. Refusal receipt step: `H("DRGDIR/RECEIPT/v3" || prev || enqSlot || setSlot || nameKey || feeNf || reason)` (166 B). -/
def hashReceiptM (prev : Node) (enqSlot setSlot : Wire) (nameKey : Node) (feeNf : DW)
    (reason zero : Wire) : SemM Node :=
  ts12Hash50M [.bytes (strBytes "DRGDIR/RECEIPT/v3"), .node prev, .u64 enqSlot, .u64 setSlot,
    .node nameKey, .dw feeNf, .byte reason] zero

/-- 8. Update statement: `H("DRGDIR/UPDATE/v3" || home || nameKey || seq || ownerPin || ctDig || blobDig || leaseExp)` (228 B). -/
def hashUpdateM (home nameKey : Node) (seq : Wire) (ownerPin ctDig blobDig : DW)
    (leaseExp zero : Wire) : SemM Node :=
  ts12Hash50M [.bytes (strBytes "DRGDIR/UPDATE/v3"), .node home, .node nameKey, .u64 seq,
    .dw ownerPin, .dw ctDig, .dw blobDig, .u64 leaseExp] zero

/-- 9. Edit fact digest: `digest50_framed("DRGDIR/EDIT/v1", [home, [op], stmt, evCommit_32])[..32]` (187 B). -/
def hashEditM (home : Node) (op : Wire) (stmt : Node) (evCommit : DW) (zero : Wire) : SemM DW :=
  ts12Hash32M (framedSegs "DRGDIR/EDIT/v1"
    [(50, [.node home]), (1, [.byte op]), (50, [.node stmt]), (32, [.dw evCommit])]) zero

/-- 10. Registration statement: `H("DRGDIR/REGISTER/v3" || home || toprf || nameKey || mode || ownerPin || ctDig || blobDig || leaseExp || feeNf)` (305 B). -/
def hashRegisterM (home toprf nameKey : Node) (mode : Wire) (ownerPin ctDig blobDig : DW)
    (leaseExp : Wire) (feeNf : DW) (zero : Wire) : SemM Node :=
  ts12Hash50M [.bytes (strBytes "DRGDIR/REGISTER/v3"), .node home, .node toprf, .node nameKey,
    .byte mode, .dw ownerPin, .dw ctDig, .dw blobDig, .u64 leaseExp, .dw feeNf] zero

#assert_std_axioms mlDsaIsPerm_of_bookIsPerm ts12Hash50M_bwp ts12Hash32M_bwp clampOpenDomainM_bwp
  hash397M_bwp extractStateFieldsM_bwp ts12Sponge_region ts12SpongeRuns_eq_absorb pkShiftMatch_region

end PanZk.Zkvm.SolanaSquared.DirectoryEditChild
