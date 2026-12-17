import PanZk.Passkey.Sha256Slab
import PanZk.Passkey.Sha256Words

/-! # SHA-256 of a byte string in chained `Sha256Slab` compressions

The pieces every circuit that hashes a message with `Sha256Slab` shares: byte gadgets on the
big-endian bytes of a word (`pinByteRow`, `linkByteRow`), a chain of compressions whose message
word `j` is `mIdx base j` (`chainRows`), and SHA-256 of an `L`-byte message with its padding pinned
(`hashRows`, `hashRows_sound`). Used by `PanZk.Passkey.WebAuthnSlab` and by the Solana bank hash
(`PanZk.Solana.BankSlab`).
-/

namespace PanZk.Passkey.Sha256Chain

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Emit.RealCrypto (sha256Compress shaH0)
open PanZk.Passkey.Sha256Slab PanZk.Passkey.Sha256Words
open PanZk.Zkvm.Sha256XorAnd (getD_append_left getD_append_right)

set_option autoImplicit false

/-! ## Byte gadgets -/

/-- Byte `k` of word `idx`, under the mask `m`, is `v`: `((x >> 8 (3 - k)) ∧ m) ⊕ v = 0`. -/
def byteMaskRow (idx k m v : Nat) : SlabAndRow :=
  ⟨shr idx (8 * (3 - k)), SlabLin.const (BitVec.ofNat 64 m), SlabLin.const (BitVec.ofNat 64 v)⟩

theorem byteMaskRow_bit {idx k m v : Nat} {w : Nat → BitVec 64} (hk : k < 4)
    (h : (byteMaskRow idx k m v).Sat w) (i : Nat) (hi : i < 8) (hm : m.testBit i = true) :
    (beByte (u (w idx)) k).toBitVec.getLsbD i = v.testBit i := by
  have hp := andRow_eq h
  rw [eval_const, eval_const, shr, eval_shift] at hp
  have hb := congrArg (fun x => BitVec.getLsbD x i) hp
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat] at hb
  rw [shrOp_bit _ (by omega) _ i (by omega), hm, decide_eq_true (show i < 64 by omega),
    decide_eq_true (show 8 * (3 - k) + i < 32 by omega)] at hb
  simp only [Bool.true_and, Bool.and_true] at hb
  rw [beByte_bit _ k i hk hi, u_bit _ _ (by omega)]
  exact hb.symm

theorem ff_bit (i : Nat) (hi : i < 8) : (255 : Nat).testBit i = true := by
  obtain h | h | h | h | h | h | h | h :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  all_goals (subst h; rfl)

/-- Byte `k` of word `idx` is `v`. -/
def pinByteRow (idx k : Nat) (v : UInt8) : SlabAndRow := byteMaskRow idx k 255 v.toNat

theorem pinByteRow_sound {idx k : Nat} {v : UInt8} {w : Nat → BitVec 64} (hk : k < 4)
    (h : (pinByteRow idx k v).Sat w) : beByte (u (w idx)) k = v := by
  apply u8_ext
  intro i hi
  rw [byteMaskRow_bit hk h i hi (ff_bit i hi)]
  exact BitVec.testBit_toNat v.toBitVec

/-- Byte `ka` of word `ia` is byte `kb` of word `ib`. -/
def linkByteRow (ia ka ib kb : Nat) : SlabAndRow :=
  ⟨(shr ia (8 * (3 - ka))).xor (shr ib (8 * (3 - kb))), SlabLin.const (BitVec.ofNat 64 255),
    SlabLin.zero⟩

theorem linkByteRow_sound {ia ka ib kb : Nat} {w : Nat → BitVec 64} (hka : ka < 4) (hkb : kb < 4)
    (h : (linkByteRow ia ka ib kb).Sat w) : beByte (u (w ia)) ka = beByte (u (w ib)) kb := by
  have hp := andRow_eq h
  rw [eval_zero, eval_const, eval_xor, shr, shr, eval_shift, eval_shift] at hp
  apply u8_ext
  intro i hi
  have hb := congrArg (fun x => BitVec.getLsbD x i) hp
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat] at hb
  rw [shrOp_bit _ (by omega) _ i (by omega), shrOp_bit _ (by omega) _ i (by omega), ff_bit i hi,
    decide_eq_true (show i < 64 by omega), decide_eq_true (show 8 * (3 - ka) + i < 32 by omega),
    decide_eq_true (show 8 * (3 - kb) + i < 32 by omega)] at hb
  simp only [Bool.true_and, Bool.and_true] at hb
  rw [beByte_bit _ ka i hka hi, beByte_bit _ kb i hkb hi, u_bit _ _ (by omega), u_bit _ _ (by omega)]
  revert hb
  cases (w ia).getLsbD (8 * (3 - ka) + i) <;> cases (w ib).getLsbD (8 * (3 - kb) + i) <;> simp

/-! ## A chain of compressions -/

/-- Message word `j` of the chain at `base`: word `j % 16` of region `j / 16`. -/
def mIdx (base j : Nat) : Nat := base + 936 * (j / 16) + j % 16

/-- The chaining value entering region `base + 936` is the output of region `base`. -/
def linkRows (base : Nat) : List SlabAndRow :=
  (List.range 8).map fun i => SlabAndRow.eqLin (wd (sIdx (base + 936) 0 i)) (wd (oIdx base i))

/-- `k + 1` chained compressions from `base`. -/
def chainRows (base : Nat) : Nat → List SlabAndRow
  | 0 => compressRows base
  | k + 1 => compressRows base ++ linkRows base ++ chainRows (base + 936) k

theorem block_words (base : Nat) (w : Nat → BitVec 64) (j : Nat) (hj : j < 16) :
    u (w (wIdx base j)) = (Vector.ofFn fun i : Fin 16 => u (w (mIdx base i.val)))[j] := by
  rw [Vector.getElem_ofFn]
  show u (w (wIdx base j)) = u (w (mIdx base j))
  have e : wIdx base j = mIdx base j := by
    unfold wIdx mIdx
    omega
  rw [e]

theorem chainRows_sound :
    ∀ (k base : Nat) (w : Nat → BitVec 64) (H : Vector UInt32 8),
      (∀ r ∈ chainRows base k, r.Sat w) →
      (∀ (i : Nat) (hi : i < 8), u (w (sIdx base 0 i)) = H[i]) →
      ∀ (i : Nat) (hi : i < 8),
        u (w (oIdx (base + 936 * k) i)) = (iterW (fun j => u (w (mIdx base j))) (k + 1) H)[i]
  | 0, base, w, H, h, hH => by
    intro i hi
    exact compressRows_sound base w H _ h hH (block_words base w) i hi
  | k + 1, base, w, H, h, hH => by
    intro i hi
    have hc : ∀ r ∈ compressRows base, r.Sat w := fun r hr => h r (by simp [chainRows, hr])
    have hl : ∀ r ∈ linkRows base, r.Sat w := fun r hr => h r (by simp [chainRows, hr])
    have ht : ∀ r ∈ chainRows (base + 936) k, r.Sat w := fun r hr => h r (by simp [chainRows, hr])
    have ho := compressRows_sound base w H _ hc hH (block_words base w)
    have hH' : ∀ (i : Nat) (hi : i < 8), u (w (sIdx (base + 936) 0 i)) =
        (sha256Compress H (Vector.ofFn fun i : Fin 16 => u (w (mIdx base i.val))))[i] := by
      intro i hi
      have hr := (eqLin_sat_iff w _ _).1
        (hl (SlabAndRow.eqLin (wd (sIdx (base + 936) 0 i)) (wd (oIdx base i)))
          (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
      rw [eval_word, eval_word] at hr
      rw [hr]
      exact ho i hi
    have hrec := chainRows_sound k (base + 936) w _ ht hH' i hi
    have e1 : base + 936 + 936 * k = base + 936 * (k + 1) := by omega
    have ef : (fun j => u (w (mIdx (base + 936) j))) = (fun j => u (w (mIdx base (16 + j)))) := by
      funext j
      have e : mIdx (base + 936) j = mIdx base (16 + j) := by
        unfold mIdx
        omega
      rw [e]
    rw [e1, ef] at hrec
    exact hrec

/-- The initial hash value as constants. -/
def h0L (i : Nat) : SlabLin := SlabLin.const (BitVec.ofNat 64 (vget shaH0 i).toNat)

/-- The chaining value entering region `base` is the initial hash value. -/
def initRows (base : Nat) : List SlabAndRow :=
  (List.range 8).map fun i => SlabAndRow.eqLin (wd (sIdx base 0 i)) (h0L i)

theorem initRows_sound (base : Nat) (w : Nat → BitVec 64) (h : ∀ r ∈ initRows base, r.Sat w) :
    ∀ (i : Nat) (hi : i < 8), u (w (sIdx base 0 i)) = shaH0[i] := by
  intro i hi
  have hr := (eqLin_sat_iff w _ _).1
    (h (SlabAndRow.eqLin (wd (sIdx base 0 i)) (h0L i)) (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
  rw [eval_word, h0L, eval_const] at hr
  rw [hr, u_ofNat, UInt32.ofNat_toNat]
  simp only [vget, hi, ↓reduceDIte]

/-- The `64 n` message bytes of the `n`-block chain at `base`. -/
def msgBytes (base n : Nat) (w : Nat → BitVec 64) : List UInt8 :=
  stream (fun j => u (w (mIdx base j))) (16 * n)

/-- The output chaining value of region `b`. -/
def outVec (b : Nat) (w : Nat → BitVec 64) : Vector UInt32 8 :=
  Vector.ofFn fun i : Fin 8 => u (w (oIdx b i.val))

/-- Bytes `L ..< 64 n` of the chain's message are the padding of an `L`-byte message. -/
def padRows (base n L : Nat) : List SlabAndRow :=
  (List.range (64 * n - L)).map fun q =>
    pinByteRow (mIdx base ((L + q) / 4)) ((L + q) % 4) (padByte L n (L + q))

/-- SHA-256 of an `L`-byte message in `k + 1` blocks from `base`. -/
def hashRows (base k L : Nat) : List SlabAndRow :=
  initRows base ++ chainRows base k ++ padRows base (k + 1) L

theorem msgBytes_getD (base n : Nat) (w : Nat → BitVec 64) (p : Nat) (hp : p < 64 * n) :
    (msgBytes base n w).getD p 0 = beByte (u (w (mIdx base (p / 4)))) (p % 4) := by
  rw [msgBytes, stream_getD _ _ p (by omega)]

theorem length_msgBytes (base n : Nat) (w : Nat → BitVec 64) : (msgBytes base n w).length = 64 * n := by
  rw [msgBytes, length_stream]
  omega

/-- **Soundness of the hash rows.** The first `L` message bytes hash to the chain's output. -/
theorem hashRows_sound (base k L : Nat) (w : Nat → BitVec 64) (hk : k + 1 = (L + 8) / 64 + 1)
    (h : ∀ r ∈ hashRows base k L, r.Sat w) :
    sha256 ((msgBytes base (k + 1) w).take L) = digestBytes (outVec (base + 936 * k) w) := by
  have hi := initRows_sound base w (fun r hr => h r (by simp [hashRows, hr]))
  have hc := chainRows_sound k base w shaH0 (fun r hr => h r (by simp [hashRows, hr])) hi
  have hpad : ∀ p, L ≤ p → p < 64 * (k + 1) →
      (stream (fun j => u (w (mIdx base j))) (16 * (k + 1))).getD p 0 = padByte L (k + 1) p := by
    intro p hp1 hp2
    have hrow := h (pinByteRow (mIdx base ((L + (p - L)) / 4)) ((L + (p - L)) % 4)
        (padByte L (k + 1) (L + (p - L)))) (by
      simp only [hashRows, List.mem_append]
      right
      exact List.mem_map.2 ⟨p - L, List.mem_range.2 (by omega), rfl⟩)
    have e : L + (p - L) = p := by omega
    rw [e] at hrow
    rw [stream_getD _ _ p (by omega)]
    exact pinByteRow_sound (Nat.mod_lt _ (by decide)) hrow
  rw [msgBytes, sha256_of_stream _ L (k + 1) hk hpad]
  congr 1
  apply Vector.ext
  intro i hi8
  rw [outVec, Vector.getElem_ofFn]
  exact (hc i hi8).symm

end PanZk.Passkey.Sha256Chain
