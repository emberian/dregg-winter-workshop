-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PrecompileBls
import Dreggference.Evm.AlpenglowOpening
import Dsig.Bls12381.HashToCurve

/-!
# A BLS signature of the proof-of-possession suite, checked by precompiles

`blsC` hashes a message to G2 (RFC 9380, `BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_`: `expand_message_xmd` by `0x02`, reduction
modulo the prime by `0x05`, the map by `0x11` twice, the sum by `0x0d`) and asks `0x0f` for the pairing product of
(key, hash) and (-generator, signature).

`Signed msg P S` is that check over Jaune's points: `HashesTo` reads the uniform bytes by dsig's own `expandMessageXmd` and `dstPop`, and the
points and the pairing are Jaune's, whose `0x0f` checks that the key and the signature are in their subgroups. `bls_wp`: the statements
go on only when `Signed` holds.
-/

namespace Dreggference.Evm.AlpenglowBls
open Jaune Dreggference.Evm Dreggference.Evm.Wp Dreggference.Evm.Erc8551 Dreggference.Evm.Erc8551.Gate Dreggference.Evm.AlpenglowOpening
open Dreggference.Evm.P3OrdinaryRun (toNat_append)
open Dreggference.Evm.Straight (toNat_cons')
open Dreggference.Evm.P3WideTimes (word word_length toNat_word)
open Dsig.Sha256 (sha256 beBytes)
open Dsig.Bls12381 (dstPop expandMessageXmd xorBytes xmdBlocks)
set_option autoImplicit false

/-! ## What the check says -/

/-- Element `i` of the four that a message's 256 uniform bytes give, each 64 bytes modulo the prime. -/
def uElem (msg : List UInt8) (i : Nat) : Nat := Bytes.toNat (((expandMessageXmd msg dstPop 256).drop (64 * i)).take 64) % blsPrime

/-- `H` is the message's point of G2: the sum of the two mapped points, each read from its 256 bytes as the precompiles hand it on. -/
def HashesTo (msg : List UInt8) (H : Bls12G2) : Prop :=
  ∃ q0 q1, Bytes.toExceptBls12G2 (Bls12G2.toBytes (blsMapFp2ToG2 (Bls12Fp2.mk (uElem msg 0) (uElem msg 1)))) = .ok q0 ∧
    Bytes.toExceptBls12G2 (Bls12G2.toBytes (blsMapFp2ToG2 (Bls12Fp2.mk (uElem msg 2) (uElem msg 3)))) = .ok q1 ∧
    Bytes.toExceptBls12G2 (Bls12G2.toBytes (q0 + q1)) true = .ok H

/-- The generator of G1, negated. -/
def negG1 : Bls12G1 := ⟨blsG1Generator.x, -blsG1Generator.y⟩

/-- `S` is a signature of `msg` under the key `P`: both are in their subgroups and `e(P, H(msg)) * e(-g1, S) = 1`. -/
def Signed (msg : List UInt8) (P : Bls12G1) (S : Bls12G2) : Prop :=
  P.mulBy blsCurveOrder = ⟨0, 0⟩ ∧ S.mulBy blsCurveOrder = ⟨0, 0⟩ ∧ ∃ H a b, HashesTo msg H ∧
    blsPairing H P = some a ∧ blsPairing S negG1 = some b ∧ 1 * a * b = (1 : Bls12Fp12)

/-- A pairing check that answered one, on a reduced key's bytes, the message's hash as the precompiles handed it on, the negated generator and the
signature's bytes, is a signature. -/
theorem signed_of {msg : List UInt8} {P : Bls12G1} {S a b : Bls12G2} {sig : Bytes} (hP : G1Reduced P) (hG : G1Reduced negG1)
    (ha : Bytes.toExceptBls12G2 (Bls12G2.toBytes (blsMapFp2ToG2 (Bls12Fp2.mk (uElem msg 0) (uElem msg 1)))) = .ok a)
    (hb : Bytes.toExceptBls12G2 (Bls12G2.toBytes (blsMapFp2ToG2 (Bls12Fp2.mk (uElem msg 2) (uElem msg 3)))) = .ok b)
    (h : Pairs2 (Bls12G1.toBytes P) (Bls12G2.toBytes (a + b)) (Bls12G1.toBytes negG1) sig) (hS : Bytes.toExceptBls12G2 sig true = .ok S) :
    Signed msg P S := by
  obtain ⟨P1, H, P2, S', x, y, r1, r2, r3, r4, p1, p2, p3⟩ := h
  obtain ⟨-, o1, o2, -, o3⟩ := readG1_ok r1
  obtain ⟨-, o4, o5, -, -⟩ := readG1_ok r3
  obtain rfl := o2.inj hP o1
  obtain rfl := o5.inj hG o4
  obtain rfl : S' = S := by rw [r4] at hS; exact Except.ok.inj hS
  exact ⟨o3 rfl, readG2_subgroup r4, H, x, y, ⟨a, b, ha, hb, r2⟩, p1, p2, p3⟩

/-! ## Constants -/

/-- The suite's tag. -/
def dst : List UInt8 := [66, 76, 83, 95, 83, 73, 71, 95, 66, 76, 83, 49, 50, 51, 56, 49, 71, 50, 95, 88, 77, 68, 58, 83, 72, 65, 45, 50, 53, 54, 95, 83,
  83, 87, 85, 95, 82, 79, 95, 80, 79, 80, 95]
theorem dst_eq : dstPop = dst := by decide +kernel
/-- The tag and its length. -/
def dstE : List UInt8 := dst ++ [43]

def pHi : Nat := 0x1a0111ea397fe69a4b1ba7b6434bacd7
def pLo : Nat := 0x64774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
def gxHi : Nat := 0x17f1d3a73197d7942695638c4fa9ac0f
def gxLo : Nat := 0xc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb
def gyHi : Nat := 0x114d1d6855d545a8aa7d76c8cf2e21f2
def gyLo : Nat := 0x67816aef1db507c96655b9d5caac42364e6f38ba0ecb751bad54dcd6b939c2ca

/-- The 64 bytes of a number are its two words. -/
theorem pack_words {k hi lo : Nat} (h : k = hi * 2 ^ 256 + lo) (h1 : hi < 2 ^ 256) (h2 : lo < 2 ^ 256) :
    Bytes.pack (Jaune.Nat.toBytes k) 64 = word hi ++ word lo := by
  have e : Bytes.toNat (word hi ++ word lo) = k := by
    rw [toNat_append, toNat_word h1, toNat_word h2, word_length, h]
  rw [← e]
  exact packed_toNat (by rw [List.length_append, word_length, word_length])

theorem p_words : Bytes.pack (Jaune.Nat.toBytes blsPrime) 64 = word pHi ++ word pLo := pack_words (by decide) (by decide) (by decide)

theorem negG1_words : Bls12G1.toBytes negG1 = abi [gxHi, gxLo, gyHi, gyLo] := by
  have hx : Bytes.pack (Jaune.Nat.toBytes negG1.x.val) 64 = word gxHi ++ word gxLo := pack_words (by decide) (by decide) (by decide)
  have hy : Bytes.pack (Jaune.Nat.toBytes negG1.y.val) 64 = word gyHi ++ word gyLo := pack_words (by decide) (by decide) (by decide)
  show Bytes.pack _ 64 ++ Bytes.pack _ 64 = _
  rw [hx, hy]; simp [abi]

theorem negG1_reduced : G1Reduced negG1 := by constructor <;> decide

/-! ## Exclusive or -/

theorem xor_split {k x y r s : Nat} (hr : r < 2 ^ k) (hs : s < 2 ^ k) : (x * 2 ^ k + r) ^^^ (y * 2 ^ k + s) = (x ^^^ y) * 2 ^ k + (r ^^^ s) := by
  rw [Nat.mul_comm x, Nat.mul_comm y, Nat.mul_comm (x ^^^ y)]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hs, Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hr hs)]
  split <;> simp [Nat.testBit_xor]

theorem toNat_xor : ∀ (a b : List UInt8), a.length = b.length → Bytes.toNat (xorBytes a b) = Bytes.toNat a ^^^ Bytes.toNat b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    have h : a.length = b.length := by simpa using h
    have la := Bytes.toNat_lt a
    have lb := Bytes.toNat_lt b
    rw [← h] at lb
    have lz : (xorBytes a b).length = a.length := by simp [xorBytes, h]
    show Bytes.toNat ((x ^^^ y) :: xorBytes a b) = _
    rw [toNat_cons', toNat_cons', toNat_cons', toNat_xor a b h, lz, ← h, UInt8.toNat_xor]
    rw [show (256 : Nat) ^ a.length = 2 ^ (8 * a.length) by rw [Nat.pow_mul]] at la lb ⊢
    exact (xor_split la lb).symm
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-! ## The statements -/

/-- The point in four words. -/
def pointP (a b c d : Fin 48) : Piece := .words 128 (.ofList [v a, v b, v c, v d])

/-- Block `i + 2` of `expand_message_xmd`, from the first and the one before it. -/
def xmdC (i : Nat) (prev out : Fin 48) : Cmd :=
  .raw 2 [numP 32 (.bin .xor (v 17) (v prev)), const (UInt8.ofNat (i + 2) :: dstE.take 31), const (dstE.drop 31)] [out] 11

def modC (a b x y : Fin 48) : Cmd :=
  .raw 5 [.words 96 (.ofList [64, 1, 64]), .words 64 (.ofList [v a, v b]), const [1], .words 64 (.ofList [.lit pHi, .lit pLo])] [x, y] 12

/-- The signature at the byte `sig` of the call data is `v 8`'s, `v 9`'s, ... key's on the message of the pieces `msg`: the key in the words `k0` to `k3`. -/
def blsC (msg : List Piece) (k0 k1 k2 k3 : Fin 48) (sig : Nat) : List Cmd := [
  .raw 2 ([.words 64 (.ofList [0, 0])] ++ msg ++ [const [1, 0, 0], const (dstE.take 32), const (dstE.drop 32)]) [17] 11,
  .raw 2 [head 32 17, const (1 :: dstE.take 31), const (dstE.drop 31)] [18] 11,
  xmdC 0 18 19, xmdC 1 19 20, xmdC 2 20 21, xmdC 3 21 22, xmdC 4 22 23, xmdC 5 23 24, xmdC 6 24 25,
  modC 18 19 26 27, modC 20 21 28 29, modC 22 23 30 31, modC 24 25 32 33,
  .raw 0x11 [pointP 26 27 28 29] [18, 19, 20, 21, 22, 23, 24, 25] 13,
  .raw 0x11 [pointP 30 31 32 33] [26, 27, 28, 29, 30, 31, 32, 33] 13,
  .raw 0x0d [.words 256 (.ofList [v 18, v 19, v 20, v 21, v 22, v 23, v 24, v 25]), .words 256 (.ofList [v 26, v 27, v 28, v 29, v 30, v 31, v 32, v 33])]
    [18, 19, 20, 21, 22, 23, 24, 25] 14,
  .raw 0x0f [pointP k0 k1 k2 k3, .words 256 (.ofList [v 18, v 19, v 20, v 21, v 22, v 23, v 24, v 25]),
    .words 128 (.ofList [.lit gxHi, .lit gxLo, .lit gyHi, .lit gyLo]), .data 256 (.lit sig)] [34] 15,
  .require (eq (v 34) 1) 16]

/-! ## One call at a time -/

variable {ctx : CallContext} {Z : List Nat → World → Prop} {L : List Nat}

theorem sets_v : ∀ (is : List (Fin 48)) (xs : List Nat) (σ : St), is.length = xs.length → is.Nodup →
    is.map (σ.sets is xs).v = xs ∧ ∀ j, j ∉ is → (σ.sets is xs).v j = σ.v j
  | [], [], _, _, _ => ⟨rfl, fun _ _ => rfl⟩
  | i :: is, x :: xs, σ, hl, hn => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    obtain ⟨a, b⟩ := sets_v is xs (σ.set i x) (by simpa using hl) h2
    refine ⟨?_, fun j hj => ?_⟩
    · rw [St.sets, List.map_cons, a, b i h1, set_same]
    · rw [St.sets, b j (fun e => hj (List.mem_cons_of_mem _ e)), St.set_v, ite_eq_right (fun e => hj (by rw [e]; exact List.mem_cons_self))]
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

/-- A raw call whose completion leaves the world and says `P` of the reply words. -/
theorem raw_last {to : Nat} {ps : List Piece} {out : List (Fin 48)} {err : Nat} {Q : St → Prop} {σ : St} {P : List Nat → Prop}
    (S : List Nat) (hS : ∀ i ∈ out, i.val ∈ S) (hn : out.Nodup)
    (step : ∀ w' outs, outs.length = out.length → Ran ctx true σ.w w' to 0 (rawInput ctx σ ps) outs → w' = σ.w ∧ P outs)
    (h : ∀ τ, Same S σ τ → P (out.map τ.v) → Q τ) : wp ctx Z True (.raw to ps out err) Q σ := by
  refine ⟨trivial, fun w' outs hl ran => ?_⟩
  obtain ⟨rfl, hp⟩ := step w' outs hl ran
  obtain ⟨a, b⟩ := sets_v out outs { σ with w := σ.w } hl.symm hn
  refine h _ ⟨sets_w _ _ _, fun i hi => b i fun e => hi (hS i e)⟩ ?_
  rw [a]; exact hp

theorem raw_wp {to : Nat} {ps : List Piece} {out : List (Fin 48)} {err : Nat} {d : Cmd} {Q : St → Prop} {σ : St} {P : List Nat → Prop}
    (S : List Nat) (hS : ∀ i ∈ out, i.val ∈ S) (hn : out.Nodup)
    (step : ∀ w' outs, outs.length = out.length → Ran ctx true σ.w w' to 0 (rawInput ctx σ ps) outs → w' = σ.w ∧ P outs)
    (h : ∀ τ, Same S σ τ → P (out.map τ.v) → wp ctx Z True d Q τ) : wp ctx Z True (.seq (.raw to ps out err) d) Q σ :=
  wp_seq (raw_last S hS hn step h)

theorem words_ev {σ : St} {n : Nat} {l : List (Fin 48)} (hn : n = 32 * l.length) :
    (Piece.words n (.ofList (l.map v))).ev ctx σ = abi (l.map σ.v) := by
  have e : ∀ l : List (Fin 48), (Args.ofList (l.map v)).ev ctx σ = l.map σ.v := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => exact congrArg (σ.v i :: ·) ih
  rw [Piece.ev, e, List.take_of_length_le (by rw [abi_length, List.length_map, hn])]

theorem words2 (σ : St) (a b : Fin 48) : (Piece.words 64 (.ofList [v a, v b])).ev ctx σ = abi [σ.v a, σ.v b] := words_ev (l := [a, b]) rfl
theorem words4 (σ : St) (a b c d : Fin 48) : (Piece.words 128 (.ofList [v a, v b, v c, v d])).ev ctx σ = abi [σ.v a, σ.v b, σ.v c, σ.v d] :=
  words_ev (l := [a, b, c, d]) rfl
theorem words8 (σ : St) (a b c d e f g h : Fin 48) : (Piece.words 256 (.ofList [v a, v b, v c, v d, v e, v f, v g, v h])).ev ctx σ =
    abi [σ.v a, σ.v b, σ.v c, σ.v d, σ.v e, σ.v f, σ.v g, σ.v h] := words_ev (l := [a, b, c, d, e, f, g, h]) rfl

/-! ## `expand_message_xmd` -/

def b0 (msg : List UInt8) : List UInt8 := sha256 (List.replicate 64 0 ++ msg ++ [1, 0] ++ [0] ++ dstE)
/-- Block `i + 1`. -/
def blk (msg : List UInt8) : Nat → List UInt8
  | 0 => sha256 (b0 msg ++ [1] ++ dstE)
  | i + 1 => sha256 (xorBytes (b0 msg) (blk msg i) ++ [UInt8.ofNat (i + 2)] ++ dstE)

theorem blk_length (msg : List UInt8) (i : Nat) : (blk msg i).length = 32 := by
  cases i <;> exact Solana.AlpenglowBlock.sha256_length _

theorem expand_eq (msg : List UInt8) : expandMessageXmd msg dstPop 256 =
    (blk msg 0 ++ blk msg 1) ++ ((blk msg 2 ++ blk msg 3) ++ ((blk msg 4 ++ blk msg 5) ++ (blk msg 6 ++ blk msg 7))) := by
  have e : expandMessageXmd msg dst 256 = (blk msg 0 ++ blk msg 1 ++ blk msg 2 ++ blk msg 3 ++ blk msg 4 ++ blk msg 5 ++ blk msg 6 ++ blk msg 7).take 256 := rfl
  rw [dst_eq, e, List.take_of_length_le (by simp only [List.length_append, blk_length]; decide)]
  simp only [List.append_assoc]

theorem elem_eq (msg : List UInt8) (i : Nat) (hi : i < 4) :
    ((expandMessageXmd msg dstPop 256).drop (64 * i)).take 64 = blk msg (2 * i) ++ blk msg (2 * i + 1) := by
  have l : ∀ j, (blk msg j ++ blk msg (j + 1)).length = 64 := fun j => by rw [List.length_append, blk_length, blk_length]
  rw [expand_eq]
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · rw [Nat.mul_zero, List.drop_zero, List.take_left' (l 0)]
  · rw [List.drop_left' (l 0), List.take_left' (l 2)]
  · rw [show 64 * 2 = 64 + 64 from rfl, ← List.drop_drop, List.drop_left' (l 0), List.drop_left' (l 2), List.take_left' (l 4)]
  · rw [show 64 * 3 = 64 + (64 + 64) from rfl, ← List.drop_drop, List.drop_left' (l 0), ← List.drop_drop, List.drop_left' (l 2), List.drop_left' (l 4),
      List.take_of_length_le (Nat.le_of_eq (l 6))]

theorem xmd_wp {msg : List UInt8} {i : Nat} {prev out : Fin 48} {d : Cmd} {Q : St → Prop} {σ : St} (nat : Natives ctx L σ.w) (h2 : 2 ∈ L)
    (h17 : σ.v 17 = Bytes.toNat (b0 msg)) (hp : σ.v prev = Bytes.toNat (blk msg i))
    (h : wp ctx Z True d Q (σ.set out (Bytes.toNat (blk msg (i + 1))))) : wp ctx Z True (.seq (xmdC i prev out) d) Q σ := by
  have l0 : (b0 msg).length = 32 := Solana.AlpenglowBlock.sha256_length _
  have lx : (xorBytes (b0 msg) (blk msg i)).length = 32 := by simp [xorBytes, l0, blk_length]
  have ex : (Exp.bin .xor (v 17) (v prev)).ev ctx σ = Bytes.toNat (xorBytes (b0 msg) (blk msg i)) := by
    rw [toNat_xor _ _ (by rw [l0, blk_length]), ← h17, ← hp]; rfl
  refine sha_wp (b := xorBytes (b0 msg) (blk msg i) ++ [UInt8.ofNat (i + 2)] ++ dstE) nat h2 ?_ (by
    simp only [List.length_append, lx, List.length_cons, List.length_nil]; decide) h
  rw [raw_cons, raw_cons, raw_cons, raw_nil, numP_ev lx (by decide) ex, const_ev (by simp [dstE, dst]), const_ev (by decide), List.append_nil,
    List.append_assoc]
  rfl

theorem mod_wp {a b x y : Fin 48} (hxy : x ≠ y) {A B : List UInt8} (hA : A.length = 32) (hB : B.length = 32) {d : Cmd} {Q : St → Prop} {σ : St}
    (nat : Natives ctx L σ.w) (h5 : 5 ∈ L) (ha : σ.v a = Bytes.toNat A) (hb : σ.v b = Bytes.toNat B) (S : List Nat) (hx : x.val ∈ S) (hy : y.val ∈ S)
    (h : ∀ τ, Same S σ τ → abi [τ.v x, τ.v y] = Bytes.pack (Jaune.Nat.toBytes (Bytes.toNat (A ++ B) % blsPrime)) 64 → wp ctx Z True d Q τ) :
    wp ctx Z True (.seq (modC a b x y) d) Q σ := by
  have hin : rawInput ctx σ [.words 96 (.ofList [64, 1, 64]), .words 64 (.ofList [v a, v b]), const [1], .words 64 (.ofList [.lit pHi, .lit pLo])] =
      modInput (A ++ B) := by
    rw [raw_cons, raw_cons, raw_cons, raw_cons, raw_nil, words2, const_ev (by decide), modInput, p_words]
    have w1 : (Piece.words 96 (.ofList [64, 1, 64])).ev ctx σ = abi [64, 1, 64] := List.take_of_length_le (Nat.le_of_eq (abi_length _))
    have w2 : (Piece.words 64 (.ofList [.lit pHi, .lit pLo])).ev ctx σ = word pHi ++ word pLo := by
      have : (Piece.words 64 (.ofList [.lit pHi, .lit pLo])).ev ctx σ = (abi [pHi % 2 ^ 256, pLo % 2 ^ 256]).take 64 := rfl
      rw [this, Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by decide), List.take_of_length_le (Nat.le_of_eq (show _ = 64 from abi_length _))]
      simp [abi]
    have w3 : abi [σ.v a, σ.v b] = A ++ B := by
      simp only [abi, List.flatMap_cons, List.flatMap_nil, List.append_nil, ha, hb, word_toNat hA, word_toNat hB]
    rw [w1, w2, w3]; simp only [List.append_assoc, List.append_nil]
  refine raw_wp S (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro i (rfl | rfl) <;> assumption) (by simpa using hxy)
    (P := fun outs => abi outs = Bytes.pack (Jaune.Nat.toBytes (Bytes.toNat (A ++ B) % blsPrime)) 64) (fun w' outs hl ran => ?_) h
  rw [hin] at ran
  exact ran.modP nat h5 hl (by rw [List.length_append, hA, hB])

theorem packed_lt (n : Nat) : n % blsPrime < 256 ^ 64 := Nat.lt_trans (Nat.mod_lt _ (by decide)) blsPrime_lt

theorem map_wp {a b c e : Fin 48} {out : List (Fin 48)} (ho : out.length = 8) (hn : out.Nodup) {x y : Nat} (hx : x < 256 ^ 64) (hy : y < 256 ^ 64)
    {d : Cmd} {Q : St → Prop} {σ : St}
    (nat : Natives ctx L σ.w) (h17 : 0x11 ∈ L) (h1 : abi [σ.v a, σ.v b] = Bytes.pack (Jaune.Nat.toBytes x) 64)
    (h2 : abi [σ.v c, σ.v e] = Bytes.pack (Jaune.Nat.toBytes y) 64) (S : List Nat) (hS : ∀ i ∈ out, i.val ∈ S)
    (h : ∀ τ, Same S σ τ → abi (out.map τ.v) = Bls12G2.toBytes (blsMapFp2ToG2 (Bls12Fp2.mk x y)) → wp ctx Z True d Q τ) :
    wp ctx Z True (.seq (.raw 0x11 [pointP a b c e] out 13) d) Q σ := by
  have hin : rawInput ctx σ [pointP a b c e] = Bytes.pack (Jaune.Nat.toBytes x) 64 ++ Bytes.pack (Jaune.Nat.toBytes y) 64 := by
    rw [raw_cons, raw_nil, List.append_nil, pointP, words4, ← h1, ← h2]
    simp [abi]
  refine raw_wp S hS hn (P := fun outs => abi outs = Bls12G2.toBytes (blsMapFp2ToG2 (Bls12Fp2.mk x y))) (fun w' outs hl ran => ?_) h
  rw [hin] at ran
  have := ran.mapG2 nat h17 (hl.trans ho) (by rw [List.length_append, pack_length, pack_length])
  rwa [List.take_left' (pack_length _ _), List.drop_left' (pack_length _ _), toNat_packed hx, toNat_packed hy] at this

/-- The words the check writes. -/
def blsVars : List Nat := [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34]

/-- The addresses the check calls. -/
def blsPre : List Nat := [2, 5, 0x0b, 0x0d, 0x0f, 0x11]

/-- **Going on past the check, the call data's signature is one of the message under the key.** -/
theorem bls_wp {msg : List Piece} {m : List UInt8} {k0 k1 k2 k3 : Fin 48} {sig : Nat} (hsig : sig < 2 ^ 256) {P : Bls12G1} {d : Cmd} {Q : St → Prop} {σ : St}
    (nat : Natives ctx blsPre σ.w) (hm : rawInput ctx σ msg = m) (ml : m.length < 2 ^ 32) (hP : G1Reduced P)
    (hk : abi [σ.v k0, σ.v k1, σ.v k2, σ.v k3] = Bls12G1.toBytes P)
    (k17 : k0.val < 17 ∧ k1.val < 17 ∧ k2.val < 17 ∧ k3.val < 17)
    (h : ∀ τ S, Same blsVars σ τ → Bytes.toExceptBls12G2 (cdRange ctx sig 256) true = .ok S → Signed m P S → wp ctx Z True d Q τ) :
    wp ctx Z True ((blsC msg k0 k1 k2 k3 sig).foldr .seq d) Q σ := by
  have h2 : 2 ∈ blsPre := by decide
  have h5 : 5 ∈ blsPre := by decide
  simp only [blsC, List.foldr_cons, List.foldr_nil]
  have raw_append : ∀ (a b : List Piece), rawInput ctx σ (a ++ b) = rawInput ctx σ a ++ rawInput ctx σ b := fun a b => List.flatMap_append
  refine sha_wp (b := List.replicate 64 0 ++ m ++ [1, 0] ++ [0] ++ dstE) nat h2 ?_ (by
    simp only [List.length_append, List.length_replicate]; simp only [show dstE.length = 44 from rfl, List.length_cons, List.length_nil]; omega) ?_
  · have z : (Piece.words 64 (.ofList [0, 0])).ev ctx σ = List.replicate 64 0 := by
      show (abi [0 % 2 ^ 256, 0 % 2 ^ 256]).take 64 = _
      decide
    rw [raw_append, raw_append, hm, raw_cons, raw_nil, z, raw_cons, raw_cons, raw_cons, raw_nil, const_ev (by decide), const_ev (by decide), const_ev (by decide)]
    have : dstE = dstE.take 32 ++ dstE.drop 32 := (List.take_append_drop 32 _).symm
    conv => rhs; rw [this]
    simp only [List.append_assoc, List.append_nil, List.cons_append, List.nil_append]
  rw [show shaN (List.replicate 64 0 ++ m ++ [1, 0] ++ [0] ++ dstE) = Bytes.toNat (b0 m) from rfl]
  have l0 : (b0 m).length = 32 := Solana.AlpenglowBlock.sha256_length _
  refine sha_wp (b := b0 m ++ [1] ++ dstE) nat h2 ?_ (by rw [List.length_append, List.length_append, l0]; decide) ?_
  · rw [raw_cons, raw_cons, raw_cons, raw_nil, head_ev 32 l0 (set_same _ _ _), const_ev (by decide), const_ev (by decide), List.append_nil,
      List.take_of_length_le (Nat.le_of_eq l0), List.append_assoc]
    rfl
  rw [show shaN (b0 m ++ [1] ++ dstE) = Bytes.toNat (blk m 0) from rfl]
  refine xmd_wp (msg := m) (i := 0) nat h2 (by simp) (by simp) ?_
  refine xmd_wp (msg := m) (i := 1) nat h2 (by simp) (by simp) ?_
  refine xmd_wp (msg := m) (i := 2) nat h2 (by simp) (by simp) ?_
  refine xmd_wp (msg := m) (i := 3) nat h2 (by simp) (by simp) ?_
  refine xmd_wp (msg := m) (i := 4) nat h2 (by simp) (by simp) ?_
  refine xmd_wp (msg := m) (i := 5) nat h2 (by simp) (by simp) ?_
  refine xmd_wp (msg := m) (i := 6) nat h2 (by simp) (by simp) ?_
  generalize hυ : (((((((((σ.set 17 (Bytes.toNat (b0 m))).set 18 (Bytes.toNat (blk m 0))).set 19 (Bytes.toNat (blk m (0 + 1)))).set 20 (Bytes.toNat (blk m (1 + 1)))).set
    21 (Bytes.toNat (blk m (2 + 1)))).set 22 (Bytes.toNat (blk m (3 + 1)))).set 23 (Bytes.toNat (blk m (4 + 1)))).set 24 (Bytes.toNat (blk m (5 + 1)))).set 25
    (Bytes.toNat (blk m (6 + 1)))) = υ
  have sυ : Same blsVars σ υ := by
    rw [← hυ]
    exact ((((((((Same.refl _ _).set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).set (by decide) _).set
      (by decide) _ |>.set (by decide) _
  have u : υ.v 18 = Bytes.toNat (blk m 0) ∧ υ.v 19 = Bytes.toNat (blk m 1) ∧ υ.v 20 = Bytes.toNat (blk m 2) ∧ υ.v 21 = Bytes.toNat (blk m 3) ∧
      υ.v 22 = Bytes.toNat (blk m 4) ∧ υ.v 23 = Bytes.toNat (blk m 5) ∧ υ.v 24 = Bytes.toNat (blk m 6) ∧ υ.v 25 = Bytes.toNat (blk m 7) := by
    rw [← hυ]; simp
  clear hυ
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ := u
  have bl := blk_length m
  have el : ∀ i, i < 4 → Bytes.toNat (blk m (2 * i) ++ blk m (2 * i + 1)) % blsPrime = uElem m i := fun i hi => by rw [uElem, elem_eq m i hi]
  refine mod_wp (S := [26, 27]) (by decide) (bl 0) (bl 1) (by rw [sυ.1]; exact nat) h5 u0 u1 (by decide) (by decide) fun τ1 s1 e1 => ?_
  have t1 : Same blsVars σ τ1 := sυ.trans (s1.mono (by decide)) fun _ h => h
  refine mod_wp (S := [28, 29]) (by decide) (bl 2) (bl 3) (by rw [t1.1]; exact nat) h5 ((s1.2 20 (by decide)).trans u2) ((s1.2 21 (by decide)).trans u3) (by decide)
    (by decide) fun τ2 s2 e2 => ?_
  have t2 : Same blsVars σ τ2 := t1.trans (s2.mono (by decide)) fun _ h => h
  refine mod_wp (S := [30, 31]) (by decide) (bl 4) (bl 5) (by rw [t2.1]; exact nat) h5 ((s2.2 22 (by decide)).trans ((s1.2 22 (by decide)).trans u4))
    ((s2.2 23 (by decide)).trans ((s1.2 23 (by decide)).trans u5)) (by decide) (by decide) fun τ3 s3 e3 => ?_
  have t3 : Same blsVars σ τ3 := t2.trans (s3.mono (by decide)) fun _ h => h
  refine mod_wp (S := [32, 33]) (by decide) (bl 6) (bl 7) (by rw [t3.1]; exact nat) h5
    ((s3.2 24 (by decide)).trans ((s2.2 24 (by decide)).trans ((s1.2 24 (by decide)).trans u6)))
    ((s3.2 25 (by decide)).trans ((s2.2 25 (by decide)).trans ((s1.2 25 (by decide)).trans u7))) (by decide) (by decide) fun τ4 s4 e4 => ?_
  have t4 : Same blsVars σ τ4 := t3.trans (s4.mono (by decide)) fun _ h => h
  rw [el 0 (by decide)] at e1
  rw [el 1 (by decide)] at e2
  rw [el 2 (by decide)] at e3
  rw [el 3 (by decide)] at e4
  have e1 : abi [τ4.v 26, τ4.v 27] = Bytes.pack (Jaune.Nat.toBytes (uElem m 0)) 64 := by
    rw [s4.2 26 (by decide), s3.2 26 (by decide), s2.2 26 (by decide), s4.2 27 (by decide), s3.2 27 (by decide), s2.2 27 (by decide)]; exact e1
  have e2 : abi [τ4.v 28, τ4.v 29] = Bytes.pack (Jaune.Nat.toBytes (uElem m 1)) 64 := by
    rw [s4.2 28 (by decide), s3.2 28 (by decide), s4.2 29 (by decide), s3.2 29 (by decide)]; exact e2
  have e3 : abi [τ4.v 30, τ4.v 31] = Bytes.pack (Jaune.Nat.toBytes (uElem m 2)) 64 := by rw [s4.2 30 (by decide), s4.2 31 (by decide)]; exact e3
  refine map_wp (x := uElem m 0) (y := uElem m 1) (S := [18, 19, 20, 21, 22, 23, 24, 25]) rfl (by decide) (packed_lt _) (packed_lt _) (by rw [t4.1]; exact nat) (by decide) e1 e2 (by decide) fun τ5 s5 q0 => ?_
  have t5 : Same blsVars σ τ5 := t4.trans (s5.mono (by decide)) fun _ h => h
  refine map_wp (x := uElem m 2) (y := uElem m 3) (S := [26, 27, 28, 29, 30, 31, 32, 33]) rfl (by decide) (packed_lt _) (packed_lt _) (by rw [t5.1]; exact nat) (by decide)
    (by rw [s5.2 30 (by decide), s5.2 31 (by decide)]; exact e3) (by rw [s5.2 32 (by decide), s5.2 33 (by decide)]; exact e4) (by decide) fun τ6 s6 q1 => ?_
  have t6 : Same blsVars σ τ6 := t5.trans (s6.mono (by decide)) fun _ h => h
  have q0 : abi ([18, 19, 20, 21, 22, 23, 24, 25].map τ6.v) = Bls12G2.toBytes (blsMapFp2ToG2 (Bls12Fp2.mk (uElem m 0) (uElem m 1))) := by
    rw [← q0]; congr 1
    exact List.map_congr_left fun i hi => s6.2 i (by revert i; decide)
  have q0' : abi [τ6.v 18, τ6.v 19, τ6.v 20, τ6.v 21, τ6.v 22, τ6.v 23, τ6.v 24, τ6.v 25] = _ := q0
  have q1' : abi [τ6.v 26, τ6.v 27, τ6.v 28, τ6.v 29, τ6.v 30, τ6.v 31, τ6.v 32, τ6.v 33] = _ := q1
  -- the sum
  refine raw_wp blsVars (by decide) (by decide) (P := fun outs => ∃ a b, Bytes.toExceptBls12G2 (Bls12G2.toBytes (blsMapFp2ToG2 (Bls12Fp2.mk (uElem m 0) (uElem m 1)))) = .ok a ∧
    Bytes.toExceptBls12G2 (Bls12G2.toBytes (blsMapFp2ToG2 (Bls12Fp2.mk (uElem m 2) (uElem m 3)))) = .ok b ∧ abi outs = Bls12G2.toBytes (a + b)) (fun w' outs hl ran => ?_)
    fun τ7 s7 ⟨a, b, ha, hb, hs⟩ => ?_
  · rw [raw_cons, raw_cons, raw_nil, List.append_nil, words8, words8, q0', q1'] at ran
    have := ran.g2Add (l := blsPre) (by rw [t6.1]; exact nat) (by decide) hl (by rw [List.length_append, g2_length, g2_length])
    rwa [List.take_left' (g2_length _), List.drop_left' (g2_length _)] at this
  have t7 : Same blsVars σ τ7 := t6.trans s7 fun _ h => h
  -- the pairing
  have kv : ∀ i : Fin 48, i.val < 17 → τ7.v i = σ.v i := fun i hi => t7.2 i (by
    simp only [blsVars, List.mem_cons, List.not_mem_nil, or_false]; omega)
  refine raw_wp blsVars (by decide) (by decide) (P := fun outs => outs = [1] → Pairs2 (Bls12G1.toBytes P) (Bls12G2.toBytes (a + b)) (Bls12G1.toBytes negG1) (cdRange ctx sig 256))
    (fun w' outs hl ran => ?_) fun τ8 s8 hp => ?_
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
    have hs' : abi [τ7.v 18, τ7.v 19, τ7.v 20, τ7.v 21, τ7.v 22, τ7.v 23, τ7.v 24, τ7.v 25] = Bls12G2.toBytes (a + b) := hs
    have c1 : (Piece.words 128 (.ofList [.lit gxHi, .lit gxLo, .lit gyHi, .lit gyLo])).ev ctx τ7 = Bls12G1.toBytes negG1 := by
      have : (Piece.words 128 (.ofList [.lit gxHi, .lit gxLo, .lit gyHi, .lit gyLo])).ev ctx τ7 =
        (abi [gxHi % 2 ^ 256, gxLo % 2 ^ 256, gyHi % 2 ^ 256, gyLo % 2 ^ 256]).take 128 := rfl
      rw [this, Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by decide),
        List.take_of_length_le (Nat.le_of_eq (show _ = 128 from abi_length _)), negG1_words]
    rw [raw_cons, raw_cons, raw_cons, raw_cons, raw_nil, List.append_nil, pointP, words4, words8, hs', c1, data_ev 256 (show (Exp.lit sig).ev ctx τ7 = sig from Nat.mod_eq_of_lt hsig)] at ran
    have hk' : abi [τ7.v k0, τ7.v k1, τ7.v k2, τ7.v k3] = Bls12G1.toBytes P := by
      simp only [kv k0 k17.1, kv k1 k17.2.1, kv k2 k17.2.2.1, kv k3 k17.2.2.2]; exact hk
    rw [hk'] at ran
    have nat7 : Natives ctx blsPre τ7.w := by rw [t7.1]; exact nat
    have len : (Bls12G1.toBytes P ++ (Bls12G2.toBytes (a + b) ++ (Bls12G1.toBytes negG1 ++ cdRange ctx sig 256))).length = 768 := by
      simp only [List.length_append, g1_length, g2_length, cdRange_length]
    refine ⟨(ran.native nat7.stateGas (by omega) (by simp) (nat7.plain _ (by decide)) (nat7.active _ (by decide))).choose_spec.choose_spec.choose_spec.2.1, fun e => ?_⟩
    obtain rfl : x = 1 := (List.cons.inj e).1
    have := (ran.pairing2 nat7 (by decide) len rfl).2
    rw [List.take_left' (g1_length _), List.drop_left' (g1_length _), List.take_left' (g2_length _), show (384 : Nat) = 128 + 256 from rfl, ← List.drop_drop,
      List.drop_left' (g1_length _), List.drop_left' (g2_length _), List.take_left' (g1_length _), show (512 : Nat) = 128 + (256 + 128) from rfl, ← List.drop_drop,
      List.drop_left' (g1_length _), ← List.drop_drop, List.drop_left' (g2_length _), List.drop_left' (g1_length _)] at this
    exact this
  refine wp_req (fun _ => trivial) fun c => ?_
  have c : τ8.v 34 = 1 := bit_ne.mp c
  have pr := hp (by simp [c])
  obtain ⟨S, hS⟩ : ∃ S, Bytes.toExceptBls12G2 (cdRange ctx sig 256) true = .ok S := by
    obtain ⟨_, _, _, S, _, _, _, _, _, r4, _⟩ := pr
    exact ⟨S, r4⟩
  exact h τ8 S (t7.trans s8 fun _ h => h) hS (signed_of hP negG1_reduced ha hb pr hS)

#assert_std_axioms bls_wp

end Dreggference.Evm.AlpenglowBls
