-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsTreePack
import PanZk.Zkvm.PublicHttpsBytes

/-! # The ciphertext delimiter in region 26

The loop reads eight words and uses zero for a ninth. That ninth word
carries the delimiter when the chunk occupies all 64 bytes.
-/
namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Tree

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word w64)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SolanaSquared.KvLeg (bwp_forIn_range)
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook
open PanZk.WitnessedCall (Bytes toU8 leBytes wordBytes)
open PanZk.WitnessedCall.Text (streamBytes streamBytes_add streamBytes_next)
open PanZk.WitnessedCall.RecordBook (leBytes_zero bytesOfWords leBytes_length cellBytes16)

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

private theorem insertOne {x : Word} {b : Nat} (hb : b < 8) (hx : x.toNat < 256^b) :
    wordBytes (x ^^^ (1#64 <<< (8*b))) =
      leBytes b x.toNat ++ [1] ++ List.replicate (7-b) 0 := by
  have lt : x.toNat + 256^b < 256^(b+1) := by
    rw [Nat.pow_succ]; omega
  have small : x.toNat + 256^b < 2^64 :=
    Nat.lt_of_lt_of_le lt (show 256^(b+1) ≤ 256^8 from Nat.pow_le_pow_right (by decide) hb)
  have val : (x ^^^ (1#64 <<< (8*b))).toNat = x.toNat + 256^b := by
    rw [lowXor hx, w64, BitVec.toNat_ofNat, show (1#64).toNat = 1 from rfl, Nat.mul_one,
      Nat.mod_eq_of_lt small]
  rw [zeroTail (b := b+1) (by rw [val]; exact lt) (by omega), val,
    show 8 - (b+1) = 7-b by omega, show [1] = leBytes 1 1 from rfl, joinBytes _ _ _ _ hx, Nat.mul_one]

private def Progress (k j : Nat) (a b : Bytes) : Prop :=
  if j ≤ k/8 then b = a else
    ∃ raw : Bytes, raw.length = k ∧ a = raw ++ List.replicate (8*j-k) 0 ∧
      b = raw ++ [1] ++ List.replicate (8*j-k-1) 0

/-- At the delimiter word the guarded bound recovers the entire raw
prefix and shows that the xor writes one immediately after its end. -/
private theorem atDelimiter {k j : Nat} {a : Bytes} {x : Word} (l : a.length = 8*j)
    (last : j = k/8) (bound : x.toNat < 256^(k%8)) :
    Progress k (j+1) (a ++ wordBytes x)
      (a ++ wordBytes (x ^^^ (1#64 <<< (8*(k%8))))) := by
  rw [Progress, ite_eq_right (by omega), insertOne (by omega) bound]
  refine ⟨a ++ leBytes (k%8) x.toNat, by rw [List.length_append, leBytes_length]; omega, ?_, ?_⟩
  · rw [zeroTail bound (by omega), List.append_assoc, show 8*(j+1)-k = 8-k%8 by omega]
  · simp only [List.append_assoc, show 8*(j+1)-k-1 = 7-k%8 by omega]

private theorem progress {k j : Nat} {a b : Bytes} {x : Word} (l : a.length = 8*j)
    (h : Progress k j a b)
    (hl : j = k/8 → x.toNat < 256^(k%8)) (ha : k/8 < j → x = 0#64) :
    Progress k (j+1) (a ++ wordBytes x)
      (b ++ wordBytes (x ^^^ (if j = k/8 then 1#64 <<< (8*(k%8)) else 0#64))) := by
  unfold Progress at h
  by_cases before : j < k/8
  · rw [ite_eq_left (by omega)] at h
    rw [Progress, ite_eq_left (by omega), ite_eq_right (by omega), BitVec.xor_zero, h]
  by_cases last : j = k/8
  · rw [ite_eq_left (by omega)] at h
    rw [ite_eq_left last, h]
    exact atDelimiter l last (hl last)
  rw [ite_eq_right (by omega)] at h
  obtain ⟨raw, rlen, ra, rb⟩ := h
  rw [Progress, ite_eq_right (by omega), ite_eq_right last, BitVec.xor_zero, ha (by omega),
    wordBytes, BitVec.toNat_zero, leBytes_zero, ra, rb]
  refine ⟨raw,rlen,?_,?_⟩ <;>
    rw [List.append_assoc, List.replicate_append_replicate] <;> congr 2 <;> omega

private theorem wordView (m : Heap) (p : Word) (k : Nat) :
    bytesOfWords ((List.range (2*k)).map (wd m p)) = streamBytes m p 0 (16*k) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1) = 2 + 2*k by omega, List.range_add, List.map_append, List.map_map,
      show 16*(k+1) = 16+16*k by omega, streamBytes_add, Nat.zero_add, cellBytes16, streamBytes_next]
    have ma : ((List.range (2*k)).map (wd m p ∘ (2 + ·))) =
        ((List.range (2*k)).map (wd m (p+1#64))) := by
      apply List.map_congr_left
      intro i _
      exact (wd_shift m p 1 i).symm
    rw [ma, ← ih]
    have pair : (List.range 2).map (wd m p) = [(m p).1,(m p).2] := by
      change [wd m p 0, wd m p 1] = _
      simp [wd,w64]
    rw [pair]
    simp [bytesOfWords]

private theorem finishChunk {m : Heap} {p : Word} {k : Nat} {ws : List Word}
    (hk : k ≤ 64)
    (h : Progress k 9 (bytesOfWords (((List.range 8).map (wd m p)) ++ [0#64])) (bytesOfWords ws)) :
    streamBytes m p 0 64 = streamBytes m p 0 k ++ List.replicate (64-k) 0 ∧
    bytesOfWords ws = streamBytes m p 0 k ++ [1] ++ List.replicate (71-k) 0 := by
  rw [Progress, ite_eq_right (by omega)] at h
  obtain ⟨raw, len, pad, enc'⟩ := h
  have a : bytesOfWords (((List.range 8).map (wd m p)) ++ [0#64]) =
      streamBytes m p 0 64 ++ wordBytes 0#64 := by
    rw [← wordView m p 4]
    simp [bytesOfWords]
  rw [a] at pad
  have size : (streamBytes m p 0 64).length = 64 := by simp [streamBytes]
  have prefixEq : streamBytes m p 0 k = raw := by
    have eq := congrArg (List.take k) pad
    rw [List.take_append_of_le_length (by omega), List.take_left' len] at eq
    have s : streamBytes m p 0 64 = streamBytes m p 0 k ++ streamBytes m p k (64-k) := by
      simpa only [Nat.zero_add, Nat.add_sub_of_le hk] using streamBytes_add m p 0 k (64-k)
    rw [s, List.take_left' (by simp [streamBytes])] at eq
    exact eq
  rw [prefixEq, enc', show 8*9-k-1 = 71-k by omega]
  exact ⟨by
    have eq := congrArg (List.take 64) pad
    rw [List.take_left' size, List.take_append, List.take_of_length_le (by omega),
      List.take_replicate, len, Nat.min_eq_left (by omega)] at eq
    exact eq, rfl⟩

private theorem chunkPad {x : Word} {k : Nat} (h : x = 1#64 <<< (8 * (k%8))) :
    x.toNat = 256^(k%8) := by
  rw [h, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl,
    Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), Nat.pow_mul]

theorem chunk_bwp {m : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gv : Bool} {n : Nat} {es : ESt}
    {p b : U} (hp : p.id < n) (hb : b.id < n) :
    SemBWP m sp C V g gv n es (chunkWords p b) (fun ws n' _ =>
      n ≤ n' ∧ Below ws n' ∧ (gv = true → (V b.id).toNat ≤ 64 →
        let k := (V b.id).toNat
        streamBytes m (V p.id) 0 64 = streamBytes m (V p.id) 0 k ++ List.replicate (64-k) 0 ∧
        bytesOfWords (vs V ws) = streamBytes m (V p.id) 0 k ++ [1] ++ List.replicate (71-k) 0)) := by
  unfold chunkWords lit
  mstep zero h0
  mstep one h1
  mstep count hc
  refine (bwp_lowW (by decide) (by widx)).step ?_
  intro tail _ _ _ ⟨_, _, ht⟩
  mstep shift hs
  refine (bwp_powW 6 0 (by widx) (by widx) (by decide)).step ?_
  intro pad _ _ _ ⟨_, _, hpad⟩
  refine (bwp_cellsW (by widx) 4 0 (Nat.le_refl _)).step ?_
  intro data n' _ _ ⟨_, bd, ld, vd⟩
  let k := (V b.id).toNat
  let input := vs V data ++ [0#64]
  have len : input.length = 9 := by simp [input, vs_length, ld]
  have countEq : (V count.id).toNat = k/8 := by rw [hc, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have padEq : V pad.id = 1#64 <<< (8*(k%8)) := by
    rw [hpad, h1, hs, BitVec.toNat_shiftLeft, ht, Nat.shiftLeft_eq, Nat.pow_zero, Nat.div_one, Nat.mul_one]
    change 1#64 <<< (k % 8 * 8 % 2^64 % 64) = _
    rw [show k % 8 * 8 % 2^64 % 64 = 8*(k%8) by omega]
  let I := fun j (ws : List U) (s : Nat) =>
    n' ≤ s ∧ Below ws s ∧ (gv = true →
      Progress k j (bytesOfWords (input.take j)) (bytesOfWords (vs V ws.reverse)))
  refine (bwp_forIn_range 0 9 [] _ I ⟨Nat.le_refl _, below_nil, fun _ => by simp [Progress,vs]⟩ ?_).step ?_
  · intro j ws s es' _ hj ⟨le, bound, inv⟩
    have bx : (data.getD j zero).id < s := by
      by_cases hd : j < data.length
      · have e : data.getD j zero = data[j] := by simp [List.getD_eq_getElem?_getD,hd]
        rw [e]; exact Nat.lt_of_lt_of_le (bd _ (List.getElem_mem hd)) le
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      change zero.id < s; omega
    have xval : V (data.getD j zero).id = input[j]'(by omega) := by
      by_cases hd : j < data.length
      · unfold input
        rw [List.getElem_append_left (by rw [vs_length]; exact hd)]
        simp [vs, List.getD_eq_getElem?_getD, hd]
      have eq : j = 8 := by omega
      subst j
      unfold input
      rw [List.getElem_append_right (by rw [vs_length, ld]; decide)]
      simp [vs_length, ld, List.getD_eq_getElem?_getD, h0]
    mstep i hi
    mstep last hl
    mstep after ha
    refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
    refine (SemBWP.of_semWP (wp_requireLtW (by widx) (by widx))).weaken ?_
    intro _ _ _ _ ⟨_, _, lt⟩
    refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
    refine (SemBWP.of_semWP (wp_requireEqW (by widx) (by widx))).weaken ?_
    intro _ _ _ _ ⟨_, _, eq⟩
    mstep extra he
    mstep w hw
    refine .pure fun _ _ _ => ⟨by omega, by omega,
      List.forall_mem_cons.mpr ⟨by widx, Below.mono' bound (by omega)⟩, fun on => ?_⟩
    have val : (V i.id).toNat = j := by rw [hi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have lastEq : (V last.id).getLsbD 0 = true ↔ j = k/8 := by
      rw [hl, maskOf_getLsbD_zero, decide_eq_true_eq, ← countEq, ← val]
      exact ⟨fun h => by rw [h], BitVec.eq_of_toNat_eq⟩
    have afterEq : (V after.id).getLsbD 0 = true ↔ k/8 < j := by
      rw [ha, maskOf_getLsbD_zero, decide_eq_true_eq, countEq, val]
    simp only [he, lastEq, padEq, h0, xval] at hw
    rw [List.take_succ_eq_append_getElem (by omega), List.reverse_cons, vs_append]
    have step := progress (k := k) (j := j) (a := bytesOfWords (input.take j)) (x := input[j]'(by omega))
      (by rw [lenWords, List.length_take, Nat.min_eq_left (by omega)]) (inv on)
      (fun e => by rw [← xval, ← chunkPad padEq]; exact lt (by rw [on, lastEq.mpr e]; rfl))
      (fun e => by rw [← xval, ← h0]; exact eq (by rw [on, afterEq.mpr e]; rfl))
    simpa only [vs, bytesOfWords, List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hw] using step
  intro ws _ _ _ ⟨_, _, bound, done⟩
  refine .pure fun _ _ _ => ⟨by omega, fun u h => bound u (List.mem_reverse.mp h), fun on small => ?_⟩
  have dat : vs V data = (List.range 8).map (wd m (V p.id)) := by
    apply List.ext_getElem (by simp [vs_length,ld])
    intro j hj hj'
    have hj8 : j < 8 := by simp [vs_length,ld] at hj; exact hj
    have h := vd j hj8
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
      Option.getD_some, on, ite_true, Nat.mul_zero, Nat.zero_add, List.getElem_map, List.getElem_range] using h
  have progress' := done on
  rw [List.take_of_length_le (by change input.length ≤ 9; omega)] at progress'
  unfold input at progress'
  rw [dat] at progress'
  exact finishChunk small progress'

#assert_std_axioms atDelimiter chunk_bwp
#print axioms atDelimiter
#print axioms chunk_bwp
end PanZk.Zkvm.SolanaSquared.PublicHttps.Tree
