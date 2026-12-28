-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.PublicHttpsTreePack
import PanZk.WitnessedCall.KeccakAgree

/-! # One-block sponge calls of the public HTTPS reader

The sponge receives a preloaded rate and zero capacity, with its
additional input disabled and relocation base zero. The digest occupies
the first two consecutive cells even when the output pointer is odd.
-/

namespace PanZk.Zkvm.SolanaSquared.PublicHttps.Tree

open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word w64 DW Dg)
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SolanaSquared.KvLeg (bwp_forIn_list)
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.Zkvm.MlDsaBook
open PanZk.WitnessedCall (Bytes toU8 leBytes wordBytes byteAt_eq block_byte keccak256Words_eq squeeze_eq blockState)
open PanZk.WitnessedCall.RecordBook (bytesOfWords toU8_bytesOfWords leBytes_zero)
open PanZk.Keccak.Keccak256Slab (keccak256Words k256Blocks k256Pad spongeState absorbLimbs)
open PqTlsn.Spec.Keccak (keccak256Block keccak256Sponge keccak256Sponge_eq)
open Dsig.Compiler.SlabKeccak (keccakF keccakFRounds_congr wordsBit limbOfBytes limbOfBytes_bit blockBit bytes_bit)

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

private theorem bits (ws : List Word) (j i : Nat) (hi : i < 64) :
    wordsBit ws (64*j+i) = (ws.getD j 0#64).getLsbD i := by
  induction ws generalizing j with
  | nil => simp [wordsBit]
  | cons w ws ih =>
    cases j with
    | zero => simp [wordsBit,hi]
    | succ j =>
      rw [wordsBit, ite_eq_right (by omega), show 64*(j+1)+i-64 = 64*j+i by omega]
      exact ih j

private theorem rateLane {msg : Digest} {ws : List Word} (hl : msg.length ≤ 127)
    (pad : toU8 (bytesOfWords ws) = keccak256Block msg) {j : Nat} (hj : j < 17) :
    limbOfBytes (k256Pad msg) j = ws.getD j 0#64 := by
  rw [toU8_bytesOfWords] at pad
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [limbOfBytes_bit _ _ _ hi, blockBit, ← block_byte msg (by omega) _ (by omega),
    ← pad, ← byteAt_eq, bytes_bit _ _ _ (by omega),
    show 8*((64*j+i)/8)+(64*j+i)%8 = 64*j+i by omega, bits _ _ _ hi]

private def carry (ws : List Word) (o : Word) : List Word :=
  ws ++ List.replicate 8 0#64 ++ [0#64,0#64,o,0#64]

private theorem single {m : Heap} {msg : Digest} {ws : List Word} {o t : Word}
    (len : ws.length = 17) (hl : msg.length ≤ 127)
    (pad : toU8 (bytesOfWords ws) = keccak256Block msg)
    (run : spongeAtC m 0#64 1#64 (carry ws o) t) :
    bytes ⟨(m o).1, (m o).2, (m (o+1#64)).1, (m (o+1#64)).2⟩ = keccak256Sponge msg := by
  have len' : (ws ++ List.replicate 8 0#64).length = 25 := by simp [len]
  have last (i : Nat) : (carry ws o).getD (25+i) 0#64 = [0#64,0#64,o,0#64].getD i 0#64 := by
    rw [carry, getD_append_r (by omega), len', Nat.add_sub_cancel_left]
  have zero : (carry ws o).getD 28 0#64 = 0#64 := last 3
  have h := run (by rw [zero]; rfl) (by decide)
  rw [zero, show shifted m 0#64 = m from funext (fun p => by simp [shifted]),
    show (carry ws o).getD 25 0#64 = 0#64 from last 0,
    show (carry ws o).getD 26 0#64 = 0#64 from last 1,
    show (carry ws o).getD 27 0#64 = o from last 2] at h
  obtain ⟨s, initial, step⟩ := h
  obtain ⟨perm, read⟩ := step 0 (by decide)
  have state : ∀ j, j < 25 →
      s 0 j ^^^ blockAt m 0#64 false false 0 j =
        absorbLimbs (spongeState (k256Pad msg) 0) (k256Pad msg) 0 j := by
    intro j hj
    simp only [initial j hj, carry]
    rw [getD_append_l (by omega)]
    by_cases lt : j < 17
    · rw [getD_append_l (by omega)]
      simp [blockAt, absorbLimbs, spongeState, lt, rateLane hl pad lt]
    · rw [getD_append_r (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_replicate_of_lt (show j - ws.length < 8 by omega)]
      simp [blockAt, absorbLimbs, spongeState, lt]
  have out (j : Nat) (hj : j < 4) : wd m o j = spongeState (k256Pad msg) 1 j := by
    have a := read j (by omega)
    rw [show o + w64 (11*0) = o by simp [w64]] at a
    rw [a, perm j (by omega)]
    exact keccakFRounds_congr state 24 j (by omega)
  have dig : [ (m o).1, (m o).2, (m (o+1#64)).1, (m (o+1#64)).2 ] = keccak256Words msg := by
    have hb : k256Blocks msg.length = 1 := by unfold k256Blocks; rw [Nat.div_eq_of_lt (by omega)]
    rw [keccak256Words, hb]
    dsimp only
    rw [← out 0 (by decide), ← out 1 (by decide), ← out 2 (by decide), ← out 3 (by decide)]
    simp [wd,w64]
  change toU8 (List.flatMap wordBytes [_,_,_,_]) = _
  rw [dig, keccak256Words_eq msg (by omega), keccak256Sponge_eq msg (by omega)]
  exact squeeze_eq (PqTlsn.Spec.Keccak.keccakF (blockState msg))

private theorem zeros (n : Nat) : bytesOfWords (List.replicate n 0#64) = List.replicate (8*n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change wordBytes 0#64 ++ bytesOfWords _ = _
    rw [ih, wordBytes, BitVec.toNat_zero, leBytes_zero, List.replicate_append_replicate, show 8+8*n = 8*(n+1) by omega]

private theorem loaded {ws : List Word} {msg : Digest} {z : Nat}
    (small : msg.length ≤ 127)
    (h : toU8 (bytesOfWords ws) = msg ++ [1] ++ List.replicate z 0)
    (fit : msg.length + 1 + z ≤ 135) :
    let rate := ws ++ List.replicate (16 - ws.length) 0#64 ++ [0x8000000000000000#64]
    rate.length = 17 ∧ toU8 (bytesOfWords rate) = keccak256Block msg := by
  have size := congrArg List.length h
  simp only [toU8, List.length_map, lenWords, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate] at size
  dsimp only
  constructor
  · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
  · have step (a b : List Word) : toU8 (bytesOfWords (a ++ b)) =
        toU8 (bytesOfWords a) ++ toU8 (bytesOfWords b) := by simp [bytesOfWords,toU8]
    have stop : toU8 (bytesOfWords [0x8000000000000000#64]) = List.replicate 7 0 ++ [128] := by decide
    have zero (n : Nat) : toU8 (bytesOfWords (List.replicate n 0#64)) = List.replicate (8*n) 0 := by
      rw [zeros, toU8, List.map_replicate]; rfl
    rw [step, step, h, stop, zero, keccak256Block, ← List.append_assoc,
      List.append_assoc (msg ++ [1]), List.append_assoc (msg ++ [1]),
      List.replicate_append_replicate, List.replicate_append_replicate]
    congr 3
    omega

theorem encU8 (V : Nat → Word) (a b : List (Nat × U)) :
    toU8 (enc V (a ++ b)) = toU8 (enc V a) ++ toU8 (enc V b) := by
  rw [enc_append, toU8, List.map_append]; rfl

private theorem ascii_bwp {m : Heap} {sp : SpongeRel} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gv : Bool} {n : Nat} {es : ESt}
    (label : String) (ascii : ∀ c ∈ label.toList, c.toNat < 256) :
    SemBWP m sp C V g gv n es (forIn label.toList ([] : List (Nat × U)) fun c acc => do
      let w ← constW (BitVec.ofNat 64 c.toNat)
      pure (.yield ((8,w)::acc))) (fun a n' _ => n ≤ n' ∧ aligned a.reverse n' ∧
        fits V a.reverse ∧ toU8 (enc V a.reverse) = PqTlsn.Spec.Wire.ascii label) := by
  let I := fun (pre : List Char) (a : List (Nat × U)) (k : Nat) =>
    aligned a.reverse k ∧ fits V a.reverse ∧
    toU8 (enc V a.reverse) = pre.map fun c => UInt8.ofNat c.toNat
  refine (bwp_forIn_list label.toList _ I [] [] (by simp [I, aligned, fits, enc, toU8]) ?_).weaken ?_
  · intro pre c post a k es' eq h
    have lt := ascii c (by rw [List.nil_append] at eq; rw [eq]; simp)
    obtain ⟨ba, fa, ea⟩ := h
    refine (SemBWP.of_semWP (wp_constW _)).step ?_
    intro w k' _ _ ⟨_, bw, _, ew⟩
    have hw : (V w.id).toNat = c.toNat := by rw [ew, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine .pure fun _ _ _ => ⟨by omega, ?_⟩
    change I _ ((8,w) :: a) _
    unfold I
    rw [List.reverse_cons, encU8, ea, List.map_append]
    refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨b,h1,h2⟩ := ba x hx
        exact ⟨by omega,h1,h2⟩
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨bw,by dsimp only <;> decide,by dsimp only <;> decide⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact fa x hx
      obtain rfl := List.mem_singleton.mp hx
      dsimp only
      rw [hw]; exact lt
    · simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        show 8 / 8 = 1 by decide, leBytes, toU8, List.map_cons, List.map_nil, hw, Nat.mod_eq_of_lt lt]
  · intro a _ _ _ ⟨le, h⟩
    exact ⟨le,h⟩

/-- The caller supplies the input without its label. With the delimiter
disabled, the chunk reader has already inserted the byte 1 and zeros. -/
theorem keccak1_bwp {big : SemBook} {K : BookContracts big} (hs : K ridSponge = spongeAtC)
    {m : Heap} {sp : SpongeRel} {V : Nat → Word} {g : W .mask} {gv : Bool}
    {n : Nat} {es : ESt} {o : U} {label : String} {fields : List (Nat × U)} {delimit : Bool}
    (ho : o.id < n) (ascii : ∀ c ∈ label.toList, c.toNat < 256) (ax : aligned fields n) :
    SemBWP m sp (ContractCallOk K m) V g gv n es (keccak1 o label fields delimit)
      (fun d n' _ => n ≤ n' ∧ d.Lt n' ∧ (gv = true → fits V fields →
        ∀ (msg : Digest) (z : Nat), msg.length + z ≤ 127 →
          PqTlsn.Spec.Wire.ascii label ++ toU8 (enc V fields) ++ (if delimit then [1] else []) =
            msg ++ [1] ++ List.replicate z 0 →
          bytes (d.v V) = keccak256Sponge msg)) := by
  unfold keccak1 lit
  refine (ascii_bwp label ascii).step ?_
  intro a _ _ _ ⟨_, ba, fa, ea⟩
  dsimp only
  mstep zero h0
  mstep one h1
  mstep stop hstop
  let tail : List (Nat × U) := if delimit then [(8,one)] else []
  refine (pack_bwp (xs := a.reverse ++ fields ++ tail) ?_).step ?_
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨b,h,w⟩ := ba x hx; exact ⟨by omega,h,w⟩
      · obtain ⟨b,h,w⟩ := ax x hx; exact ⟨by omega,h,w⟩
    cases delimit <;> simp [tail] at hx
    subst x
    exact ⟨by dsimp only; widx, by dsimp only <;> decide, by dsimp only <;> decide⟩
  intro ws _ _ _ ⟨_, bw, hw⟩
  mstep ks hks
  refine (bwp_callW (by widx) (by widx) (by widx) ?_).step ?_
  · intro u hu
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with (((h|⟨_,rfl⟩)|rfl)|⟨_,rfl⟩)|rfl|rfl|rfl|rfl
    · have := bw u h; omega
    all_goals widx
  intro t _ _ _ ⟨_, _, call, _⟩
  refine (readLinearD_bwp (by widx)).weaken ?_
  intro d _ _ _ ⟨_, bd, hd⟩
  refine ⟨by omega, bd, fun on fit msg z small input => ?_⟩
  have ht : fits V tail ∧ toU8 (enc V tail) = (if delimit then [1] else []) := by
    unfold tail
    cases delimit
    · simp [fits, enc, toU8]
    · simp only [ite_true]
      constructor
      · intro x hx
        obtain rfl := List.mem_singleton.mp hx
        dsimp only
        rw [h1]; decide
      · simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil, h1]
        <;> rfl
  obtain ⟨k, lt, eq⟩ := hw (by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact fa x hx
      exact fit x hx
    exact ht.1 x hx)
  have encoded : toU8 (bytesOfWords (vs V ws)) = msg ++ [1] ++ List.replicate (z+k) 0 := by
    rw [eq, show ∀ a b, toU8 (a ++ b) = toU8 a ++ toU8 b from fun _ _ => List.map_append,
      encU8, encU8, ea, ht.2, input]
    rw [show toU8 (List.replicate k 0) = List.replicate k 0 by rw [toU8, List.map_replicate]; rfl,
      List.append_assoc (msg ++ [1]),
      List.replicate_append_replicate]
  obtain ⟨rate, pad⟩ := loaded (by omega) encoded (by omega)
  have c := call on rfl
  dsimp only at c
  rw [hks, h0, h1, show (BitVec.ofNat 64 ridSponge).toNat = ridSponge from rfl, hs] at c
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, h0, hstop] at c
  rw [hd on]
  refine single (t := V t.id) rate (by omega) pad ?_
  simp only [carry, vs, List.length_map]
  exact c

#assert_std_axioms keccak1_bwp
#print axioms keccak1_bwp
end PanZk.Zkvm.SolanaSquared.PublicHttps.Tree
