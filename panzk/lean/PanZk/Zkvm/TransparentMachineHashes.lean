-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineSem
import PanZk.Zkvm.LastProofHashing
import PanZk.Zkvm.TransparentOpeningSound
import PanZk.Zkvm.TransparentOpeningSponge
import Dsig.Tactics.StdAxioms

/-! # The regions' duplex and sponges are the last proof's transcript and trees

Over the relation of the real permutation, `Keccak-p[1600, 12]` (`TransparentDuplex.realSponge 12`), what the verifier's
regions say of the heap is what `LastProofHashing` says of the last proof's streams:

* `transcript_of_duplexed`: `Duplexed` calls from the zero state make streams `0` and `1` a transcript's (`Transcript`): each
  permutation of a padded block is one `Dsig.Emit.Duplex.call` (`TransparentOpeningSound.call_lanes`);
* `trees_of_sponged`: the sponges of `SpongedAll` make stream `3` the trees' (`Trees`): the words after a message are the first
  of `TurboSHAKE256` of its bytes (`sponged_lanes`, `TransparentOpeningSponge.lanes_absorbFin`). -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.TransparentRun
open PanZk.Zkvm.TransparentReplay (PermStep padBlock)
open PanZk.Zkvm.TransparentDuplex (realSponge perm permStep_real)
open PanZk.Zkvm.TransparentOpeningSponge (permF blockW stepB lanes_absorbFin lanesOf_empty)
open PanZk.WitnessedCall.Text (lanesOf absorbFin turboShake_eq)
open PanZk.Zkvm.LastProofSteps (before drawnBefore spongeAt streamList)
open Dsig.Emit (KeccakState getLaneKs turboShake256List)
open Dsig.Emit.Duplex (wordsBytes)

set_option autoImplicit false

/-- The heap's words `t ..< t + n`, as the hashes take them. -/
def words64 (heap : Heap) (t n : Nat) : List UInt64 := (List.range n).map fun j => UInt64.ofBitVec (word heap (t + j))

theorem zero_getD (i : Nat) : (List.replicate 25 0#64).getD i 0#64 = 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

/-! ## The transcript -/

/-- The calls from any state: the words of a call that is drawn from are the lanes of the duplex's state after it. -/
theorem duplexed_lanes (heap : Heap) (dom : UInt8) : ∀ (calls : List (Nat × Bool)) (st : List (BitVec 64)) (ks : KeccakState)
    (a q : Nat), (∀ j < 25, lanesOf ks j = st.getD j 0#64) → (∀ c ∈ calls, c.1 ≤ 16) →
    Duplexed (realSponge 12 dom) heap calls st a q →
    ∀ n < calls.length, (calls.getD n (0, false)).2 = true → ∀ j < 17,
      word heap (q + (17 * drawnBefore calls n + j)) = lanesOf (Dsig.Emit.Duplex.chain ((List.range (n + 1)).map fun i =>
        words64 heap (a + before (calls.map (·.1)) i) ((calls.map (·.1)).getD i 0)) ks) j
  | [], _, _, _, _, _, _, _, n, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | (len, sq) :: rest, st, ks, a, q, hks, h16, ⟨st', hp, hd, hr⟩, n, hn, hsq, j, hj => by
    have hst := (permStep_real 12 dom _ _ (TransparentDuplex.padBlock_length ..)).mp hp
    have hlanes : ∀ i < 25, lanesOf (Dsig.Emit.Duplex.call ks (words64 heap a len)) i = st'.getD i 0#64 := fun i hi => by
      rw [hst]
      exact TransparentOpeningSound.call_lanes ks st hks (fun i => word heap (a + i)) len (h16 _ List.mem_cons_self) i hi
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show _ = lanesOf (Dsig.Emit.Duplex.chain _ (Dsig.Emit.Duplex.call ks (words64 heap a len))) j
    cases n with
    | zero =>
      show word heap (q + (17 * 0 + j)) = lanesOf (Dsig.Emit.Duplex.call ks (words64 heap a len)) j
      rw [Nat.mul_zero, Nat.zero_add, hd hsq j hj, hlanes j (by omega)]
    | succ n =>
      have ih := duplexed_lanes heap dom rest st' _ _ _ hlanes (fun c hc => h16 c (List.mem_cons_of_mem _ hc)) hr n
        (Nat.lt_of_succ_lt_succ hn) hsq j hj
      have hb : drawnBefore ((len, sq) :: rest) (n + 1) = (if sq then 1 else 0) + drawnBefore rest n := by
        unfold drawnBefore
        rw [List.take_succ_cons]
        cases sq
        · simp
        · simp [Nat.add_comm]
      have hq : q + (17 * drawnBefore ((len, sq) :: rest) (n + 1) + j) =
          (q + if sq then 17 else 0) + (17 * drawnBefore rest n + j) := by
        rw [hb]; cases sq <;> simp <;> omega
      rw [hq, ih]
      congr 2
      refine List.map_congr_left fun i _ => ?_
      show words64 heap (a + len + before (rest.map (·.1)) i) _ = words64 heap (a + before (len :: rest.map (·.1)) (i + 1)) _
      unfold before
      rw [List.take_succ_cons, List.sum_cons, Nat.add_assoc]
      rfl

/-- **The regions' duplex is a transcript.** -/
theorem transcript_of_duplexed (heap : Heap) (dom : UInt8) (calls : List (Nat × Bool)) (S : Streams) (a q : Nat)
    (h0 : ∀ i, S 0 i = word heap (a + i)) (h1 : ∀ i, S 1 i = word heap (q + i)) (h16 : ∀ c ∈ calls, c.1 ≤ 16)
    (h : Duplexed (TransparentDuplex.realSponge 12 dom) heap calls (List.replicate 25 0#64) a q) :
    LastProofSteps.Transcript S calls := by
  intro n hn hsq j hj
  have := duplexed_lanes heap dom calls _ {} a q (fun j hj => by rw [lanesOf_empty j hj, zero_getD]) h16 h n hn hsq j hj
  rw [h1, this]
  unfold LastProofSteps.blocks streamList words64
  simp only [h0, Nat.add_assoc]
  rfl

/-! ## The trees -/

/-- The rest of a sponge over the words `U`, which the heap has from word `a` on, after `b` full blocks: the words after the
message are the lanes of the blocks from `b` on. -/
theorem sponged_lanes (heap : Heap) (dom d : UInt8) (dw : BitVec 64) (hdw : dw = BitVec.ofNat 64 d.toNat) (U : List (BitVec 64))
    (a : Nat) (hU : ∀ j < U.length, U.getD j 0#64 = word heap (a + j)) (nb : Nat) (hnb : nb = U.length / 17 + 1) :
    ∀ (m b : Nat) (st : List (BitVec 64)) (S : Nat → BitVec 64), (∀ j < 25, st.getD j 0#64 = S j) → U.length / 17 = b + m →
      Sponged (realSponge 12 dom) heap (U.length % 17) dw m st (a + 17 * b) →
      ∀ i < 17, word heap (a + U.length + i) = (List.range' b (m + 1)).foldl (fun S c => stepB U d nb c S) S i
  | 0, b, st, S, hS, hb, ⟨st', hp, hg⟩, i, hi => by
    have hst := (permStep_real 12 dom _ _ (by simp [lastBlock])).mp hp
    rw [show a + U.length + i = a + 17 * b + U.length % 17 + i by omega, hg i hi, hst]
    show _ = permF _ i
    unfold permF
    congr 2
    refine List.map_congr_left fun j hj => ?_
    have hj : j < 25 := List.mem_range.mp hj
    rw [hS j hj]
    unfold blockW
    have hlast : b + 1 = nb := by omega
    by_cases h17 : j < 17
    · have hw : (if j < U.length % 17 then word heap (a + 17 * b + j) else 0#64) = U.getD (17 * b + j) 0#64 := by
        by_cases h : j < U.length % 17
        · rw [ite_eq_left h, hU _ (by omega), Nat.add_assoc]
        · rw [ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hw]
      simp only [h17, hlast, true_and, ite_true, hdw]
    · simp only [h17, show ¬ j < U.length % 17 by omega, show j ≠ U.length % 17 by omega, show j ≠ 16 by omega, ite_false,
        BitVec.xor_zero]
  | m + 1, b, st, S, hS, hb, ⟨st', hp, hr⟩, i, hi => by
    have hst := (permStep_real 12 dom _ _ (by simp [fullBlock])).mp hp
    rw [List.range'_succ, List.foldl_cons]
    refine sponged_lanes heap dom d dw hdw U a hU nb hnb m (b + 1) st' _ (fun j hj => ?_) (by omega)
      (by rw [show a + 17 * (b + 1) = a + 17 * b + 17 by omega]; exact hr) i hi
    rw [hst]
    show _ = permF _ j
    unfold permF
    congr 2
    refine List.map_congr_left fun j hj => ?_
    rw [hS j (List.mem_range.mp hj)]
    unfold blockW
    have hn : ¬ b + 1 = nb := by omega
    by_cases h17 : j < 17
    · simp only [h17, hn, false_and, ite_true, ite_false, BitVec.xor_zero]
      rw [hU _ (by omega), Nat.add_assoc]
    · simp only [h17, ite_false, BitVec.xor_zero]

/-- **One sponge**: the words after a message are those of `TurboSHAKE256` of its bytes. -/
theorem sponged_turbo (heap : Heap) (dom d : UInt8) (dw : BitVec 64) (hdw : dw = BitVec.ofNat 64 d.toNat) (a len : Nat)
    (h : Sponged (realSponge 12 dom) heap (len % 17) dw (len / 17) (List.replicate 25 0#64) a) (i : Nat) (hi : i < 17) :
    UInt64.ofBitVec (word heap (a + len + i)) =
      Dsig.Emit.Duplex.wordAt (turboShake256List (wordsBytes (words64 heap a len)) d 136) i := by
  let U := (List.range len).map fun j => word heap (a + j)
  have hUl : U.length = len := by simp [U]
  have hU : ∀ j < U.length, U.getD j 0#64 = word heap (a + j) := fun j hj =>
    PanZk.Zkvm.TransparentReplay.getD_map_range _ _ _ _ (by omega)
  have hUw : words64 heap a len = U.map UInt64.ofBitVec := by simp [words64, U]
  have hR : (wordsBytes (U.map UInt64.ofBitVec)).length / 136 = U.length / 17 := by
    rw [Dsig.Emit.Duplex.wordsBytes_length, List.length_map]; omega
  have h1 := sponged_lanes heap dom d dw hdw U a hU _ rfl (U.length / 17) 0 _ (fun _ => 0#64) (fun j _ => zero_getD j)
    (by omega) (by rw [hUl]; exact h) i hi
  have h2 := lanes_absorbFin U d _ rfl (U.length / 17) 0 {} (fun _ => 0#64) lanesOf_empty (by omega) i (by omega)
  rw [Nat.mul_zero, List.drop_zero] at h2
  rw [hUw, turboShake_eq, hR]
  refine Eq.trans ?_ (Dsig.LastProof.wordAt_output _ i hi).symm
  rw [← hUl, h1, ← h2]
  rfl

theorem sponged_trees (heap : Heap) (dom : UInt8) : ∀ (sponges : List (List Nat × Nat)) (ds : List (BitVec 64)) (a : Nat),
    ds.map lenOf = (sponges.map fun p => p.1.sum) → ds.map (fun d => (domOf d).toNat) = sponges.map Prod.snd →
    (∀ p ∈ sponges, p.2 < 256) → SpongedAll (realSponge 12 dom) heap ds a → ∀ t < sponges.length, ∀ i < 17,
      let p := sponges.getD t ([], 0)
      UInt64.ofBitVec (word heap (a + (spongeAt sponges t + p.1.sum + i))) = Dsig.Emit.Duplex.wordAt
        (turboShake256List (wordsBytes (words64 heap (a + spongeAt sponges t) p.1.sum)) (UInt8.ofNat p.2) 136) i
  | [], _, _, _, _, _, _, t, ht, _, _ => absurd ht (Nat.not_lt_zero _)
  | p :: ps, [], _, hl, _, _, _, _, _, _, _ => by cases hl
  | p :: ps, d :: ds, a, hl, hd, hs, ⟨h1, h2⟩, t, ht, i, hi => by
    simp only [List.map_cons, List.cons.injEq] at hl hd
    cases t with
    | zero =>
      show UInt64.ofBitVec (word heap (a + (0 + p.1.sum + i))) = Dsig.Emit.Duplex.wordAt
        (turboShake256List (wordsBytes (words64 heap (a + 0) p.1.sum)) (UInt8.ofNat p.2) 136) i
      rw [Nat.zero_add, Nat.add_zero, ← Nat.add_assoc, ← hl.1]
      refine sponged_turbo heap dom (UInt8.ofNat p.2) (domOf d) ?_ a (lenOf d) h1 i hi
      have hp := hs p List.mem_cons_self
      rw [show (UInt8.ofNat p.2).toNat = p.2 from by rw [UInt8.toNat_ofNat']; omega, ← hd.1, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    | succ t =>
      have ih := sponged_trees heap dom ps ds _ hl.2 hd.2 (fun q hq => hs q (List.mem_cons_of_mem _ hq)) h2 t
        (Nat.lt_of_succ_lt_succ ht) i hi
      have hb : spongeAt (p :: ps) (t + 1) = lenOf d + 17 + spongeAt ps t := by
        unfold spongeAt; rw [List.take_succ_cons, List.map_cons, List.sum_cons, hl.1]
      dsimp only at ih ⊢
      rw [show (p :: ps).getD (t + 1) ([], 0) = ps.getD t ([], 0) from rfl, hb,
        show a + (lenOf d + 17 + spongeAt ps t) = a + lenOf d + 17 + spongeAt ps t by omega, ← ih]
      congr 2
      omega

/-- **The regions' sponges are the trees'.** -/
theorem trees_of_sponged (heap : Heap) (dom : UInt8) (sponges : List (List Nat × Nat)) (ds : List (BitVec 64)) (S : Streams)
    (a : Nat) (h3 : ∀ i, S 3 i = word heap (a + i)) (hlen : ds.map lenOf = sponges.map fun p => p.1.sum)
    (hdom : ds.map (fun d => (domOf d).toNat) = sponges.map Prod.snd) (hsmall : ∀ p ∈ sponges, p.2 < 256)
    (h : SpongedAll (TransparentDuplex.realSponge 12 dom) heap ds a) : LastProofSteps.Trees S sponges := by
  intro t ht i hi
  have := sponged_trees heap dom sponges ds a hlen hdom hsmall h t ht i hi
  dsimp only at this ⊢
  unfold streamList
  simp only [h3]
  unfold words64 at this
  simp only [Nat.add_assoc] at this ⊢
  exact this

#assert_std_axioms duplexed_lanes transcript_of_duplexed sponged_lanes sponged_turbo sponged_trees trees_of_sponged

end PanZk.Zkvm.TransparentMachine
