-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairEffects
import SolanaLift.SolanaSquaredSbpfEvidencePairDecode

/-! Read the net account pass from a single region-45 derivation.
The remaining inputs relate the external frame to the opening, header,
packed words, program address and the two byte-hash specifications.
The projection to bank accounts still requires the physical readings
and the local account digests of the pair receiver. -/

namespace SolanaLift.SolanaSquared.SbpfGeneral.Pair

open Svm PanZk.Zkvm PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SolanaSquared.Book (Word Dg Comp Asked IsComp w64 w64_of w64_toNat recAt)
open PanZk.Zkvm.SolanaSquared.SbpfEvidence
open PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {H : Comp} {Q : Asked}
  {p fi fo ret : Word} {f : Frame} {vault inst acc : Dg}

/-- On the bounded input the declared payload length plus the eight
domain bytes does not wrap. This comparison is between the two hash
specifications, independent of any chosen salt or call reply. -/
def taggedPayload (mem : Heap) (p : Word) (size : Nat) :=
  headDgOf (textRun true (MlDsaBook.wd mem (inputMsg mem p)) (size + 8)
    (List.replicate 25 0#64)).1

def programByte (mem : Heap) (p : Word) :=
  byteAtSpec mem (inputMsg mem p) (startAt (keysOf mem p))

/-- Produce the receiver's own Net, with the same pointer as the join
and the same account result. The single-message end binds the actual
return digest to the claim consumed by that Net. -/
theorem runPair_net (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (run : BookSem book mem sponge ⟨45#64,p,1#64,fi,ret,fo,0#64,acc.words⟩)
    (fuel : fi.toNat + 256 ≤ 2^31)
    (manifest : Manifest mem sponge inst)
    (identity : (heapWords mem 1#64 7).take 7 = vault.words ++ [0#64,0#64,0#64])
    (slot : pairSlot mem p = f.slot)
    (bytes : (byteCount mem p).toNat = f.msg.size)
    (packed : ∀ i, i < (f.msg.size + 8 + 7) / 8 →
      MlDsaBook.wd mem (inputMsg mem p) i =
        w64 (loadLE ("SSQPLD01".toUTF8 ++ f.msg) (8 * i) (min 8 (f.msg.size + 8 - 8 * i))))
    (count : (keysOf mem p).toNat = f.tx.staticKeys.size)
    (address : keyAtSpec mem (inputMsg mem p) (programByte mem p) = f.key f.x.programIdx)
    (hash : taggedPayload mem p f.msg.size = payload f.msg) :
    ∃ (w : Paid H Q mem sponge fi.toNat p 1#64 acc ret)
      (n : Net H Q mem sponge f vault inst (pairTx mem p) w.claim p w.pair.changes),
      n.effects.invoked = w.pair.invoked ∧ n.effects.ret = w.result ∧ n.effects.salt = w.salt ∧
      JoinChecks mem sponge p n.effects.invoked w.pair.ca w.pair.cb w.pair.changes ∧
      (mem p).2 = 0#64 ∧ Q acc w.claim ∧ recAt mem ret = H acc w.claim ∧
      ∃ x y, BothRead mem p f.msg f.start (w.pair.mid.toNat - 8) x y ∧
        x.programIdx = w.pair.program.toNat := by
  have paid : Nonempty (Paid H Q mem sponge fi.toNat p 1#64 acc ret) :=
    runPair_effects hs run rfl rfl rfl
  obtain ⟨w⟩ := paid
  have len : byteCount mem p = w64 f.msg.size := by rw [← bytes,w64_of]
  have size : keysOf mem p = w64 f.tx.staticKeys.size := by rw [← count,w64_of]
  have key : keyAtSpec mem (inputMsg mem p) w.pair.program = f.key f.x.programIdx := by
    rw [← w.pair.first.cursor.index]
    exact address
  have same : w.salt = payload f.msg := by
    obtain ⟨_,d⟩ := w.digest hp
    have small := w.pair.bound
    have width : (byteCount mem p + 8#64).toNat = f.msg.size + 8 := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
    apply Eq.trans _ hash
    unfold taggedPayload
    rw [← width]
    exact d.1
  have effect : ∃ e : AccountCall H Q mem sponge p (inputMsg mem p) (w64 f.msg.size)
      (keysOf mem p) (pairOrder mem p) f.slot 0#64 w.pair.changes (f.key f.x.programIdx)
      (pairTx mem p) w.claim,
      e.invoked = w.pair.invoked ∧ e.ret = w.result ∧ e.salt = w.salt := by
    rw [← len,← slot,← key]
    exact ⟨w.accountCall hp fuel,rfl,rfl,rfl⟩
  obtain ⟨e,inv,result,salt⟩ := effect
  let n : Net H Q mem sponge f vault inst (pairTx mem p) w.claim p w.pair.changes :=
    ⟨manifest,identity,slot,len,packed,size,w.pair.lower,w.pair.upper,e,salt.trans same⟩
  refine ⟨w,n,inv,result,salt,?_,w.last.1,w.asked,w.last.2,?_⟩
  · change JoinChecks mem sponge p e.invoked _ _ _
    rw [inv]
    exact w.pair.checked join_provides
  · exact n.decoded w.pair (bytes ▸ (byteCount mem p).isLt) (count ▸ (keysOf mem p).isLt)

/-- The key table comparison is at the tagged message, before either
invocation. Region 31 gives the key of each net cell. Region 47 carries
that address back to the first input, and region 33 supplies uniqueness.
The only bank readings here are for the non-program positions. -/
theorem physical_of_paid {budget : Nat} (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (w : Paid H Q mem sponge budget p 1#64 acc ret)
    (count : (keysOf mem p).toNat = f.tx.staticKeys.size)
    (keys : ∀ i : Word, i.toNat < (keysOf mem p).toNat →
      f.key i.toNat = keyAtSpec mem (inputMsg mem p) i)
    (program : f.x.programIdx < f.tx.staticKeys.size)
    (bank : ∀ i : Word, i.toNat < (keysOf mem p).toNat → i.toNat ≠ f.x.programIdx → Bank mem p f i) :
    Physical mem p f := by
  have cap := w.pair.upper
  refine ⟨w.pair.first.message,w.pair.second.message,by omega,?_,?_,bank⟩
  · intro i hi
    have joined := ((w.pair.checked join_provides).accounting
      (Nat.lt_trans (by decide) w.pair.lower) w.pair.first.message w.pair.second.message).rows i hi
    obtain ⟨rs,seq,_⟩ := w.rows hs hp
    obtain ⟨v,_,idx,_,_,_,rd,_⟩ := seq.lookupValid hi
    have addr := rd.address
    rw [rd.b,rd.record.1,rd.key,idx] at addr
    have netKey : keyOf mem (cellsAtKey mem p i) = keyAtSpec mem (inputMsg mem p) i := addr
    rw [keys i hi,← netKey]
    apply congrArg headDgOf
    apply List.map_congr_left
    intro k hk
    have col := stable_fields joined.joined.header k (by simp [fixed] at hk ⊢; grind)
    have same := congrArg Prod.fst col.2.2
    exact same
  · intro i hi eq
    obtain ⟨_,sort⟩ := w.sorted
    have atIx (j : Nat) (hj : j < f.tx.staticKeys.size) :
        (w64 j).toNat < (keysOf mem p).toNat ∧ (w64 j).toNat = j := by
      rw [w64_toNat (by omega)]
      exact ⟨by omega,rfl⟩
    obtain ⟨li,ii⟩ := atIx i hi
    obtain ⟨lp,pp⟩ := atIx _ program
    have same := sort.injective li lp (by rw [← keys _ li,← keys _ lp,ii,pp,eq])
    exact ii.symm.trans ((congrArg BitVec.toNat same).trans pp)

#assert_std_axioms runPair_net physical_of_paid

end SolanaLift.SolanaSquared.SbpfGeneral.Pair
