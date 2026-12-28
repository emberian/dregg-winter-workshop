-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.DirectoryAnswerPay
import PanZk.Zkvm.SolanaSquaredGiftLegSound

/-!
# The outer directory answer leg

The receiver name is a parameter of the book, never advice. A successful
run checks one transparent child for the configuration, prior state,
instance, answer chain, payee, nonce, slot and amount, and takes its
successor. The transaction digest and debit are computed here, independently
of that proof. No receiver is registered by this definition.
-/
namespace PanZk.Zkvm.SolanaSquared.Book.DirectoryAnswer

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire Answers requireChildM requireChildM_bwp receiver_proof)
open PanZk.Zkvm.SolanaSquared.GiftLeg (spineM spineM_bwp)
open PanZk.Zkvm.SolanaSquared.Closing (meets_of_bwp regionC_id)
open PanZk.Zkvm.TransparentMachine (machineBook IsMachine ids has_of Child IsProof nameOf describes readBy)
open PanZk.Zkvm.TransparentRun (Streams)
open PanZk.Zkvm.TransparentDuplex (realSponge)
open PanZk.Zkvm.SolanaSquared.Fold (dgS nameWords instAt preAt settledAt)
set_option autoImplicit false

abbrev Pin := { p : Dg // p ≠ Dg.zero }

/-- Domain separator for the native answer under a dedicated verifier. -/
def answerTag : Word := 0x3152534e41515353#64

def request (inst salt to : Dg) (nonce slot amount : Word) : List Dg :=
  [inst, salt, to, ⟨nonce, slot, amount, answerTag⟩]

def projection (digest inst : Dg) (nonce slot amount : Word) : List Word :=
  [0#64, 0#64 - amount, 0#64] ++ digest.words ++ [nonce, slot] ++ directoryKey.words ++ inst.words

/-- Heap cells 0 and 1 contain the child pointer and amount, then nonce and
slot. The four pairs starting at cell 2 hold post, instance, salt and payee. -/
def receiverM (pin : Pin) : SemM Wire := do
  let pre := dwAt 2
  let config := dwAt 6
  let zero ← constW 0#64
  let (base, amount) ← consReadW zero.toConsPtr
  let one ← constW 1#64
  let (nonce, slot) ← consReadW one.toConsPtr
  requireLtW amount (← constW 0x4000000000000000#64)
  let post ← readPair (← constW 2#64)
  let inst ← readPair (← constW 4#64)
  let salt ← readPair (← constW 6#64)
  let to ← readPair (← constW 8#64)
  let tag ← constW answerTag
  let bound ← chainM pre [inst, salt, to, ⟨nonce, slot, amount, tag⟩]
  let shape : DW := ⟨← constW pin.val.a, ← constW pin.val.b, ← constW pin.val.c, ← constW pin.val.d⟩
  requireChildM base shape config bound post
  let (digest, gain) ← payM salt to amount zero
  let key : DW := ⟨← constW directoryKey.a, ← constW directoryKey.b, ← constW directoryKey.c, ← constW directoryKey.d⟩
  let root ← allocD post
  let tail ← spineM ([zero, gain, zero] ++ digest.wires ++ [nonce, slot] ++ key.wires ++ inst.wires) zero
  return (← consAllocW root.fromHashPtr tail).fromConsPtr

def receiver (pin : Pin) : SemBook :=
  { name := "ssq_directory_answer", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := machineBook.srcs ++ [SemM.regionC 9 "directory_answer" 1 8 (receiverM pin)] }

def Received (H : Comp) (Q : Asked) (pin : Pin) (C : SRec → Prop) (mem : Heap)
    (pre config : Dg) (ret : Word) : Prop :=
  ∃ (base amount nonce slot : Word) (post inst salt to : Dg),
    amount.toNat < 2 ^ 62 ∧
    ChainIn H Q pre (request inst salt to nonce slot amount) ∧
    Answers C mem base pin.val config (chainFrom H pre (request inst salt to nonce slot amount)) post ∧
    Pays H Q (tx H salt to amount) (nativeExits to amount) ∧
    recAt mem (mem ret).1 = post ∧
    (List.range 17).map (spineWord mem (mem ret).2) = projection (tx H salt to amount) inst nonce slot amount

variable {H : Comp} {Q : Asked}

set_option maxHeartbeats 2000000 in
theorem receiverM_bwp {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop} {V : Nat → Word}
    {g : W .mask} {es : ESt} (hs : IsComp H Q sponge) (pin : Pin) :
    SemBWP mem sponge C V g true 11 es (receiverM pin)
      (fun r _ _ => Received H Q pin C mem ((dwAt 2).v V) ((dwAt 6).v V) (V r.id)) := by
  unfold receiverM
  dsimp only
  bstep zero h0
  sv3a_read base amount hb
  bstep one h1
  sv3a_read nonce slot hn
  bstep limit hl
  bstep _small hsmall
  bstep i2 c2
  bfrag sv3a_readPair (by wlt) with post e2
  bstep i4 c4
  refine SemBWP.step (sv3a_readPair (by wlt)) ?_
  intro inst mInst _ _ ⟨_, hi, e4⟩
  bstep i6 c6
  bfrag sv3a_readPair (by wlt) with salt e6
  bstep i8 c8
  bfrag sv3a_readPair (by wlt) with to e8
  bstep tag ht
  refine SemBWP.step (chainM_bwp hs _ (x := dwAt 2) ⟨by wlt, by wlt, by wlt, by wlt⟩ ?_) ?_
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · dlt
    · dlt
    · dlt
    · exact ⟨by wlt, by wlt, by wlt, by wlt⟩
  intro bound _ _ _ ⟨_, bbound, val⟩
  bstep p0 hp0
  bstep p1 hp1
  bstep p2 hp2
  bstep p3 hp3
  refine SemBWP.step (requireChildM_bwp (by wlt) ⟨by wlt, by wlt, by wlt, by wlt⟩
    ⟨by wlt, by wlt, by wlt, by wlt⟩ (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, proof⟩
  refine SemBWP.step (payM_bwp hs (by dlt) (by dlt) (by wlt) (by wlt) h0) ?_
  intro ⟨dig, gain⟩ _ _ _ ⟨_, hd, hg, eg, ed, paid⟩
  dsimp only at hd hg eg ed paid ⊢
  bstep k0 hk0
  bstep k1 hk1
  bstep k2 hk2
  bstep k3 hk3
  bfrag allocD_bwp (by dlt) with root er
  refine SemBWP.step (spineM_bwp _ (by wlt) ?_) ?_
  · intro w hw
    obtain ⟨_, _, _, _⟩ := hi
    obtain ⟨_, _, _, _⟩ := hd
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wlt
  intro tail _ _ _ ⟨_, htail, published⟩
  refine SemBWP.step (bwp_consAllocW (by wlt) htail) ?_
  intro c _ _ _ ⟨_, _, result, _⟩
  have result : mem (V c.fromConsPtr.id) = (V root.fromHashPtr.id, V tail.id) := result rfl
  have shape : DW.v V ⟨p0,p1,p2,p3⟩ = pin.val := Dg.ext hp0 hp1 hp2 hp3
  have pos : DW.v V ⟨nonce, slot, amount, tag⟩ = ⟨V nonce.id, V slot.id, V amount.id, answerTag⟩ :=
    Dg.ext rfl rfl rfl ht
  have val := val rfl
  simp only [List.map_cons, List.map_nil, pos] at val
  rw [shape, val.1] at proof
  rw [hl] at hsmall
  rw [ed] at paid
  refine .pure fun _ _ _ => ⟨_, _, _, _, _, _, _, _, hsmall, val.2, proof, paid, ?_, ?_⟩
  · rw [result]; exact er
  · rw [result]
    refine Eq.trans published ?_
    rw [← ed]
    simp only [projection, DW.wires, Dg.words, DW.v, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      h0, eg, hk0, hk1, hk2, hk3]

private theorem receiver_ids (pin : Pin) : (receiver pin).srcs.map (·.regionId) = List.range 10 := by
  unfold receiver
  dsimp only
  rw [List.map_append, ids]
  simp only [List.map_cons, List.map_nil, regionC_id]
  rfl

theorem receiver_machine (pin : Pin) : IsMachine (receiver pin) := by
  have has := has_of (receiver pin) 10 (by decide) (receiver_ids pin)
  have first : ∀ i < 9, (receiver pin).srcs[i]? = machineBook.srcs[i]? := fun i h => by
    change (machineBook.srcs ++ [SemM.regionC 9 "directory_answer" 1 8 (receiverM pin)])[i]? = machineBook.srcs[i]?
    rw [List.getElem?_append_left (by rw [show machineBook.srcs.length = 9 by simpa using congrArg List.length ids]; exact h)]
  exact ⟨has 0 _ (first 0 (by decide)), has 1 _ (first 1 (by decide)), has 2 _ (first 2 (by decide)),
    has 3 _ (first 3 (by decide)), has 4 _ (first 4 (by decide)), has 5 _ (first 5 (by decide)),
    has 6 _ (first 6 (by decide)), has 7 _ (first 7 (by decide)), has 8 _ (first 8 (by decide))⟩

private theorem last_region (pin : Pin) {src : SemSrc} (m : src ∈ (receiver pin).srcs)
    (id : BitVec.ofNat 64 src.regionId = 9#64) : src = SemM.regionC 9 "directory_answer" 1 8 (receiverM pin) := by
  have last : (receiver pin).srcs[9]? = some (SemM.regionC 9 "directory_answer" 1 8 (receiverM pin)) := by
    change (machineBook.srcs ++ [SemM.regionC 9 "directory_answer" 1 8 (receiverM pin)])[9]? = _
    have len : machineBook.srcs.length = 9 := by simpa using congrArg List.length ids
    rw [List.getElem?_append_right (by omega), len]; rfl
  exact has_of (receiver pin) 10 (by decide) (receiver_ids pin) 9 _ last src m id

seal receiverM in
theorem receiver_run {sponge : SpongeRel} (hs : IsComp H Q sponge) (pin : Pin)
    (mem : Heap) (r : SRec) (d : BookSem (receiver pin) mem sponge r)
    (reg : r.region = 9#64) (st : r.status = 0#64) :
    Received H Q pin (BookSem (receiver pin) mem sponge) mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret := by
  cases d with
  | mk _ calls runs called =>
    obtain ⟨src, m, id, clen, rs, ret, _, status, filt, logOk⟩ := runs
    have e := last_region pin m (id.trans reg)
    subst e
    have log : ∀ qr ∈ (evalSrc (SemM.regionC 9 "directory_answer" 1 8 (receiverM pin)) r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (BookSem (receiver pin) mem sponge) qr := fun qr h =>
      ⟨logOk qr h, fun c hc => called c (by rw [← filt]; exact List.mem_filterMap.mpr ⟨qr, h, hc⟩)⟩
    have res := meets_of_bwp (sponge := sponge) (K := BookSem (receiver pin) mem sponge) (mem := mem)
      (P := fun _ _ cs ret => Received H Q pin (BookSem (receiver pin) mem sponge) mem (dgAt cs 0) (dgAt cs 4) ret)
      9 "directory_answer" 1 8 (receiverM pin)
      (fun _ _ cs _ V es₁ _ _ hvc => by
        have pre : (dwAt 2).v V = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have cfg : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        rw [← pre, ← cfg]
        exact receiverM_bwp hs pin)
      r.arg0 r.arg1 r.fuelIn r.carry rs clen (status.trans st) log
    rwa [ret] at res

theorem Received.child {pin : Pin} {dom : UInt8} {mem : Heap} {pre config : Dg} {ret : Word}
    (run : Received H Q pin (BookSem (receiver pin) mem (realSponge 12 dom)) mem pre config ret)
    (D : List Word) (c : Child) (desc : describes D c = true)
    (pinned : pin.val = dgS (fun j => (nameOf 12 D).getD j 0#64) 0) :
    ∃ (base amount nonce slot : Word) (post inst salt to : Dg),
      Pays H Q (tx H salt to amount) (nativeExits to amount) ∧
      recAt mem (mem ret).1 = post ∧
      (List.range 17).map (spineWord mem (mem ret).2) = projection (tx H salt to amount) inst nonce slot amount ∧
      ((readBy mem base.toNat ≠ D ∧ nameOf 12 (readBy mem base.toNat) = nameOf 12 D) ∨
        ∃ S : Streams, IsProof c S ∧
          (∀ j w, c.stated[j]? = some w → Closing.outOf mem base (nameWords + j) = S 0 w) ∧
          dgS (Closing.outOf mem base) (nameWords + instAt) = config ∧
          dgS (Closing.outOf mem base) (nameWords + preAt) = chainFrom H pre (request inst salt to nonce slot amount) ∧
          dgS (Closing.outOf mem base) (nameWords + settledAt) = post) := by
  obtain ⟨base, amount, nonce, slot, post, inst, salt, to, _, _, proof, pay, root, published⟩ := run
  exact ⟨base, amount, nonce, slot, post, inst, salt, to, pay, root, published, receiver_proof (receiver_machine pin) proof D c desc pinned⟩

#assert_std_axioms receiverM_bwp receiver_machine receiver_run Received.child
end PanZk.Zkvm.SolanaSquared.Book.DirectoryAnswer
