-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssignEffects
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssignMessage
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAssignTail
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCalls
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployed
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceText

/-! Region 44 of the emitted evidence book. The signer named by the posted
message is both the fee payer and the account being assigned. Authentication
of the posted bytes belongs to the inbox. The entry opens the deployed
programs under the initial ledger root. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

variable {Program M : RegionPost}

namespace Assignment

/-- All pointers in this witness refer to the same six cells of advice.
The program address comes from the instruction, and the message read by
the parser is also the precise 149-byte input to the salt computation. -/
structure Witness (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (Program : RegionPost) (p : Word) (claim : Dg) (next : Word) where
  payer : Dg
  owner : Dg
  image : Word
  salt : Dg
  extra : Dg
  msg : Word
  tx : Dg
  lam : Word
  slot : Word
  which : Word
  entry : Word
  advice :
    let ws := heapWords mem p 6
    lam = ws.getD 0 0#64 ∧ next = ws.getD 1 0#64 ∧ slot = ws.getD 2 0#64 ∧
    entry = ws.getD 3 0#64 ∧ msg = ws.getD 4 0#64 ∧ which = ws.getD 5 0#64 ∧
    tx = headDgOf (ws.drop 8)
  payload : Payload (MlDsaBook.wd mem msg) ((heapWords mem 4#64 2).drop 1) payer owner
  which_ne : which ≠ 0#64
  lookup : Program entry which owner.words image
  digest : DigestOk mem sponge (maskOf true) msg 149#64 salt extra
  effects : Effects H Q sponge salt payer owner lam slot tx claim

/-- Join the actual nonzero call to 34 with the entry's deployed-program
openings. No external designation of an owner is required. -/
theorem Witness.deployed {p next : Word} {claim accounts : Dg}
    (w : Witness H Q mem sponge Program p claim next)
    (known : ∀ a b cs r, Program a b cs r → Asked34 mem a b cs r)
    (found : ∀ j : Word, j.toNat < (mem 15#64).1.toNat →
      InAccounts H Q accounts (laterKey mem (laterImage mem j)) (laterName mem (laterImage mem j))) :
    InAccounts H Q accounts w.owner (laterName mem w.image) := by
  obtain ⟨j, small, image, key⟩ := known _ _ _ _ w.lookup w.which_ne
  have h := found j small
  rw [← image, key] at h
  exact h

/-- In a batch the 34 call also carries the fuel margin used by the
sparse program. Its actual derivation identifies the deployed record. -/
theorem Witness.called_deployed (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    {p next : Word} {claim accounts : Dg}
    (w : Witness H Q mem sponge (Called mem sponge 34) p claim next)
    (found : ∀ j : Word, j.toNat < (mem 15#64).1.toNat →
      InAccounts H Q accounts (laterKey mem (laterImage mem j)) (laterName mem (laterImage mem j))) :
    InAccounts H Q accounts w.owner (laterName mem w.image) := by
  obtain ⟨fi, fo, der, _⟩ := w.lookup
  exact program_known hs hp der rfl rfl w.which_ne found

/-- The evidence receiver has exactly one write, with all the leaf and claim queries. -/
theorem Witness.project {p next : Word} {claim : Dg} (w : Witness H Q mem sponge Program p claim next) :
    let l := items w.payer w.owner w.lam
    EvItem.posted ∈ l ∧ ((l.filterMap EvItem.write?).map (·.1)).Nodup ∧
    (∀ x ∈ l, x.In H Q w.tx) ∧ ChainIn H Q Dg.zero (evBlocks H w.tx w.slot feeW l) ∧
    claim = chain H (evBlocks H w.tx w.slot feeW l) :=
  ⟨List.mem_cons_self, by change [w.payer].Nodup; simp, w.effects.items_in, w.effects.blocks, w.effects.digest⟩

end Assignment

def AssignStep (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (Program : RegionPost) (p : Word) (claim : Dg) (next : Word) : Prop :=
  Nonempty (Assignment.Witness H Q mem sponge Program p claim next)

/-- The first claim and the remaining messages are separate so a caller
can either retain the actual child call or use its induction hypothesis. -/
def Assignment.Outcome (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (Program M : RegionPost) : RegionPost := fun p left cs ret =>
  ∃ claim next, AssignStep H Q mem sponge Program p claim next ∧ Q (dgAt cs 0) claim ∧
    if left - 1#64 = 0#64 then next = 0#64 ∧ recAt mem ret = H (dgAt cs 0) claim
    else M next (left - 1#64) (H (dgAt cs 0) claim).words ret

set_option maxHeartbeats 2400000 in
theorem Assignment.body (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (ht : Provides C 30 28 (TextOk mem sponge)) (h34 : Provides C 34 4 Program)
    (h25 : Provides C 25 4 M) (h44 : Provides C 44 4 M) :
    RegionBWP mem sponge C 4 assign (Assignment.Outcome H Q mem sponge Program M) := by
  intro V es a0 a1 cs len h0 h1 carry
  have acc : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (carry 0 (by decide)) (carry 1 (by decide)) (carry 2 (by decide)) (carry 3 (by decide))
  unfold assign
  refine (SemBWP.of_semWP (wp_arg0W _ (by decide))).step fun p _ _ _ ⟨_, _, _, lp, vp⟩ => ?_
  refine (SemBWP.of_semWP (wp_arg1W _ (by omega))).step fun rem _ _ _ ⟨_, _, _, lr, vr⟩ => ?_
  refine (bwp_cellsM_val rfl 6 (by omega)).step fun a _ _ _ ⟨_, ba, la, va⟩ => ?_
  rw [vp, h0] at va
  dsimp only
  have idxL := idx_lt ba (by omega)
  have ln := idxL 1
  have lg := idxL 6
  have lw := idxL 5
  have lm := idxL 4
  have ll := idxL 0
  have ls := idxL 2
  have le := idxL 3
  have ltx := headD_lt' (drop_lt ba 8) (by simp [la])
  refine (SemBWP.of_semWP (wp_constW 0#64)).step fun z _ _ _ ⟨_, hz, _, vz⟩ => ?_
  refine Assignment.message_bwp (msg := idx a 4) (by omega) hz vz
    (finish := fun payer owner => do
      let zero := zeroD z
      let tx := headD (a.drop 8)
      let lam := idx a 0
      requireW (← neZeroW (idx a 5))
      let _ ← callW (← k 34) (idx a 3) (idx a 5) owner.wires
      requireLtW lam (← k (2^57))
      requireLeW (← k (128 * 0xa0f)) lam
      let (salt, _) ← digestOf (← isZeroW z) (idx a 4) (← k 149)
      sameD (← hashD (← chainM zero [← hashD salt zero]) payer) tx
      let ws ← framed "solana-squared.account/v1" [(32,owner.wires), (1,[z]), (0,[])]
      let none_ : Holds := ⟨⟨z.id⟩, ⟨z.id⟩, z, z⟩
      let pair ← chainM zero [← leafOf zero payer (← constD emptyData) none_ (← lam +w (← constW feeW)),
        ← leafOf zero payer (headD ws) none_ lam]
      let claim ← chainM zero [tx, ⟨← k 10,z,z,z⟩, ⟨← k 6,z,z,z⟩, pair, ⟨← k 9, ← constW feeW, idx a 2, z⟩]
      let after ← hashD (dwAt 2) claim
      let left ← rem -w (← k 1)
      sem_if (← neZeroW left) then do
        messageM (idx a 6) (idx a 1) left after
      else do
        requireEqW (idx a 1) z
        return (← allocD after).fromHashPtr) ?_
  intro payer owner _ _ _ hk ho payload
  dsimp only
  unfold k
  bstep nonzero vn
  bstep u checked
  have ne : V (idx a 5).id ≠ 0#64 := by
    simpa only [vn, maskOf_getLsbD_zero, decide_eq_true_eq] using checked
  bstep rid vid
  refine (bwp_callW (by omega) (by omega) (by omega) (wires_lt (ho.mono (by omega)))).step ?_
  intro image _ _ _ ⟨_, _, call, _⟩
  have lookup := h34 _ (call rfl) rfl vid rfl
  bstep upper vu
  bstep u bound
  bstep minRent vmin
  refine (SemBWP.of_semWP (wp_requireLeW (by omega) (by omega))).step
    fun _ _ _ _ ⟨_, _, rent⟩ => ?_
  have rent := rent rfl
  rw [vmin] at rent
  rw [vu] at bound
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step fun inbox _ _ _ ⟨_, hi, _, vi⟩ => ?_
  bstep size vsize
  refine (bwp_digestOf hp ht rfl (by omega) (by omega) (by omega)).step ?_
  intro ⟨salt, extra⟩ _ _ _ ⟨_, hsa, _, digest⟩
  dsimp only at hsa digest ⊢
  rw [vi, vz, vsize] at digest
  refine Assignment.claim_bwp hs hp (by omega) vz (lam := idx a 0) (slot := idx a 2)
    (by omega) (by omega) hsa (hk.mono (by omega)) (ho.mono (by omega)) (ltx.mono (by omega))
    rent bound (constD_bwp emptyData) ?_
  intro claim _ _ _ hc effects
  refine (hashD_bwp hs (dwAt_lt (by omega)) hc).step fun after _ _ _ ⟨_, ha, hafter⟩ => ?_
  obtain ⟨vafter, qafter⟩ := hafter rfl
  bstep one vo
  refine (bwp_messageTail h25 h44 (ha.mono (by omega)) (by omega) (by omega) vo
    (by omega) (by omega) (by omega) vz).weaken ?_
  intro ret _ _ _ ⟨_, _, tail⟩
  rw [vafter, vr, h1] at tail
  rw [acc] at qafter tail
  refine ⟨claim.v V, V (idx a 1).id, ?_, qafter, tail⟩
  refine ⟨⟨payer.v V, owner.v V, V image.id, salt.v V, extra.v V, V (idx a 4).id,
    (headD (a.drop 8)).v V, V (idx a 0).id, V (idx a 2).id, V (idx a 5).id, V (idx a 3).id,
    ?_, payload, ne, lookup, digest, effects⟩⟩
  dsimp only
  rw [← va]
  refine ⟨idx_v _ (by omega), idx_v _ (by omega), idx_v _ (by omega),
    idx_v _ (by omega), idx_v _ (by omega), idx_v _ (by omega), ?_⟩
  rw [headD_v' (by simp [la]), vs, List.map_drop]; rfl

/-- A successful 44 contributes exactly one assignment claim. The induction
for messages 25 and 44 supplies their child contracts and consumes this step. -/
theorem bwp_assign (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (ht : Provides C 30 28 (TextOk mem sponge)) (h34 : Provides C 34 4 Program)
    (h25 : Provides C 25 4 M) (h44 : Provides C 44 4 M)
    (step : ∀ p claim next (left : Word) (acc : Dg) ret,
      AssignStep H Q mem sponge Program p claim next → Q acc claim →
      (if left - 1#64 = 0#64 then next = 0#64 ∧ recAt mem ret = H acc claim
        else M next (left - 1#64) (H acc claim).words ret) → M p left acc.words ret) :
    RegionBWP mem sponge C 4 assign M := by
  intro V es a0 a1 cs len h0 h1 carry
  refine (Assignment.body hs hp ht h34 h25 h44 (es := es) len h0 h1 carry).weaken ?_
  intro ret _ _ _ result
  obtain ⟨claim, next, assigned, query, tail⟩ := result
  have words : (dgAt cs 0).words = cs := by
    match cs, len with
    | [_, _, _, _], _ => rfl
  have h := step a0 claim next a1 (dgAt cs 0) (V ret.id) assigned query tail
  rwa [words] at h

/-- A real, successful child derivation, including both arguments, all
carried words and the actual return value. -/
def Assignment.Child (mem : Heap) (sponge : SpongeRel) (tags : List Word) : RegionPost :=
  fun p n cs ret => ∃ r, BookSem sbpfEvidenceBook mem sponge r ∧ r.status = 0#64 ∧
    r.region ∈ tags ∧ r.arg0 = p ∧ r.arg1 = n ∧ r.carry = cs ∧ r.ret = ret

/-- A standalone projection for the actual emitted region 44, before
folding its successor into the stretch of messages. -/
theorem assign_provides (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) {mem : Heap} :
    Provides (BookSem sbpfEvidenceBook mem sponge) 44 4
      (Assignment.Outcome H Q mem sponge (Assignment.Child mem sponge [34#64])
        (Assignment.Child mem sponge [25#64, 44#64])) := by
  refine provides_of_bwp (name := "assign") (prog := assign)
    (by change assignSrc ∈ outerSrcs; simp [outerSrcs]) ?_
  intro C sub _
  refine Assignment.body hs hp ((text_provides hp).restrict sub) ?_ ?_ ?_
  all_goals
    intro r hr ok id _
    exact ⟨r, sub _ hr, ok, by rw [id]; simp, rfl, rfl, rfl, rfl⟩

/-- For the standalone projection the lookup is a derivation itself,
so the entry's account openings suffice to recover the deployed owner. -/
theorem Assignment.Witness.owner_record (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    {p next : Word} {claim accounts : Dg}
    (w : Assignment.Witness H Q mem sponge (Assignment.Child mem sponge [34#64]) p claim next)
    (found : ∀ j : Word, j.toNat < (mem 15#64).1.toNat →
      InAccounts H Q accounts (laterKey mem (laterImage mem j)) (laterName mem (laterImage mem j))) :
    InAccounts H Q accounts w.owner (laterName mem w.image) := by
  obtain ⟨r, der, ok, tag, _, which, carry, ret⟩ := w.lookup
  have h := program_known hs hp der (List.mem_singleton.mp tag) ok (by rw [which]; exact w.which_ne) found
  rw [carry, ret] at h
  exact h

#assert_std_axioms Assignment.Witness.deployed Assignment.Witness.called_deployed
  Assignment.Witness.owner_record Assignment.Witness.project bwp_assign assign_provides

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
