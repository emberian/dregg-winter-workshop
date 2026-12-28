-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInduction
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceImage
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployed
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployedLedger

/-! Regions 41–43 of the general evidence book. The body rules use actual
child derivations, which satisfy the deployed-program contracts by
`later_known`. The opening below refers to the address in the selected
image and the name computed from the other fourteen words of that image. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {C : SRec → Prop}

set_option maxHeartbeats 1000000 in
/-- A call cannot start past the last deployment. It logs the actual
permutation queries for this image, with the address words zeroed. -/
theorem bwp_deployed_image (hp : MlDsaBook.IsPerm sponge) :
    RegionBWP mem sponge C 4 deployed (fun i _ _ _ =>
      i.toNat < (mem 15#64).1.toNat ∧ ProgramLogged sponge
        (List.replicate 4 0#64 ++ (heapWords mem (laterImage mem i) 9).drop 4)) := by
  intro V es a0 a1 cs _ h0 _ _
  unfold deployed k atCell zeroD
  dsimp only
  refine (SemBWP.of_semWP (wp_arg0W _ (by wlt))).step ?_
  intro i _ _ _ ⟨_, _, _, _, hi⟩
  bstep z hz
  bstep c15 hc
  bstep m hm
  refine SemBWP.step (laterAt_bwp (by wlt)) ?_
  intro ⟨e, image⟩ _ _ _ ⟨_, le, li, ats⟩
  obtain ⟨small, ptr, _⟩ := ats rfl
  dsimp only at le li ptr ⊢
  have index : V i.id = a0 := hi.trans h0
  rw [index] at small ptr
  refine SemBWP.step (bwp_cellsM_val rfl 4 (by wlt)) ?_
  intro _ _ _ _ _
  refine SemBWP.step (bwp_cellsM_val rfl 9 (by wlt)) ?_
  intro words n _ _ ⟨_, below, len, values⟩
  rw [ptr] at values
  have args : Below (DW.wires ⟨z, z, z, z⟩ ++ words.drop 4) n := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false, or_self] at hw
      subst hw
      omega
    · exact below w (List.mem_of_mem_drop hw)
  refine SemBWP.step (bwp_programName hp args (by simp [DW.wires, len])) ?_
  intro _ _ _ _ ⟨_, _, _, _, logged⟩
  have z0 : V z.id = 0#64 := hz
  have nameInput : vs V (DW.wires ⟨z, z, z, z⟩ ++ words.drop 4) =
      List.replicate 4 0#64 ++ (heapWords mem (laterImage mem a0) 9).drop 4 := by
    rw [show ∀ a b : List Wire, vs V (a ++ b) = vs V a ++ vs V b from
      fun a b => List.map_append, vs_drop, values]
    simp [vs, DW.wires, z0, List.replicate]
  rw [nameInput] at logged
  exact ⟨fun _ _ _ _ _ _ => ⟨small, logged⟩⟩

section Calls

variable (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
include hs hp

theorem provides_deployed :
    Provides (BookSem sbpfEvidenceBook mem sponge) 41 4 (Recorded H Q mem) :=
  fun r der ok rid _ => (later_known hs hp mem r der).recorded rid ok

/-- The first account is present unconditionally on any successful call
of region 41 with the correct arity. The suffix follows from `Recorded`. -/
theorem provides_deployed_at :
    Provides (BookSem sbpfEvidenceBook mem sponge) 41 4 (fun i _ cs _ =>
      i.toNat < (mem 15#64).1.toNat ∧
      ProgramLogged sponge (List.replicate 4 0#64 ++ (heapWords mem (laterImage mem i) 9).drop 4) ∧
      InAccounts H Q (dgAt cs 0) (laterKey mem (laterImage mem i)) (laterName mem (laterImage mem i))) := by
  have image : Provides (BookSem sbpfEvidenceBook mem sponge) 41 4
      (fun i _ _ _ => i.toNat < (mem 15#64).1.toNat ∧ ProgramLogged sponge
        (List.replicate 4 0#64 ++ (heapWords mem (laterImage mem i) 9).drop 4)) :=
    provides_of_bwp (name := "deployed") (prog := deployed)
      (by change deployedSrc ∈ outerSrcs; simp [outerSrcs]) (fun _ _ => bwp_deployed_image hp)
  intro r der ok rid arity
  obtain ⟨small, logged⟩ := image r der ok rid arity
  exact ⟨small, logged, provides_deployed hs hp r der ok rid arity r.arg0 (Nat.le_refl _) small⟩

theorem provides_under :
    Provides (BookSem sbpfEvidenceBook mem sponge) 42 8 (Rooted H Q mem) :=
  fun r der ok rid _ => (later_known hs hp mem r der).rooted rid ok

theorem provides_climb :
    Provides (BookSem sbpfEvidenceBook mem sponge) 43 6 (Climbed H Q mem) :=
  fun r der ok rid _ => (later_known hs hp mem r der).climbed rid ok

variable (sub : ∀ r, C r → BookSem sbpfEvidenceBook mem sponge r)
include sub

/-- The induction at a caller supplies a derivation for each call in its log.
Keep the heap, sponge, arguments, replies and returned word unchanged. -/
private theorem of_deployed_contracts {α : Type} {m : SemM α}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {P : α → Nat → ESt → Prop}
    (body : SemBWP mem sponge (Meets H Q mem) V g true n es m P) :
    SemBWP mem sponge C V g true n es m P :=
  ⟨fun len lt bit agree ok log => body.hold len lt bit agree ok fun qr hqr =>
    ⟨(log qr hqr).1, fun r hr => later_known hs hp mem r (sub r ((log qr hqr).2 r hr))⟩⟩

theorem bwp_deployed : RegionBWP mem sponge C 4 deployed (Recorded H Q mem) := by
  intro V es a0 a1 cs _ h0 _ hv
  exact of_deployed_contracts hs hp sub (deployed_bwp hs hp h0 hv)

theorem bwp_under : RegionBWP mem sponge C 8 under (Rooted H Q mem) := by
  intro V es a0 a1 cs _ _ h1 hv
  exact of_deployed_contracts hs hp sub (under_bwp hs h1 hv)

theorem bwp_climb : RegionBWP mem sponge C 6 climb (Climbed H Q mem) := by
  intro V es a0 a1 cs _ _ h1 hv
  exact of_deployed_contracts hs hp sub (climb_bwp hs h1 hv)

theorem bwp_begins {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} :
    SemBWP mem sponge C V g true n es begins (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ ∃ t : Top, o.v V = chain H (t.high H) ∧
        ChainIn H Q Dg.zero t.low ∧ ChainIn H Q Dg.zero (t.high H) ∧
        ∀ j : Word, j.toNat < (mem 15#64).1.toNat →
          InAccounts H Q t.accounts (laterKey mem (laterImage mem j))
            (laterName mem (laterImage mem j))) :=
  of_deployed_contracts hs hp sub (begins_bwp hs)

end Calls

/-- Complete the account path with both chains actually checked by `begins`.
Constructing the opening needs no assumption about an underlying ledger. -/
theorem InAccounts.opens {t : Top} {P name root : Dg}
    (h : InAccounts H Q t.accounts P name) (low : ChainIn H Q Dg.zero t.low)
    (high : ChainIn H Q Dg.zero (t.high H)) (eq : root = chain H (t.high H)) :
    ∃ n port, Opens H Q root (slotOf P) (programRecord P n name port) := by
  obtain ⟨n, port, record, path⟩ := h
  exact ⟨n, port, P, t.accounts, t.done, t.registry, ⟨t.fees, t.inbox, 0#64, 0#64⟩,
    ⟨t.vault, t.slot, t.bond, 0#64⟩, rfl, rfl, record, ⟨by simp [programRecord], path⟩, low, high, eq⟩

theorem laterKey_eq (mem : Heap) (image : Word) :
    laterKey mem image = headDgOf (heapWords mem image 9) := rfl

theorem laterName_eq (mem : Heap) (image : Word) :
    laterName mem image = headDgOf (programNameSpec
      (List.replicate 4 0#64 ++ (heapWords mem image 9).drop 4)) := rfl

/-- A successful selection of a later program opens the exact six-block
record under the first root. Its address and commitment come from the same
nine cells. The premise on the deployment index excludes a directory hit. -/
theorem deployed_image_opens (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    {r : SRec} (der : BookSem sbpfEvidenceBook mem sponge r)
    (region : r.region = 34#64) (ok : r.status = 0#64) (later : r.arg1 ≠ 0#64)
    {t : Top} {root : Dg} (eq : root = chain H (t.high H))
    (low : ChainIn H Q Dg.zero t.low) (high : ChainIn H Q Dg.zero (t.high H))
    (found : ∀ j : Word, j.toNat < (mem 15#64).1.toNat →
      InAccounts H Q t.accounts (laterKey mem (laterImage mem j))
        (laterName mem (laterImage mem j))) :
    headDgOf (heapWords mem r.ret 9) = dgAt r.carry 0 ∧
    ∃ j : Word, j.toNat < (mem 15#64).1.toNat ∧ r.ret = laterImage mem j ∧
    ∃ n port, Opens H Q root (slotOf (dgAt r.carry 0))
      (programRecord (dgAt r.carry 0) n (laterName mem r.ret) port) := by
  have h := later_known hs hp mem r der ok
  rw [region] at h
  obtain ⟨j, small, chosen, key⟩ := (show Asked34 mem r.arg0 r.arg1 r.carry r.ret from h) later
  have record := program_known hs hp der region ok later found
  exact ⟨key, j, small, chosen, record.opens low high eq⟩

/-- Read off the actual account, retaining the nonce and port witnessed by
the opening. Only ledger well-formedness, coverage of its queries and the
usual exclusion of `Book.Broken` are needed. -/
theorem deployed_image_account {s : L2State} (nb : ¬ Book.Broken H Q)
    (good : GoodLedger s.accounts) (within : LedgerIn H Q s.accounts) (asked : RootIn H Q s)
    {P : Dg} {image n : Word} {port : Dg}
    (h : Opens H Q (rootOf H s) (slotOf P) (programRecord P n (laterName mem image) port)) :
    ∃ v : VkAccount, get (wide P) s.accounts = some (.vk v) ∧
      v.vk = wide deployedKey ∧ v.floor = none ∧
      v.commitment = wide (headDgOf (programNameSpec
        (List.replicate 4 0#64 ++ (heapWords mem image 9).drop 4))) ∧
      v.nonce = n.toNat ∧ portW v.port = port :=
  (plain_record_opens_iff nb good within asked).1 h

/-- The entry fragment checks the opening under its own returned root.
For any state with that root the opened record is the actual program account,
including the very nonce and balances encoded in the opening. -/
theorem bwp_begins_opens (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge)
    (sub : ∀ r, C r → BookSem sbpfEvidenceBook mem sponge r)
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} :
    SemBWP mem sponge C V g true n es begins (fun o n' _ =>
      n ≤ n' ∧ o.Lt n' ∧ ∀ r, BookSem sbpfEvidenceBook mem sponge r →
        r.region = 34#64 → r.status = 0#64 → r.arg1 ≠ 0#64 →
        let P := dgAt r.carry 0
        let name := laterName mem r.ret
        headDgOf (heapWords mem r.ret 9) = P ∧
        ∃ j : Word, j.toNat < (mem 15#64).1.toNat ∧ r.ret = laterImage mem j ∧
        ∃ nonce port, Opens H Q (o.v V) (slotOf P) (programRecord P nonce name port) ∧
          ∀ s : L2State, rootOf H s = o.v V → ¬ Book.Broken H Q →
            GoodLedger s.accounts → LedgerIn H Q s.accounts → RootIn H Q s →
            ∃ v : VkAccount, get (wide P) s.accounts = some (.vk v) ∧
              v.vk = wide deployedKey ∧ v.floor = none ∧ v.commitment = wide name ∧
              v.nonce = nonce.toNat ∧ portW v.port = port) := by
  refine (bwp_begins hs hp sub).weaken ?_
  rintro o _ _ _ ⟨le, lt, t, eq, low, high, found⟩
  refine ⟨le, lt, ?_⟩
  intro r der region ok later
  obtain ⟨key, j, small, chosen, nonce, port, opened⟩ :=
    deployed_image_opens hs hp der region ok later eq low high found
  refine ⟨key, j, small, chosen, nonce, port, opened, ?_⟩
  intro s root nb good within asked
  rw [← root] at opened
  exact deployed_image_account nb good within asked opened

/-- Even without a ledger witness, two openings at the same root and
address bind the same program name. This says nothing about injectivity
of the digest on program images. -/
theorem deployed_name_unique (nb : ¬ Book.Broken H Q) {root P name name' port port' : Dg}
    {n n' : Word}
    (a : Opens H Q root (slotOf P) (programRecord P n name port))
    (b : Opens H Q root (slotOf P) (programRecord P n' name' port')) : name = name' := by
  have e := opened_unique nb a b
  simp only [programRecord, List.cons.injEq] at e
  exact e.2.2.2.2.1

#assert_std_axioms bwp_deployed_image provides_deployed provides_deployed_at provides_under provides_climb bwp_deployed bwp_under
  bwp_climb bwp_begins InAccounts.opens laterKey_eq laterName_eq deployed_image_opens
  deployed_image_account bwp_begins_opens deployed_name_unique

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
