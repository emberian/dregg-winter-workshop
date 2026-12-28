-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryEditChild
import PanZk.Zkvm.SolanaSquaredDirectoryBookSound
import PanZk.Zkvm.SolanaSquaredDirectoryHeader
import PanZk.Zkvm.SolanaSquaredClosingVenue

/-!
# A name's edit as one proof

`directory_edit` was two: `DirectoryEditChild` checked the edit, and a second program verified that proof
and restated it in the seventeen words the closing's lane reads. This book holds the twenty-four regions of
`DirectoryEditChild` and one more, which calls the first of them where the second program verified a proof
of it. It makes the claim's binding of the account's commitment, hands it over, and says the transaction,
the count, the slot, the account and the ledger that the binding is of, and the commitment after.

* `edit_calls`: every region the entry can call keeps its contract in this book.
* `direct_run`: an accepted run is an edit that `EditChildRunOk` describes, from the frame committed in the
  statement to the frame committed in its result, at the place its seventeen words name; or two inputs of
  the hash that a run asked for have one value.

The heap is the edit child's. Word 10 of its header, which that program does not read, is the cell of the
fact, the digest the child settles beside the commitment after.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryEditDirect

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.SolanaSquared.Fold
open DirectoryFrame (Wire Frame resultM resultM_bwp header_bwp headerBlock headerBlock_eq)
open DirectoryEditChild
open PanZk.Zkvm.MlDsaBook (wd)
open PanZk.Zkvm.MlDsa44Book (mldsa44Srcs mldsa44RegionContract mldsa44Regions_satisfy)
open Closing (meets_of_bwp regionC_id)

set_option autoImplicit false

def entryId : Nat := 24

def entryM : SemM Wire := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let header ← cellsM zero 32
  let x := fun i => header.toArray[i]?.getD zero
  let block := fun i => (⟨x (4*i), x (4*i+1), x (4*i+2), x (4*i+3)⟩ : DW)
  let bound ← chainM (dwAt 2) [block 12, block 0, block 1, ⟨x 8, x 9, one, zero⟩]
  let ret ← callW zero zero zero (bound.wires ++ (dwAt 6).wires)
  let settled ← readD (← consReadW ret.toConsPtr).1
  let words ← cellsM (x 10) 2
  let y := fun i => words.toArray[i]?.getD zero
  sameD settled (← hashD (block 15) ⟨y 0, y 1, y 2, y 3⟩)
  resultM (block 15) (block 0) (block 1) (block 12) (x 8) (x 9) zero

def entrySrc : SemSrc := SemM.regionC entryId "directory_edit" 1 8 entryM

def book : SemBook :=
  { name := "ssq_directory_edit_direct", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := directoryEditChildBook.srcs ++ [entrySrc] }

/-- What an accepted run says, in the words of its heap and its result. -/
structure Direct (H : Comp) (Q : Asked) (mem : Heap) (pre config : Dg) (ret : Word) (run : EditChildWitness) : Prop where
  /-- The edit, its authorization and its receipts, as `DirectoryEditChild` proves them. -/
  edit : ∃ bound out, EditChildProof H Q keccakP12Perm mem bound config out run
  before : pre = run.pre.commit H
  after : recAt mem (mem ret).1 = run.post
  outputs : (List.range 17).map (spineWord mem (mem ret).2) =
    [0#64, 0#64, 0#64] ++ run.tx.words ++ [run.nonce, run.slot] ++ run.key.words ++ run.inst.words

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

private theorem ids : book.srcs.map (·.regionId) = List.range 25 := by
  have all := editChild_ids false
  change (directoryEditChildBook.srcs ++ [entrySrc]).map (·.regionId) = List.range 25
  rw [List.map_append, List.map_singleton, show entrySrc.regionId = 24 from regionC_id .., all]
  rfl

set_option maxRecDepth 4096 in
/-- Every region that the entry can call keeps the contract it has in the edit child's book. -/
theorem edit_calls (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge)
    (mem : Heap) (r : SRec) (d : BookSem book mem sponge r) :
    ContractCallOk (book := book) (editContractsFor false H Q) mem r := by
  have small : ∀ src ∈ book.srcs, src.regionId < 2 ^ 64 := fun src m => by
    have := List.mem_map_of_mem (f := (·.regionId)) m
    rw [ids, List.mem_range] at this
    omega
  refine prove_sembook_all_records book small sponge (editContractsFor false H Q) (fun src m => ?_) mem r d
  rcases List.mem_append.mp m with m | m
  · exact editChild_regions false hs hp src m
  · obtain rfl := List.mem_singleton.mp m
    intro _ _ _ _ _ _ _ _ _
    rw [show entrySrc.regionId = 24 from regionC_id ..]
    unfold editContractsFor editEntryId
    simp

private theorem get_lt {l : List Wire} {z : Wire} {n : Nat} (hl : ∀ w ∈ l, w.id < n) (hz : z.id < n) (i : Nat) :
    (l.toArray[i]?.getD z).id < n := by
  cases h : l.toArray[i]? with
  | none => exact hz
  | some w => exact hl w (by simpa using Array.mem_of_getElem? h)

set_option maxHeartbeats 1200000 in
theorem entryM_bwp {mem : Heap} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    (hs : IsComp H Q sponge) (nb : ¬ Book.Broken H Q) (hn : 11 ≤ n) :
    SemBWP mem sponge (ContractCallOk (book := book) (editContractsFor false H Q) mem) V g true n es entryM
      (fun r m _ => n ≤ m ∧ r.id < m ∧ ∃ run, Direct H Q mem ((dwAt 2).v V) ((dwAt 6).v V) (V r.id) run) := by
  have at2 : ∀ m, n ≤ m → (dwAt 2).Lt m := fun m h => ⟨by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega⟩
  have at6 : ∀ m, n ≤ m → (dwAt 6).Lt m := fun m h => ⟨by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega⟩
  unfold entryM
  refine (SemBWP.of_semWP (wp_constW 0#64)).step ?_
  intro zero n₁ _ _ ⟨l₁, bz, _, ez⟩
  refine (SemBWP.of_semWP (wp_constW 1#64)).step ?_
  intro one n₂ _ _ ⟨l₂, b1, _, e1⟩
  refine (header_bwp 32 zero (by omega)).step ?_
  intro header n₃ _ _ ⟨l₃, small, _⟩
  let x : Nat → Wire := fun i => header.toArray[i]?.getD zero
  let blk : Nat → DW := fun i => ⟨x (4*i), x (4*i+1), x (4*i+2), x (4*i+3)⟩
  have bx : ∀ i, (x i).id < n₃ := get_lt small (by omega)
  have bb : ∀ m, n₃ ≤ m → ∀ i, (blk i).Lt m := fun m h i =>
    ⟨Nat.lt_of_lt_of_le (bx _) h, Nat.lt_of_lt_of_le (bx _) h, Nat.lt_of_lt_of_le (bx _) h, Nat.lt_of_lt_of_le (bx _) h⟩
  refine (chainM_bwp hs [blk 12, blk 0, blk 1, ⟨x 8, x 9, one, zero⟩] (at2 _ (by omega)) (fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact bb _ (Nat.le_refl _) _
    · exact bb _ (Nat.le_refl _) _
    · exact bb _ (Nat.le_refl _) _
    · exact ⟨bx 8, bx 9, by dsimp; omega, by dsimp; omega⟩)).step ?_
  intro bound n₄ _ _ ⟨l₄, bbound, ebound⟩
  have h6 := at6 n₄ (by omega)
  refine (bwp_callW (by omega) (by omega) (by omega) (fun w hw => by
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bbound.a
    · exact bbound.b
    · exact bbound.c
    · exact bbound.d
    · exact h6.a
    · exact h6.b
    · exact h6.c
    · exact h6.d)).step ?_
  intro ret n₅ _ _ ⟨l₅, bret, call, _⟩
  refine (bwp_consReadW (p := ret.toConsPtr) bret).step ?_
  intro pair n₆ _ _ ⟨l₆, bp, _, epair, _⟩
  refine (readD_bwp bp).step ?_
  intro settled n₇ _ _ ⟨l₇, bset, eset⟩
  refine (cellsM_bwp 2 (Nat.lt_of_lt_of_le (bx 10) (by omega))).step ?_
  intro words n₈ _ _ ⟨l₈, _, bwords⟩
  let y : Nat → Wire := fun i => words.toArray[i]?.getD zero
  have byy : ∀ i, (y i).id < n₈ := get_lt bwords (by omega)
  refine (hashD_bwp hs (bb _ (by omega) 15) (show (⟨y 0, y 1, y 2, y 3⟩ : DW).Lt n₈ from ⟨byy 0, byy 1, byy 2, byy 3⟩)).step ?_
  intro mine n₉ _ _ ⟨l₉, bmine, emine⟩
  refine (sameD_bwp (bset.mono (by omega)) bmine).step ?_
  intro _ n₁₀ _ _ ⟨l₁₀, same⟩
  refine (resultM_bwp (bb _ (by omega) 15) (bb _ (by omega) 0) (bb _ (by omega) 1) (bb _ (by omega) 12)
    (Nat.lt_of_lt_of_le (bx 8) (by omega)) (Nat.lt_of_lt_of_le (bx 9) (by omega)) (by omega) ez).weaken ?_
  intro r m _ _ ⟨l₁₁, br, after, outs⟩
  -- What region 0 said of this call.
  have said := call rfl rfl
  rw [ez] at said
  have carry0 : dgAt ((bound.wires ++ (dwAt 6).wires).map fun w => V w.id) 0 = bound.v V := by simp [dgAt, DW.wires, DW.v]
  have carry4 : dgAt ((bound.wires ++ (dwAt 6).wires).map fun w => V w.id) 4 = (dwAt 6).v V := by simp [dgAt, DW.wires, DW.v]
  change EditRunFor false H Q keccakP12Perm mem _ _ _ at said
  rw [carry0, carry4] at said
  obtain ⟨run, ok⟩ := said
  -- The two bindings are of one commitment and one place.
  obtain ⟨eb, asked⟩ := ebound rfl
  obtain ⟨before, places⟩ := chainFrom_inj nb (by simp) asked ok.boundChain (eb.symm.trans ok.boundVal)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at places
  obtain ⟨hinst, htx, hkey, hlast⟩ := places
  have hnonce : V (x 8).id = run.nonce := congrArg Dg.a hlast
  have hslot : V (x 9).id = run.slot := congrArg Dg.b hlast
  -- The commitment after is the one region 0 settled.
  obtain ⟨_, askedPost, settles⟩ := ok.factBlocks
  obtain ⟨em, askedMine⟩ := emine rfl
  have hp : V pair.1.id = (mem (V ret.id)).1 := (epair rfl).1
  have both := (same rfl).symm.trans ((eset rfl).trans ((congrArg (recAt mem) hp).trans settles))
  have post : (blk 15).v V = run.post := (block_inj nb askedMine askedPost (em.symm.trans both)).1
  refine ⟨by omega, br, run, ⟨_, _, ok⟩, before, after.trans post, ?_⟩
  rw [outs, hnonce, hslot, show (blk 0).v V = run.tx from htx, show (blk 1).v V = run.key from hkey,
    show (blk 12).v V = run.inst from hinst]

private theorem entry_of {src : SemSrc} (m : src ∈ book.srcs) (id : BitVec.ofNat 64 src.regionId = 24#64) : src = entrySrc := by
  have small := List.mem_map_of_mem (f := (·.regionId)) m
  rw [ids, List.mem_range] at small
  have last_ : src.regionId = 24 := by
    have e := congrArg BitVec.toNat id
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
    exact e
  rcases List.mem_append.mp m with old | last
  · have lt := List.mem_map_of_mem (f := (·.regionId)) old
    rw [editChild_ids false, List.mem_range, last_] at lt
    exact absurd lt (by decide)
  · exact List.mem_singleton.mp last

/-- **An accepted run is an edit**, between the commitments and at the place that it states. -/
theorem direct_run (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge) (nb : ¬ Book.Broken H Q)
    (mem : Heap) (r : SRec) (d : BookSem book mem sponge r) (reg : r.region = 24#64) (st : r.status = 0#64) :
    ∃ run, Direct H Q mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret run := by
  cases d with
  | mk _ calls runs called =>
    obtain ⟨src, m, id, clen, rs, ret, _, status, filt, logOk⟩ := runs
    have e := entry_of m (id.trans reg)
    rw [e] at clen ret status filt logOk
    have log : ∀ qr ∈ (evalSrc entrySrc r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (ContractCallOk (book := book) (editContractsFor false H Q) mem) qr := fun qr h =>
      ⟨logOk qr h, fun c hc => edit_calls hs hp mem c (called c (by rw [← filt]; exact List.mem_filterMap.mpr ⟨qr, h, hc⟩))⟩
    have res := meets_of_bwp (sponge := sponge) (mem := mem)
      (P := fun _ _ cs out => ∃ run, Direct H Q mem (dgAt cs 0) (dgAt cs 4) out run)
      entryId "directory_edit" 1 8 entryM
      (fun _ _ cs _ V es₁ _ _ hvc => by
        have pre : (dwAt 2).v V = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
        have cfg : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
        exact (entryM_bwp hs nb (Nat.le_refl 11)).weaken fun _ _ _ _ ⟨_, _, run⟩ => by rwa [pre, cfg] at run)
      r.arg0 r.arg1 r.fuelIn r.carry rs clen (status.trans st) log
    rw [show SemM.regionC entryId "directory_edit" 1 8 entryM = entrySrc from rfl, ret] at res
    exact res

#assert_std_axioms edit_calls entryM_bwp direct_run
end PanZk.Zkvm.SolanaSquared.DirectoryEditDirect
