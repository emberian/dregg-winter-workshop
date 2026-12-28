-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployedPath
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceDeployedLane
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRelocB
import PanZk.Zkvm.SolanaSquaredClosingSound

/-!
# What the evidence book says of a program that was deployed on the ledger

Regions 41 to 43 of `sbpfEvidenceBook` and the part of its entry that calls them (`begins`), and region 34, by which a run's lanes ask what an address is.

* `begins_bwp`: the root among the book's outputs is of a state in whose accounts every deployed program that the advice has is recorded under its name (`InAccounts`): the digest of the described program with
  zeros in the place of the address.
* `program_known`: an address that is taken for a deployed program is that of one of these.
* `InAccounts.named`: in a state of the ledger with that root the address has the account of a program with that name (`DeployedPrograms.Named`), so `a_program_stays` is about it.

With `Closing.Executed.shown_from_first` the root is the one that the closed proof begins with. What regions 24 to 33 and 35 to 40 make of the program's description is not stated here.
-/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.SbpfChipletSound (bwp_branch)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

section
variable {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} {CallOk : SRec → Prop}

set_option maxHeartbeats 1000000 in
/-- **The root that the book says**: it is of a state of a ledger, and the accounts of that state have every program that the advice calls a deployed one. -/
theorem begins_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge (Meets H Q mem) V g true n es begins (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ ∃ t : Top, o.v V = chain H (t.high H) ∧ ChainIn H Q Dg.zero t.low ∧ ChainIn H Q Dg.zero (t.high H) ∧
      ∀ j : Word, j.toNat < (mem 15#64).1.toNat → InAccounts H Q t.accounts (laterKey mem (laterImage mem j)) (laterName mem (laterImage mem j))) := by
  unfold begins k zeroD
  dsimp only
  bstep z hz
  have zv : DW.v V ⟨z, z, z, z⟩ = Dg.zero := dw0 hz
  have zz : V z.id = 0#64 := hz
  bstep c16 h1
  refine SemBWP.step (cellsM_words 11 (by wlt)) ?_
  intro l n₁ _ _ ⟨_, bl, ll, _⟩
  have p0 : 0 < n₁ := by omega
  have L := fun i => idx_lt bl p0 i
  have r0 := headD_lt bl p0
  have r4 := headD_lt (below_drop bl 4) p0
  have r8 := headD_lt (below_drop bl 8) p0
  have r18 := headD_lt (below_drop bl 18) p0
  refine SemBWP.step (chainM_bwp hs _ ⟨by wlt, by wlt, by wlt, by wlt⟩ ?_) ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact r18
    · exact r4
    · exact ⟨L 12, L 13, by wlt, by wlt⟩
  intro low n₂ _ _ ⟨_, llow, vlow⟩
  obtain ⟨vlow, qlow⟩ := vlow rfl
  refine SemBWP.step (chainM_bwp hs _ ⟨by wlt, by wlt, by wlt, by wlt⟩ ?_) ?_
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact llow
    · exact r8.mono (by omega)
    · exact ⟨Nat.lt_of_lt_of_le (L 14) (by omega), Nat.lt_of_lt_of_le (L 15) (by omega), Nat.lt_of_lt_of_le (L 16) (by omega), by wlt⟩
  intro high n₃ _ _ ⟨_, lhigh, vhigh⟩
  obtain ⟨vhigh, qhigh⟩ := vhigh rfl
  refine SemBWP.step (sameD_bwp (r0.mono (by omega)) lhigh) ?_
  intro _ _ _ _ ⟨_, same⟩
  have same := same rfl
  bstep c15 h2
  bstep m h3
  have at15 : V m.1.id = (mem 15#64).1 := by rw [h3.1]; show (mem (V c15.id)).1 = _; rw [h2]
  bstep some_ h4
  rw [at15] at h4
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep k41 h5
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    obtain ⟨_, _, _, _⟩ := r18
    simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> omega
  intro o _ _ _ ⟨_, _, ok, _⟩
  refine .pure fun _ _ _ => ⟨by omega, r0.mono (by omega), ⟨(headD (l.drop 18)).v V, (headD (l.drop 4)).v V, (headD (l.drop 8)).v V, V (idx l 12).id, V (idx l 13).id, V (idx l 14).id, V (idx l 15).id,
    V (idx l 16).id⟩, ?_, ?_, ?_, ?_⟩
  · rw [same, vhigh, zv]
    simp only [Top.high, Top.low, List.map_cons, List.map_nil, vlow, zv]
    simp only [DW.v, zz]; rfl
  · have q := qlow
    rw [zv] at q
    simp only [List.map_cons, List.map_nil, DW.v, zz] at q
    exact q
  · have q := qhigh
    rw [zv] at q
    simp only [List.map_cons, List.map_nil, vlow, zv] at q
    simp only [DW.v, zz] at q
    exact q
  · intro j lt
    have ne : (mem 15#64).1 ≠ 0#64 := fun e => by rw [e] at lt; exact absurd lt (Nat.not_lt_zero _)
    have on : (true && (V some_.id).getLsbD 0) = true := by rw [h4, maskOf_getLsbD_zero]; simpa using ne
    have c := (ok on).recorded h5 rfl
    exact c j (by rw [zz]; exact Nat.zero_le _) lt

theorem entryAt_lt {r : W .u64} (hr : r.id < n) : SemBWP mem sponge CallOk V g gVal n es (entryAt r) (fun o n' _ => n ≤ n' ∧ o.id < n') := by
  unfold entryAt k
  bstep c h1
  refine (bwp_consReadW (p := c.toConsPtr) (by wlt)).step ?_
  intro ⟨a, b⟩ _ _ _ ⟨_, la, _, _⟩
  dsimp only at la ⊢
  bstep x h2
  bstep y h3
  refine (SemBWP.of_semWP (wp_addW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, _⟩
  exact ⟨by omega, by omega⟩

theorem sameDW_lt {x y : DW} (hx : x.Lt n) (hy : y.Lt n) : SemBWP mem sponge CallOk V g gVal n es (sameDW x y) (fun o n' _ => n ≤ n' ∧ o.id < n') := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  unfold sameDW
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step fun _ _ _ _ ⟨_, _, _, _⟩ => ?_
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step fun _ _ _ _ ⟨_, _, _, _⟩ => ?_
  bstep a h1
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step fun _ _ _ _ ⟨_, _, _, _⟩ => ?_
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step fun _ _ _ _ ⟨_, _, _, _⟩ => ?_
  bstep b h2
  bstep c h3
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).weaken ?_
  intro o _ _ _ ⟨_, _, _, _⟩
  exact ⟨by omega, by omega⟩

theorem ltD_lt {x y : DW} (hx : x.Lt n) (hy : y.Lt n) : SemBWP mem sponge CallOk V g gVal n es (ltD x y) (fun o n' _ => n ≤ n' ∧ o.id < n') := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  unfold ltD
  bstep a1 _h
  bstep a2 _h
  bstep a3 _h
  bstep a4 _h
  bstep c _h
  bstep b1 _h
  bstep b2 _h
  bstep b3 _h
  bstep b _h
  bstep d1 _h
  bstep d2 _h
  bstep d3 _h
  refine (SemBWP.of_semWP (wp_orW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, _⟩
  exact ⟨by omega, by omega⟩

theorem impliesM_lt {p q : W .mask} (hp : p.id < n) (hq : q.id < n) : SemBWP mem sponge CallOk V g gVal n es (impliesM p q) (fun _ n' _ => n ≤ n') := by
  unfold impliesM
  bstep a _h
  bstep b _h
  refine (SemBWP.of_semWP (wp_trapWhenW (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _⟩
  omega

set_option maxHeartbeats 1000000 in
theorem program_bwp {a0 a1 : Word} {cs : List Word} (h1 : V 1 = a1) (hv : ∀ i < 4, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge CallOk V ⟨6⟩ true 7 es program (fun o _ _ => Asked34 mem a0 a1 cs (V o.id)) := by
  have ca : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  clear hv
  unfold program k
  dsimp only
  bstep r h_r
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro d _ _ _ ⟨_, _, _, _, hd⟩
  have hd : V d.id = a1 := hd.trans h1
  bstep c12 _h
  refine (bwp_consReadW (p := c12.toConsPtr) (by wlt)).step ?_
  intro ⟨m, x⟩ _ _ _ ⟨_, lm, _, _⟩
  dsimp only at lm ⊢
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, _⟩
  refine SemBWP.step (entryAt_lt (by wlt)) ?_
  intro at_ _ _ _ ⟨_, _⟩
  refine SemBWP.step (cellsM_words 5 (by wlt)) ?_
  intro e n₁ _ _ ⟨_, be, _, _⟩
  have p0 : 0 < n₁ := by omega
  have here := headD_lt be p0
  have next := headD_lt (below_drop be 6) p0
  refine SemBWP.step (sameDW_lt here (by dlt)) ?_
  intro is n₂ _ _ ⟨_, _⟩
  refine SemBWP.step (ltD_lt (here.mono (by omega)) (by dlt)) ?_
  intro x1 n₃ _ _ ⟨_, _⟩
  refine SemBWP.step (ltD_lt (by dlt) (next.mono (by omega))) ?_
  intro x2 _ _ _ ⟨_, _⟩
  bstep between _h
  bstep any _h
  bstep u _h
  bstep later h2
  rw [hd] at h2
  refine SemBWP.step (impliesM_lt (by wlt) (by wlt)) ?_
  intro _ _ _ _ _
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep one h3
  bstep i h4
  refine SemBWP.step (laterAt_bwp (by wlt)) ?_
  intro ⟨w, image⟩ _ _ _ ⟨_, _, li, ats⟩
  dsimp only at li ats ⊢
  refine SemBWP.step (cellsM_words 2 (by wlt)) ?_
  intro l n₄ _ _ ⟨_, bl, ll, vl⟩
  refine SemBWP.step (sameD_bwp (by dlt) (headD_lt bl (by omega))) ?_
  intro _ _ _ _ ⟨_, same⟩
  refine .pure fun _ _ _ => ?_
  bstep z _h
  have i4 := idx_lt be p0 4
  bstep known _h
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, vo⟩ ne
  have on : (V later.id).getLsbD 0 = true := by rw [h2, maskOf_getLsbD_zero]; simpa using ne
  have t : (true && (V later.id).getLsbD 0) = true := by rw [on]; rfl
  obtain ⟨small, vim, _⟩ := ats t
  have vo : V o.id = laterImage mem (V i.id) := by rw [vo, on, ← vim]; rfl
  refine ⟨V i.id, small, vo, ?_⟩
  have same := same t
  rw [headD_v (by omega), vl t, vim, ca] at same
  rw [vo]
  exact same.symm

end

/-! ## Every record of these regions -/

theorem sbpfEvidenceBook_small : ∀ src ∈ sbpfEvidenceBook.srcs, src.regionId < 2 ^ 64 := by
  intro s hs
  simp only [sbpfEvidenceBook, List.mem_append] at hs
  rcases hs with h | h
  · exact Nat.lt_trans (relocate_mem_regionId_lt s h) (by decide)
  · exact Nat.lt_of_le_of_lt (outerSrcs_meta s h).2.1 (by decide)

theorem laterContracts_else {k : Nat} (h : k ≠ 34 ∧ (k < 41 ∨ 43 < k)) : laterContracts H Q k = fun _ _ _ _ _ => True := by
  unfold laterContracts
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h.1]

/-- **Every record that derives in the book meets its region's contract**, of the four regions that have one here. -/
theorem later_known (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) (mem : Heap) (r : SRec) (hder : BookSem sbpfEvidenceBook mem sponge r) : Meets H Q mem r := by
  refine Closing.records_meet _ sbpfEvidenceBook_small _ mem (fun src hsrc a0 a1 fuelIn cs rs hcs hst hlog => ?_) r hder
  have log : ∀ qr ∈ (evalSrc src a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (Meets H Q mem) qr := fun qr m => ⟨(hlog qr m).1, fun c e => ((hlog qr m).2 c e).2⟩
  have none_ : src.regionId ≠ 34 ∧ (src.regionId < 41 ∨ 43 < src.regionId) → laterContracts H Q src.regionId mem a0 a1 cs (evalSrc src a0 a1 fuelIn cs rs).ret := fun h => by
    rw [laterContracts_else h]; trivial
  simp only [sbpfEvidenceBook, List.mem_append] at hsrc
  rcases hsrc with h | h
  · have := relocate_mem_regionId_lt src h
    exact none_ (by omega)
  · by_cases low : src.regionId ≠ 34 ∧ (src.regionId < 41 ∨ 43 < src.regionId)
    · exact none_ low
    · have at_ := outerSrcs_at (s := src) h
      have m := outerSrcs_meta src h
      have : src.regionId = 34 ∨ src.regionId = 41 ∨ src.regionId = 42 ∨ src.regionId = 43 := by omega
      rcases this with e | e | e | e <;> rw [e] at at_
      · obtain rfl : programSrc = src := Option.some.inj at_
        rw [programSrc_meta.1]
        exact Closing.meets_of_bwp (P := Asked34 mem) 34 "program" 1 4 program (fun _ _ _ _ _ _ _ h1 hv => program_bwp h1 hv) a0 a1 fuelIn cs rs hcs hst log
      · obtain rfl : deployedSrc = src := Option.some.inj at_
        rw [deployedSrc_meta.1]
        exact Closing.meets_of_bwp (P := Recorded H Q mem) 41 "deployed" 1 4 deployed (fun _ _ _ _ _ _ h0 _ hv => deployed_bwp hs hp h0 hv) a0 a1 fuelIn cs rs hcs hst log
      · obtain rfl : underSrc = src := Option.some.inj at_
        rw [underSrc_meta.1]
        exact Closing.meets_of_bwp (P := Rooted H Q mem) 42 "under" 1 8 under (fun _ _ _ _ _ _ _ h1 hv => under_bwp hs h1 hv) a0 a1 fuelIn cs rs hcs hst log
      · obtain rfl : climbSrc = src := Option.some.inj at_
        rw [climbSrc_meta.1]
        exact Closing.meets_of_bwp (P := Climbed H Q mem) 43 "climb" 1 6 climb (fun _ _ _ _ _ _ _ h1 hv => climb_bwp hs h1 hv) a0 a1 fuelIn cs rs hcs hst log

/-- What the entry's call of region 41 leaves: every deployed program from number `arg0` on is in the accounts whose root it was handed. -/
theorem deployed_known (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) {mem : Heap} {r : SRec} (hder : BookSem sbpfEvidenceBook mem sponge r) (region : r.region = 41#64) (ok : r.status = 0#64)
    {j : Word} (from_ : r.arg0.toNat ≤ j.toNat) (small : j.toNat < (mem 15#64).1.toNat) : InAccounts H Q (dgAt r.carry 0) (laterKey mem (laterImage mem j)) (laterName mem (laterImage mem j)) :=
  (later_known hs hp mem r hder).recorded region ok j from_ small

/-- An address that a call of region 34 takes for a deployed program is that of one of those that `begins_bwp` finds in the accounts. -/
theorem program_known (hs : IsComp H Q sponge) (hp : MlDsaBook.IsPerm sponge) {mem : Heap} {r : SRec} (hder : BookSem sbpfEvidenceBook mem sponge r) (region : r.region = 34#64) (ok : r.status = 0#64)
    (said : r.arg1 ≠ 0#64) {accounts : Dg} (found : ∀ j : Word, j.toNat < (mem 15#64).1.toNat → InAccounts H Q accounts (laterKey mem (laterImage mem j)) (laterName mem (laterImage mem j))) :
    InAccounts H Q accounts (dgAt r.carry 0) (laterName mem r.ret) := by
  have h := later_known hs hp mem r hder ok
  rw [region] at h
  obtain ⟨j, small, e, key⟩ := (show Asked34 mem r.arg0 r.arg1 r.carry r.ret from h) said
  have f := found j small
  rw [← e, key] at f
  exact f

#assert_std_axioms begins_bwp program_bwp later_known deployed_known program_known

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
