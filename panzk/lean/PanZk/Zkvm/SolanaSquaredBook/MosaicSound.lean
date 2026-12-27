-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Mosaic

/-! # What the venue room settles

Each discharged claim has an execution of one of the four fixed checkers, with
the ledger's instance and that claim digest on its input wires. Claims left for L1
retain their order. This is an operational specification of the checks in `checkLeg`.
It makes no assumption about a host verifier, or about a native market's economics. -/

namespace PanZk.Zkvm.SolanaSquared.Book.Mosaic

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-- Successful execution of a fixed, emitted venue checker. Its carry consists of the
instance and the digest. The replies to its reads and hashes must agree with the
same arena and sponge as the step. -/
def CheckedAt (k : Nat) (mem : Heap) (sponge : SpongeRel) (inst y : Dg) : Prop :=
  ∃ (i : Nat) (c : Dsig.Compiler.SlabCircuit.SlabCircuit) (a b fuel : Word) (cs : List Word) (rs : List Reply),
    k = rEntry + 4 + i ∧ venues[i]? = some c ∧ cs.length = 8 ∧
    dgAt cs 0 = inst ∧ dgAt cs 4 = y ∧
    let run := evalSrc (venueSrc i c) a b fuel cs rs
    run.status = 0#64 ∧ ∀ qr ∈ run.log, ReplyOk mem sponge qr

def Checked (mem : Heap) (sponge : SpongeRel) (inst y : Dg) : Prop :=
  ∃ k, CheckedAt k mem sponge inst y

/-- A selective, order-preserving discharge. -/
inductive Discharges (ok : Dg → Prop) : List Dg → List Dg → Prop where
  | nil : Discharges ok [] []
  | keep {y ys zs} : Discharges ok ys zs → Discharges ok (y :: ys) (y :: zs)
  | take {y ys zs} : ok y → Discharges ok ys zs → Discharges ok (y :: ys) zs

def Walk (H : Comp) (Q : Asked) (ok : Dg → Prop) (a target b result : Dg) : Prop :=
  ∃ ys zs, Discharges ok ys zs ∧ ChainIn H Q a ys ∧ chainFrom H a ys = target ∧
    ChainIn H Q b zs ∧ chainFrom H b zs = result

def Settled (H : Comp) (Q : Asked) (mem : Heap) (sponge : SpongeRel)
    (pre inst post : Dg) (outs : List Word) : Prop :=
  ∃ (x : Left) (pending : Dg), BookStep H Q pre inst post x ∧ zeroAc.In H Q x ∧
    Walk H Q (Checked mem sponge inst) Dg.zero (chain H x.claims) Dg.zero pending ∧
    outs = ({ zeroAc.after H x with claims := pending } : Ac).words

/-- The returned digest names the exact claims still to be shown. -/
theorem claims {mem : Heap} {pre inst post pending : Dg} {n : Word} {flows : List Word}
    {left : List Dg} (nb : ¬ Broken H Q) (hl : ChainIn H Q Dg.zero left) (he : chain H left = pending)
    (h : Settled H Q mem sponge pre inst post (n :: (pending.words ++ flows))) :
    ∃ x : Left, BookStep H Q pre inst post x ∧ Discharges (Checked mem sponge inst) x.claims left := by
  obtain ⟨x, d, st, hin, ⟨ys, zs, good, hy, ey, hz, ez⟩, outs⟩ := h
  simp only [Ac.words, List.cons.injEq] at outs
  have hd : pending = d := dg_of_words (List.append_inj outs.2 rfl).1
  have a := chain_eq nb hin.claims hy ey.symm
  have b := chain_eq nb hl hz (he.trans (hd.trans ez.symm))
  exact ⟨x, st, by rw [a, b]; exact good⟩

def contracts (H : Comp) (Q : Asked) (sponge : SpongeRel) : BookContracts nodeBook := fun k =>
  if k = 0 then fun mem _ _ cs ret => cs.length = 8 ∧
    Settled H Q mem sponge (dgAt cs 0) (dgAt cs 4) (recAt mem (mem ret).1)
      ((List.range 13).map (spineWord mem (mem ret).2))
  else if k < rEntry then stepContracts H Q k
  else if k = rEntry then fun mem _ _ cs ret => cs.length = 8 ∧ Entry H Q mem (dgAt cs 0) (dgAt cs 4) ret
  else if k ≤ rEntry + 3 then fun mem _ _ cs ret => cs.length = 16 ∧
    Walk H Q (Checked mem sponge (dgAt cs 12)) (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (recAt mem ret)
  else fun mem _ _ cs _ => cs.length = 8 ∧ CheckedAt k mem sponge (dgAt cs 0) (dgAt cs 4)

private def old : SOp → Bool := callsOf fun n => n != 8 && n != 16

private theorem stepCalls : (openSrc :: stepSrcs).all (fun s => s.ops.all old) = true := by decide +kernel

private theorem liftCall {mem : Heap} {c : SRec}
    (h : ContractCallOk (contracts H Q sponge) mem c)
    (len : (c.carry.length != 8 && c.carry.length != 16) = true) :
    ContractCallOk (stepContracts H Q) mem c := by
  intro ok
  have h := h ok
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at len
  dsimp only [contracts] at h
  split at h
  · exact absurd h.1 len.1
  split at h
  · exact h
  split at h
  · exact absurd h.1 len.1
  split at h
  · exact absurd h.1 len.2
  · exact absurd h.1 len.1

private theorem base (hs : IsComp H Q sponge) {src : SemSrc} (m : src ∈ stepSrcs) :
    RegionSatisfiesContract nodeBook sponge (contracts H Q sponge) src := by
  intro mem a b fuel cs rs len st log
  have low := List.all_eq_true.1 steps_calls src m
  simp only [Bool.and_eq_true] at low
  have low := of_decide_eq_true low.1
  have calls := List.all_eq_true.1 stepCalls src (List.mem_cons_of_mem _ m)
  dsimp only [contracts]
  rw [ite_eq_right (by omega), ite_eq_left low.2]
  exact solanaSquaredStepBook_regions hs src (List.mem_cons_of_mem _ m) mem a b fuel cs rs len st fun qr h =>
    ⟨(log qr h).1, fun c e => liftCall ((log qr h).2 c e)
      (evalSrc_calls src (few := fun n => n != 8 && n != 16) calls a b fuel cs rs qr h c e)⟩

private theorem start (hs : IsComp H Q sponge) :
    RegionSatisfiesContract nodeBook sponge (contracts H Q sponge) openSrc := by
  intro mem a b fuel cs rs len st log
  have calls := List.all_eq_true.1 stepCalls openSrc (List.mem_cons_self ..)
  exact ⟨len, entry_region hs mem a b fuel cs rs len st fun qr h =>
    ⟨(log qr h).1, fun c e => liftCall ((log qr h).2 c e)
      (evalSrc_calls openSrc (few := fun n => n != 8 && n != 16) calls a b fuel cs rs qr h c e)⟩⟩

private theorem checkedRegion {i : Nat} {c : Dsig.Compiler.SlabCircuit.SlabCircuit} (hc : venues[i]? = some c) :
    RegionSatisfiesContract nodeBook sponge (contracts H Q sponge) (venueSrc i c) := by
  intro mem a b fuel cs rs len st log
  have src := (semRegionC_no_slots (rEntry + 4 + i) s!"ssq_venue_{i}" 1 8 (venueCheck i c)).1
  have hi : (venueSrc i c).regionId = rEntry + 4 + i := by unfold venueSrc; rw [src]
  have hn : (venueSrc i c).ncarry = 8 := by unfold venueSrc; rw [src]
  rw [hn] at len
  rw [hi]
  dsimp only [contracts]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  exact ⟨len, i, c, a, b, fuel, cs, rs, rfl, hc, len, rfl, rfl, st, fun qr h => (log qr h).1⟩

private theorem visit_bwp {mem : Heap} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {p : W .u64} {a t b i : DW} (hp : p.id < n) (ha : a.Lt n) (ht : t.Lt n) (hb : b.Lt n) (hi : i.Lt n) :
    SemBWP mem sponge (ContractCallOk (contracts H Q sponge) mem) V g true n es (visit p a t b i)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
        Walk H Q (Checked mem sponge (i.v V)) (a.v V) (t.v V) (b.v V) (recAt mem (V o.id))) := by
  unfold visit
  bstep tag htag
  bstep k hk
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, gt⟩
  bstep q hq
  refine (bwp_callW (by wlt) (by wlt) (by wlt) fun w hw => ?_).weaken ?_
  · rcases List.mem_append.1 hw with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Nat.lt_of_lt_of_le (wires_lt ha w h) (by omega)
        · exact Nat.lt_of_lt_of_le (wires_lt ht w h) (by omega)
      · exact Nat.lt_of_lt_of_le (wires_lt hb w h) (by omega)
    · exact Nat.lt_of_lt_of_le (wires_lt hi w h) (by omega)
  intro o _ _ _ ⟨_, _, h, _⟩
  have h := h rfl rfl
  have gt := gt rfl
  rw [hk] at gt
  have big : rEntry < (V tag.1.id).toNat := gt
  dsimp only [contracts] at h
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h
  split at h
  · exact ⟨by omega, by omega, h.2⟩
  · exact absurd h.1 (by simp [DW.wires])

private theorem finishRegion :
    RegionSatisfiesContract nodeBook sponge (contracts H Q sponge) nodeFinish := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hc0 : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hc4 : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hc8 : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hc12 : DW.v V (dwAt 14) = dgAt cs 12 := Dg.ext (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide)) (hvc 15 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ finish (fun r _ _ => cs.length = 16 ∧
    Walk H Q (Checked mem sponge (dgAt cs 12)) (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (recAt mem (V r.id)))
  rw [← hc0, ← hc4, ← hc8, ← hc12]
  unfold finish
  try dsimp only [W.fromHashPtr]
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h⟩
  bfrag allocD_bwp (by dlt) with r hr
  exact .pure fun _ _ _ => ⟨hcs, [], [], .nil, trivial, h rfl, trivial, hr.symm⟩

private theorem keepRegion (hs : IsComp H Q sponge) :
    RegionSatisfiesContract nodeBook sponge (contracts H Q sponge) nodeKeep := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hc0 : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hc4 : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hc8 : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hc12 : DW.v V (dwAt 14) = dgAt cs 12 := Dg.ext (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide)) (hvc 15 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ keep (fun r _ _ => cs.length = 16 ∧
    Walk H Q (Checked mem sponge (dgAt cs 12)) (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (recAt mem (V r.id)))
  rw [← hc0, ← hc4, ← hc8, ← hc12]
  unfold keep
  try dsimp only [W.fromHashPtr]
  bstep p hp
  bfrag readD_bwp (by wlt) with y hy
  bfrag hashD_bwp hs (by dlt) (by dlt) with a ha
  bfrag hashD_bwp hs (by dlt) (by dlt) with b hb
  bstep q hq
  refine (visit_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, _, walk⟩
  rw [ha.1, hb.1] at walk
  obtain ⟨ys, zs, d, h, e, j, f⟩ := walk
  exact ⟨hcs, _ :: ys, _ :: zs, .keep d, ⟨ha.2, h⟩, e, ⟨hb.2, j⟩, f⟩

private theorem dischargeRegion (hs : IsComp H Q sponge) :
    RegionSatisfiesContract nodeBook sponge (contracts H Q sponge) nodeTake := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hc0 : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hc4 : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hc8 : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  have hc12 : DW.v V (dwAt 14) = dgAt cs 12 := Dg.ext (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide)) (hvc 15 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ discharge (fun r _ _ => cs.length = 16 ∧
    Walk H Q (Checked mem sponge (dgAt cs 12)) (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (recAt mem (V r.id)))
  rw [← hc0, ← hc4, ← hc8, ← hc12]
  unfold discharge
  try dsimp only [W.fromHashPtr]
  bstep p hp
  bfrag readD_bwp (by wlt) with y hy
  bstep u hu
  bstep data hd
  bstep k hk
  bstep req gt
  bstep q hq
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) fun w hw => ?_) ?_
  · rcases List.mem_append.1 hw with h | h
    · exact Nat.lt_of_lt_of_le (wires_lt (x := dwAt 14) (n := 19) ⟨by wlt, by wlt, by wlt, by wlt⟩ w h) (by omega)
    · exact wires_lt (by dlt) w h
  intro _ _ _ _ ⟨_, _, checked, _⟩
  have checked := checked rfl rfl
  rw [hk] at gt
  have big : rEntry + 3 < (V data.1.id).toNat := gt
  dsimp only [contracts] at checked
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at checked
  have ok : Checked mem sponge (DW.v V (dwAt 14)) (y.v V) := ⟨_, checked.2⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with a ha
  bstep q' hq'
  refine (visit_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, _, walk⟩
  rw [ha.1] at walk
  obtain ⟨ys, zs, d, h, e, j, f⟩ := walk
  exact ⟨hcs, y.v V :: ys, zs, .take ok d, ⟨ha.2, h⟩, e, j, f⟩

private theorem entryRegion : RegionSatisfiesContract nodeBook sponge (contracts H Q sponge) nodeEntry := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hi : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ closeVenues (fun r _ _ => cs.length = 8 ∧ Settled H Q mem sponge (dgAt cs 0) (dgAt cs 4)
    (recAt mem (mem (V r.id)).1) ((List.range 13).map (spineWord mem (mem (V r.id)).2)))
  rw [← hp, ← hi]
  unfold closeVenues
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  bstep zero h0
  bstep k h1
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) fun w hw => ?_) ?_
  · rcases List.mem_append.1 hw with h | h
    · exact Nat.lt_of_lt_of_le (wires_lt (x := dwAt 2) (n := 11) ⟨by wlt, by wlt, by wlt, by wlt⟩ w h) (by omega)
    · exact Nat.lt_of_lt_of_le (wires_lt (x := dwAt 6) (n := 11) ⟨by wlt, by wlt, by wlt, by wlt⟩ w h) (by omega)
  intro r _ _ _ ⟨_, _, step, _⟩
  have step := step rfl rfl
  dsimp only at step
  rw [h1] at step
  have step : Entry H Q mem (DW.v V (dwAt 2)) (DW.v V (dwAt 6)) (V r.id) := step.2
  obtain ⟨x, bs, hin, out⟩ := entry_step step
  bstep c0 e0
  bstep c1 e1
  bstep c2 e2
  bstep c3 e3
  bstep c4 e4
  bstep c5 e5
  bstep nine h9
  bstep t e6
  bfrag visit_bwp (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) with ptr rest
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro pending _ _ _ ⟨_, ⟨_, _, _, _⟩, he⟩
  have he := he rfl
  bstep s4 f4
  bstep s3 f3
  bstep s2 f2
  bstep s1 f1
  bstep s0 f0
  bstep ret f
  dsimp only [W.toConsPtr] at e0 e1 e2 e3 e4 e5
  refine .pure fun _ _ _ => ⟨hcs, x, pending.v V, ?_, hin, ?_, ?_⟩
  · rw [f]; exact e0.1 ▸ bs
  · -- The four words after the first are the digest of the claims.
    have claims : DW.v V ⟨c2.1, c3.1, c4.1, c5.1⟩ = chain H x.claims := by
      simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, Ac.words, Ac.after, Dg.words, List.cons_append, List.cons.injEq] at out
      obtain ⟨_, o₁, o₂, o₃, o₄, _⟩ := out
      refine Dg.ext ?_ ?_ ?_ ?_
      all_goals simp only [DW.v, e0.2, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1]
      · exact o₁
      · exact o₂
      · exact o₃
      · exact o₄
    rw [dw0 h0, claims, ← he] at rest; exact rest
  · simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, Ac.words, Ac.after, Dg.words, List.cons_append, List.cons.injEq] at out ⊢
    obtain ⟨o₀, _, _, _, _, o₅⟩ := out
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [f, f0, f1, f2, f3, f4, e0.1, e0.2, e1.1, e1.2, e2.2, e3.2, e4.2, e5.2]
    · exact o₀
    · rfl
    · rfl
    · rfl
    · rfl
    · exact o₅

theorem regions (hs : IsComp H Q sponge) :
    ∀ src ∈ nodeBook.srcs, RegionSatisfiesContract nodeBook sponge (contracts H Q sponge) src := by
  intro src m
  change src ∈ nodeEntry :: (stepSrcs ++ [openSrc, nodeFinish, nodeKeep, nodeTake] ++ venueSrcs) at m
  rcases List.mem_cons.1 m with rfl | m
  · exact entryRegion
  rcases List.mem_append.1 m with m | m
  · rcases List.mem_append.1 m with m | m
    · exact base hs m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact start hs
    · exact finishRegion
    · exact keepRegion hs
    · exact dischargeRegion hs
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
    have hc : venues[x.2]? = some x.1 := List.mem_zipIdx_iff_getElem?.1 hx
    exact checkedRegion (i := x.2) (c := x.1) hc

/-- The emitter checks the anchor gate on the concrete book before writing its bytes.
The remaining hypotheses are the step proof's ordinary compiled trace obligations. -/
theorem sound (hs : IsComp H Q sponge) (anchors : checkBookAnchors nodeBook 0 = true) (obl : Bool)
    (mem : Heap) (lanes : List (SemSrc × (Nat → BitVec 64)))
    (hSat : ∀ l ∈ lanes, l.1 ∈ nodeBook.srcs ∧ (SemReg.compile l.1).circuit.Sat l.2 ∧ (SemReg.compile l.1).FieldSat l.2)
    (hExec : ∀ l ∈ lanes, ∀ p ∈ (SemReg.compile l.1).execPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ m ∈ lanes, p.vals.map l.2 = (SemReg.compile m.1).record.map m.2)
    (hArena : ∀ l ∈ lanes, ∀ p ∈ (SemReg.compile l.1).arenaPorts, (l.2 p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map l.2 = [(mem (l.2 a)).1, (mem (l.2 a)).2])
    (hHash : ∀ l ∈ lanes, ∀ p ∈ (SemReg.compile l.1).hashPorts, (l.2 p.en).getLsbD 0 = true → sponge (p.vals.map l.2))
    (hTable : ∀ l ∈ lanes, ∀ tp, Effect.tread tp ∈ (SemReg.compile l.1).effects → (l.2 tp.en).getLsbD 0 = true →
      ∃ j < tp.tbl.length, l.2 tp.key = BitVec.ofNat 64 j ∧ tp.vals.map l.2 = tp.tbl.getD j [])
    (we : Nat → BitVec 64)
    (hEntrySat : (stateEntryCircuit stepAbi obl).Sat we)
    (hwe : we entryWEn = BitVec.allOnes 64)
    (hRoot : ∃ m ∈ lanes, (stateEntryRecord stepAbi obl).map we = (SemReg.compile m.1).record.map m.2)
    (hEntryArena : ∀ p ∈ stateEntryArenaPorts stepAbi obl, (we p.en).getLsbD 0 = true →
      ∃ a, p.addr = some a ∧ p.vals.map we = [(mem (we a)).1, (mem (we a)).2])
    (hEntryReg : we entryWRegion = 0#64) (hOk : we entryWStatus = 0#64) :
    Settled H Q mem sponge (dgAt (entryPreRoots.map we) 0) (dgAt ((stateEntryArgs stepAbi obl).map we) 0) (dgAt (entrySettledRoots.map we) 0)
      ((stateEntryOuts stepAbi obl).map we) := by
  obtain ⟨hC, hSettled, hOuts⟩ := (state_entry_contract nodeBook stepAbi 0 obl anchors sponge
    (contracts H Q sponge) (regions hs) mem lanes hSat hExec hArena hHash hTable we hEntrySat hwe hRoot
    hEntryArena hEntryReg).1 hOk
  obtain ⟨x, d, st, hin, rest, hw⟩ := hC.2
  refine ⟨x, d, ?_, hin, rest, ?_⟩
  · have e : dgAt (entrySettledRoots.map we) 0 = recAt mem (mem (we entryWRet0)).1 := by rw [hSettled]; rfl
    rw [e]; exact st
  · rw [← hw]
    simp only [stateEntryOuts, stepAbi, List.map_map]
    exact List.map_congr_left fun j hj => hOuts j (List.mem_range.mp hj)

/-- With no receipt, every claim of the authenticated ledger step passed
one of the four checkers on the very instance used at entry. -/
theorem closed {mem : Heap} {pre inst post : Dg} {n : Word} {flows : List Word}
    (nb : ¬ Broken H Q)
    (h : Settled H Q mem sponge pre inst post (n :: (Dg.zero.words ++ flows))) :
    ∃ x : Left, BookStep H Q pre inst post x ∧ ∀ y ∈ x.claims, Checked mem sponge inst y := by
  obtain ⟨x, step, ok⟩ := claims (left := []) nb trivial rfl h
  refine ⟨x, step, ?_⟩
  suffices ∀ {ys zs}, Discharges (Checked mem sponge inst) ys zs → zs = [] →
      ∀ y ∈ ys, Checked mem sponge inst y from this ok rfl
  intro ys zs d
  induction d with
  | nil => simp
  | keep => simp
  | take h _ ih => exact fun e => List.forall_mem_cons.2 ⟨h, ih e⟩

#assert_std_axioms claims sound closed

end PanZk.Zkvm.SolanaSquared.Book.Mosaic
