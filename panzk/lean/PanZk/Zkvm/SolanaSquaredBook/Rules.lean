-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.Program

/-!
# Rules for the step book's fragments

`bstep o h` runs the next operation of a region's proof, naming its result `o` and what is known of it `h`.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-- A wire's index bound. -/
macro "wlt" : tactic => `(tactic| first | omega | (dsimp only [cw, dwAt, W.toConsPtr, W.toHashPtr, W.fromConsPtr, W.fromHashPtr]; omega))
/-- A digest's. -/
macro "dlt" : tactic => `(tactic| first
  | exact DW.Lt.mono (by assumption) (by omega)
  | exact ⟨by wlt, by wlt, by wlt, by wlt⟩
  | (dsimp only [cw]; first | exact DW.Lt.mono (by assumption) (by omega) | exact ⟨by wlt, by wlt, by wlt, by wlt⟩))
/-- Every digest of a list. -/
macro "dall" : tactic => `(tactic| repeat first
  | exact fun _ h => absurd h List.not_mem_nil
  | refine List.forall_mem_cons.2 ⟨by dlt, ?_⟩)

@[simp] theorem maskOf_bit (b : Bool) : (maskOf b)[0] = b := by cases b <;> rfl

theorem guard_true {p : Prop} (h : true = true → p) : p := h rfl

open Lean Meta Elab Tactic in
elab "bstep" o:ident h:ident : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``SemBWP 11 do throwError "bstep: not a program"
  let m := (tgt.getAppArgs)[9]!.consumeMData.headBeta
  unless m.isAppOfArity ``Bind.bind 6 do throwError "bstep: no operation left in{indentExpr m}"
  let some n := (m.getAppArgs)[4]!.consumeMData.getAppFn.constName? | throwError "bstep: head"
  let w (t : TSyntax `term) : TacticM Unit := do
    evalTactic (← `(tactic| refine (SemBWP.of_semWP $t).step ?_))
    evalTactic (← `(tactic| (intro $o _ _ _ ⟨_, _, _, $h⟩; (try dsimp only))))
  let r (t : TSyntax `term) : TacticM Unit := do
    evalTactic (← `(tactic| refine (SemBWP.of_semWP $t).step ?_))
    evalTactic (← `(tactic| (intro _ _ _ _ ⟨_, _, $h⟩; (try dsimp only); try (replace $h := guard_true $h))))
  if n == ``arg0W then w (← `(wp_arg0W _ (by wlt)))
  else if n == ``constW then w (← `(wp_constW _))
  else if n == ``andW then w (← `(wp_andW (by wlt) (by wlt)))
  else if n == ``orW then w (← `(wp_orW (by wlt) (by wlt)))
  else if n == ``notW then w (← `(wp_notW (by wlt)))
  else if n == ``shlW then w (← `(wp_shlW (by wlt)))
  else if n == ``shrW then w (← `(wp_shrW (by wlt)))
  else if n == ``addW then w (← `(wp_addW (by wlt) (by wlt)))
  else if n == ``subW then w (← `(wp_subW (by wlt) (by wlt)))
  else if n == ``addKW then w (← `(wp_addKW (by wlt)))
  else if n == ``neZeroW then w (← `(wp_neZeroW (by wlt)))
  else if n == ``bit0W then w (← `(wp_bit0W (by wlt)))
  else if n == ``eqW then w (← `(wp_eqW (by wlt) (by wlt)))
  else if n == ``ltW then w (← `(wp_ltW (by wlt) (by wlt)))
  else if n == ``muxW then w (← `(wp_muxW (by wlt) (by wlt) (by wlt)))
  else if n == ``requireW then r (← `(wp_requireW (by wlt)))
  else if n == ``requireEqW then r (← `(wp_requireEqW (by wlt) (by wlt)))
  else if n == ``requireLtW then r (← `(wp_requireLtW (by wlt) (by wlt)))
  else if n == ``consReadW then
    evalTactic (← `(tactic| refine (bwp_consReadW (by wlt)).step ?_))
    evalTactic (← `(tactic| (intro $o _ _ _ ⟨_, _, _, $h, _⟩; (try dsimp only); try (replace $h := guard_true $h))))
  else if n == ``consAllocW then
    evalTactic (← `(tactic| refine (bwp_consAllocW (by wlt) (by wlt)).step ?_))
    evalTactic (← `(tactic| (intro $o _ _ _ ⟨_, _, $h, _⟩; (try dsimp only); try (replace $h := guard_true $h))))
  else throwError "bstep: {n}"

/-- `bstep` for a fragment, by its rule. -/
macro "bfrag" t:term " with " o:ident h:ident : tactic => `(tactic| (
  refine SemBWP.step $t ?_
  intro $o _ _ _ ⟨_, _, $h⟩
  (try dsimp only)
  try (replace $h := guard_true $h)))

section
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem portM_bwp {p : DW} {d0 a d1 zero : W .u64} (hp : p.Lt n) (h0 : d0.id < n) (ha : a.id < n) (h1 : d1.id < n)
    (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (portM p d0 a d1 zero) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      PortAdd (p.v V) (V d0.id) (V a.id) (V d1.id) (o.v V)) := by
  obtain ⟨pa, pb, pc, pd⟩ := hp
  unfold portM
  bstep one h1
  bstep two h2
  bstep az h3
  bstep isTwo h4
  bstep notTwo h5
  bstep e h6
  bstep ok₁ h7
  bstep ok h8
  bstep u h9
  refine SemBWP.step (smallM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, s0⟩; have s0 := s0 rfl
  bstep b h10
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, s1⟩; have s1 := s1 rfl
  bstep v h11
  refine SemBWP.step (smallM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, s2⟩; have s2 := s2 rfl
  bstep d h12
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, s3⟩; have s3 := s3 rfl
  bstep c h13
  bstep few h14
  bstep m h15
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by wlt⟩, ?_⟩
  rw [h10] at s1
  refine ⟨s0, h10, by simpa only [DW.v, h10] using s1, ?_⟩
  simp only [DW.v]
  rw [h3, z] at h11 h13
  rw [h3, z, h5, h4, h2, maskOf_not_eq, SemBookWP.maskOf_and_val] at h14
  rw [h8, h7, h6, h5, h4, h3, h2, z, maskOf_not_eq, maskOf_or_maskOf, maskOf_or_maskOf, maskOf_getLsbD_zero] at h9
  rw [h15, h14, h1, h2]
  by_cases q : V a.id = 0#64
  · refine .inl ⟨q, ?_, ?_, ?_⟩
    · rw [h13]; simp [q]
    · rw [h12, h11]; simp [q]
    · by_cases t : V p.a.id = 2#64 <;> simp [q, t]
  · have hv : V v.id = V d1.id := by rw [h11]; simp [q]
    refine .inr ⟨q, ?_, by rw [← hv]; exact s2, ?_, ?_, by rw [h12, hv], s3⟩
    · simpa [q] using h9
    · simp [q]
    · rw [h13]; simp [q]

theorem flowM_bwp {fa fv a v zero : W .u64} (h0 : fa.id < n) (h1 : fv.id < n) (h2 : a.id < n) (h3 : v.id < n)
    (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (flowM fa fv a v zero) (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧
      FlowAdd (V fa.id) (V fv.id) (V a.id) (V v.id) (V o.1.id) (V o.2.id)) := by
  unfold flowM
  bstep az e1
  bstep vz e2
  bstep skip e3
  bstep f0 e4
  bstep fe e5
  bstep ok₁ e6
  bstep ok e7
  bstep x e8
  bstep u e9
  refine SemBWP.step (smallM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, s0⟩; have s0 := s0 rfl
  bstep s e10
  refine SemBWP.step (smallM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, s1⟩; have s1 := s1 rfl
  bstep r e11
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, ?_⟩
  rw [e1, e2, z, maskOf_or_maskOf] at e3
  rw [e3, maskOf_getLsbD_zero, z] at e9
  rw [e3, maskOf_getLsbD_zero] at e11
  rw [e7, e6, e5, e4, e3, z, maskOf_or_maskOf, maskOf_or_maskOf, maskOf_getLsbD_zero] at e8
  simp only [Bool.or_eq_true, decide_eq_true_eq] at e8 e9 e11
  by_cases q : V a.id = 0#64 ∨ V v.id = 0#64
  · refine .inl ⟨q, by simpa [q] using e11, ?_⟩
    rw [e10, e9]; simp [q]
  · have hu : V u.id = V v.id := by simpa [q] using e9
    refine .inr ⟨fun t => q (.inl t), ?_, by rw [← hu]; exact s0, s1, by simpa [q] using e11, by rw [e10, hu]⟩
    rcases e8 with (h | h) | h
    · exact absurd h q
    · exact .inl h
    · exact .inr h

theorem tagM_bwp {t : W .u64} (ht : t.id < n) :
    SemBWP mem sponge CallOk V g true n es (tagM t) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (V t.id = tagPlain ∨ V t.id = tagFloor) ∧ V o.id = maskOf (decide (V t.id = tagFloor))) := by
  unfold tagM
  bstep a e1
  bstep b e2
  bstep x e3
  bstep y e4
  bstep ok e5
  bstep u e6
  refine .pure fun _ _ _ => ⟨by omega, by wlt, ?_, by rw [e4, e2]⟩
  rw [e5, e4, e3, e2, e1, maskOf_or_maskOf, maskOf_getLsbD_zero] at e6
  simpa using e6

/-- The six digests read by the account reader, two cells apiece. -/
def vkRecordAt (mem : Heap) (p : Word) : List Dg :=
  [recAt mem p, recAt mem (p + 2#64), recAt mem (p + 4#64), recAt mem (p + 6#64), recAt mem (p + 8#64), recAt mem (p + 10#64)]

/-- The six blocks of a record at `p`. -/
theorem readVk_bwp {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g true n es (readVk p) (fun o n' _ => n ≤ n' ∧
      (o.1.Lt n' ∧ o.2.1.Lt n' ∧ o.2.2.1.Lt n' ∧ o.2.2.2.1.Lt n' ∧ o.2.2.2.2.1.Lt n' ∧ o.2.2.2.2.2.Lt n') ∧
      [o.1.v V, o.2.1.v V, o.2.2.1.v V, o.2.2.2.1.v V, o.2.2.2.2.1.v V, o.2.2.2.2.2.v V] = vkRecordAt mem (V p.id)) := by
  unfold readVk
  bfrag readD_bwp (by wlt) with k h1
  bstep p1 e1
  bfrag readD_bwp (by wlt) with vk h2
  bstep p2 e2
  bfrag readD_bwp (by wlt) with m h3
  bstep p3 e3
  bfrag readD_bwp (by wlt) with fl h4
  bstep p4 e4
  bfrag readD_bwp (by wlt) with cm h5
  bstep p5 e5
  bfrag readD_bwp (by wlt) with pt h6
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩, ?_⟩
  dsimp only
  rw [h1, h2, h3, h4, h5, h6, e1, e2, e3, e4, e5]
  rfl

end

/-! ## Calls and items -/

/-- All wires are defined before `n`. -/
structure CW.Lt (c : CW) (n : Nat) : Prop where
  acc : c.acc.Lt n
  done : c.done.Lt n
  reg : c.reg.Lt n
  inst : c.inst.Lt n
  tx : c.tx.Lt n
  nm : c.nm.Lt n
  ev : c.ev.Lt n
  claims : c.claims.Lt n
  deposits : c.deposits.Lt n
  exits : c.exits.Lt n
  pay : c.pay.Lt n
  vault : c.vault.id < n
  fees : c.fees.id < n
  inbox : c.inbox.id < n
  slot : c.slot.id < n
  bond : c.bond.id < n
  fn : c.fn.id < n
  fa : c.fa.id < n
  fv : c.fv.id < n
  op : c.op.id < n
  wr : c.wr.id < n
  acts : c.acts.id < n

theorem CW.Lt.mono {c : CW} {n m : Nat} (h : c.Lt n) (l : n ≤ m) : c.Lt m :=
  ⟨h.acc.mono l, h.done.mono l, h.reg.mono l, h.inst.mono l, h.tx.mono l, h.nm.mono l, h.ev.mono l, h.claims.mono l, h.deposits.mono l,
    h.exits.mono l, h.pay.mono l, Nat.lt_of_lt_of_le h.vault l, Nat.lt_of_lt_of_le h.fees l, Nat.lt_of_lt_of_le h.inbox l,
    Nat.lt_of_lt_of_le h.slot l, Nat.lt_of_lt_of_le h.bond l, Nat.lt_of_lt_of_le h.fn l, Nat.lt_of_lt_of_le h.fa l, Nat.lt_of_lt_of_le h.fv l,
    Nat.lt_of_lt_of_le h.op l, Nat.lt_of_lt_of_le h.wr l, Nat.lt_of_lt_of_le h.acts l⟩

theorem CW.Lt.wires {c : CW} {n : Nat} (h : c.Lt n) : ∀ w ∈ c.wires, w.id < n := by
  intro w hw
  have d : ∀ {x : DW}, x.Lt n → w ∈ x.wires → w.id < n := by
    intro x hx m
    simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact hx.a
    · exact hx.b
    · exact hx.c
    · exact hx.d
  simp only [CW.wires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ((((((((((m | m) | m) | m) | m) | m) | m) | m) | m) | m) | m) | m
  · exact d h.acc m
  · exact d h.done m
  · exact d h.reg m
  · exact d h.inst m
  · exact d h.tx m
  · exact d h.nm m
  · exact d h.ev m
  · exact d h.claims m
  · exact d h.deposits m
  · exact d h.exits m
  · exact d h.pay m
  · rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.vault
    · exact h.fees
    · exact h.inbox
    · exact h.slot
    · exact h.bond
    · exact h.fn
    · exact h.fa
    · exact h.fv
    · exact h.op
    · exact h.wr
    · exact h.acts

theorem cw_lt {n : Nat} (h : 58 ≤ n) : cw.Lt n := by
  constructor <;> first
    | exact Nat.lt_of_lt_of_le (by decide) h
    | exact ⟨Nat.lt_of_lt_of_le (by decide) h, Nat.lt_of_lt_of_le (by decide) h, Nat.lt_of_lt_of_le (by decide) h, Nat.lt_of_lt_of_le (by decide) h⟩

theorem cx_of (V : Nat → Word) (c : CW) : Cx.of (c.wires.map fun w => V w.id) = c.cx V := by
  simp only [CW.wires, DW.wires, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
  rfl
theorem ac_of (V : Nat → Word) (c : CW) : Ac.of (c.wires.map fun w => V w.id) = c.ac V := by
  simp only [CW.wires, DW.wires, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
  rfl

variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- Child calls meet the input contract. A successful return meets the output contract,
which can account for the row executed by this activation. -/
def RegionAdvances (book : SemBook) (sponge : SpongeRel)
    (Contracts Returns : BookContracts book) (src : SemSrc) : Prop :=
  ∀ (mem : Heap) (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (rs : List Reply),
    cs.length = src.ncarry →
    (evalSrc src a0 a1 fuelIn cs rs).status = 0#64 →
    (∀ qr ∈ (evalSrc src a0 a1 fuelIn cs rs).log, EnvLogOk mem sponge (ContractCallOk Contracts mem) qr) →
    Returns src.regionId mem a0 a1 cs (evalSrc src a0 a1 fuelIn cs rs).ret

/-- Discharge `RegionAdvances` for a `SemDsl` (`SemM.regionC`) region via `SemBWP` + `sem_bvcgen`! -/
theorem regionAdvances_of_bwp {α : SemTy}
    (book : SemBook) (sponge : SpongeRel) (Contracts Returns : BookContracts book)
    (regionId : Nat) (name : String) (cost ncarry : Nat) (prog : SemM (W α))
    (hbwp : ∀ (mem : Heap) (a0 a1 : BitVec 64) (cs : List (BitVec 64)),
      cs.length = ncarry →
      ∀ (V : Nat → BitVec 64) (es₁ : ESt),
        V 0 = a0 →
        V 1 = a1 →
        (∀ i < ncarry, V (2 + i) = cs.getD i 0#64) →
        SemBWP mem sponge (ContractCallOk Contracts mem) V ⟨2 + ncarry⟩ true (3 + ncarry) es₁
          prog (fun retW _ _ => Returns regionId mem a0 a1 cs (V retW.id))) :
    RegionAdvances book sponge Contracts Returns (SemM.regionC regionId name cost ncarry prog) := by
  intro mem a0 a1 fuelIn cs rs hcs hstatus hlog
  obtain ⟨hsrc, hnof, _, _⟩ := semRegionC_no_slots regionId name cost ncarry prog
  let src := SemM.regionC regionId name cost ncarry prog
  have hrid : src.regionId = regionId := by show (SemM.regionC ..).regionId = regionId; rw [hsrc]
  have hnc : src.ncarry = ncarry := by show (SemM.regionC ..).ncarry = ncarry; rw [hsrc]
  rw [hnc] at hcs
  rw [hrid]
  refine (SemM.evalSrcC_wp regionId name cost ncarry prog a0 a1 fuelIn cs hcs rs
    (fun ret log =>
      (∀ qr ∈ log, EnvLogOk mem sponge (ContractCallOk Contracts mem) qr) →
      Returns regionId mem a0 a1 cs ret)
    (fun V es₁ h0 h1 hvc _ => ⟨fun hlen₁ hgLt hgBit hAgF hStF hLogF =>
      (hbwp mem a0 a1 cs hcs V es₁ h0 h1 hvc).hold hlen₁ hgLt hgBit hAgF hStF hLogF⟩)
    hstatus).2 hlog

abbrev PaysRow (H : Comp) (Q : Asked) (sponge : SpongeRel) (budget : Option Nat) :=
  RegionAdvances solanaSquaredStepBook sponge (stepContractsAt H Q budget)
    (stepContractsAt H Q (budget.map Nat.succ))

variable {budget : Option Nat}

theorem contract_item {k : Nat} (h : 3 ≤ k) (l : k < 3 + items) {a0 a1 : Word} {cs : List Word} {ret : Word} :
    stepContractsAt H Q budget k mem a0 a1 cs ret = ItemAt H Q budget k mem (Cx.of cs) (Ac.of cs) ret := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  dsimp only [stepContractsAt]
  rw [ite_eq_left (show j < items by omega)]

theorem item_of_call {k : Nat} (h : 3 ≤ k) (l : k < 3 + items) {a0 a1 : Word} {cs : List Word} {ret : Word} (c : stepContractsAt H Q budget k mem a0 a1 cs ret) :
    ItemAt H Q budget k mem (Cx.of cs) (Ac.of cs) ret := by rwa [contract_item h l] at c

theorem contract_tree {a0 n : Word} {cs : List Word} {ret : Word} : stepContractsAt H Q budget rTree mem a0 n cs ret =
    ∀ i, LeftOf H (dgAt cs 0) n.toNat i → Under32 H Q i (dgAt cs 4) (dgAt cs 8) n.toNat (recAt mem (mem ret).1) (recAt mem (mem ret).2) := rfl

theorem contract_nest {a0 n : Word} {cs : List Word} {ret : Word} : stepContractsAt H Q budget rNest mem a0 n cs ret =
    ∀ i, LeftOf H (dgAt cs 0) n.toNat i → Rises H Q i (dgAt cs 4) (dgAt cs 8) (n.toNat + 1) (recAt mem (mem ret).1) (recAt mem (mem ret).2) := rfl

theorem contract_lone {a0 n : Word} {cs : List Word} {ret : Word} : stepContractsAt H Q budget rLone mem a0 n cs ret =
    Lone H Q (cs.getD 0 0#64).toNat n.toNat (dgAt cs 1) (dgAt cs 5) (recAt mem ret) := rfl

/-- The call of the next item, whichever it is. -/
theorem jumpM_bwp {p : W .u64} {c : CW} (hp : p.id < n) (hc : c.Lt n) :
    SemBWP mem sponge (ContractCallOk (stepContractsAt H Q budget) mem) V g true n es (jumpM p c) (fun o _ _ =>
      ∃ k, ItemAt H Q budget k mem (c.cx V) (c.ac V) (V o.id)) := by
  unfold jumpM
  bstep t h1
  bstep three h2
  bstep k h5
  bstep all h6
  bstep u h3
  bstep q h4
  refine (bwp_callW (by wlt) (by wlt) (by wlt) fun w m => Nat.lt_of_lt_of_le (hc.wires w m) (by omega)).weaken ?_
  intro o _ _ _ ⟨_, _, h, _⟩
  rw [h6, h5, h2] at h3
  have lt := (V t.1.id).isLt
  have low : ((V t.1.id) - 3#64).toNat < items := h3
  rw [BitVec.toNat_sub] at low
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, items] at low lt
  have := h rfl rfl
  dsimp only at this
  rw [contract_item (by omega) (by simp only [items]; omega)] at this
  rw [cx_of, ac_of] at this
  exact ⟨_, this⟩

/-- **An item's region meets its contract** when its program does on the wires `cw`. -/
theorem item_region {k : Nat} (name : String) (prog : SemM (W .u64)) (is : 3 ≤ k ∧ k < 3 + items)
    (h : ∀ (mem : Heap) (V : Nat → Word) (es : ESt),
      SemBWP mem sponge (ContractCallOk (stepContractsAt H Q budget) mem) V ⟨57⟩ true 58 es prog
        (fun o _ _ => ItemAt H Q (budget.map Nat.succ) k mem (cw.cx V) (cw.ac V) (V o.id))) :
    PaysRow H Q sponge budget (SemM.regionC k name 1 ncarry prog) := by
  apply regionAdvances_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  refine (h mem V es₁).weaken fun o _ _ _ hi => ?_
  have e : cs = cw.wires.map fun w => V w.id := by
    apply List.ext_getElem
    · rw [hcs]; rfl
    · intro i h₁ h₂
      have hi : i < ncarry := hcs ▸ h₁
      have := hvc i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, Option.getD_some] at this
      rw [← this, List.getElem_map]
      congr 1
      have all : ∀ i : Fin ncarry, (cw.wires[i.val]?.map (·.id)) = some (2 + i.val) := by decide
      have a := all ⟨i, hi⟩
      rw [List.getElem?_eq_getElem (by simpa using h₂)] at a
      exact (Option.some.inj a).symm
  rw [← cx_of, ← ac_of, ← e] at hi
  show stepContractsAt H Q (budget.map Nat.succ) k mem a0 a1 cs (V o.id)
  rw [contract_item is.1 is.2]; exact hi

/-- An item starts at wire 58. Reuse the input bounds for fields it carries unchanged. -/
theorem CW.Lt.of_cw {c : CW} {m : Nat} (h : 58 ≤ m) (step : cw.Lt m → c.Lt m) : c.Lt m :=
  step (cw_lt h)

/-- After its step an item's program jumps: `k` is the next region and `h` its contract. -/
macro "bjump" k:ident h:ident : tactic => `(tactic| (
  refine (jumpM_bwp (by wlt) (by
    -- The entry region builds a fresh carry before the first item.
    try (refine CW.Lt.of_cw (by omega) ?_; intro old; cases old)
    constructor <;> first
      | assumption
      | (dsimp only; omega)
      | (dsimp only; exact DW.Lt.mono (by assumption) (by omega))
      | (dsimp only [cw]; omega)
      | (dsimp only [cw]; exact ⟨by wlt, by wlt, by wlt, by wlt⟩))).weaken ?_
  intro _ _ _ _ ⟨$k, $h⟩))

theorem climbM_bwp {gVal : Bool} {sib idx : W .u64} {levels : Word} {v w : DW} (hs : sib.id < n) (hi : idx.id < n)
    (hv : v.Lt n) (hw : w.Lt n) :
    SemBWP mem sponge (ContractCallOk (stepContractsAt H Q budget) mem) V g gVal n es (climbM sib idx levels v w) (fun o n' _ => n ≤ n' ∧
      (o.1.Lt n' ∧ o.2.Lt n') ∧
      (gVal = true → Climbs H Q (V idx.id).toNat levels.toNat (v.v V) (w.v V) (o.1.v V) (o.2.v V))) := by
  obtain ⟨_, _, _, _⟩ := hv
  obtain ⟨_, _, _, _⟩ := hw
  unfold climbM
  bstep one h1
  bstep m h2
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro p _ _ _ ⟨_, _, h3, _⟩
  bstep r h4
  bfrag readD_bwp (by wlt) with x h5
  bfrag readD_bwp (by wlt) with y h6
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt⟩, fun t => ?_⟩
  subst t
  have h3 := h3 rfl rfl
  have h4 := h4 rfl
  dsimp only at h3
  rw [h1, h2] at h3
  dsimp only
  rw [h5 rfl, h6 rfl, h4.1, h4.2]
  exact h3

theorem slot_shift (x : Word) : (x <<< 32 >>> 32).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

theorem rootsM_bwp {CallOk : SRec → Prop} {gVal : Bool} {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (rootsM p) (fun o n' _ => n ≤ n' ∧ (o.1.Lt n' ∧ o.2.Lt n') ∧
      (gVal = true → o.1.v V = recAt mem (mem (V p.id)).1 ∧ o.2.v V = recAt mem (mem (V p.id)).2)) := by
  unfold rootsM
  bstep r h1
  bfrag readD_bwp (by wlt) with x h2
  bfrag readD_bwp (by wlt) with y h3
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt⟩, fun t => ?_⟩
  have h1 := h1 t
  exact ⟨by rw [h2 t, h1.1]; rfl, by rw [h3 t, h1.2]; rfl⟩

/-- The words that `tree` and `nest` carry. -/
theorem carried_lt {x y z : DW} (hx : x.Lt n) (hy : y.Lt n) (hz : z.Lt n) : ∀ w ∈ x.wires ++ (y.wires ++ z.wires), w.id < n := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  obtain ⟨_, _, _, _⟩ := hz
  intro w hw
  simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem placeMAt_bwp {book : SemBook} {K : BookContracts book} {tree : Word}
    (treeC : K tree.toNat = stepContracts H Q rTree)
    {gVal : Bool} {sib : W .u64} {at_ key v w r : DW} (hs : sib.id < n) (hk : at_.Lt n) (hv : v.Lt n) (hw : w.Lt n) (hr : r.Lt n)
    (is : gVal = true → at_.v V = H Dg.zero (key.v V)) :
    SemBWP mem sponge (ContractCallOk K mem) V g gVal n es (placeMAt tree sib at_ v w r) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → Put H Q (slotOf (key.v V)) (v.v V) (w.v V) (r.v V) (o.v V))) := by
  unfold placeMAt
  bstep t h1
  bstep q h2
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (carried_lt (by dlt) (by dlt) (by dlt))) ?_
  intro p _ _ _ ⟨_, _, h3, _⟩
  refine SemBWP.step (rootsM_bwp (by wlt)) ?_
  intro x _ _ _ ⟨_, ⟨_, _⟩, h4⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h5⟩
  refine .pure fun _ _ _ => ⟨by omega, by dlt, fun t => ?_⟩
  have h3 := h3 t rfl
  dsimp only at h3
  rw [h1, h2, treeC] at h3
  have h3 : ∀ i, LeftOf H (at_.v V) 0 i → Under32 H Q i (v.v V) (w.v V) 0 (recAt mem (mem (V p.id)).1) (recAt mem (mem (V p.id)).2) := h3
  have := h3 (slotOf (key.v V)) (by rw [is t]; simp [LeftOf, placeOf, dgOf_slotOf])
  rw [← (h4 t).1, ← (h4 t).2, h5 t] at this
  exact this

theorem placeM_bwp {gVal : Bool} {sib : W .u64} {at_ key v w r : DW} (hs : sib.id < n) (hk : at_.Lt n) (hv : v.Lt n) (hw : w.Lt n) (hr : r.Lt n)
    (is : gVal = true → at_.v V = H Dg.zero (key.v V)) :
    SemBWP mem sponge (ContractCallOk (stepContractsAt H Q budget) mem) V g gVal n es (placeM sib at_ v w r) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → Put H Q (slotOf (key.v V)) (v.v V) (w.v V) (r.v V) (o.v V))) :=
  placeMAt_bwp (tree := stepPlaceIds.tree) (K := stepContractsAt H Q budget) (Q := Q) rfl hs hk hv hw hr is

theorem putM_bwp (hs : IsComp H Q sponge) {sib : W .u64} {key v w r : DW} (hi : sib.id < n) (hk : key.Lt n) (hv : v.Lt n) (hw : w.Lt n) (hr : r.Lt n) :
    SemBWP mem sponge (ContractCallOk (stepContractsAt H Q budget) mem) V g true n es (putM sib key v w r) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      Put H Q (slotOf (key.v V)) (v.v V) (w.v V) (r.v V) (o.v V)) := by
  unfold putM
  bstep zero h0
  bfrag hashD_bwp hs (by dlt) (by dlt) with at_ h1
  refine (placeM_bwp (key := key) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) fun _ => ?_).weaken fun _ _ _ _ ⟨a, b, c⟩ => ⟨by omega, b, c rfl⟩
  rw [h1.1]; simp only [DW.v, h0]; rfl

theorem enterM_bwp (hs : IsComp H Q sponge) {sib : W .u64} {key y r : DW} (hi : sib.id < n) (hk : key.Lt n) (hy : y.Lt n) (hr : r.Lt n) :
    SemBWP mem sponge (ContractCallOk (stepContractsAt H Q budget) mem) V g true n es (enterM sib key y r) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      Enters H Q (key.v V) (y.v V) (r.v V) (o.v V)) := by
  unfold enterM
  bstep zero h0
  (try dsimp only)
  bfrag hashD_bwp hs (by dlt) (by dlt) with at_ h1
  bfrag hashD_bwp hs (by dlt) (by dlt) with x h2
  have z : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := by simp only [DW.v, h0]; rfl
  rw [z] at h1
  refine (placeM_bwp (key := key) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) fun _ => h1.1).weaken fun _ _ _ _ ⟨a, b, c⟩ => ⟨by omega, b, ?_⟩
  have c := c rfl
  rw [z, h2.1, h1.1] at c
  rw [h1.1] at h2
  exact ⟨⟨h1.2, h2.2, trivial⟩, c⟩

theorem memberM_bwp (hs : IsComp H Q sponge) {gVal : Bool} {sib : W .u64} {key y r : DW} (hi : sib.id < n) (hk : key.Lt n) (hy : y.Lt n) (hr : r.Lt n) :
    SemBWP mem sponge (ContractCallOk (stepContractsAt H Q budget) mem) V g gVal n es (memberM sib key y r) (fun _ n' _ => n ≤ n' ∧
      (gVal = true → IsIn H Q (key.v V) (y.v V) (r.v V))) := by
  unfold memberM
  bstep zero h0
  (try dsimp only)
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro at_ _ _ _ ⟨_, _, h1⟩
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro x _ _ _ ⟨_, _, h2⟩
  have z : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := by simp only [DW.v, h0]; rfl
  rw [z] at h1
  refine SemBWP.step (placeM_bwp (key := key) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) fun t => (h1 t).1) ?_
  intro o _ _ _ ⟨_, _, h3⟩
  refine .pure fun _ _ _ => ⟨by omega, fun t => ?_⟩
  obtain ⟨e1, q1⟩ := h1 t
  obtain ⟨e2, q2⟩ := h2 t
  have h3 := h3 t
  rw [e2, e1] at h3
  rw [e1] at q2
  exact ⟨⟨q1, q2, trivial⟩, _, h3⟩

/-- `ItemAt.next`, with the wires' values rewritten apart. -/
theorem ItemAt.next' {k k' : Nat} {c c' c₁ : Cx} {a a₁ : Ac} {x : Left} {ret : Word} (h : ItemAt H Q budget k' mem c₁ a₁ ret)
    (step : Step H Q k c x c') (ec : c₁ = c') (ea : a₁ = a.after H x) (ha : a.In H Q x) : ItemAt H Q (budget.map Nat.succ) k mem c a ret := by
  subst ec; exact ItemAt.next H Q step ha ea h

theorem dw0 {zero : W .u64} (z : V zero.id = 0#64) : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := by simp only [DW.v, z]; rfl

theorem dwv {a b c d : W .u64} : DW.v V ⟨a, b, c, d⟩ = ⟨V a.id, V b.id, V c.id, V d.id⟩ := rfl

theorem maskOf_ne {b : Bool} (h : (maskOf b).getLsbD 0 = true) : b = true := by rwa [maskOf_getLsbD_zero] at h

theorem ne_of_mask {x : Word} {o : W .mask} (e : V o.id = maskOf (decide (x ≠ 0#64))) (h : (V o.id).getLsbD 0 = true) : x ≠ 0#64 := by
  rw [e] at h; exact of_decide_eq_true (maskOf_ne h)

theorem w64_one : w64 1 = 1#64 := rfl
theorem w64_zero (x : Word) : x + w64 0 = x := BitVec.add_zero x

#assert_std_axioms regionAdvances_of_bwp ItemAt.next' portM_bwp flowM_bwp tagM_bwp readVk_bwp jumpM_bwp item_region climbM_bwp placeM_bwp putM_bwp enterM_bwp memberM_bwp

end PanZk.Zkvm.SolanaSquared.Book
