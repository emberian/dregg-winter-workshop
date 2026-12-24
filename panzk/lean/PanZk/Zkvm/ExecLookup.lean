import PanZk.Zkvm.ActivationChannel
import PanZk.Zkvm.SemVmRegionsEmit
import Dsig.Piop.PointerLinkParts
import Dsig.Tactics.StdAxioms

/-! # `PanZk.Zkvm.ExecLookup` — calls and returns as lookups (`sem_vm`'s exec link)

`panzk-zkvm/src/sem_vm.rs` (`LinkKind::Exec`) replaced the exec multiset channel by one lookup per
call port: every enabled call port (the entry's root call and every subcall of every region lane)
reads, through a one-hot pointer, the whole 8-word activation record
`(en, region, arg0, arg1, fuel_in, ret0, fuel_out, status)` of some entry of a target made of one
part per active region (`Dsig.Piop.PointerLinkParts`). There is no back-pointer, no coverage
condition and no call id.

## The theorem (section 2)

`exec_lookup_sound`: if every enabled lane runs its region body (`TreeRun`, each call answered by
one full record, with strict fuel descent `subFuel < fuelIn`) and every record an enabled lane's
call reads is the record of some **enabled lane that satisfies its region** (one-way inclusion),
then every enabled lane's `(ret, fuel_out)` and the entry's result are `evalProc` of their call.
No call id, no multiplicities; phantom (uncalled) lanes and several callers of one lane are
allowed (`tooth_lookup_phantom_lanes`).

Both are instances of `exec_lookup_derives`, which holds for any record type and any relational
region semantics `Runs`: if every enabled lane runs, its calls name smaller fuel, and each is an
enabled lane's record, every enabled lane's record `Derives` (a finite big-step derivation). With
`TreeRun` of a deterministic `prog` a derivation is `evalProc` (`derives_evalProc`). The compiled
`sem_vm` books are the relational instance: an allocation may return any cell holding its pairs,
so their semantics is not a function (`PanZk.Zkvm.SemVmRefine.book_sound`).

## What carries the weight (sections 3–4)

* **Strict descent.** `tooth_equal_fuel_cycle_forges`: with `subFuel ≤ fuelIn` a lane that calls
  itself at equal fuel reads its own record and returns anything. The region circuits enforce the
  strict form: `PanZk.Zkvm.SemVmFuelDescent`.
* **Combined record.** `tooth_lookup_rejects_swapped_returns`: the return swap that the two
  balanced multisets of `ActivationChannel.tooth_duplicate_callId_forges_return` accepted has no
  lane holding the caller's records, so the lookup hypothesis fails.
* **Every target entry is a constrained lane.** `exec_port_reads_lane`: over the Rust placement, a
  port whose `en` value is nonzero cannot read a gap (the zero record has `en = 0`) and reads lane
  `u` of some part `k`; it is a lane the region circuit constrains only if the part has no more
  entries than the region has constrained lanes (`hcov`). An enabled port's `en` is `!0`, the
  value an enabled lane's `en` has (`SemVmFuelDescent.books_call_en`).

## Why a part is exactly the constrained lanes (section 4)

Until 2026-12-11 the Rust hiding mode (`exec_parts(.., zk = true)`) gave region `k` a part of
`2^(max(lv + wv, 6) - wv)` lanes, the data half of its `WordAndZkCo` segment, while the tiled
region system (`WordSystem::tile_lanes(lv)`) constrains only the first `2^lv`. The lanes past it
are zero only in the honest witness (`WordAndZkCo::fill`), and nothing (no row, no `Wiring` pin)
binds them. When `lv + wv < 6` (`zkPartVars_gt_iff`) a prover wrote any record with an enabled
`en` there and a call port read it. `branch_even` of `oblivious_branch_and_loop` has 11 words
(`wv = 4`) and runs once (`lv = 0`): its data half has 4 lanes, lanes 1..3 unconstrained
(`branch_even_zk_part_has_free_lane`); `tooth_unconstrained_lane_forges` is the forged trace (the
entry returns `999` where `evalProc` gives `0x1111 + 2`). The transparent and OuterLab71 modes always
used `lanes = lv`.

The Rust now gives every part exactly `2^lv` lanes in every mode, which is the hypothesis `hcov`
of `exec_port_reads_lane`. Hiding *hosts* still have the data-half geometry `zkPartVars`, which is
harmless: a port in an unconstrained host lane only reads, and no part includes that lane. The
Rust regression test is `sem_vm::tests::a_hiding_call_cannot_read_an_unconstrained_lane`: the
forged proof verified before the fix and is refused at `exec_link` after it.
-/

namespace PanZk.Zkvm.ExecLookup

open PanZk.Zkvm.ActivationChannel

set_option autoImplicit false

/-! ## 1. Records, region runs, lanes -/

/-- An activation record (the 8 words without `en`): call and return in one. -/
structure Rec (K : Nat) (Val : Type) where
  region : Fin K
  arg : Val
  fuelIn : Nat
  ret : Val
  fuelOut : Nat
  deriving DecidableEq, Repr

/-- A region body run under budget `bound`, each call answered by one record whose callee,
argument and fuel are the call's, and whose `(ret, fuelOut)` the continuation consumes. -/
inductive TreeRun {K : Nat} {Val : Type} (bound : Nat) :
    RegionTree K Val → List (Rec K Val) → Val → Nat → Prop where
  | ret (v : Val) (fuelOut : Nat) : TreeRun bound (.ret v fuelOut) [] v fuelOut
  | call (callee : Fin K) (subArg : Val) (subFuel : Nat) (cont : Val → Nat → RegionTree K Val)
      (retVal : Val) (retFuel : Nat) (rest : List (Rec K Val))
      (finalVal : Val) (finalFuel : Nat) :
      subFuel < bound →
      TreeRun bound (cont retVal retFuel) rest finalVal finalFuel →
      TreeRun bound (.call callee subArg subFuel cont)
        (⟨callee, subArg, subFuel, retVal, retFuel⟩ :: rest) finalVal finalFuel

/-- A lane of a region: its `en` bit, its record, and the records its enabled call ports read. -/
structure Lane (R : Type) where
  en : Bool
  rcd : R
  calls : List R
  deriving DecidableEq, Repr

/-- The big-step semantics of a relational region semantics `Runs` (record `r` is a run whose
call ports read `calls`): a record derives when it runs with calls that derive. Inductive, so a
derivation is a finite tree. -/
inductive Derives {R : Type} (Runs : R → List R → Prop) : R → Prop where
  | mk (r : R) (calls : List R) : Runs r calls → (∀ c ∈ calls, Derives Runs c) → Derives Runs r

/-- Every call a region run makes names a fuel below the run's budget. -/
theorem treeRun_calls_lt {K : Nat} {Val : Type} {bound : Nat} {tree : RegionTree K Val}
    {calls : List (Rec K Val)} {v : Val} {fo : Nat} (h : TreeRun bound tree calls v fo) :
    ∀ c ∈ calls, c.fuelIn < bound := by
  induction h with
  | ret => intro c hc; cases hc
  | call _ _ _ _ _ _ _ _ _ hlt _ ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hlt
    · exact ih c hc

/-- A region run whose calls return `evalProc` returns `evalTreeWith` of its tree. -/
theorem treeRun_eval {K : Nat} {Val : Type} (prog : Fin K → Val → Nat → RegionTree K Val) {bound : Nat}
    {tree : RegionTree K Val} {calls : List (Rec K Val)} {v : Val} {fo : Nat} (h : TreeRun bound tree calls v fo)
    (hc : ∀ c ∈ calls, (c.ret, c.fuelOut) = evalProc prog c.region c.arg c.fuelIn) :
    (v, fo) = evalTreeWith (bound := bound) (fun callee subArg subFuel _ => evalProc prog callee subArg subFuel) tree := by
  induction h with
  | ret v fo => rfl
  | call callee subArg subFuel cont retVal retFuel rest fv ff hlt _ ih =>
    have hsub := hc _ List.mem_cons_self
    simp only [evalTreeWith, hlt, ↓reduceDIte]
    rw [← hsub]
    exact ih (fun c hc' => hc c (List.mem_cons_of_mem _ hc'))

/-- With a deterministic semantics (`TreeRun` of `prog`), a derivation is `evalProc`. -/
theorem derives_evalProc {K : Nat} {Val : Type} (prog : Fin K → Val → Nat → RegionTree K Val) (r : Rec K Val)
    (h : Derives (fun r calls => TreeRun r.fuelIn (prog r.region r.arg r.fuelIn) calls r.ret r.fuelOut) r) :
    (r.ret, r.fuelOut) = evalProc prog r.region r.arg r.fuelIn := by
  induction h with
  | mk r calls hrun _ ih =>
    rw [evalProc]
    exact treeRun_eval prog hrun ih

/-! ## 2. Lookup soundness -/

/-- **Every enabled lane derives.** For any record type, region semantics `Runs` and fuel
measure: if every enabled lane runs (`hValid`), every call an enabled lane reads names a smaller
fuel than its own (`hDesc`), and every such call is the record of an enabled lane (`hLook`, the
link's conclusion), then every enabled lane's record derives. -/
theorem exec_lookup_derives {R : Type} (fuel : R → Nat) (Runs : R → List R → Prop) (lanes : List (Lane R))
    (hValid : ∀ a ∈ lanes, a.en = true → Runs a.rcd a.calls)
    (hDesc : ∀ a ∈ lanes, a.en = true → ∀ c ∈ a.calls, fuel c < fuel a.rcd)
    (hLook : ∀ a ∈ lanes, a.en = true → ∀ c ∈ a.calls, ∃ b ∈ lanes, b.en = true ∧ b.rcd = c) :
    ∀ a ∈ lanes, a.en = true → Derives Runs a.rcd := by
  have key : ∀ (f : Nat) (a : Lane R), a ∈ lanes → a.en = true → fuel a.rcd ≤ f → Derives Runs a.rcd := by
    intro f
    induction f using Nat.strongRecOn with
    | ind f ih =>
      intro a ha hen hle
      refine Derives.mk _ _ (hValid a ha hen) fun c hc => ?_
      obtain ⟨b, hb, hben, rfl⟩ := hLook a ha hen c hc
      have := hDesc a ha hen _ hc
      exact ih (fuel b.rcd) (by omega) b hb hben (Nat.le_refl _)
  exact fun a ha hen => key _ a ha hen (Nat.le_refl _)

/-- **Every enabled lane is the big-step semantics of its call.** -/
theorem exec_lookup_lane_sound {K : Nat} {Val : Type}
    (prog : Fin K → Val → Nat → RegionTree K Val) (lanes : List (Lane (Rec K Val)))
    (hValid : ∀ a ∈ lanes, a.en = true →
      TreeRun a.rcd.fuelIn (prog a.rcd.region a.rcd.arg a.rcd.fuelIn) a.calls a.rcd.ret a.rcd.fuelOut)
    (hLook : ∀ a ∈ lanes, a.en = true → ∀ c ∈ a.calls, ∃ b ∈ lanes, b.en = true ∧ b.rcd = c) :
    ∀ a ∈ lanes, a.en = true →
      (a.rcd.ret, a.rcd.fuelOut) = evalProc prog a.rcd.region a.rcd.arg a.rcd.fuelIn := fun a ha hen =>
  derives_evalProc prog _ (exec_lookup_derives (fun r => r.fuelIn) _ lanes hValid
    (fun a ha hen => treeRun_calls_lt (hValid a ha hen)) hLook a ha hen)

/-- **Exec lookup soundness.** The entry's root call reads the record `root` of an enabled lane;
its `(ret, fuel_out)` is `evalProc` of `(region, arg, fuel_in)`. -/
theorem exec_lookup_sound {K : Nat} {Val : Type}
    (prog : Fin K → Val → Nat → RegionTree K Val) (lanes : List (Lane (Rec K Val)))
    (hValid : ∀ a ∈ lanes, a.en = true →
      TreeRun a.rcd.fuelIn (prog a.rcd.region a.rcd.arg a.rcd.fuelIn) a.calls a.rcd.ret a.rcd.fuelOut)
    (hLook : ∀ a ∈ lanes, a.en = true → ∀ c ∈ a.calls, ∃ b ∈ lanes, b.en = true ∧ b.rcd = c)
    (root : Rec K Val) (hRoot : ∃ b ∈ lanes, b.en = true ∧ b.rcd = root) :
    (root.ret, root.fuelOut) = evalProc prog root.region root.arg root.fuelIn := by
  obtain ⟨b, hb, hben, rfl⟩ := hRoot
  exact exec_lookup_lane_sound prog lanes hValid hLook b hb hben

/-! ## 3. Teeth -/

theorem treeRun_ret_val {K : Nat} {Val : Type} {bound : Nat} {v v' : Val} {fo fo' : Nat}
    {calls : List (Rec K Val)} (h : TreeRun bound (.ret v fo) calls v' fo') : v' = v := by
  cases h; rfl

theorem treeRun_call_lt {K : Nat} {Val : Type} {bound : Nat} {c : Fin K} {x : Val} {sf : Nat}
    {k : Val → Nat → RegionTree K Val} {calls : List (Rec K Val)} {v : Val} {fo : Nat}
    (h : TreeRun bound (.call c x sf k) calls v fo) : sf < bound := by
  cases h; assumption

/-- Lanes of `toothRecProg` (`sumTo 2 = 3` by mutual recursion), a phantom enabled lane nobody
calls, and a disabled padding lane holding a garbage record. -/
def toothLanes : List (Lane (Rec 2 Nat)) :=
  [ ⟨true, ⟨0, 2, 4, 3, 0⟩, [⟨1, 2, 3, 3, 0⟩]⟩,
    ⟨true, ⟨1, 2, 3, 3, 0⟩, [⟨0, 1, 2, 1, 0⟩]⟩,
    ⟨true, ⟨0, 1, 2, 1, 0⟩, [⟨1, 1, 1, 1, 0⟩]⟩,
    ⟨true, ⟨1, 1, 1, 1, 0⟩, [⟨0, 0, 0, 0, 0⟩]⟩,
    ⟨true, ⟨0, 0, 0, 0, 0⟩, []⟩,
    ⟨true, ⟨0, 0, 9, 0, 9⟩, []⟩,
    ⟨false, ⟨1, 5, 5, 12345, 5⟩, []⟩ ]

theorem toothLanes_look :
    ∀ a ∈ toothLanes, a.en = true → ∀ c ∈ a.calls, ∃ b ∈ toothLanes, b.en = true ∧ b.rcd = c := by
  decide

/-- **Satisfiable, with phantom lanes.** The theorem's hypotheses hold for `toothLanes`, and it
gives `evalProc toothRecProg 0 2 4 = (3, 0)`. -/
theorem tooth_lookup_phantom_lanes :
    evalProc toothRecProg 0 2 4 = (3, 0) := by
  have hValid : ∀ a ∈ toothLanes, a.en = true →
      TreeRun a.rcd.fuelIn (toothRecProg a.rcd.region a.rcd.arg a.rcd.fuelIn) a.calls a.rcd.ret
        a.rcd.fuelOut := by
    intro a ha hen
    simp only [toothLanes, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact TreeRun.call _ _ _ _ _ _ _ _ _ (by decide) (TreeRun.ret _ _)
    · exact TreeRun.call _ _ _ _ _ _ _ _ _ (by decide) (TreeRun.ret _ _)
    · exact TreeRun.call _ _ _ _ _ _ _ _ _ (by decide) (TreeRun.ret _ _)
    · exact TreeRun.call _ _ _ _ _ _ _ _ _ (by decide) (TreeRun.ret _ _)
    · exact TreeRun.ret _ _
    · exact TreeRun.ret _ _
    · exact absurd hen (by decide)
  exact (exec_lookup_sound toothRecProg toothLanes hValid toothLanes_look ⟨0, 2, 4, 3, 0⟩
    ⟨_, List.mem_cons_self, rfl, rfl⟩).symm

/-- The lanes of the return swap of `tooth_duplicate_callId_forges_return`: the caller's two
records `(1, 10, 0, 20, 0)` and `(1, 20, 0, 10, 0)`. -/
def swapLanes : List (Lane (Rec 2 Nat)) :=
  [ ⟨true, ⟨0, 0, 1, 20, 0⟩, [⟨1, 10, 0, 20, 0⟩, ⟨1, 20, 0, 10, 0⟩]⟩,
    ⟨true, ⟨1, 10, 0, 10, 0⟩, []⟩,
    ⟨true, ⟨1, 20, 0, 20, 0⟩, []⟩ ]

/-- **The lookup rejects the return swap** that the two balanced multisets accepted:
no lane holds the caller's records. -/
theorem tooth_lookup_rejects_swapped_returns :
    ¬ (∀ a ∈ swapLanes, a.en = true → ∀ c ∈ a.calls, ∃ b ∈ swapLanes, b.en = true ∧ b.rcd = c) := by
  decide

/-- A region run where calls need only `subFuel ≤ bound` (no strict descent). -/
inductive TreeRunLe {K : Nat} {Val : Type} (bound : Nat) :
    RegionTree K Val → List (Rec K Val) → Val → Nat → Prop where
  | ret (v : Val) (fuelOut : Nat) : TreeRunLe bound (.ret v fuelOut) [] v fuelOut
  | call (callee : Fin K) (subArg : Val) (subFuel : Nat) (cont : Val → Nat → RegionTree K Val)
      (retVal : Val) (retFuel : Nat) (rest : List (Rec K Val))
      (finalVal : Val) (finalFuel : Nat) :
      subFuel ≤ bound →
      TreeRunLe bound (cont retVal retFuel) rest finalVal finalFuel →
      TreeRunLe bound (.call callee subArg subFuel cont)
        (⟨callee, subArg, subFuel, retVal, retFuel⟩ :: rest) finalVal finalFuel

/-- A region that calls itself with its own argument and fuel and returns the answer. -/
def loopProg : Fin 1 → Nat → Nat → RegionTree 1 Nat :=
  fun _ x f => .call 0 x f (fun v fo => .ret v fo)

/-- One lane of `loopProg` that reads its own record. -/
def loopLane : Lane (Rec 1 Nat) := ⟨true, ⟨0, 5, 3, 42, 3⟩, [⟨0, 5, 3, 42, 3⟩]⟩

/-- **Strict descent is load-bearing.** With `subFuel ≤ fuelIn`, a lane that reads its own record
satisfies its region and the lookup and returns `42`; `evalProc` returns `(5, 0)`; the strict
run does not exist. -/
theorem tooth_equal_fuel_cycle_forges :
    TreeRunLe 3 (loopProg 0 5 3) loopLane.calls 42 3 ∧
    (∀ c ∈ loopLane.calls, ∃ b ∈ [loopLane], b.en = true ∧ b.rcd = c) ∧
    ((42 : Nat), (3 : Nat)) ≠ evalProc loopProg 0 5 3 ∧
    ¬ TreeRun 3 (loopProg 0 5 3) loopLane.calls 42 3 := by
  refine ⟨TreeRunLe.call _ _ _ _ _ _ _ _ _ (Nat.le_refl _) (TreeRunLe.ret _ _), by decide, ?_, ?_⟩
  · have he : evalProc loopProg 0 5 3 = (5, 0) := by
      rw [evalProc]
      simp [loopProg, evalTreeWith]
    rw [he]
    decide
  · intro h
    exact absurd (treeRun_call_lt h) (by decide)

/-! ## 4. Target geometry, gaps, and why a part must not exceed the constrained lanes -/

open Dsig.Piop.PointerLink (entryAt placeAlong rustOrder placeAlong_keys rust_order_mem)

/-- **A port with a nonzero `en` reads a lane of a part, never a gap.** Over the Rust placement of
parts of `2^{ws_k}` lanes, whose 8-word records `lane k u` are all of length 8: a port tuple that
is the entry at its pointer and starts with `en ≠ 0` is `lane k u` for some part `k` and
`u < 2^{ws_k}`. If
every part has no more entries than its region has constrained lanes (`hcov`), that lane is
constrained. -/
theorem exec_port_reads_lane (ws : List Nat) (lane : Nat → Nat → List Nat) (lv : Nat → Nat)
    (hcov : ∀ k, k < ws.length → ws.getD k 0 ≤ lv k)
    (port : List Nat) (σ : Nat)
    (en : Nat) (hen0 : en ≠ 0)
    (hport : port = entryAt ws lane 8 (placeAlong ws (rustOrder ws) 0) σ)
    (hen : port.head? = some en) :
    ∃ k u, k < ws.length ∧ u < 2 ^ ws.getD k 0 ∧ u < 2 ^ lv k ∧ lane k u = port := by
  unfold entryAt at hport
  cases hf : (placeAlong ws (rustOrder ws) 0).find?
      (fun kf => decide (kf.2 ≤ σ ∧ σ < kf.2 + 2 ^ ws.getD kf.1 0)) with
  | none =>
    rw [hf] at hport
    rw [hport] at hen
    simp at hen
    exact absurd hen.symm hen0
  | some kf =>
    obtain ⟨k, f⟩ := kf
    rw [hf] at hport
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    have hk : k < ws.length :=
      (rust_order_mem ws k).mp (placeAlong_keys ws _ 0 k f hmem)
    refine ⟨k, σ - f, hk, by omega, ?_, hport.symm⟩
    exact Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) (hcov k hk))

/-- The lane variables of a region's data half in the hiding mode, `(lv + wv).max(6) - wv`: the
geometry of a hiding host (`link_hosts`), and of a hiding target part before the fix described in
the module header. -/
def zkPartVars (lv wv : Nat) : Nat := max (lv + wv) 6 - wv

/-- The data half has more lanes than the `2^lv` the tiled region constrains exactly when
`lv + wv < 6`. -/
theorem zkPartVars_gt_iff (lv wv : Nat) : lv < zkPartVars lv wv ↔ lv + wv < 6 := by
  unfold zkPartVars; omega

/-- `transparent_word_vars`: `word_count.next_power_of_two().trailing_zeros()`. -/
def wordVars (n : Nat) : Nat := Dsig.Piop.PointerLink.clog2 n

open PanZk.Zkvm.SemVmRegionsEmit in
/-- **`branch_even` has unconstrained lanes in its hiding data half.** Region 1 of
`oblivious_branch_and_loop` has 11 words (`wv = 4`); run once (`lv = 0`) its hiding data half has
`2^2` lanes, and the tiled system constrains `2^0`. Region 0 (`dispatch`) has 31 words
(`wv = 5`): one free lane. -/
theorem branch_even_zk_part_has_free_lane :
    (obliviousBranchLoopBook.regions.map (fun r => r.circuit.numWords)).take 2 = [31, 11] ∧
    wordVars 11 = 4 ∧ zkPartVars 0 (wordVars 11) = 2 ∧ zkPartVars 0 (wordVars 31) = 1 := by
  decide +kernel

/-- The forged trace of the hiding mode: `dispatch` (region 0) calls `branch_even` (region 1, which
returns `arg + 0x1111`) and returns its answer. -/
def evenProg : Fin 2 → Nat → Nat → RegionTree 2 Nat := fun k x f =>
  match k.val with
  | 0 => if f = 0 then .ret 0 0 else .call 1 x (f - 1) (fun v fo => .ret v fo)
  | _ => .ret (x + 0x1111) f

/-- The constrained lanes: the dispatch lane, whose call port reads `(1, 2, 9, 999, 9)`, and
the one constrained (honest) `branch_even` lane. -/
def forgedCl : List (Lane (Rec 2 Nat)) :=
  [ ⟨true, ⟨0, 2, 10, 999, 9⟩, [⟨1, 2, 9, 999, 9⟩]⟩,
    ⟨true, ⟨1, 2, 9, 4371, 9⟩, []⟩ ]

/-- The free lane (lane 1 of region 1's hiding data half): `en = 1`, `ret = 999`. -/
def forgedFree : Lane (Rec 2 Nat) := ⟨true, ⟨1, 2, 9, 999, 9⟩, []⟩

/-- **A target that includes a free lane accepts a forged return.** Region constraints hold on the
constrained lanes, every enabled call port reads an enabled lane of the target (constrained lanes
and the free lane), and the root call reads the dispatch lane, whose result `999` is not
`evalProc`'s `4371`. The lane read is the free one, which satisfies no region constraint. -/
theorem tooth_unconstrained_lane_forges :
    (∀ a ∈ forgedCl, a.en = true →
      TreeRun a.rcd.fuelIn (evenProg a.rcd.region a.rcd.arg a.rcd.fuelIn) a.calls a.rcd.ret a.rcd.fuelOut) ∧
    (∀ a ∈ forgedCl, a.en = true → ∀ c ∈ a.calls, ∃ b ∈ forgedCl ++ [forgedFree], b.en = true ∧ b.rcd = c) ∧
    ¬ (∀ a ∈ forgedCl, a.en = true → ∀ c ∈ a.calls, ∃ b ∈ forgedCl, b.en = true ∧ b.rcd = c) ∧
    ((999 : Nat), (9 : Nat)) ≠ evalProc evenProg 0 2 10 ∧
    ¬ TreeRun 9 (evenProg 1 2 9) ([] : List (Rec 2 Nat)) 999 9 := by
  have h1 : evalProc evenProg 1 2 9 = (4371, 9) := by
    rw [evalProc]; simp [evenProg, evalTreeWith]
  have he : evalProc evenProg 0 2 10 = (4371, 9) := by
    rw [evalProc]; simp [evenProg, evalTreeWith, h1]
  refine ⟨fun a ha hen => ?_, by decide, by decide, by rw [he]; decide, fun h => ?_⟩
  · simp only [forgedCl, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact TreeRun.call _ _ _ _ _ _ _ _ _ (by decide) (TreeRun.ret _ _)
    · exact TreeRun.ret _ _
  · exact absurd (treeRun_ret_val h) (by decide)

#assert_std_axioms exec_lookup_derives
#assert_std_axioms derives_evalProc
#assert_std_axioms exec_lookup_lane_sound
#assert_std_axioms exec_lookup_sound
#assert_std_axioms tooth_lookup_phantom_lanes
#assert_std_axioms tooth_lookup_rejects_swapped_returns
#assert_std_axioms tooth_equal_fuel_cycle_forges
#assert_std_axioms exec_port_reads_lane
#assert_std_axioms branch_even_zk_part_has_free_lane
#assert_std_axioms tooth_unconstrained_lane_forges

end PanZk.Zkvm.ExecLookup
