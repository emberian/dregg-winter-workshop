-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfStuckRules
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputKeys

/-! The nonzero branch of region 25. Reads and calls have meaning only
under the active guard. The output wires are in scope under either guard. -/
namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.MlDsaBook (vs)
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

def refusalM (msg n ro programAt nacc at_ later cells changes slot keys exit z one : Wire)
    (salt tx : DW) : SemM DW := do
  let (count, _) ← consReadW z.toConsPtr
  sameL [count, n, ro, programAt, nacc, ← byteAt msg at_, later, cells, changes]
    [one, ← k 2, one, one, one, z, z, one, z]
  stuckClaim (← keyAt msg z) salt tx slot keys exit

structure Refusal (H : Comp) (Q : Asked) (mem : Heap)
    (msg n ro programAt nacc at_ later cells changes slot keys exit : Word) (salt tx claim : Dg) : Prop where
  count : (mem 0#64).1 = 1#64
  addresses : n = 2#64
  readonly : ro = 1#64
  program : programAt = 1#64
  accounts : nacc = 1#64
  index : byteAtSpec mem msg at_ = 0#64
  named : later = 0#64
  tape : cells = 1#64
  unchanged : changes = 0#64
  failed : FailedAt H Q mem (keyAtSpec mem msg 0#64) salt tx slot keys exit claim

private theorem key_guard {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {j : Nat}
    {es : ESt} {C : SRec → Prop} {p i : Wire} (hp : p.id < j) (hi : i.id < j) :
    SemBWP mem sponge C V g gVal j es (keyAt p i)
      (fun o j' _ => o.Lt j' ∧ (gVal = true → o.v V = keyAtSpec mem (V p.id) (V i.id))) := by
  refine ⟨fun l lt v ag st log => ⟨?_, fun on =>
    ((bwp_keyAt (mem := mem) (sponge := sponge) (CallOk := C) (V := V) (g := g)
      (es := es) on hp hi).hold l lt v ag st log).2.2⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> repeat' first | exact Nat.lt_succ_self _ | apply Nat.lt.step

private theorem byte_guard {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {j : Nat}
    {es : ESt} {C : SRec → Prop} {p i : Wire} (hp : p.id < j) (hi : i.id < j) :
    SemBWP mem sponge C V g gVal j es (byteAt p i)
      (fun o j' _ => o.id < j' ∧ (gVal = true → V o.id = byteAtSpec mem (V p.id) (V i.id))) := by
  refine ⟨fun l lt v ag st log => ⟨?_, fun on =>
    ((bwp_byteAt (mem := mem) (sponge := sponge) (CallOk := C) (V := V) (g := g)
      (es := es) on hp hi).hold l lt v ag st log).2.2⟩⟩
  exact Nat.lt_succ_self _

private theorem same_guard {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {j : Nat}
    {es : ESt} {C : SRec → Prop} {xs ys : Words} (hx : Below xs j) (hy : Below ys j)
    (len : xs.length = ys.length) :
    SemBWP mem sponge C V g gVal j es (sameL xs ys)
      (fun _ _ _ => gVal = true → vs V xs = vs V ys) :=
  ⟨fun l lt v ag st log on =>
    ((bwp_sameL_eq (mem := mem) (sponge := sponge) (CallOk := C) (V := V) (g := g)
      (es := es) on hx hy len).hold l lt v ag st log).2⟩

set_option maxHeartbeats 1500000 in
theorem bwp_refusalM {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {j : Nat}
    {es : ESt} {C : SRec → Prop} {salt tx : DW}
    {msg n ro programAt nacc at_ later cells changes slot keys exit z one : Wire}
    (hs : IsComp H Q sponge) (under : Provides C 42 8 (Rooted H Q mem))
    (hm : msg.id < j) (hn : n.id < j) (hr : ro.id < j) (hp : programAt.id < j)
    (ha : nacc.id < j) (hi : at_.id < j) (hl : later.id < j) (hc : cells.id < j)
    (hd : changes.id < j) (ht : slot.id < j) (hk : keys.id < j) (he : exit.id < j)
    (hz : z.id < j) (ho : one.id < j) (bs : salt.Lt j) (bt : tx.Lt j)
    (vz : V z.id = 0#64) (vo : V one.id = 1#64) :
    SemBWP mem sponge C V g gVal j es
      (refusalM msg n ro programAt nacc at_ later cells changes slot keys exit z one salt tx)
      (fun o k _ => j ≤ k ∧ o.Lt k ∧ (gVal = true →
        Refusal H Q mem (V msg.id) (V n.id) (V ro.id) (V programAt.id) (V nacc.id) (V at_.id)
          (V later.id) (V cells.id) (V changes.id) (V slot.id) (V keys.id) (V exit.id)
          (salt.v V) (tx.v V) (o.v V))) := by
  unfold refusalM k
  bstep pair hpair
  refine (byte_guard (by wlt) (by wlt)).step ?_
  intro digit _ _ _ ⟨_, val⟩
  bstep two v2
  refine (same_guard ?_ ?_ ?_).step ?_
  · simp only [Below, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' first | constructor | wlt
  · simp only [Below, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    repeat' first | constructor | wlt
  · rfl
  intro _ _ _ _ same
  refine (key_guard (by wlt) (by wlt)).step ?_
  intro payer _ _ _ ⟨lp, pay⟩
  obtain ⟨_, _, _, _⟩ := bs
  obtain ⟨_, _, _, _⟩ := bt
  refine (bwp_stuckClaim hs under lp (by dlt) (by dlt) (by wlt) (by wlt) (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, bound, done⟩
  refine ⟨by omega, bound, fun on => ?_⟩
  have check := same on
  have count := (hpair on).1
  dsimp only [W.toConsPtr] at count
  rw [vz] at count
  simp only [vs, List.map_cons, List.map_nil, List.cons.injEq, and_true, count, val on, vo, v2, vz] at check
  obtain ⟨c, n', r, p, a, i, l, t, u⟩ := check
  refine ⟨c, n', r, p, a, i, l, t, u, ?_⟩
  have d := done on
  rw [pay on, vz] at d
  exact d

#assert_std_axioms bwp_refusalM

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
