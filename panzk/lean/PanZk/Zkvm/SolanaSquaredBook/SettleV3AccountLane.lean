-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Lanes
import PanZk.Zkvm.SolanaSquaredBook.SettleV3DirectoryProgram
import PanZk.Zkvm.SolanaSquaredBook.RegionsTree

/-!
# The lane that opens an account of the ledger

A settle book reads one account under the root before a batch and under the root after it. The step book's lanes for the map of accounts (`treeProg`, `nestProg`, `loneProg`) also change it, and
show that a key is absent. To read a key that is there takes less: its place is a path of 32 levels, and where other keys share its first 32 bits, one more path for each 32 bits that they share.

* `openedProgAt r c`: one lane a digit of the place, which calls itself (`r`) for the next digit and the climb (`c`) for its own 32 levels. It returns where the root is.
* `opened_region`: it meets `openedC` at any number of any book whose region `c` climbs.
* `opened_put`: called with the place of a key and a value, at digit 0, it returns a root under which the key has that value.

A second path is followed only where the advice says so, and what follows from a wrong advice is another root. Whoever knows an address with the same first 32 bits costs the prover one more path.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-- Carried: what is left of a key's place (`0..3`) and a value (`4..7`). Under the root returned the key has that value, from digit `q` of its place on. -/
def openedC (H : Comp) (Q : Asked) : RegionContract := fun mem _ q cs ret => cs.length = 8 ∧
  ∀ i, LeftOf H (dgAt cs 0) q.toNat i → Under32 H Q i (dgAt cs 4) (dgAt cs 4) q.toNat (recAt mem ret) (recAt mem ret)

set_option maxHeartbeats 2000000 in
theorem opened_region {H : Comp} {Q : Asked} {sponge : SpongeRel} {book : SemBook} (K : BookContracts book) {r c : Nat} (hr : r < 2 ^ 64) (hc : c < 2 ^ 64)
    (is : K r = openedC H Q)
    (climbs : K c = fun mem _ a1 cs ret => Climbs H Q (cs.getD 0 0#64).toNat a1.toNat (dgAt cs 1) (dgAt cs 5) (recAt mem (mem ret).1) (recAt mem (mem ret).2))
    (hs : IsComp H Q sponge) : RegionSatisfiesContract book sponge K (openedSrcAt r c) := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have c0 : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have c1 : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  show SemBWP mem sponge (ContractCallOk K mem) V _ true _ es₁ (openedProgAt r c) (fun o _ _ => K r mem a0 a1 cs (V o.id))
  rw [is]
  unfold openedC
  rw [← c0, ← c1]
  unfold openedProgAt
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro q _ _ _ ⟨_, _, _, _, h2⟩
  have h2 : V q.id = a1 := h2.trans e1
  (try dsimp only)
  bstep s h3
  bstep more h4
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep seven k7
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, few⟩
  bstep one o1
  bstep q' q1
  bstep p' q2
  bstep nx q3
  refine SemBWP.step (shiftD_bwp (x := dwAt 2) ⟨by wlt, by wlt, by wlt, by wlt⟩) ?_
  intro left _ _ _ ⟨_, hl, q4⟩
  have ⟨_, _, _, _⟩ := hl
  bstep self q5
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wlt
  intro o _ _ _ ⟨_, _, call, _⟩
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro T _ _ _ ⟨_, hT, t1⟩
  bstep zero h0
  refine (hashD_bwp hs ⟨by wlt, by wlt, by wlt, by wlt⟩ (hT.mono (by omega))).weaken ?_
  intro below _ _ _ ⟨_, hb, t2⟩
  refine SemBWP.step (muxD_bwp (y := dwAt 6) (by wlt) hb ⟨by wlt, by wlt, by wlt, by wlt⟩) ?_
  intro u _ _ _ ⟨_, hu, m1⟩
  have ⟨_, _, _, _⟩ := hu
  bstep hi i1
  bstep idx i2
  bstep k i3
  bstep levels i4
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro o' _ _ _ ⟨_, _, climb, _⟩
  bstep x x1
  refine .pure fun _ _ _ => ⟨hcs, ?_⟩
  intro i here
  have climb := climb rfl rfl
  dsimp only at climb
  rw [i3, i4, show (BitVec.ofNat 64 c).toNat = c by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hc, climbs] at climb
  have climb : Climbs H Q (V idx.id).toNat 32 (u.v V) (u.v V) (recAt mem (mem (V o'.id)).1) (recAt mem (mem (V o'.id)).2) := climb
  rw [i2, i1, show (V (dwAt 2).a.id <<< (32 : UInt8).toNat >>> (32 : UInt8).toNat).toNat = digit a1.toNat (placeOf H i) from here.low.symm] at climb
  obtain ⟨sibs, len, path, _⟩ := climb
  rw [show recAt mem (V x.1.id) = recAt mem (mem (V o'.id)).1 by rw [x1.1]; rfl]
  refine ⟨u.v V, u.v V, sibs, len, path, path, ?_⟩
  rw [h4, maskOf_getLsbD_zero] at m1
  by_cases b : (V s.2.id).getLsbD 0 = true
  · have t : (true && (V more.id).getLsbD 0) = true := by rw [h4, maskOf_getLsbD_zero, b]; rfl
    have few : a1.toNat < 7 := by have := few t; rw [k7, h2] at this; exact this
    have next : (V q'.id).toNat = a1.toNat + 1 := by
      rw [q1, o1, h2, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    have call := call t rfl
    dsimp only at call
    rw [q5, show (BitVec.ofNat 64 r).toNat = r by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hr, is] at call
    have call : ∀ i, LeftOf H (left.v V) (V q'.id).toNat i → Under32 H Q i ((dwAt 6).v V) ((dwAt 6).v V) (V q'.id).toNat (recAt mem (V o.id)) (recAt mem (V o.id)) := call.2
    rw [next, q4] at call
    obtain ⟨w, w', sibs', len', old, new, rest⟩ := call i here.right
    have t2 := t2 t
    rw [dw0 h0, t1 t] at t2
    rw [m1, b, ite_eq_left rfl, t2.1]
    exact .down _ _ _ w w' sibs' len' old new t2.2 t2.2 rest
  · rw [m1, ite_eq_right b]
    exact .here _

/-- What the lane returns for a key's place at digit 0 is a root under which the key has the value. -/
theorem opened_put {H : Comp} {Q : Asked} {mem : Heap} {p ret : Word} {cs : List Word} (h : openedC H Q mem p 0#64 cs ret) (key : Dg)
    (at_ : dgAt cs 0 = H Dg.zero key) : Put H Q (slotOf key) (dgAt cs 4) (dgAt cs 4) (recAt mem ret) (recAt mem ret) :=
  h.2 (slotOf key) (by rw [at_]; simp [LeftOf, placeOf, dgOf_slotOf])

#assert_std_axioms opened_region opened_put

end PanZk.Zkvm.SolanaSquared.Book
