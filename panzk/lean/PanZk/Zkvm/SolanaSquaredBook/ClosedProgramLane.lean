-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedKeys
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramSound

/-!
# The lane of a leg under a key that is a program meets its contract

`prog_region`: the lane makes the leg's claim, opens the key to its program, requires the tapes of the statement to be the leg's and runs the program; so the leg
is one that the program takes (`Ran`), and the claims go on.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.ZkLean.AgileVerifier (accepts tapeOf tapesC zerosC pushTC)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation}

section
variable {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

/-- **A signature that a lane has read is one**: the lane goes on with one, as the machine does with the book's reading of the symbol. -/
theorem sigM_bwp (hs : IsComp H Q sponge) {e : PEnv} (he : e.Ok V n) (k : Nat) {key m r : DW} (hk : key.Lt n) (hm : m.Lt n) (hr : r.Lt n) :
    SemBWP mem sponge (ContractCallOk (closedContracts H Q P) mem) V g gVal n es (sigM e k key m r) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → (o.v V).nat = 1 ∧ ∃ s path, SigOk H Q (key.v V) (V r.a.id).toNat (m.v V) s path)) := by
  have := hr.a
  have := he.zero
  have := he.one
  unfold sigM
  refine SemBWP.step (hintM_bwp he k) ?_
  intro x _ _ _ ⟨_, _, _⟩
  (try dsimp only)
  refine SemBWP.step (hintM_bwp (he.mono (by omega)) (k + 1)) ?_
  intro y _ _ _ ⟨_, _, _⟩
  (try dsimp only)
  refine SemBWP.step (signedM_bwp (closed_low (k := 1) (by decide) (by decide)) (closed_low (k := 2) (by decide) (by decide)) hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) he.vz (by decide)) ?_
  intro _ _ _ _ ⟨_, says⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨Nat.lt_of_lt_of_le he.one (by omega), Nat.lt_of_lt_of_le he.zero (by omega), Nat.lt_of_lt_of_le he.zero (by omega),
    Nat.lt_of_lt_of_le he.zero (by omega)⟩, fun t => ⟨?_, (says t).2⟩⟩
  have v : (e.word e.one).v V = ⟨1#64, 0#64, 0#64, 0#64⟩ := by simp only [PEnv.word, DW.v, he.vo, he.vz]
  rw [v, nat_word]
  rfl

end

/-- A region after the members' has the contract of a claim's lane. -/
theorem closed_high {k : Nat} (h : rMember < k) : closedContracts H Q P k = fun _ _ _ cs _ =>
    cs.length = 15 ∧ Rest H Q P (dgAt cs 11) (hereAt cs) (dgAt cs 0) (dgAt cs 4) := by
  have e : rMember = 27 := rfl
  have e' : rEntry = 19 := rfl
  dsimp only [closedContracts]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

set_option maxHeartbeats 4000000 in
/-- **The lane of a leg under a key that is a program.** -/
theorem prog_region {sponge : SpongeRel} (hs : IsComp H Q sponge) {i : Nat} {pr : Prog} (hi : programs[i]? = some pr) (hk : pr.keyWords < 2 ^ 32) :
    RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) (progSrc i pr) := by
  unfold progSrc
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  rw [closed_high (k := rProg + i) (by simp only [rMember, rProg]; omega)]
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hh : (V 10, V 11, V 12) = hereAt cs := by rw [hereAt, ← hvc 8 (by decide), ← hvc 9 (by decide), ← hvc 10 (by decide)]
  have hinst : DW.v V (dwAt 13) = dgAt cs 11 := Dg.ext (hvc 11 (by decide)) (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ (progProg i pr) (fun _ _ _ => cs.length = 15 ∧ Rest H Q P (dgAt cs 11) (hereAt cs) (dgAt cs 0) (dgAt cs 4))
  rw [← ha, ← ht, ← hh, ← hinst]
  unfold progProg
  dsimp only
  bstep p hp0
  bstep zero h0
  bstep one h1
  bfrag readD_bwp (by wlt) with tx i1
  bstep p₁ i2
  bfrag readD_bwp (by wlt) with key i3
  bstep p₂ i4
  bfrag readD_bwp (by wlt) with com i5
  bstep p₃ i6
  bstep x i7
  bstep p₄ i8
  bstep x' i9
  bstep p₅ i10
  bfrag readD_bwp (by wlt) with before i11
  bstep p₆ i12
  bfrag readD_bwp (by wlt) with vk i13
  bstep p₇ i14
  bstep u i15
  bstep p₈ i16
  bstep w i17
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y hl
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' w9
  -- The second port.
  refine (SemBWP.of_semWP (wp_isZeroW (by wlt))).step ?_
  intro none_ _ _ _ ⟨_, _, _, n1⟩
  (try dsimp only)
  bstep same n2
  bstep ok n3
  bstep trap n4
  -- The key.
  bfrag tapeM_bwp 0 pr.keyWords (by wlt) with b₀ t0
  refine SemBWP.step (digestsM_bwp pr.keyWords (by wlt)) ?_
  intro ws _ _ _ ⟨_, ⟨_, bws⟩, vws⟩
  (try dsimp only)
  have vws : ws.map (DW.v V) = wordsAt mem (V b₀.id) pr.keyWords := vws rfl
  bstep c16 k16
  bstep ci ki
  bstep c17 k17
  refine SemBWP.step (chainM_bwp hs _ (by dlt) ?_) ?_
  · intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · exact (bws d hd).mono (by omega)
    · rw [List.eq_of_mem_replicate hd]; exact ⟨by wlt, by wlt, by wlt, by wlt⟩
  intro k _ _ _ ⟨_, _, kv⟩
  (try dsimp only)
  have kv := kv rfl
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, kk⟩
  (try dsimp only)
  have kk := kk rfl
  -- The statement.
  bfrag tapeM_bwp 1 3 (by wlt) with b₁ t1
  bfrag readD_bwp (by wlt) with s₀ r0
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e0⟩
  (try dsimp only)
  have e0 := e0 rfl
  bstep q₁ j1
  bfrag readD_bwp (by wlt) with s₁ r1
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e1⟩
  (try dsimp only)
  have e1 := e1 rfl
  bstep q₂ j2
  bfrag readD_bwp (by wlt) with s₂ r2
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  (try dsimp only)
  have e2 := e2 rfl
  refine SemBWP.step (flowsM_bwp (by wlt) (by wlt) h0) ?_
  intro f _ _ _ ⟨_, ⟨_, _⟩, fi, fo⟩
  (try dsimp only)
  refine SemBWP.step (flowsM_bwp (by wlt) (by wlt) h0) ?_
  intro f' _ _ _ ⟨_, ⟨_, _⟩, fi', fo'⟩
  (try dsimp only)
  refine SemBWP.step (pairM_bwp 2 (by wlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, g2⟩
  (try dsimp only)
  obtain ⟨b₂, t2, u0, u1⟩ := g2 rfl
  refine SemBWP.step (pairM_bwp 3 (by wlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, g3⟩
  (try dsimp only)
  obtain ⟨b₃, t3, o0, o1⟩ := g3 rfl
  bfrag tapeM_bwp 4 0 (by wlt) with b₄ t4
  -- The program.
  have sig : SigRule H Q mem sponge (ContractCallOk (closedContracts H Q P) mem) V ⟨w.1, w.2, zero, one⟩ :=
    fun k _ _ _ _ _ _ _ he hk hm hr => sigM_bwp hs he k hk hm hr
  bfrag compileCode_bwp hs ⟨w.1, w.2, zero, one⟩ sig pr.code [] 0 ⟨by wlt, by wlt, by wlt, by wlt, h0, h1⟩
    (fun _ h => absurd h List.not_mem_nil) with regs ran
  bstep q hq
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, _, rest⟩
  have rest := rest rfl
  refine ⟨hcs, ?_⟩
  dsimp only at rest
  -- The claim.
  simp only [List.map_cons, List.map_nil, vz, dwv, h0, h1] at hl
  have el : y.v V = chain H (legOf (tx.v V) (key.v V) (com.v V) (V x.1.id) (V x.2.id) (V x'.1.id) (before.v V) (vk.v V) (DW.v V (dwAt 13))
      (V u.1.id) (V u.2.id)) := hl.1
  have hashed : ChainIn H Q Dg.zero (legOf (tx.v V) (key.v V) (com.v V) (V x.1.id) (V x.2.id) (V x'.1.id) (before.v V) (vk.v V) (DW.v V (dwAt 13))
      (V u.1.id) (V u.2.id)) := hl.2
  -- The key is the program's.
  have headv : DW.v V ⟨c16, x'.2, ci, zero⟩ = progHead (V x'.2.id) i := by simp only [DW.v, k16, ki, h0]; rfl
  have tailv : DW.v V ⟨c17, zero, zero, zero⟩ = progTail := by simp only [DW.v, k17, h0]; rfl
  rw [List.map_append, List.map_replicate, headv, tailv, vws] at kv
  have port : V x'.1.id = 0#64 ∨ V x.2.id = V x'.2.id := by
    rw [n3, n1, n2, maskOf_or_maskOf, maskOf_getLsbD_zero] at n4
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using n4
  -- The tapes are the leg's.
  rw [j1] at r1
  rw [j2] at r2
  obtain ⟨msg, tapes⟩ := tapes_eq (i0 := flowIn (V x.1.id)) (i1 := flowIn (V x'.1.id)) (o0 := flowOut (V x.1.id)) (o1 := flowOut (V x'.1.id)) hk
    t0 t1 (r0.symm.trans e0) (r1.symm.trans e1) (r2.symm.trans e2)
    t2 (by rw [u0, dwv, fi, h0]) (by rw [u1, dwv, fi', h0]) t3 (by rw [o0, dwv, fo, h0]) (by rw [o1, dwv, fo', h0]) t4
  have go := ran.1
  rw [regsOf_nil] at go
  dsimp only at go
  rw [tapes] at go
  have took : Ran H Q (before.v V) (com.v V) (V x.1.id) (V x.2.id) (V x'.1.id) (vk.v V) (y.v V) :=
    ⟨i, pr, V x'.2.id, wordsAt mem (V b₀.id) pr.keyWords, msg, hi, by simp only [wordsAt, List.length_map, List.length_range],
      kk.symm.trans kv.1, kv.2, port, go⟩
  rw [el] at took
  rw [w9.1, el] at rest
  have q9 := w9.2
  rw [el] at q9
  exact Rest.cons (.ran (tx.v V) (key.v V) (com.v V) (V x.1.id) (V x.2.id) (V x'.1.id) (before.v V) (vk.v V) (V u.1.id) (V u.2.id) hashed took) q9 rest

#assert_std_axioms sigM_bwp closed_high prog_region

end PanZk.Zkvm.SolanaSquared.Book
