-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgram

/-!
# Rules for the closed step book's fragments, and its regions' contracts
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation}

/-! ## Contracts -/

/-- What the entry proves: a step of the book, and that what it claims was checked. The outputs are the step's, and of claims none. -/
def Closes (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap) (pre inst : Dg) (ret : Word) : Prop :=
  ∃ x : Left, BookStep H Q pre inst (recAt mem (mem ret).1) x ∧ zeroAc.In H Q x ∧ (∃ here, RunsHere P inst here ∧ Rest H Q P inst here Dg.zero (chain H x.claims)) ∧
    (List.range 13).map (spineWord mem (mem ret).2) = ({ zeroAc.after H x with claims := Dg.zero } : Ac).words

/-- What the lanes of claims are told of the instance. -/
def hereAt (cs : List Word) : Word × Word × Word := (cs.getD 8 0#64, cs.getD 9 0#64, cs.getD 10 0#64)

/-- The step book's regions have its contracts, but for its entry, which is region `19` here. A region that is new carries eight words, fifteen or
twenty-nine, as no region that the step book's call does. -/
def closedContracts (H : Comp) (Q : Asked) (P : Permutation) : BookContracts closedStepBook := fun k =>
  if k = 0 then fun mem _ _ cs ret => cs.length = 8 ∧ Closes H Q P mem (dgAt cs 0) (dgAt cs 4) ret
  else if k < rEntry then stepContracts H Q k
  else if k = rEntry then fun mem _ _ cs ret => cs.length = 8 ∧ Entry H Q mem (dgAt cs 0) (dgAt cs 4) ret
  else if k = rMember then fun _ _ n cs _ => cs.length = 29 ∧
    MembersLeft H Q P (dgAt cs 11) (hereAt cs) n.toNat (dgAt cs 15) (dgAt cs 19) (dgAt cs 23) (cs.getD 27 0#64) (cs.getD 28 0#64) (dgAt cs 0) (dgAt cs 4)
  else fun _ _ _ cs _ => cs.length = 15 ∧ Rest H Q P (dgAt cs 11) (hereAt cs) (dgAt cs 0) (dgAt cs 4)

/-- A region of the step book answers a call here as it does there. -/
theorem closed_low {k : Nat} (pos : 0 < k) (low : k < rEntry) : closedContracts H Q P k = stepContracts H Q k := by
  dsimp only [closedContracts]
  rw [ite_eq_right (by omega), ite_eq_left low]

/-! ## Fragments -/

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem apartM_bwp {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (apartM x y) (fun _ n' _ => n ≤ n' ∧ (gVal = true → x.v V ≠ y.v V)) := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  unfold apartM
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro a _ _ _ ⟨_, _, _, ha⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro b _ _ _ ⟨_, _, _, hb⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro c _ _ _ ⟨_, _, _, hc⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro d _ _ _ ⟨_, _, _, hd⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro e _ _ _ ⟨_, _, _, he⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro f _ _ _ ⟨_, _, _, hf⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro o _ _ _ ⟨_, _, _, ho⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro u _ _ _ ⟨_, _, _, hu⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, h⟩
  refine ⟨by omega, fun t q => ?_⟩
  have h := h t
  simp only [DW.v, Dg.mk.injEq] at q
  rw [hu, ho, he, hf, ha, hb, hc, hd, q.1, q.2.1, q.2.2.1, q.2.2.2] at h
  simp [maskOf] at h

theorem xorsW_bwp : ∀ {l m : List (W .u64)} {n : Nat} {es : ESt}, (∀ w ∈ l, w.id < n) → (∀ w ∈ m, w.id < n) →
    SemBWP mem sponge CallOk V g gVal n es (xorsW l m) (fun o n' _ => n ≤ n' ∧ (o.length = min l.length m.length ∧ ∀ w ∈ o, w.id < n') ∧
      o.map (fun w => V w.id) = List.zipWith (· ^^^ ·) (l.map fun w => V w.id) (m.map fun w => V w.id))
  | [], _, n, es, _, _ => by
    unfold xorsW; exact .pure fun _ _ _ => ⟨Nat.le_refl _, ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩, by simp⟩
  | _ :: _, [], n, es, _, _ => by
    unfold xorsW; exact .pure fun _ _ _ => ⟨Nat.le_refl _, ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩, by simp⟩
  | a :: l, b :: m, n, es, hl, hm => by
    unfold xorsW
    refine (SemBWP.of_semWP (wp_xorW (hl a List.mem_cons_self) (hm b List.mem_cons_self))).step ?_
    intro x n₁ _ l₁ ⟨_, bx, _, hx⟩
    refine (xorsW_bwp (fun w h => Nat.lt_of_lt_of_le (hl w (List.mem_cons_of_mem _ h)) l₁)
      (fun w h => Nat.lt_of_lt_of_le (hm w (List.mem_cons_of_mem _ h)) l₁)).step ?_
    intro r n₂ _ l₂ ⟨_, ⟨len, hr⟩, e⟩
    refine .pure fun _ _ _ => ⟨Nat.le_trans l₁ l₂, ⟨by simp [len, Nat.succ_min_succ], fun w h => ?_⟩, by simp [hx, e]⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_of_lt_of_le bx l₂
    · exact hr w h

theorem headD_v {l : List (W .u64)} (h : l.length = 25) : (headD l).v V = headDg (l.map fun w => V w.id) := by
  match l, h with
  | _ :: _ :: _ :: _ :: _, _ => rfl

theorem headD_lt {l : List (W .u64)} (h : l.length = 25) (hl : ∀ w ∈ l, w.id < n) : (headD l).Lt n := by
  match l, h with
  | a :: b :: c :: d :: l, _ => exact ⟨hl a (by simp), hl b (by simp), hl c (by simp), hl d (by simp)⟩

theorem wires_lt {x : DW} (h : x.Lt n) : ∀ w ∈ x.wires, w.id < n := by
  intro w hw
  simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact h.a
  · exact h.b
  · exact h.c
  · exact h.d

theorem twoBlocksM_bwp (hp : IsPerm P sponge) {l : List (W .u64)} {zero : W .u64} (len : l.length = 34) (hl : ∀ w ∈ l, w.id < n)
    (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (twoBlocksM l zero) (fun o n' _ => n ≤ n' ∧ (o.length = 25 ∧ ∀ w ∈ o, w.id < n') ∧
      o.map (fun w => V w.id) = twoBlocks P (l.map fun w => V w.id)) := by
  unfold twoBlocksM
  refine SemBWP.step (permW_bwp hp (by simp [len]) ?_) ?_
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact hl w (List.mem_of_mem_take hw)
    · rw [(List.mem_replicate.1 hw).2]; exact hz
  intro st _ _ _ ⟨_, ⟨ls, hst⟩, vst⟩
  refine SemBWP.step (xorsW_bwp (fun w hw => hst w (List.mem_of_mem_take hw)) (fun w hw => Nat.lt_of_lt_of_le (hl w (List.mem_of_mem_drop hw)) (by omega))) ?_
  intro b _ _ _ ⟨_, ⟨lb, hb⟩, vb⟩
  have lb : b.length = 17 := by rw [lb]; simp [ls, len]
  refine (permW_bwp hp (by simp [lb, ls]) ?_).weaken ?_
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact hb w hw
    · exact Nat.lt_of_lt_of_le (hst w (List.mem_of_mem_drop hw)) (by omega)
  intro o _ _ _ ⟨_, ho, vo⟩
  refine ⟨by omega, ho, ?_⟩
  rw [vo, List.map_append, vb, List.map_take, List.map_drop, List.map_drop, vst]
  simp only [twoBlocks, absorbed, List.map_append, List.map_take, List.map_replicate, z]

theorem saltM_bwp (hp : IsPerm P sponge) {src dst life : DW} {a zero : W .u64} (h₁ : src.Lt n) (h₂ : dst.Lt n) (h₃ : life.Lt n) (h₄ : a.id < n)
    (hz : zero.id < n) (z : V zero.id = 0#64) (l m : Word) (there : Bool) (slot : Word) :
    SemBWP mem sponge CallOk V g gVal n es (saltM src dst life a zero) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      o.v V = (⟨src.v V, dst.v V, life.v V, V a.id, l, m, there, slot⟩ : Sent).salt P) := by
  unfold saltM
  bstep c0 e0
  bstep c1 e1
  bstep c2 e2
  bstep c3 e3
  bstep c4 e4
  bstep c5 e5
  bstep x e6
  bstep y e7
  bstep c e8
  bstep d e9
  bstep c6 e10
  refine SemBWP.step (twoBlocksM_bwp hp (by simp [DW.wires]) ?_ (by wlt) z) ?_
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with ((((rfl | rfl | rfl | rfl | rfl) | hw) | hw) | ⟨_, rfl⟩) | (((hw | (rfl | rfl | rfl)) | ⟨_, rfl⟩) | rfl)
    all_goals first
      | omega
      | exact Nat.lt_of_lt_of_le (wires_lt h₁ _ hw) (by omega)
      | exact Nat.lt_of_lt_of_le (wires_lt h₂ _ hw) (by omega)
      | exact Nat.lt_of_lt_of_le (wires_lt h₃ _ hw) (by omega)
  intro o _ _ _ ⟨_, ⟨lo, ho⟩, vo⟩
  refine .pure fun _ _ _ => ⟨by omega, headD_lt lo ho, ?_⟩
  rw [headD_v lo, vo]
  simp only [Sent.salt, Sent.block₁, Sent.block₂, List.map_append, List.map_cons, List.map_nil, List.map_replicate, DW.wires, DW.v, Dg.words,
    e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, z]
  rfl

theorem spillM_bwp (k j : UInt8) : ∀ {l : List (W .u64)} {x : W .u64} {n : Nat} {es : ESt}, x.id < n → (∀ w ∈ l, w.id < n) →
    SemBWP mem sponge CallOk V g gVal n es (spillM k j x l) (fun o n' _ => n ≤ n' ∧ (o.length = l.length ∧ ∀ w ∈ o, w.id < n') ∧
      o.map (fun w => V w.id) = spill k.toNat j.toNat (V x.id) (l.map fun w => V w.id))
  | [], _, n, es, _, _ => by
    unfold spillM; exact .pure fun _ _ _ => ⟨Nat.le_refl _, ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩, rfl⟩
  | y :: l, x, n, es, hx, hl => by
    have hy := hl y List.mem_cons_self
    unfold spillM
    bstep a ha
    bstep b hb
    refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
    intro c n₁ _ l₁ ⟨_, bc, _, hc⟩
    refine (spillM_bwp k j (Nat.lt_of_lt_of_le hy (by omega)) (fun w h => Nat.lt_of_lt_of_le (hl w (List.mem_cons_of_mem _ h)) (by omega))).step ?_
    intro r n₂ _ l₂ ⟨_, ⟨len, hr⟩, e⟩
    refine .pure fun _ _ _ => ⟨by omega, ⟨by simp [len], fun w h => ?_⟩, by simp only [List.map_cons, spill, hc, ha, hb, e]⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_of_lt_of_le bc l₂
    · exact hr w h

theorem cellsM_bwp : ∀ (k : Nat) {p : W .u64} {n : Nat} {es : ESt}, p.id < n →
    SemBWP mem sponge CallOk V g gVal n es (cellsM p k) (fun o n' _ => n ≤ n' ∧ (o.length = 2 * k ∧ ∀ w ∈ o, w.id < n'))
  | 0, p, n, es, _ => by
    unfold cellsM; exact .pure fun _ _ _ => ⟨Nat.le_refl _, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | k + 1, p, n, es, hp => by
    unfold cellsM
    refine (bwp_consReadW (p := p.toConsPtr) hp).step ?_
    intro c n₁ _ l₁ ⟨_, c₁, c₂, _⟩
    refine (SemBWP.of_semWP (wp_addKW (Nat.lt_of_lt_of_le hp l₁))).step ?_
    intro q n₂ _ l₂ ⟨_, hq, _⟩
    refine (cellsM_bwp k hq).step ?_
    intro r n₃ _ l₃ ⟨_, len, hr⟩
    refine .pure fun _ _ _ => ⟨by omega, by simp only [List.length_cons, len]; omega, fun w h => ?_⟩
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_of_lt_of_le c₁ (by omega)
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.lt_of_lt_of_le c₂ (by omega)
    · exact hr w h

/-- Twenty words by name. -/
theorem twenty {α : Type} {l : List α} (h : l.length = 20) : ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19,
    l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19], _ =>
    exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩

theorem getD_v (V : Nat → Word) {l : List (W .u64)} {zero : W .u64} (z : V zero.id = 0#64) (i : Nat) :
    V (l.getD i zero).id = (l.map fun w => V w.id).getD i 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => exact z
  | some _ => rfl

theorem getD_lt {l : List (W .u64)} {zero : W .u64} (hl : ∀ w ∈ l, w.id < n) (hz : zero.id < n) (i : Nat) : (l.getD i zero).id < n := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact hz
  | some w => exact hl w (List.mem_of_getElem? e)

set_option maxHeartbeats 2000000 in
/-- **The opening of an instance** gives a name of its messages. -/
theorem hereM_bwp (hp : IsPerm P sponge) {p : W .u64} {inst : DW} {zero : W .u64} (h₁ : p.id < n) (h₂ : inst.Lt n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (hereM p inst zero) (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.id < n') ∧
      RunsHere P (inst.v V) (V o.1.id, V o.2.1.id, V o.2.2.id)) := by
  unfold hereM
  refine SemBWP.step (cellsM_bwp 10 h₁) ?_
  intro l _ _ _ ⟨_, len, hl⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := twenty len
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hl
  have r : ∀ z : W .u64, List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 6 z = a6 ∧ List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 7 z = a7 ∧ List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 8 z = a8 ∧
      List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 9 z = a9 ∧ List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 13 z = a13 ∧
      List.getD [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] 19 z = a19 := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have t : List.take 7 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] = [a0, a1, a2, a3, a4, a5, a6] ∧
      List.take 7 (List.drop 7 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) = [a7, a8, a9, a10, a11, a12, a13] ∧
      List.drop 14 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] = [a14, a15, a16, a17, a18, a19] := ⟨rfl, rfl, rfl⟩
  dsimp only
  rw [(r zero).1, (r zero).2.1, (r zero).2.2.1, (r zero).2.2.2.1, (r zero).2.2.2.2.1, (r zero).2.2.2.2.2, t.1, t.2.1, t.2.2]
  bstep small e0
  bstep u1 q1
  bstep u2 q2
  bstep top e1
  bstep pad e2
  bstep s0 e3
  bstep l1 e4
  bstep l2 e5
  bstep s3 e6
  bstep s4 e7
  refine SemBWP.step (spillM_bwp 40 24 (by wlt) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)) ?_
  intro a _ _ _ ⟨_, ⟨la, ha⟩, va⟩
  bstep len_ e8
  refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le (getD_lt ha (by omega) 6) (by omega)) (by omega))).step ?_
  intro a6' _ _ _ ⟨_, _, _, e9⟩
  refine SemBWP.step (spillM_bwp 56 8 (by wlt) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩)) ?_
  intro b _ _ _ ⟨_, ⟨lb, hb⟩, vb⟩
  bstep u e10
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro b7 _ _ _ ⟨_, _, _, e11⟩
  refine SemBWP.step (twoBlocksM_bwp hp (by simp [la, lb]) ?_ (by wlt) z) ?_
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with (((((((rfl | rfl | rfl | rfl | rfl) | hw) | rfl) | hw) | rfl) | ⟨_, rfl⟩) | rfl)
    all_goals first
      | omega
      | exact Nat.lt_of_lt_of_le (ha _ (List.mem_of_mem_take hw)) (by omega)
      | exact Nat.lt_of_lt_of_le (hb _ hw) (by omega)
  intro d _ _ _ ⟨_, ⟨ld, hd⟩, vd⟩
  bstep low e12
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le (getD_lt hd (by omega) 6) (by omega)) (by omega))).step ?_
  intro g6 _ _ _ ⟨_, _, _, e13⟩
  bstep i0 e14
  bstep i3 e15
  bstep i4 e16
  refine SemBWP.step (spillM_bwp 56 8 (by wlt) (by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (hd _ (List.mem_of_mem_take hw)) (by omega)
    · rw [List.mem_singleton.1 hw]; omega)) ?_
  intro e _ _ _ ⟨_, ⟨le_, he⟩, ve⟩
  bstep v e17
  bstep len' e18
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro e7' _ _ _ ⟨_, _, _, e19⟩
  refine SemBWP.step (spillM_bwp 8 56 (by wlt) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)) ?_
  intro f _ _ _ ⟨_, ⟨lf, hf⟩, vf⟩
  bstep w e20
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro f6 _ _ _ ⟨_, _, _, e21⟩
  refine SemBWP.step (twoBlocksM_bwp hp (by simp [le_, lf, ld]) ?_ (by wlt) z) ?_
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with (((((((rfl | rfl | rfl | rfl | rfl) | hw) | rfl) | hw) | rfl) | ⟨_, rfl⟩) | rfl)
    all_goals first
      | omega
      | exact Nat.lt_of_lt_of_le (he _ hw) (by omega)
      | exact Nat.lt_of_lt_of_le (hf _ hw) (by omega)
  intro o _ _ _ ⟨_, ⟨lo, ho⟩, vo⟩
  refine SemBWP.step (sameD_bwp (headD_lt lo ho) (h₂.mono (by omega))) ?_
  intro _ _ _ _ ⟨_, same⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt⟩, ?_⟩
  -- The words are those of the opening.
  rw [e0] at q1 q2
  let id : D50 := ⟨V a0.id, V a1.id, V a2.id, V a3.id, V a4.id, V a5.id, V a6.id⟩
  let ch : D50 := ⟨V a7.id, V a8.id, V a9.id, V a10.id, V a11.id, V a12.id, V a13.id⟩
  refine ⟨id, ch, [V a14.id, V a15.id, V a16.id, V a17.id, V a18.id, V a19.id], rfl, q1, q2, rfl, ?_⟩
  rw [← same rfl, headD_v lo, vo]
  have hd' : d.map (fun w => V w.id) = twoBlocks P (solanaBlocks id ch) := by
    rw [vd]
    simp only [solanaBlocks, List.map_append, List.map_cons, List.map_nil, List.map_replicate, List.map_take, va, vb, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
      z, getD_v V z]
    rfl
  have hdg : (d.take 6 ++ [g6]).map (fun w => V w.id) = (headD50 (twoBlocks P (solanaBlocks id ch))).words := by
    rw [List.map_append, List.map_take, List.map_cons, List.map_nil, e13, getD_v V z, e12, hd']
    have : (twoBlocks P (solanaBlocks id ch)).length = 25 := by rw [← hd', List.length_map, ld]
    generalize twoBlocks P (solanaBlocks id ch) = t at this ⊢
    match t, this with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
  have hg : V g6.id = (headD50 (twoBlocks P (solanaBlocks id ch))).g := by rw [e13, getD_v V z, e12, hd']; rfl
  simp only [instanceBlocks, List.map_append, List.map_cons, List.map_nil, List.map_replicate, ve, vf, ← hdg, e1, e2, e4, e5, e14, e15, e16, e17, e18, e19, e20,
    e21, z, hg]
  rfl

theorem walletM_bwp (hs : IsComp H Q sponge) {z e k : DW} {one a : W .u64} (hz : z.Lt n) (he : e.Lt n) (hk : k.Lt n) (h1 : one.id < n) (ha : a.id < n)
    (vz : z.v V = Dg.zero) (ve : e.v V = emptyData) (v1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g gVal n es (walletM z e k one a) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → o.v V = leafOf H (k.v V) (some (wallet (V a.id))) ∧ ChainIn H Q Dg.zero (enc (wide (k.v V)) (wallet (V a.id))))) := by
  have z0 : V z.a.id = 0#64 := congrArg Dg.a vz
  unfold walletM
  refine (chainM_bwp hs _ (by dlt) ?_).weaken ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hk
    · exact he
    · exact ⟨h1, ha, hz.a, hz.a⟩
    all_goals exact hz
  intro o _ _ _ ⟨l, ho, h⟩
  refine ⟨l, ho, fun t => ?_⟩
  have h := h t
  have w : (⟨V one.id, V a.id, V z.a.id, V z.a.id⟩ : Dg) = ⟨1#64, w64 (V a.id).toNat, 0#64, 0#64⟩ := by
    rw [v1, z0, w64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [List.map_cons, List.map_nil, vz, ve] at h
  rw [show (DW.v V ⟨one, a, z.a, z.a⟩) = ⟨1#64, w64 (V a.id).toNat, 0#64, 0#64⟩ from w] at h
  simpa only [leafOf, wallet, enc, nar_wide, chain] using h

end

/-! ## The claims -/

section
variable {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem nextM_bwp {gVal : Bool} {p : W .u64} {acc target : DW} {here : W .u64 × W .u64 × W .u64} {inst : DW} (hp : p.id < n) (ha : acc.Lt n)
    (ht : target.Lt n) (hh : here.1.id < n ∧ here.2.1.id < n ∧ here.2.2.id < n) (hi : inst.Lt n) :
    SemBWP mem sponge (ContractCallOk (closedContracts H Q P) mem) V g gVal n es (nextM p acc target here inst) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (gVal = true → Rest H Q P (inst.v V) (V here.1.id, V here.2.1.id, V here.2.2.id) (acc.v V) (target.v V))) := by
  unfold nextM
  refine (bwp_consReadW (p := p.toConsPtr) hp).step ?_
  intro t _ _ _ ⟨_, _, _, _, _⟩
  bstep b h2
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, h3⟩
  bstep q h4
  refine (bwp_callW (by wlt) (by wlt) (by wlt) fun w hw => ?_).weaken ?_
  · rcases List.mem_append.1 hw with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Nat.lt_of_lt_of_le (wires_lt ha w h) (by omega)
        · exact Nat.lt_of_lt_of_le (wires_lt ht w h) (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> omega
    · exact Nat.lt_of_lt_of_le (wires_lt hi w h) (by omega)
  intro o _ _ _ ⟨_, _, h, _⟩
  refine ⟨by omega, by omega, fun tt => ?_⟩
  subst tt
  have h := h rfl rfl
  have h3 := h3 rfl
  rw [h2] at h3
  have big : rEntry < (V t.1.id).toNat := h3
  dsimp only [closedContracts] at h
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h
  split at h
  · exact absurd h.1 (by simp [DW.wires])
  · exact h.2

theorem end_region : RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) endSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  show SemBWP mem sponge _ V _ true _ es₁ endProg (fun _ _ _ => cs.length = 15 ∧ Rest H Q P (dgAt cs 11) (hereAt cs) (dgAt cs 0) (dgAt cs 4))
  unfold endProg
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h⟩
  refine (SemBWP.of_semWP (wp_constW _)).weaken fun _ _ _ _ _ => ⟨hcs, [], fun _ m => (absurd m List.not_mem_nil), trivial, ?_⟩
  rw [← ha, ← ht]; exact h rfl

/-- One more claim. -/
theorem Rest.cons {inst : Dg} {here : Word × Word × Word} {acc target y : Dg} (hy : Shown H Q P inst here y) (q : Q acc y)
    (h : Rest H Q P inst here (H acc y) target) : Rest H Q P inst here acc target := by
  obtain ⟨cl, all, hin, e⟩ := h
  exact ⟨y :: cl, List.forall_mem_cons.2 ⟨hy, all⟩, ⟨q, hin⟩, e⟩

end

#assert_std_axioms apartM_bwp xorsW_bwp twoBlocksM_bwp saltM_bwp spillM_bwp cellsM_bwp hereM_bwp walletM_bwp nextM_bwp end_region
end PanZk.Zkvm.SolanaSquared.Book
