-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineSem
import PanZk.Zkvm.TransparentOpeningLeaf
import Dsig.Tactics.StdAxioms

/-! # The descriptor's hash, from the chain that computes it

`digest_sound`: a status-`0` record of region `digestSrc` on `m` blocks from cell `p`, the state `st` and the cell `at_`
gives the state after the `m` duplex calls on those blocks, which starts with the four words at `at_`.

A lane reads its block, absorbs it (`absorb16`, `tri_absorb16I`), permutes, and either calls the next lane or compares
the new state with the words at `at_` (`DigestLane`, `tri_digestProg`). `SpTri.region_ind` follows the calls. The rules
for a `mapM` and for a loop that appends one value id a pass (`tri_mapMI`, `tri_forAppI`) are stated for any body. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (cellWord PermStep padBlock)
open PanZk.Zkvm.SemVmTranscript (cellWord_ofNat)
open PanZk.Zkvm.TransparentOpeningClimb (Ids tri_thenK tri_constI tri_xorI tri_andI tri_subI tri_notI tri_addKI
  tri_readCellsI tri_neqI tri_trapI tri_callNextI tri_permI tri_op1 getD_mem_of zip_getD_mem take_getD getD_d ids_cons_drop)
open PanZk.Zkvm.TransparentOpeningSponge (ids_mono)

set_option autoImplicit false

/-! ## Rules for lists of value ids -/

section Rules

variable (E : Env)

/-- A `mapM` whose body gives one value id of which `G i` holds. -/
theorem tri_mapMI (f : Nat → SP Nat) (G : Nat → Nat → Prop) : ∀ (l I : List Nat),
    (∀ i ∈ l, ∀ J : List Nat, (∀ x ∈ I, x ∈ J) → Tri E (fun n _ => Ids J n) (f i) (fun a n _ => Ids (a :: J) n ∧ G i a)) →
    Tri E (fun n _ => Ids I n) (l.mapM f)
      (fun as n _ => Ids (as ++ I) n ∧ (as.length = l.length ∧ ∀ j (hj : j < l.length), G l[j] (as.getD j 0)))
  | [], _, _ => tri_ret E [] fun _ _ h => ⟨h, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | i :: l, I, h => by
    rw [List.mapM_cons]
    refine tri_thenK E (h i List.mem_cons_self I fun _ hx => hx) fun a => ?_
    refine tri_bind E (tri_mapMI f G l (a :: I) fun j hj J hJ =>
      h j (List.mem_cons_of_mem _ hj) J fun x hx => hJ x (List.mem_cons_of_mem _ hx)) fun as => ?_
    refine tri_ret E _ fun n _ ⟨hI, hl, hG⟩ ha => ⟨ids_mono hI fun x hx => ?_, by simp [hl], fun j hj => ?_⟩
    · simp only [List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with h | h | h <;> simp [h]
    · cases j with
      | zero => exact ha
      | succ j => exact hG j (by simpa using hj)

/-- A loop over `0 .. N - 1` whose pass `i` appends one value id of which `G i` holds. -/
theorem tri_forAppI (I : List Nat) (N : Nat) (f : Nat → List Nat → SP (ForInStep (List Nat))) (G : Nat → Nat → Prop)
    (h : ∀ i < N, ∀ (b J : List Nat), (∀ x ∈ I, x ∈ J) → Tri E (fun n _ => Ids J n) (f i b)
      (fun r n _ => ∃ a, r = .yield (b ++ [a]) ∧ Ids (a :: J) n ∧ G i a)) :
    Tri E (fun n _ => Ids I n) (forIn (List.range N) ([] : List Nat) f)
      (fun as n _ => Ids (as ++ I) n ∧ (as.length = N ∧ ∀ j < N, G j (as.getD j 0))) := by
  refine tri_conseq E (tri_forIn E (List.range N) f (fun i as n _ => Ids (as ++ I) n ∧ (as.length = i ∧
    ∀ j < i, G j (as.getD j 0))) ?_ []) (fun n _ h => ⟨h, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    fun as n _ h => by rwa [List.length_range] at h
  intro i hi b
  rw [List.length_range] at hi
  simp only [List.getElem_range]
  refine tri_conseq E (tri_frame E (h i hi b (b ++ I) fun x hx => List.mem_append_right _ hx)
    (fun _ _ => b.length = i ∧ ∀ j < i, G j (b.getD j 0)) fun _ _ _ _ _ _ h => h) (fun _ _ h => h)
    fun r n _ ⟨⟨a, hr, hI, ha⟩, hl, hG⟩ => ⟨_, hr, ids_mono hI fun x hx => ?_, by simp [hl], fun j hj => ?_⟩
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with (h | h) | h <;> simp [h]
  · by_cases hji : j < i
    · rw [getD_append_lt _ _ _ _ (by omega)]; exact hG j hji
    · obtain rfl : j = i := by omega
      rw [getD_append_ge _ _ _ _ (by omega), hl, Nat.sub_self]; exact ha

theorem tri_neZeroI (I : List Nat) (x : Nat) (hx : x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.neZero x) (fun a n _ => Ids (a :: I) n ∧ E.w a = maskOf (decide (E.w x ≠ 0#64))) :=
  tri_op1 E (.neZero x) rfl rfl rfl I _ fun _ _ hI h => h (hI x hx)

theorem tri_subKI (I : List Nat) (x : Nat) (k : BitVec 64) (hx : x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.subK x k) (fun a n _ => Ids (a :: I) n ∧ E.w a = E.w x - k) := by
  refine tri_bind E (tri_constI E I k) fun c => ?_
  refine tri_conseq E (tri_frame E (tri_subI E (c :: I) x c (List.mem_cons_of_mem _ hx) List.mem_cons_self)
    (fun _ _ => E.w c = k) fun _ _ _ _ _ _ h => h) (fun _ _ h => h) fun a n _ ⟨⟨hI, hw⟩, hc⟩ =>
    ⟨ids_cons_drop hI, by rw [hw, hc]⟩

end Rules

/-- The carried words' value ids. -/
theorem carryIns_eq (n : Nat) : (List.range n).mapM SP.carryIn = (pure ((List.range n).map (2 + ·)) : SP (List Nat)) := by
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih]; rfl

theorem carry_getD (n i d : Nat) (h : i < n) : ((List.range n).map (2 + ·)).getD i d = 2 + i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem map_eq_range {α β : Type} (f : α → β) (l : List α) (d : α) (n : Nat) (h : l.length = n) (g : Nat → β)
    (hg : ∀ i < n, f (l.getD i d) = g i) : l.map f = (List.range n).map g := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  have hi : i < l.length := by simpa using h1
  have := hg i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
  simpa using this

/-! ## A lane -/

/-- **`absorb16`**: the state with a block of sixteen words and the pad absorbed. -/
theorem tri_absorb16I (E : Env) (I st blk : List Nat) (hstl : st.length = 25) (hst : ∀ x ∈ st, x ∈ I)
    (hblk : ∀ x ∈ blk, x ∈ I) :
    Tri E (fun n _ => Ids I n) (absorb16 st blk) (fun as n _ => Ids (as ++ I) n ∧ (as.length = 25 ∧
      (blk.length = 16 → as.map E.w = padBlock (st.map E.w) (fun i => E.w (blk.getD i 0)) 16))) := by
  unfold absorb16
  refine tri_thenK E (tri_constI E _ 0#64) fun z => ?_
  refine tri_thenK E (tri_constI E _ 0x8000000000000030#64) fun pad => ?_
  refine tri_conseq E (tri_frame E (tri_mapMI E _ (fun i a => blk.length = 16 → E.w pad = 0x8000000000000030#64 →
    E.w a = (st.map E.w).getD i 0#64 ^^^ ((if i < 16 then E.w (blk.getD i 0) else 0#64) ^^^
      (if i = 16 then 0x30#64 else 0#64) ^^^ (if i = 16 then 0x8000000000000000#64 else 0#64))) (List.range 25)
    (pad :: z :: I) fun i hi J hJ => ?_) (fun _ _ => True) fun _ _ _ _ _ _ h => h) (fun _ _ h => ⟨h, trivial⟩)
    fun as n _ ⟨⟨hI, hl, hG⟩, _⟩ hpad _ => ⟨ids_mono hI fun x hx => ?_, by simpa using hl, fun hbl => ?_⟩
  · have hi : i < 25 := List.mem_range.mp hi
    have hv : E.w (st.getD i z) = (st.map E.w).getD i 0#64 := by
      simp [List.getD_eq_getElem?_getD, show i < st.length by omega]
    have hs : st.getD i z ∈ J := hJ _ (getD_mem_of (by simp) fun x hx => by simp [hst x hx])
    refine tri_ite E _ (fun h16 => ?_) fun h16 => tri_ite E _ (fun he => ?_) fun he => ?_
    · refine tri_conseq E (tri_xorI E J _ _ hs (hJ _ (getD_mem_of (by simp) fun x hx => by simp [hblk x hx])))
        (fun _ _ h => h) fun a n _ ⟨hI, ha⟩ => ⟨hI, fun hbl _ => ?_⟩
      rw [ha, hv, getD_d z (by omega)]
      simp [h16, show i ≠ 16 by omega]
    · subst he
      refine tri_conseq E (tri_xorI E J _ _ hs (hJ _ (by simp))) (fun _ _ h => h) fun a n _ ⟨hI, ha⟩ => ⟨hI, fun _ hp => ?_⟩
      rw [ha, hv, hp, ite_eq_right h16, ite_eq_left rfl, ite_eq_left rfl]
      rfl
    · refine tri_ret E _ fun n _ hI => ⟨ids_mono hI fun x hx => ?_, fun _ _ => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hs
        · exact hx
      · rw [hv]; simp [h16, he]
  · rcases List.mem_append.mp hx with hx | hx <;> simp [hx]
  · refine map_eq_range _ _ 0 25 (by simpa using hl) _ fun i hi => ?_
    have := hG i (by simpa using hi)
    rw [List.getElem_range] at this
    exact this hbl hpad

/-- The body of `digestSrc`. -/
def digestProg : SP Nat := do
  let one ← SP.const 1#64
  let self ← SP.const (BitVec.ofNat 64 digestId)
  let p ← SP.arg0; let left ← SP.arg1
  let st ← (List.range 25).mapM SP.carryIn
  let pD ← SP.carryIn 25
  let out ← SP.perm (← absorb16 st (← readCells one p 8))
  let left' ← SP.subK left 1#64
  let more ← SP.neZero left'
  let last ← SP.not more
  let want ← readCells last pD 2
  SP.trapIf (← SP.and last (← neqWords want (out.take 4)))
  let _ ← SP.callNext more self (← SP.addK p 8#64) left' (out ++ [pD])
  pure one

theorem digestSrc_eq : digestSrc = SP.regionC digestId "verifier_digest" 1 26 digestProg := rfl

/-- **What a lane of the digest establishes**, on the block at the cell `E.w 0` with `E.w 1` blocks left: with `st'` the
state after the block's call, the next lane is called on it when blocks are left after this one, and otherwise it starts
with the four words at the cell `E.w 27`. -/
def DigestLane (E : Env) : Prop :=
  ∃ st', PermStep E.sponge (padBlock ((List.range 25).map fun i => E.w (2 + i)) (cellWord E.heap (E.w 0)) 16) st' ∧
    (E.w 1 - 1#64 ≠ 0#64 →
      Called E (BitVec.ofNat 64 digestId) (E.w 0 + 8#64) (E.w 1 - 1#64) (st' ++ [E.w 27])) ∧
    (E.w 1 - 1#64 = 0#64 → ∀ i < 4, cellWord E.heap (E.w 27) i = st'.getD i 0#64)

theorem padBlock_congr (st : List (BitVec 64)) (f g : Nat → BitVec 64) (len : Nat) (h : ∀ i < len, f i = g i) :
    padBlock st f len = padBlock st g len := by
  unfold padBlock
  refine List.map_congr_left fun i _ => ?_
  by_cases hi : i < len
  · rw [h i hi]
  · simp only [hi, ite_false]

theorem tri_digestProg (E : Env) : Tri E (fun n _ => Ids (List.range 28) n) digestProg (fun _ _ _ => DigestLane E) := by
  unfold digestProg
  rw [carryIns_eq]
  simp only [SP.arg0, SP.arg1, SP.carryIn, pure_bind]
  generalize hS : (List.range 25).map (2 + ·) = S
  have hSl : S.length = 25 := by simp [← hS]
  have hSm : ∀ x ∈ S, x ∈ List.range 28 := fun x hx => by
    rw [← hS] at hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_range] at hj ⊢; omega
  refine tri_thenK E (tri_constI E _ 1#64) fun one => ?_
  refine tri_thenK E (tri_constI E _ _) fun self => ?_
  refine tri_thenK E (tri_readCellsI E _ one 0 8 (by simp) (by simp)) fun blk => ?_
  refine tri_thenK E (tri_absorb16I E _ S blk hSl (fun x hx => by
    simp only [List.mem_append, List.mem_cons, hSm x hx, or_true]) fun x hx => by simp [hx]) fun inp => ?_
  refine tri_thenK E (tri_permI E _ inp fun x hx => by simp [hx]) fun out => ?_
  refine tri_thenK E (tri_subKI E _ 1 _ (by simp)) fun left => ?_
  refine tri_thenK E (tri_neZeroI E _ left (by simp)) fun more => ?_
  refine tri_thenK E (tri_notI E _ more (by simp)) fun last => ?_
  refine tri_thenK E (tri_readCellsI E _ last (2 + 25) 2 (by simp) (by simp)) fun want => ?_
  refine tri_thenK E (tri_neqI E _ want (out.take 4) fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · simp [hx]
    · simp [List.mem_of_mem_take hx]) fun bad => ?_
  refine tri_thenK E (tri_andI E _ last bad (by simp) (by simp)) fun badL => ?_
  refine tri_thenK E (tri_trapI E _ badL (by simp)) fun _ => ?_
  refine tri_thenK E (tri_addKI E _ 0 8#64 (by simp)) fun p1 => ?_
  refine tri_thenK E (tri_callNextI E _ more self p1 left (out ++ [2 + 25]) (by simp) (by simp) (by simp) (by simp)
    fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · simp [hx]
      · simp only [List.mem_singleton] at hx; subst hx; simp) fun _ => ?_
  refine tri_ret E _ fun _ _ _ => ?_
  rintro h_call h_p1 h_trap h_badL h_bad ⟨h_wl, h_want⟩ h_last h_more h_left ⟨h_ol, rep, h_rep, h_out⟩ ⟨_, h_inp⟩
    ⟨h_bl, h_blk⟩ h_self h_one
  have hb1 : (E.w one).getLsbD 0 = true := by rw [h_one]; rfl
  have hSw : S.map E.w = (List.range 25).map fun i => E.w (2 + i) := by rw [← hS, List.map_map]; rfl
  rw [h_inp h_bl, hSw, padBlock_congr _ _ (cellWord E.heap (E.w 0)) 16 fun i hi => h_blk hb1 i hi] at h_rep
  rw [h_left] at h_more
  refine ⟨(List.range 25).map fun i => rep.getD i 0#64, ⟨rep, h_rep, rfl⟩, fun hne => ?_, fun he i hi => ?_⟩
  · have := h_call (by rw [h_more, PanZk.Zkvm.TransparentReplay.maskOf_bit]; simpa using hne)
    rwa [h_self, h_p1, h_left, List.map_append, map_eq_range E.w out 0 25 h_ol _ h_out] at this
  · have hl : (E.w last).getLsbD 0 = true := by rw [h_last, h_more, he]; rfl
    rw [h_badL, BitVec.getLsbD_and, hl, Bool.true_and] at h_trap
    have := h_bad h_trap _ (zip_getD_mem want (out.take 4) i (by omega) (by simp; omega))
    rw [h_want hl i (by omega), take_getD out 4 i 0 hi (by omega), h_out i (by omega)] at this
    rw [show (27 : Nat) = 2 + 25 from rfl, this]
    simp [List.getD_eq_getElem?_getD, show i < 25 by omega]

/-! ## Along the chain -/

/-- The carried words a run starts from: the state, and what follows it. -/
theorem carried_state (E : Env) (a0 a1 : BitVec 64) (st tl : List (BitVec 64)) (m : Nat) (hst : st.length = 25)
    (hm : m = 25 + tl.length) (hin : ∀ i < 2 + m, E.w i = ([a0, a1] ++ (st ++ tl)).getD i 0#64) :
    ((List.range 25).map fun i => E.w (2 + i)) = st ∧ ∀ i < tl.length, E.w (27 + i) = tl.getD i 0#64 := by
  subst hm
  have h2 : ∀ i < 25 + tl.length, E.w (2 + i) = (st ++ tl).getD i 0#64 := fun i hi => by
    rw [hin (2 + i) (by omega), getD_append_ge _ _ _ _ (by simp)]; simp
  refine ⟨?_, fun i hi => ?_⟩
  · rw [← map_eq_range id st 0#64 25 hst _ fun i hi => ?_, List.map_id]
    rw [h2 i (by omega), getD_append_lt _ _ _ _ (by omega)]; rfl
  · rw [show 27 + i = 2 + (25 + i) by omega, h2 (25 + i) (by omega), getD_append_ge _ _ _ _ (by omega), hst,
      Nat.add_sub_cancel_left]

theorem permStep_length {sponge : List (BitVec 64) → Prop} {inp out : List (BitVec 64)} (h : PermStep sponge inp out) :
    out.length = 25 := by
  obtain ⟨_, _, rfl⟩ := h
  simp

theorem ofNat_sub_one (m : Nat) (h0 : 0 < m) : BitVec.ofNat 64 m - 1#64 = BitVec.ofNat 64 (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [BitVec.ofNat_add, Nat.add_sub_cancel]
  exact BitVec.add_sub_cancel _ _

attribute [local irreducible] SP.regionC in
theorem digest_chain (b : SemBook) (heap : Heap) (sponge : Sponge) (hsrc : Has b digestId digestSrc) :
    ∀ r : SRec, BookSem b heap sponge r → r.region = BitVec.ofNat 64 digestId → r.status = 0#64 →
      ∀ (m p at_ : Nat) (st : List (BitVec 64)), 0 < m → m < 2 ^ 64 → st.length = 25 → r.arg0 = BitVec.ofNat 64 p →
        r.arg1 = BitVec.ofNat 64 m → r.carry = st ++ [BitVec.ofNat 64 at_] →
        ∃ out, Absorbs sponge heap m (2 * p) st out ∧ ∀ i < 4, word heap (2 * at_ + i) = out.getD i 0#64 := by
  refine region_ind b heap sponge digestId "verifier_digest" 1 26 digestProg
    (fun src hs hid => (hsrc src hs hid).trans digestSrc_eq) _ ?_
  intro r _ _ _ E hE1 hE2 _ _ hIH htri m p at_ st hm0 hm hst ha0 ha1 hc
  let Hin : Prop := ∀ i < 2 + 26, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  obtain ⟨_, _, _, ⟨⟨st', hperm, hnext, hlast⟩, hin⟩, -⟩ := htri (fun n _ => Ids (List.range 28) n ∧ Hin)
    (fun _ _ _ => DigestLane E ∧ Hin) (tri_frame E (tri_digestProg E) (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  have h0 : E.w 0 = BitVec.ofNat 64 p := (hin 0 (by omega)).trans ha0
  have h1 : E.w 1 = BitVec.ofNat 64 m := (hin 1 (by omega)).trans ha1
  simp only [Hin, hc] at hin
  obtain ⟨hs, ht⟩ := carried_state E _ _ st [BitVec.ofNat 64 at_] 26 hst rfl hin
  have h27 : E.w 27 = BitVec.ofNat 64 at_ := ht 0 (by simp)
  rw [h1, ofNat_sub_one m hm0, h0, h27] at hnext
  rw [h1, ofNat_sub_one m hm0, h27, hE1] at hlast
  rw [hs, h0, hE1, hE2, padBlock_congr _ _ (fun i => word heap (2 * p + i)) 16 fun i _ => cellWord_ofNat heap p i] at hperm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hnext hlast
  by_cases hk : k = 0
  · subst hk
    exact ⟨st', ⟨st', hperm, rfl⟩, fun i hi => (cellWord_ofNat heap at_ i).symm.trans (hlast rfl i hi)⟩
  · have hne : BitVec.ofNat 64 k ≠ 0#64 := fun h => hk (by
      have := congrArg BitVec.toNat h
      rwa [PanZk.Zkvm.TransparentReplay.toNat_small k (by omega)] at this)
    obtain ⟨f, rep, hmem, hst0⟩ := hnext hne
    obtain ⟨out, habs, hout⟩ := hIH _ _ _ _ _ _ hmem rfl hst0 k (p + 8) at_ st' (by omega) (by omega)
      (permStep_length hperm) (BitVec.ofNat_add _ _).symm rfl rfl
    exact ⟨out, ⟨st', hperm, by rw [show 2 * p + 16 = 2 * (p + 8) by omega]; exact habs⟩, hout⟩

/-- **The descriptor's hash**, for every book, heap and sponge. -/
theorem digest_sound (b : SemBook) (heap : Heap) (sponge : Sponge) : DigestSound b heap sponge :=
  fun hsrc m p at_ st r hm0 hm hst hr =>
    digest_chain b heap sponge hsrc r hr.derives hr.region hr.status m p at_ st hm0 (by omega) hst hr.arg0 hr.arg1 hr.carry

#assert_std_axioms tri_mapMI tri_forAppI tri_absorb16I tri_digestProg digest_chain digest_sound

end PanZk.Zkvm.TransparentMachine
