-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineReplaySound

/-! # The trees' sponges, from the chain that runs them

`trees_sound`: a status-`0` record of region `treesSrc` on the descriptors at the words `k ..< n`, from the zero state at the
word address `a`, gives `SpongedAll`: one after another from `a` on, each sponge's message is absorbed and the `17` words after
it are the first of its last state.

A lane is one block (`TreesLane`, `tri_treesProg`). With `c` of a message's `len` words absorbed, it is a full block when
`len - c` is at least `17`, and the next lane goes on with the same message; otherwise it is the message's last, the lane
compares the words after the message, and the next lane starts the next message from the zero state. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (PermStep maskOf_bit toNat_small)
open PanZk.Zkvm.TransparentOpeningClimb (Ids tri_thenK tri_constI tri_xorI tri_andI tri_addI tri_subI tri_notI tri_ltuI
  tri_eqI tri_muxI tri_shiftI tri_neqI tri_trapI tri_callNextI tri_permI getD_mem_of zip_getD_mem take_getD getD_d)
open PanZk.Zkvm.TransparentOpeningSponge (ids_mono)
open PanZk.Zkvm.TransparentOpeningLeaf (tri_arenaWordsDynI not_maskOf)

set_option autoImplicit false

/-- The body of `treesSrc`. -/
def treesProg : SP Nat := do
  let one ← SP.const 1#64; let z ← SP.const 0#64
  let hi80 ← SP.const 0x8000000000000000#64
  let c17 ← SP.const 17#64
  let self ← SP.const (BitVec.ofNat 64 treesId)
  let k ← SP.arg0; let n ← SP.arg1
  let st ← (List.range 25).mapM SP.carryIn
  let a ← SP.carryIn 25; let c ← SP.carryIn 26
  let desc := (← arenaWordsDyn one k 1).getD 0 z
  let len ← SP.and desc (← SP.const 0xFFFFFFFF#64)
  let dom ← SP.shr desc 32
  let left ← SP.sub len c
  let last ← SP.ltu left c17
  let msg ← arenaWordsDyn one (← SP.add a c) 17
  let mut permIn : List Nat := []
  for i in List.range 25 do
    if i < 17 then
      let ic ← SP.const (BitVec.ofNat 64 i)
      let mw ← SP.and (← SP.ltu ic left) (msg.getD i z)
      let pw ← SP.and (← SP.eq ic left) dom
      let x ← SP.xor (st.getD i z) (← SP.xor mw pw)
      permIn := permIn ++ [← if i = 16 then do SP.xor x (← SP.and last hi80) else pure x]
    else
      permIn := permIn ++ [st.getD i z]
  let out ← SP.perm permIn
  let at_ ← SP.add a len
  let gives ← arenaWordsDyn last at_ 17
  SP.trapIf (← SP.and last (← neqWords gives (out.take 17)))
  let on ← SP.not last
  let st' ← out.mapM fun x => SP.and on x
  let a' ← SP.mux last (← SP.add at_ c17) a
  let c' ← SP.and on (← SP.add c c17)
  let k' ← SP.add k (← SP.and last one)
  let more ← SP.ltu k' n
  let _ ← SP.callNext more self k' n (st' ++ [a', c'])
  pure one

theorem treesSrc_eq : treesSrc = SP.regionC treesId "verifier_trees" 1 27 treesProg := rfl

/-! ## The block a lane permutes -/

/-- Word `i` of the block, from the state's `s`, with `left` words of the message to absorb: the message's words, the domain word
after them, and in the last block the last bit of the rate. -/
def treeWord (s : BitVec 64) (blk : Nat → BitVec 64) (left : Nat) (dom : BitVec 64) (i : Nat) : BitVec 64 :=
  if i < 17 then s ^^^ ((if i < left then blk i else 0#64) ^^^ (if i = left then dom else 0#64)) ^^^
    (if i = 16 ∧ left < 17 then 0x8000000000000000#64 else 0#64)
  else s

theorem treeWord_last (s : BitVec 64) (blk : Nat → BitVec 64) (left : Nat) (dom : BitVec 64) (i : Nat) (h : left < 17) :
    treeWord s blk left dom i = s ^^^ ((if i < left then blk i else 0#64) ^^^ (if i = left then dom else 0#64) ^^^
      (if i = 16 then 0x8000000000000000#64 else 0#64)) := by
  unfold treeWord
  by_cases hi : i < 17
  · simp only [hi, h, and_true, ite_true, BitVec.xor_assoc]
  · simp only [hi, show ¬ i < left by omega, show i ≠ left by omega, show i ≠ 16 by omega, ite_false, BitVec.xor_zero]

theorem treeWord_full (s : BitVec 64) (blk : Nat → BitVec 64) (left : Nat) (dom : BitVec 64) (i : Nat) (h : ¬ left < 17) :
    treeWord s blk left dom i = s ^^^ if i < 17 then blk i else 0#64 := by
  unfold treeWord
  by_cases hi : i < 17
  · simp only [hi, h, show i < left by omega, show i ≠ left by omega, and_false, ite_true, ite_false, BitVec.xor_zero]
  · simp only [hi, ite_false, BitVec.xor_zero]

/-- What the lane's loop puts at position `i`. -/
def TreeAt (E : Env) (st msg : List Nat) (left dom last hi80 i a : Nat) : Prop :=
  E.w last = maskOf (decide ((E.w left).toNat < 17)) → E.w hi80 = 0x8000000000000000#64 → msg.length = 17 →
    E.w a = treeWord (E.w (st.getD i 0)) (fun i => E.w (msg.getD i 0)) (E.w left).toNat (E.w dom) i

/-- A choice of a program before the same rest. -/
theorem tri_iteBind (E : Env) {α β : Type} (c : Prop) [Decidable c] {P : Nat → Nat → Prop} {Q : β → Nat → Nat → Prop}
    (a b : SP α) (f : α → SP β) (h : Tri E P ((if c then a else b) >>= f) Q) :
    Tri E P (if c then a >>= f else b >>= f) Q := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h ⊢; exact h
  · rw [ite_eq_right hc] at h ⊢; exact h

/-- **One pass of the lane's loop.** -/
theorem tri_treeBodyI (E : Env) (J st msg b : List Nat) (left dom last hi80 z i : Nat) (hi : i < 25) (hstl : st.length = 25)
    (hst : ∀ x ∈ st, x ∈ J) (hmsg : ∀ x ∈ msg, x ∈ J) (hl : left ∈ J) (hd : dom ∈ J) (hla : last ∈ J) (hh : hi80 ∈ J)
    (hz : z ∈ J) :
    Tri E (fun n _ => Ids J n)
      (if i < 17 then do
        let ic ← SP.const (BitVec.ofNat 64 i)
        let mw ← SP.and (← SP.ltu ic left) (msg.getD i z)
        let pw ← SP.and (← SP.eq ic left) dom
        let x ← SP.xor (st.getD i z) (← SP.xor mw pw)
        let y ← if i = 16 then do SP.xor x (← SP.and last hi80) else pure x
        pure (ForInStep.yield (b ++ [y]))
      else pure (ForInStep.yield (b ++ [st.getD i z])))
      (fun r n _ => ∃ a, r = .yield (b ++ [a]) ∧ Ids (a :: J) n ∧ TreeAt E st msg left dom last hi80 i a) := by
  have hs : ∀ j, st.getD j z ∈ J := fun j => getD_mem_of hz hst
  have hm : msg.getD i z ∈ J := getD_mem_of hz hmsg
  have hsz : st.getD i z = st.getD i 0 := getD_d z (by omega)
  refine tri_ite E _ (fun h17 => ?_) fun h17 => ?_
  · refine tri_thenK E (tri_constI E J _) fun ic => ?_
    refine tri_thenK E (tri_ltuI E _ ic left (by simp) (by simp [hl])) fun lt => ?_
    refine tri_thenK E (tri_andI E _ lt (msg.getD i z) (by simp) (by simp only [List.mem_cons, hm, or_true])) fun mw => ?_
    refine tri_thenK E (tri_eqI E _ ic left (by simp) (by simp [hl])) fun eq => ?_
    refine tri_thenK E (tri_andI E _ eq dom (by simp) (by simp [hd])) fun pw => ?_
    refine tri_thenK E (tri_xorI E _ mw pw (by simp) (by simp)) fun x0 => ?_
    refine tri_thenK E (tri_xorI E _ (st.getD i z) x0 (by simp only [List.mem_cons, hs, or_true]) (by simp)) fun x => ?_
    refine tri_iteBind E (i = 16) (SP.and last hi80 >>= fun e => SP.xor x e) (pure x)
      (fun y => pure (ForInStep.yield (b ++ [y]))) ?_
    refine tri_thenK E (J := fun y => y :: J) (G := fun y => E.w y = if i = 16 then E.w x ^^^ (E.w last &&& E.w hi80) else E.w x)
      (tri_ite E (i = 16) (fun h => ?_) fun h => ?_) fun y => ?_
    · refine tri_thenK E (tri_andI E _ last hi80 (by simp [hla]) (by simp [hh])) fun e => ?_
      refine tri_conseq E (tri_xorI E _ x e (by simp) (by simp)) (fun _ _ h => h) fun y n _ ⟨hI, hy⟩ he =>
        ⟨ids_mono hI fun v hv => ?_, by rw [hy, he, ite_eq_left h]⟩
      rcases List.mem_cons.mp hv with rfl | hv <;> simp [*]
    · refine tri_ret E _ fun n _ hI => ⟨ids_mono hI fun v hv => ?_, by rw [ite_eq_right h]⟩
      rcases List.mem_cons.mp hv with rfl | hv <;> simp [*]
    · refine tri_ret E _ fun n _ hI h_y h_x h_x0 h_pw h_eq h_mw h_lt h_ic => ⟨y, rfl, hI, fun h_last h_hi h_ml => ?_⟩
      have heq : (BitVec.ofNat 64 i = E.w left) = (i = (E.w left).toNat) := propext
        ⟨fun h => by rw [← h, toNat_small i (by omega)], fun h => by rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
      rw [h_y, h_x, h_x0, h_pw, h_eq, h_mw, h_lt, h_ic, h_last, h_hi]
      simp only [PanZk.Zkvm.TransparentReplay.maskOf_and, decide_eq_true_eq, heq, toNat_small i (show i < 2 ^ 64 by omega)]
      rw [hsz, getD_d z (by omega)]
      unfold treeWord
      rw [ite_eq_left h17]
      by_cases h16 : i = 16
      · simp only [h16, true_and, ite_true]
      · simp only [h16, false_and, ite_false, BitVec.xor_zero]
  · refine tri_ret E _ fun n _ hI => ⟨_, rfl, ids_mono hI fun y hy => ?_, fun _ _ _ => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hs i
      · exact hy
    · unfold treeWord
      rw [hsz, ite_eq_right h17]

/-! ## A lane -/

/-- **What a lane of the sponges establishes**, on the descriptor at the word address `E.w 0`, the message at `E.w 27` and
`E.w 28` of its words absorbed. -/
def TreesLane (E : Env) : Prop :=
  let d := word E.heap (E.w 0).toNat
  let len := BitVec.ofNat 64 (lenOf d)
  let left := (len - E.w 28).toNat
  let st := (List.range 25).map fun i => E.w (2 + i)
  let blk := fun i => word E.heap ((E.w 27 + E.w 28).toNat + i)
  (left < 17 → ∃ st', PermStep E.sponge (lastBlock st blk left (domOf d)) st' ∧
    (∀ i < 17, word E.heap ((E.w 27 + len).toNat + i) = st'.getD i 0#64) ∧
    ((E.w 0 + 1#64).toNat < (E.w 1).toNat → Called E (BitVec.ofNat 64 treesId) (E.w 0 + 1#64) (E.w 1)
      (List.replicate 25 0#64 ++ [E.w 27 + len + 17#64, 0#64]))) ∧
  (¬ left < 17 → ∃ st', PermStep E.sponge (fullBlock st blk) st' ∧
    ((E.w 0).toNat < (E.w 1).toNat → Called E (BitVec.ofNat 64 treesId) (E.w 0) (E.w 1)
      (st' ++ [E.w 27, E.w 28 + 17#64])))

theorem and_len (d : BitVec 64) : d &&& 0xFFFFFFFF#64 = BitVec.ofNat 64 (lenOf d) := by
  apply BitVec.eq_of_toNat_eq
  unfold lenOf
  rw [BitVec.toNat_and, toNat_small (d.toNat % 2 ^ 32) (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod d.toNat 32

theorem tri_treesProg (E : Env) : Tri E (fun n _ => Ids (List.range 29) n) treesProg (fun _ _ _ => TreesLane E) := by
  unfold treesProg
  rw [carryIns_eq]
  simp only [SP.arg0, SP.arg1, SP.carryIn, pure_bind]
  generalize hS : (List.range 25).map (2 + ·) = S
  have hSl : S.length = 25 := by simp [← hS]
  have hSm : ∀ x ∈ S, x ∈ List.range 29 := fun x hx => carried_mem 29 (by omega) x (hS ▸ hx)
  refine tri_thenK E (tri_constI E _ 1#64) fun one => ?_
  refine tri_thenK E (tri_constI E _ 0#64) fun z => ?_
  refine tri_thenK E (tri_constI E _ 0x8000000000000000#64) fun hi80 => ?_
  refine tri_thenK E (tri_constI E _ 17#64) fun c17 => ?_
  refine tri_thenK E (tri_constI E _ _) fun self => ?_
  refine tri_thenK E (tri_arenaWordsDynI E _ one 0 1 (by simp) (by simp)) fun ds => ?_
  refine tri_thenK E (tri_constI E _ 0xFFFFFFFF#64) fun ff => ?_
  refine tri_thenK E (tri_andI E _ (ds.getD 0 z) ff (getD_mem_of (by simp) fun x hx => by simp [hx]) (by simp))
    fun len => ?_
  refine tri_thenK E (tri_shiftI E _ (ds.getD 0 z) _ (getD_mem_of (by simp) fun x hx => by simp [hx])) fun dom => ?_
  refine tri_thenK E (tri_subI E _ len (2 + 26) (by simp) (by simp)) fun left => ?_
  refine tri_thenK E (tri_ltuI E _ left c17 (by simp) (by simp)) fun last => ?_
  refine tri_thenK E (tri_addI E _ (2 + 25) (2 + 26) (by simp) (by simp)) fun ac => ?_
  refine tri_thenK E (tri_arenaWordsDynI E _ one ac 17 (by simp) (by simp)) fun msg => ?_
  refine tri_thenK E (tri_forAppI E _ 25 _ (TreeAt E S msg left dom last hi80) fun i hi b J hJ => ?_) fun inp => ?_
  · exact tri_treeBodyI E J S msg b left dom last hi80 z i hi hSl
      (fun x hx => hJ x (by simp only [List.mem_append, List.mem_cons, hSm x hx, or_true]))
      (fun x hx => hJ x (by simp [hx])) (hJ _ (by simp)) (hJ _ (by simp)) (hJ _ (by simp)) (hJ _ (by simp)) (hJ _ (by simp))
  refine tri_thenK E (tri_permI E _ inp fun x hx => by simp [hx]) fun out => ?_
  refine tri_thenK E (tri_addI E _ (2 + 25) len (by simp) (by simp)) fun at_ => ?_
  refine tri_thenK E (tri_arenaWordsDynI E _ last at_ 17 (by simp) (by simp)) fun gv => ?_
  refine tri_thenK E (tri_neqI E _ gv (out.take 17) fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · simp [hx]
    · simp [List.mem_of_mem_take hx]) fun bad => ?_
  refine tri_thenK E (tri_andI E _ last bad (by simp) (by simp)) fun badL => ?_
  refine tri_thenK E (tri_trapI E _ badL (by simp)) fun _ => ?_
  refine tri_thenK E (tri_notI E _ last (by simp)) fun on => ?_
  refine tri_thenK E (tri_mapMI E (fun x => SP.and on x) (fun x y => E.w y = E.w on &&& E.w x) out _ fun x hx J hJ =>
    tri_andI E J on x (hJ _ (by simp)) (hJ _ (by simp [hx]))) fun st' => ?_
  refine tri_thenK E (tri_addI E _ at_ c17 (by simp) (by simp)) fun an => ?_
  refine tri_thenK E (tri_muxI E _ last an (2 + 25) (by simp) (by simp) (by simp)) fun a' => ?_
  refine tri_thenK E (tri_addI E _ (2 + 26) c17 (by simp) (by simp)) fun cn => ?_
  refine tri_thenK E (tri_andI E _ on cn (by simp) (by simp)) fun c' => ?_
  refine tri_thenK E (tri_andI E _ last one (by simp) (by simp)) fun kn => ?_
  refine tri_thenK E (tri_addI E _ 0 kn (by simp) (by simp)) fun k' => ?_
  refine tri_thenK E (tri_ltuI E _ k' 1 (by simp) (by simp)) fun more => ?_
  refine tri_thenK E (tri_callNextI E _ more self k' 1 (st' ++ [a', c']) (by simp) (by simp) (by simp) (by simp)
    fun x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl <;> simp [*]) fun _ => ?_
  refine tri_ret E _ fun _ _ _ => ?_
  rintro h_next h_more h_k h_kn h_c h_cn h_a h_an ⟨h_sl, h_st⟩ h_on h_trap h_badL h_bad ⟨h_gl, h_gv⟩ h_at
    ⟨h_ol, rep, h_rep, h_out⟩ ⟨h_il, h_inp⟩ ⟨h_ml, h_msg⟩ h_ac h_last h_left h_dom h_len h_ff ⟨h_dl, h_d⟩ h_self h_17 h_hi _
    h_one
  have hb1 : (E.w one).getLsbD 0 = true := by rw [h_one]; rfl
  have hd : E.w (ds.getD 0 z) = word E.heap (E.w 0).toNat := by
    rw [getD_d z (by omega), h_d hb1 0 (by omega)]; rfl
  unfold TreesLane
  dsimp only
  generalize word E.heap (E.w 0).toNat = d at hd ⊢
  rw [hd, h_ff, and_len] at h_len
  have hdom : E.w dom = domOf d := by rw [h_dom, hd]; rfl
  rw [h_len] at h_left h_at
  simp only [show (2 : Nat) + 25 = 27 from rfl, show (2 : Nat) + 26 = 28 from rfl] at *
  have h_last' : E.w last = maskOf (decide ((E.w left).toNat < 17)) := by rw [h_last, h_17]; rfl
  have hblk : ∀ i < 17, E.w (msg.getD i 0) = word E.heap ((E.w 27 + E.w 28).toNat + i) := fun i hi => by
    rw [h_msg hb1 i hi, h_ac]; rfl
  have hin : inp.map E.w = (List.range 25).map fun i => treeWord (((List.range 25).map fun i => E.w (2 + i)).getD i 0#64)
      (fun i => word E.heap ((E.w 27 + E.w 28).toNat + i)) (E.w left).toNat (domOf d) i := by
    refine (map_eq_range E.w inp 0 25 h_il _ fun i hi => h_inp i hi h_last' h_hi h_ml).trans ?_
    refine List.map_congr_left fun i hi => ?_
    have hi : i < 25 := List.mem_range.mp hi
    rw [hdom, ← hS, carry_getD 25 i 0 hi, PanZk.Zkvm.TransparentReplay.getD_map_range _ _ _ _ hi]
    unfold treeWord
    by_cases h : i < 17
    · simp only [hblk i h]
    · rw [ite_eq_right h, ite_eq_right h]
  rw [hin] at h_rep
  have hmap : ∀ g : BitVec 64 → BitVec 64, (∀ i < 25, E.w (st'.getD i 0) = g (E.w (out.getD i 0))) →
      st'.map E.w = (List.range 25).map fun i => g (rep.getD i 0#64) := fun g hg =>
    map_eq_range E.w st' 0 25 (by omega) _ fun i hi => by rw [hg i hi, h_out i hi]
  have hst' : ∀ i < 25, E.w (st'.getD i 0) = E.w on &&& E.w (out.getD i 0) := fun i hi => by
    have := h_st i (by omega)
    rwa [show out[i]'(by omega) = out.getD i 0 by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]] at this
  rw [← h_left]
  refine ⟨fun hl => ⟨(List.range 25).map fun i => rep.getD i 0#64, ⟨rep, ?_, rfl⟩, fun i hi => ?_, fun hlt => ?_⟩,
    fun hl => ⟨(List.range 25).map fun i => rep.getD i 0#64, ⟨rep, ?_, rfl⟩, fun hlt => ?_⟩⟩
  · simpa only [lastBlock, treeWord_last _ _ _ _ _ hl] using h_rep
  · have hb : (E.w last).getLsbD 0 = true := by rw [h_last', maskOf_bit]; simpa using hl
    rw [h_badL, BitVec.getLsbD_and, hb, Bool.true_and] at h_trap
    have := h_bad h_trap _ (zip_getD_mem gv (out.take 17) i (by omega) (by simp; omega))
    rw [h_gv hb i hi, take_getD out 17 i 0 hi (by omega), h_out i (by omega), h_at] at this
    refine Eq.trans this ?_
    rw [PanZk.Zkvm.TransparentReplay.getD_map_range _ _ _ _ (by omega)]
  · rw [decide_eq_true hl] at h_last'
    have hon : E.w on = 0#64 := by rw [h_on, h_last']; rfl
    have hk : E.w k' = E.w 0 + 1#64 := by rw [h_k, h_kn, h_last', h_one]; rfl
    have ha : E.w a' = E.w 27 + BitVec.ofNat 64 (lenOf d) + 17#64 := by
      rw [h_a, h_last', maskOf_bit, ite_eq_left rfl, h_an, h_at, h_17]
    have hc : E.w c' = 0#64 := by rw [h_c, hon, BitVec.zero_and]
    have hz : st'.map E.w = List.replicate 25 0#64 :=
      (hmap (fun _ => 0#64) fun i hi => by rw [hst' i hi, hon, BitVec.zero_and]).trans rfl
    have := h_next (by rw [h_more, hk, maskOf_bit]; simpa using hlt)
    rw [h_self, hk, List.map_append, hz] at this
    simp only [List.map_cons, List.map_nil] at this
    rwa [ha, hc] at this
  · simpa only [fullBlock, treeWord_full _ _ _ _ _ hl] using h_rep
  · rw [decide_eq_false hl] at h_last'
    have hon : E.w on = maskOf true := by rw [h_on, h_last']; exact not_maskOf false
    have hk : E.w k' = E.w 0 := by rw [h_k, h_kn, h_last', h_one]; exact BitVec.add_zero _
    have ha : E.w a' = E.w 27 := by rw [h_a, h_last', maskOf_bit]; rfl
    have hc : E.w c' = E.w 28 + 17#64 := by
      rw [h_c, hon, PanZk.Zkvm.TransparentReplay.maskOf_and, ite_eq_left rfl, h_cn, h_17]
    have hz := hmap id fun i hi => by
      rw [hst' i hi, hon, PanZk.Zkvm.TransparentReplay.maskOf_and, ite_eq_left rfl]; rfl
    have := h_next (by rw [h_more, hk, maskOf_bit]; simpa using hlt)
    rw [h_self, hk, List.map_append, hz] at this
    simp only [List.map_cons, List.map_nil, id] at this
    rwa [ha, hc] at this

/-! ## Along the chain -/

theorem spongeWords_cons (d : BitVec 64) (ds : List (BitVec 64)) : spongeWords (d :: ds) = lenOf d + 17 + spongeWords ds := by
  unfold spongeWords; rw [List.map_cons, List.sum_cons]

theorem ofNat_sub (m c : Nat) (h : c ≤ m) : BitVec.ofNat 64 m - BitVec.ofNat 64 c = BitVec.ofNat 64 (m - c) := by
  obtain ⟨e, rfl⟩ : ∃ e, m = e + c := ⟨m - c, by omega⟩
  rw [BitVec.ofNat_add, Nat.add_sub_cancel]
  exact BitVec.add_sub_cancel _ _

attribute [local irreducible] SP.regionC in
/-- From a lane with `c` words of its message absorbed, a multiple of `17`: the rest of that sponge, and the sponges after it. -/
theorem trees_chain (b : SemBook) (heap : Heap) (sponge : Sponge) (hsrc : Has b treesId treesSrc) :
    ∀ r : SRec, BookSem b heap sponge r → r.region = BitVec.ofNat 64 treesId → r.status = 0#64 →
      ∀ (k n a c : Nat) (st : List (BitVec 64)), k < n → n < 2 ^ 60 → st.length = 25 → c % 17 = 0 → c ≤ lenOf (word heap k) →
        a + spongeWords (wordsOf heap k n) < 2 ^ 60 → r.arg0 = BitVec.ofNat 64 k → r.arg1 = BitVec.ofNat 64 n →
        r.carry = st ++ [BitVec.ofNat 64 a, BitVec.ofNat 64 c] →
        Sponged sponge heap (lenOf (word heap k) % 17) (domOf (word heap k)) ((lenOf (word heap k) - c) / 17) st (a + c) ∧
          SpongedAll sponge heap (wordsOf heap (k + 1) n) (a + lenOf (word heap k) + 17) := by
  refine region_ind b heap sponge treesId "verifier_trees" 1 27 treesProg
    (fun src hs hid => (hsrc src hs hid).trans treesSrc_eq) _ ?_
  intro r _ _ _ E hE1 hE2 _ _ hIH htri k n a c st hkn hn hst hc17 hcl ha ha0 ha1 hc
  let Hin : Prop := ∀ i < 2 + 27, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri (fun n _ => Ids (List.range 29) n ∧ Hin)
    (fun _ _ _ => TreesLane E ∧ Hin) (tri_frame E (tri_treesProg E) (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  have h0 : E.w 0 = BitVec.ofNat 64 k := (hin 0 (by omega)).trans ha0
  have h1 : E.w 1 = BitVec.ofNat 64 n := (hin 1 (by omega)).trans ha1
  simp only [Hin, hc] at hin
  obtain ⟨hs, ht⟩ := carried_state E _ _ st [BitVec.ofNat 64 a, BitVec.ofNat 64 c] 27 hst rfl hin
  have h27 : E.w 27 = BitVec.ofNat 64 a := ht 0 (by simp)
  have h28 : E.w 28 = BitVec.ofNat 64 c := ht 1 (by simp)
  have hk1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := (BitVec.ofNat_add _ _).symm
  have hsplit := wordsOf_cons heap k n hkn
  rw [hsplit, spongeWords_cons] at ha
  unfold TreesLane at hlane
  dsimp only at hlane
  rw [hE1, hE2, h0, h1, h27, h28, hs, hk1, toNat_small k (by omega)] at hlane
  generalize hd : word heap k = d at hcl ha hlane hsplit ⊢
  generalize hL : lenOf d = len at hcl ha hlane ⊢
  have h17 : BitVec.ofNat 64 a + BitVec.ofNat 64 len + 17#64 = BitVec.ofNat 64 (a + len + 17) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
  have hc' : BitVec.ofNat 64 c + 17#64 = BitVec.ofNat 64 (c + 17) := (BitVec.ofNat_add _ _).symm
  rw [ofNat_sub len c hcl, h17, hc', ← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_small (len - c) (by omega),
    toNat_small (a + c) (by omega), toNat_small (a + len) (by omega), toNat_small (k + 1) (by omega),
    toNat_small n (by omega)] at hlane
  by_cases hl : len - c < 17
  · obtain ⟨st', hperm, hgive, hnext⟩ := hlane.1 hl
    have hm : len % 17 = len - c := by omega
    rw [show (len - c) / 17 = 0 by omega, hm]
    refine ⟨⟨st', hperm, fun i hi => ?_⟩, ?_⟩
    · rw [show a + c + (len - c) + i = a + len + i by omega]; exact hgive i hi
    · by_cases hlt : k + 1 < n
      · obtain ⟨f, rep, hmem, hst0⟩ := hnext hlt
        have := hIH _ _ _ _ _ _ hmem rfl hst0 (k + 1) n (a + len + 17) 0 _ hlt hn (List.length_replicate ..) rfl
          (Nat.zero_le _) (by omega) rfl rfl rfl
        rw [wordsOf_cons heap (k + 1) n hlt]
        exact this
      · have hnil : wordsOf heap (k + 1) n = [] := by
          unfold wordsOf; rw [show n - (k + 1) = 0 by omega]; rfl
        rw [hnil]
        trivial
  · obtain ⟨st', hperm, hnext⟩ := hlane.2 hl
    obtain ⟨f, rep, hmem, hst0⟩ := hnext hkn
    have := hIH _ _ _ _ _ _ hmem rfl hst0 k n a (c + 17) st' hkn hn (permStep_length hperm) (by omega)
      (by rw [hd, hL]; omega) (by rw [hsplit, spongeWords_cons, hL]; exact ha) rfl rfl rfl
    rw [hd, hL] at this
    rw [show (len - c) / 17 = (len - (c + 17)) / 17 + 1 by omega]
    exact ⟨⟨st', hperm, this.1⟩, this.2⟩

/-- **The trees' sponges**, for every book, heap and sponge. -/
theorem trees_sound (b : SemBook) (heap : Heap) (sponge : Sponge) : TreesSound b heap sponge := by
  intro hsrc k n a r hkn hn ha hr
  rw [wordsOf_cons heap k n hkn]
  exact trees_chain b heap sponge hsrc r hr.derives hr.region hr.status k n a 0 _ hkn hn (List.length_replicate ..) rfl
    (Nat.zero_le _) ha hr.arg0 hr.arg1 hr.carry

#assert_std_axioms tri_treeBodyI tri_treesProg trees_chain trees_sound

end PanZk.Zkvm.TransparentMachine
