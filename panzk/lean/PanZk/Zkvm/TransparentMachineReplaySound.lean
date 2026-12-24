-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentMachineDigestSound

/-! # The child's duplex, from the chain that replays it

`replay_sound`: a status-`0` record of region `replaySrc` on the call words `k ..< n`, the state `st` and the word addresses
`a` and `q` gives `TransparentReplay.ReplaysFrom` on the heap's words from `a` and from `q`, under the schedule those call
words are.

A lane reads its call word, absorbs that many words with the pad, permutes, compares the drawn words when the call is
drawn from, and calls the next lane, or `finishSrc` after the last call (`ReplayLane`, `tri_replayProg`); `finishSrc`
compares the 25 words after the drawn ones with the state (`finish_words`). The chain carries addresses where
`ReplaysFrom` counts words, so its induction goes through `replaysFrom_shift`: the relation on streams advanced to the
position is the relation at the position. -/

namespace PanZk.Zkvm.TransparentMachine

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SpTri
open PanZk.Zkvm.SemVmQueryPhase
open PanZk.Zkvm.TransparentRun (heapStream)
open PanZk.Zkvm.TransparentReplay (PermStep padBlock ReplaysFrom maskOf_bit toNat_small)
open PanZk.Zkvm.TransparentOpeningClimb (Ids tri_thenK tri_constI tri_xorI tri_andI tri_addI tri_notI tri_ltuI tri_eqI
  tri_bit0I tri_shiftI tri_addKI tri_neqI tri_trapI tri_callNextI tri_permI getD_mem_of zip_getD_mem take_getD getD_d)
open PanZk.Zkvm.TransparentOpeningSponge (ids_mono)
open PanZk.Zkvm.TransparentOpeningLeaf (tri_arenaWordsDynI not_maskOf)

set_option autoImplicit false

/-- **`ReplaysFrom` on advanced streams.** The relation depends on the streams from its position on alone. -/
theorem replaysFrom_shift (sponge : Sponge) (A A' Q Q' : Nat → BitVec 64) : ∀ (calls : List (Nat × Bool))
    (st : List (BitVec 64)) (a a' s s' : Nat), (∀ i, A (a + i) = A' (a' + i)) → (∀ i, Q (17 * s + i) = Q' (17 * s' + i)) →
    ReplaysFrom sponge A Q calls st a s → ReplaysFrom sponge A' Q' calls st a' s'
  | [], _, _, _, _, _, _, hQ, h => fun i hi => (hQ i).symm.trans (h i hi)
  | (len, sq) :: rest, st, a, a', s, s', hA, hQ, ⟨st', hp, hd, hr⟩ => by
    refine ⟨st', ?_, fun hs i hi => (hQ i).symm.trans (hd hs i hi),
      replaysFrom_shift sponge A A' Q Q' rest st' _ _ _ _ (fun i => ?_) (fun i => ?_) hr⟩
    · rwa [← show (fun i => A (a + i)) = fun i => A' (a' + i) from funext hA]
    · rw [Nat.add_assoc, Nat.add_assoc]; exact hA _
    · rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc, Nat.add_assoc]; exact hQ _

/-! ## The finish -/

theorem tri_callCI (E : Env) (I : List Nat) (c k a0 a1 : Nat) (cs : List Nat) (hc : c ∈ I) (hk : k ∈ I) (h0 : a0 ∈ I)
    (h1 : a1 ∈ I) (hcs : ∀ x ∈ cs, x ∈ I) :
    Tri E (fun n _ => Ids I n) (SP.callC c k a0 a1 cs) (fun _ n _ => Ids I n ∧
      ((E.w c).getLsbD 0 = true → Called E (E.w k) (E.w a0) (E.w a1) (cs.map E.w))) :=
  tri_conseq E (tri_callC E _ c k a0 a1 cs) (fun _ _ h => h) fun a n _ ⟨hI, hn, hsat⟩ =>
    ⟨fun x hx => by have := hI x hx; omega, fun hb => by
      obtain ⟨f, rep, hmem, hst, -⟩ := hsat (hI c hc) (hI k hk) (hI a0 h0) (hI a1 h1) (fun x hx => hI x (hcs x hx)) hb
      exact ⟨f, rep, hmem, hst⟩⟩

/-- The body of `finishSrc`. -/
def finishProg : SP Nat := do
  let one ← SP.const 1#64
  let at_ ← SP.arg0
  let st ← (List.range 25).mapM SP.carryIn
  SP.trapIf (← neqWords (← arenaWordsDyn one at_ 25) st)
  pure one

theorem finishSrc_eq : finishSrc = SP.regionC (replayId + 1) "verifier_replay_finish" 1 25 finishProg := rfl

theorem carried_mem (N : Nat) (h : 27 ≤ N) : ∀ x ∈ (List.range 25).map (2 + ·), x ∈ List.range N := fun x hx => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  simp only [List.mem_range] at hj ⊢; omega

theorem tri_finishProg (E : Env) : Tri E (fun n _ => Ids (List.range 27) n) finishProg
    (fun _ _ _ => ∀ i < 25, word E.heap ((E.w 0).toNat + i) = E.w (2 + i)) := by
  unfold finishProg
  rw [carryIns_eq]
  simp only [SP.arg0, pure_bind]
  refine tri_thenK E (tri_constI E _ 1#64) fun one => ?_
  refine tri_thenK E (tri_arenaWordsDynI E _ one 0 25 (by simp) (by simp)) fun ws => ?_
  refine tri_thenK E (tri_neqI E _ ws _ fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · simp [hx]
    · simp only [List.mem_append, List.mem_cons, carried_mem 27 (by omega) x hx, or_true]) fun bad => ?_
  refine tri_thenK E (tri_trapI E _ bad (by simp)) fun _ => ?_
  refine tri_ret E _ fun _ _ _ => ?_
  rintro h_trap h_bad ⟨h_l, h_ws⟩ h_one i hi
  have := h_bad h_trap _ (zip_getD_mem ws ((List.range 25).map (2 + ·)) i (by omega) (by simpa using hi))
  rw [carry_getD 25 i 0 hi, h_ws (by rw [h_one]; rfl) i hi] at this
  exact this

attribute [local irreducible] SP.regionC in
theorem finish_words (b : SemBook) (heap : Heap) (sponge : Sponge) (hsrc : Has b (replayId + 1) finishSrc) (q : Nat)
    (hq : q < 2 ^ 64) (st : List (BitVec 64)) (r : SRec) (hder : BookSem b heap sponge r)
    (hreg : r.region = BitVec.ofNat 64 (replayId + 1)) (hs : r.status = 0#64) (h0 : r.arg0 = BitVec.ofNat 64 q)
    (hc : r.carry = st) : ∀ i < 25, word heap (q + i) = st.getD i 0#64 := by
  obtain ⟨-, E, hE1, -, -, -, htri⟩ := region_tri b heap sponge (replayId + 1) "verifier_replay_finish" 1 25 finishProg
    (fun src hs hid => (hsrc src hs hid).trans finishSrc_eq) r hder hreg hs
  let Hin : Prop := ∀ i < 2 + 25, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  obtain ⟨_, _, _, ⟨hw, hin⟩, -⟩ := htri (fun n _ => Ids (List.range 27) n ∧ Hin) (fun _ _ _ => _ ∧ Hin)
    (tri_frame E (tri_finishProg E) (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  intro i hi
  have := hw i hi
  rw [(hin 0 (by omega)).trans h0, toNat_small q hq, hE1, hin (2 + i) (by omega),
    getD_append_ge _ _ _ _ (by simp), hc] at this
  simpa using this

/-! ## A lane -/

/-- The body of `replaySrc`. -/
def replayProg : SP Nat := do
  let one ← SP.const 1#64; let z ← SP.const 0#64
  let dom30 ← SP.const 0x30#64; let hi80 ← SP.const 0x8000000000000000#64
  let self ← SP.const (BitVec.ofNat 64 replayId)
  let k ← SP.arg0; let n ← SP.arg1
  let st ← (List.range 25).mapM SP.carryIn
  let aCur ← SP.carryIn 25; let sCur ← SP.carryIn 26
  let desc := (← arenaWordsDyn one k 1).getD 0 z
  let blkLen ← SP.and desc (← SP.const 0xFF#64)
  let sq ← SP.bit0 (← SP.shr desc 8)
  let msg ← arenaWordsDyn one aCur 16
  let mut permIn : List Nat := []
  for i in List.range 25 do
    if i < 16 then
      let ic ← SP.const (BitVec.ofNat 64 i)
      let mw ← SP.and (← SP.ltu ic blkLen) (msg.getD i z)
      let pw ← SP.and (← SP.eq ic blkLen) dom30
      permIn := permIn ++ [← SP.xor (st.getD i z) (← SP.xor mw pw)]
    else if i = 16 then
      let pw16 ← SP.and (← SP.eq (← SP.const 16#64) blkLen) dom30
      permIn := permIn ++ [← SP.xor (st.getD 16 z) (← SP.xor pw16 hi80)]
    else
      permIn := permIn ++ [st.getD i z]
  let out ← SP.perm permIn
  let drawn ← arenaWordsDyn sq sCur 17
  SP.trapIf (← SP.and sq (← neqWords drawn (out.take 17)))
  let aNext ← SP.add aCur blkLen
  let sNext ← SP.add sCur (← SP.and sq (← SP.const 17#64))
  let k1 ← SP.addK k 1#64
  let more ← SP.ltu k1 n
  let last ← SP.not more
  let fin ← SP.addK self 1#64
  let _ ← SP.callC last fin sNext one out
  let _ ← SP.callNext more self k1 n (out ++ [aNext, sNext])
  pure one

theorem replaySrc_eq : replaySrc = SP.regionC replayId "verifier_replay" 1 27 replayProg := rfl

/-- Word `i` of the padded block of `len` words, from the state's `s`. -/
def padWord (s : BitVec 64) (blk : Nat → BitVec 64) (len i : Nat) : BitVec 64 :=
  s ^^^ ((if i < len then blk i else 0#64) ^^^ (if i = len then 0x30#64 else 0#64) ^^^
    (if i = 16 then 0x8000000000000000#64 else 0#64))

/-- What the lane's loop puts at position `i`: the padded block's word, when the constants, the length and the block are
what they are. -/
def PadAt (E : Env) (st msg : List Nat) (blkLen dom30 hi80 i a : Nat) : Prop :=
  ∀ len ≤ 16, E.w blkLen = BitVec.ofNat 64 len → E.w dom30 = 0x30#64 → E.w hi80 = 0x8000000000000000#64 → msg.length = 16 →
    E.w a = padWord (E.w (st.getD i 0)) (fun i => E.w (msg.getD i 0)) len i

/-- **What a lane of the replay establishes**, on the call word at the word address `E.w 0`: the call's permutation step on
the words at the address `E.w 27`, its first `17` words at the address `E.w 28` when it is drawn from, and the call of the
next lane on the advanced addresses, or after the last call that of the finish. -/
def ReplayLane (E : Env) : Prop :=
  let d := word E.heap (E.w 0).toNat
  let s' := E.w 28 + if d.getLsbD 8 then 17#64 else 0#64
  d.toNat % 256 ≤ 16 →
  ∃ st', PermStep E.sponge (padBlock ((List.range 25).map fun i => E.w (2 + i))
      (fun i => word E.heap ((E.w 27).toNat + i)) (d.toNat % 256)) st' ∧
    (d.getLsbD 8 = true → ∀ i < 17, word E.heap ((E.w 28).toNat + i) = st'.getD i 0#64) ∧
    ((E.w 0 + 1#64).toNat < (E.w 1).toNat → Called E (BitVec.ofNat 64 replayId) (E.w 0 + 1#64) (E.w 1)
      (st' ++ [E.w 27 + BitVec.ofNat 64 (d.toNat % 256), s'])) ∧
    (¬ (E.w 0 + 1#64).toNat < (E.w 1).toNat → Called E (BitVec.ofNat 64 (replayId + 1)) s' 1#64 st')

theorem and_ff (d : BitVec 64) : d &&& 0xFF#64 = BitVec.ofNat 64 (d.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_small (d.toNat % 256) (by omega)]
  exact Nat.and_two_pow_sub_one_eq_mod d.toNat 8

theorem shr8_bit (d : BitVec 64) : ((PanZk.Zkvm.WordCompile.ShiftOp.srl 8).eval d).getLsbD 0 = d.getLsbD 8 := by
  rw [PanZk.Zkvm.TransparentReplay.eval_srl8, BitVec.getLsbD_ushiftRight]

theorem ofNat_eq_iff (i j : Nat) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) : BitVec.ofNat 64 i = BitVec.ofNat 64 j ↔ i = j :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [toNat_small i hi, toNat_small j hj] at this, fun h => h ▸ rfl⟩

/-- **One pass of the lane's loop**: the word at position `i` of the padded block. -/
theorem tri_padBodyI (E : Env) (J st msg b : List Nat) (blkLen dom30 hi80 z i : Nat) (hi : i < 25) (hstl : st.length = 25)
    (hst : ∀ x ∈ st, x ∈ J) (hmsg : ∀ x ∈ msg, x ∈ J) (hbl : blkLen ∈ J) (hd : dom30 ∈ J) (hh : hi80 ∈ J) (hz : z ∈ J) :
    Tri E (fun n _ => Ids J n)
      (if i < 16 then do
        let ic ← SP.const (BitVec.ofNat 64 i)
        let mw ← SP.and (← SP.ltu ic blkLen) (msg.getD i z)
        let pw ← SP.and (← SP.eq ic blkLen) dom30
        let x ← SP.xor (st.getD i z) (← SP.xor mw pw)
        pure (ForInStep.yield (b ++ [x]))
      else if i = 16 then do
        let pw16 ← SP.and (← SP.eq (← SP.const 16#64) blkLen) dom30
        let x ← SP.xor (st.getD 16 z) (← SP.xor pw16 hi80)
        pure (ForInStep.yield (b ++ [x]))
      else pure (ForInStep.yield (b ++ [st.getD i z])))
      (fun r n _ => ∃ a, r = .yield (b ++ [a]) ∧ Ids (a :: J) n ∧ PadAt E st msg blkLen dom30 hi80 i a) := by
  have hs : ∀ j, st.getD j z ∈ J := fun j => getD_mem_of hz hst
  have hm : msg.getD i z ∈ J := getD_mem_of hz hmsg
  have hsz : st.getD i z = st.getD i 0 := getD_d z (by omega)
  refine tri_ite E _ (fun h16 => ?_) fun h16 => tri_ite E _ (fun he => ?_) fun he => ?_
  · refine tri_thenK E (tri_constI E J _) fun ic => ?_
    refine tri_thenK E (tri_ltuI E _ ic blkLen (by simp) (by simp [hbl])) fun lt => ?_
    refine tri_thenK E (tri_andI E _ lt (msg.getD i z) (by simp) (by simp only [List.mem_cons, hm, or_true])) fun mw => ?_
    refine tri_thenK E (tri_eqI E _ ic blkLen (by simp) (by simp [hbl])) fun eq => ?_
    refine tri_thenK E (tri_andI E _ eq dom30 (by simp) (by simp [hd])) fun pw => ?_
    refine tri_thenK E (tri_xorI E _ mw pw (by simp) (by simp)) fun x => ?_
    refine tri_thenK E (tri_xorI E _ (st.getD i z) x (by simp only [List.mem_cons, hs, or_true]) (by simp)) fun a => ?_
    refine tri_ret E _ fun n _ hI h_a h_x h_pw h_eq h_mw h_lt h_ic => ⟨a, rfl, ids_mono hI fun y hy => ?_,
      fun len hlen h_len h_d _ h_ml => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy <;> simp [*]
    · rw [h_a, h_x, h_pw, h_eq, h_mw, h_lt, h_ic, h_len, h_d, PanZk.Zkvm.TransparentReplay.maskOf_and,
        PanZk.Zkvm.TransparentReplay.maskOf_and, toNat_small i (by omega), toNat_small len (by omega), hsz, getD_d z (by omega)]
      simp only [decide_eq_true_eq, ofNat_eq_iff i len (by omega) (by omega)]
      unfold padWord
      rw [ite_eq_right (show i ≠ 16 by omega), BitVec.xor_zero]
  · subst he
    refine tri_thenK E (tri_constI E J _) fun ic => ?_
    refine tri_thenK E (tri_eqI E _ ic blkLen (by simp) (by simp [hbl])) fun eq => ?_
    refine tri_thenK E (tri_andI E _ eq dom30 (by simp) (by simp [hd])) fun pw => ?_
    refine tri_thenK E (tri_xorI E _ pw hi80 (by simp) (by simp [hh])) fun x => ?_
    refine tri_thenK E (tri_xorI E _ (st.getD 16 z) x (by simp only [List.mem_cons, hs, or_true]) (by simp)) fun a => ?_
    refine tri_ret E _ fun n _ hI h_a h_x h_pw h_eq h_ic => ⟨a, rfl, ids_mono hI fun y hy => ?_,
      fun len hlen h_len h_d h_h _ => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy <;> simp [*]
    · rw [h_a, h_x, h_pw, h_eq, h_ic, h_len, h_d, h_h, PanZk.Zkvm.TransparentReplay.maskOf_and, hsz]
      simp only [decide_eq_true_eq, ofNat_eq_iff 16 len (by omega) (by omega)]
      unfold padWord
      rw [ite_eq_right (show ¬ 16 < len by omega), ite_eq_left (rfl : 16 = 16), BitVec.zero_xor]
  · refine tri_ret E _ fun n _ hI => ⟨_, rfl, ids_mono hI fun y hy => ?_, fun len hlen _ _ _ _ => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hs i
      · exact hy
    · unfold padWord
      rw [hsz, ite_eq_right (show ¬ i < len by omega), ite_eq_right (show i ≠ len by omega), ite_eq_right he]
      simp

theorem tri_replayProg (E : Env) : Tri E (fun n _ => Ids (List.range 29) n) replayProg (fun _ _ _ => ReplayLane E) := by
  unfold replayProg
  rw [carryIns_eq]
  simp only [SP.arg0, SP.arg1, SP.carryIn, pure_bind]
  generalize hS : (List.range 25).map (2 + ·) = S
  have hSl : S.length = 25 := by simp [← hS]
  have hSm : ∀ x ∈ S, x ∈ List.range 29 := fun x hx => carried_mem 29 (by omega) x (hS ▸ hx)
  refine tri_thenK E (tri_constI E _ 1#64) fun one => ?_
  refine tri_thenK E (tri_constI E _ 0#64) fun z => ?_
  refine tri_thenK E (tri_constI E _ 0x30#64) fun dom30 => ?_
  refine tri_thenK E (tri_constI E _ 0x8000000000000000#64) fun hi80 => ?_
  refine tri_thenK E (tri_constI E _ _) fun self => ?_
  refine tri_thenK E (tri_arenaWordsDynI E _ one 0 1 (by simp) (by simp)) fun ds => ?_
  refine tri_thenK E (tri_constI E _ 0xFF#64) fun ff => ?_
  refine tri_thenK E (tri_andI E _ (ds.getD 0 z) ff (getD_mem_of (by simp) fun x hx => by simp [hx]) (by simp))
    fun blkLen => ?_
  refine tri_thenK E (tri_shiftI E _ (ds.getD 0 z) _ (getD_mem_of (by simp) fun x hx => by simp [hx])) fun d8 => ?_
  refine tri_thenK E (tri_bit0I E _ d8 (by simp)) fun sq => ?_
  refine tri_thenK E (tri_arenaWordsDynI E _ one (2 + 25) 16 (by simp) (by simp)) fun msg => ?_
  refine tri_thenK E (tri_forAppI E _ 25 _ (PadAt E S msg blkLen dom30 hi80) fun i hi b J hJ => ?_) fun inp => ?_
  · exact tri_padBodyI E J S msg b blkLen dom30 hi80 z i hi hSl
      (fun x hx => hJ x (by simp only [List.mem_append, List.mem_cons, hSm x hx, or_true]))
      (fun x hx => hJ x (by simp [hx])) (hJ _ (by simp)) (hJ _ (by simp)) (hJ _ (by simp)) (hJ _ (by simp))
  refine tri_thenK E (tri_permI E _ inp fun x hx => by simp [hx]) fun out => ?_
  refine tri_thenK E (tri_arenaWordsDynI E _ sq (2 + 26) 17 (by simp) (by simp)) fun dr => ?_
  refine tri_thenK E (tri_neqI E _ dr (out.take 17) fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · simp [hx]
    · simp [List.mem_of_mem_take hx]) fun bad => ?_
  refine tri_thenK E (tri_andI E _ sq bad (by simp) (by simp)) fun badS => ?_
  refine tri_thenK E (tri_trapI E _ badS (by simp)) fun _ => ?_
  refine tri_thenK E (tri_addI E _ (2 + 25) blkLen (by simp) (by simp)) fun aN => ?_
  refine tri_thenK E (tri_constI E _ 17#64) fun c17 => ?_
  refine tri_thenK E (tri_andI E _ sq c17 (by simp) (by simp)) fun adv => ?_
  refine tri_thenK E (tri_addI E _ (2 + 26) adv (by simp) (by simp)) fun sN => ?_
  refine tri_thenK E (tri_addKI E _ 0 1#64 (by simp)) fun k1 => ?_
  refine tri_thenK E (tri_ltuI E _ k1 1 (by simp) (by simp)) fun more => ?_
  refine tri_thenK E (tri_notI E _ more (by simp)) fun last => ?_
  refine tri_thenK E (tri_addKI E _ self 1#64 (by simp)) fun fin => ?_
  refine tri_thenK E (tri_callCI E _ last fin sN one out (by simp) (by simp) (by simp) (by simp)
    fun x hx => by simp [hx]) fun _ => ?_
  refine tri_thenK E (tri_callNextI E _ more self k1 1 (out ++ [aN, sN]) (by simp) (by simp) (by simp) (by simp)
    fun x hx => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl <;> simp [*]) fun _ => ?_
  refine tri_ret E _ fun _ _ _ => ?_
  rintro h_next h_fin h_finId h_last h_more h_k1 h_sN h_adv h_17 h_aN h_trap h_badS h_bad ⟨_, h_dr⟩
    ⟨h_ol, rep, h_rep, h_out⟩ ⟨h_il, h_inp⟩ ⟨h_ml, h_msg⟩ h_sq h_d8 h_len h_ff ⟨h_dl, h_d⟩ h_self h_hi h_dom _ h_one
  have hb1 : (E.w one).getLsbD 0 = true := by rw [h_one]; rfl
  have hd : E.w (ds.getD 0 z) = word E.heap (E.w 0).toNat := by
    rw [getD_d z (by omega), h_d hb1 0 (by omega)]; rfl
  unfold ReplayLane
  dsimp only
  generalize word E.heap (E.w 0).toNat = d at hd ⊢
  intro hle
  generalize hL : d.toNat % 256 = len at hle ⊢
  have hlen : E.w blkLen = BitVec.ofNat 64 len := by rw [h_len, hd, h_ff, and_ff, hL]
  have hsq : E.w sq = maskOf (d.getLsbD 8) := by rw [h_sq, h_d8, hd]; exact congrArg maskOf (shr8_bit d)
  have hinp : inp.map E.w = padBlock ((List.range 25).map fun i => E.w (2 + i))
      (fun i => word E.heap ((E.w 27).toNat + i)) len := by
    refine (map_eq_range E.w inp 0 25 h_il _ fun i hi => h_inp i hi len hle hlen h_dom h_hi h_ml).trans ?_
    refine List.map_congr_left fun i hi => ?_
    have hi : i < 25 := List.mem_range.mp hi
    have hblk : (if i < len then E.w (msg.getD i 0) else 0#64) =
        if i < len then word E.heap ((E.w 27).toNat + i) else 0#64 := by
      by_cases h : i < len
      · rw [ite_eq_left h, ite_eq_left h]; exact h_msg hb1 i (by omega)
      · rw [ite_eq_right h, ite_eq_right h]
    unfold padWord
    rw [hblk, ← hS, carry_getD 25 i 0 hi, PanZk.Zkvm.TransparentReplay.getD_map_range _ _ _ _ hi]
  rw [hinp] at h_rep
  have hsN : E.w sN = E.w 28 + if d.getLsbD 8 then 17#64 else 0#64 := by
    rw [h_sN, h_adv, hsq, h_17, PanZk.Zkvm.TransparentReplay.maskOf_and]
  have hmap : out.map E.w = (List.range 25).map fun i => rep.getD i 0#64 := map_eq_range E.w out 0 25 h_ol _ h_out
  rw [h_k1] at h_more
  refine ⟨(List.range 25).map fun i => rep.getD i 0#64, ⟨rep, h_rep, rfl⟩, fun hs i hi => ?_, fun hlt => ?_, fun hge => ?_⟩
  · have hb : (E.w sq).getLsbD 0 = true := by rw [hsq, maskOf_bit, hs]
    rw [h_badS, BitVec.getLsbD_and, hb, Bool.true_and] at h_trap
    obtain ⟨h_drl, h_dr⟩ : dr.length = 17 ∧ _ := ⟨‹_›, h_dr hb⟩
    have := h_bad h_trap _ (zip_getD_mem dr (out.take 17) i (by omega) (by simp; omega))
    rw [h_dr i hi, take_getD out 17 i 0 hi (by omega), h_out i (by omega)] at this
    refine Eq.trans this ?_
    rw [PanZk.Zkvm.TransparentReplay.getD_map_range _ _ _ _ (by omega)]
  · have := h_next (by rw [h_more, maskOf_bit]; simpa using hlt)
    rw [h_self, h_k1, List.map_append, hmap] at this
    simp only [List.map_cons, List.map_nil] at this
    rwa [h_aN, hsN, hlen] at this
  · have := h_fin (by rw [h_last, h_more, not_maskOf, maskOf_bit]; simpa using hge)
    rwa [h_finId, h_self, h_one, hsN, hmap] at this

/-! ## Along the chain -/

theorem wordsOf_cons (heap : Heap) (k n : Nat) (h : k < n) : wordsOf heap k n = word heap k :: wordsOf heap (k + 1) n := by
  unfold wordsOf
  rw [show n - k = (n - (k + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congr (congrArg _ rfl) (List.map_congr_left fun j _ => ?_)
  exact congrArg (word heap) (by simp only [Nat.succ_eq_add_one]; omega)

attribute [local irreducible] SP.regionC in
theorem replay_chain (b : SemBook) (heap : Heap) (sponge : Sponge) (hsrc : Has b replayId replaySrc)
    (hfin : Has b (replayId + 1) finishSrc) :
    ∀ r : SRec, BookSem b heap sponge r → r.region = BitVec.ofNat 64 replayId → r.status = 0#64 →
      ∀ (k n a q : Nat) (st : List (BitVec 64)), k < n → n < 2 ^ 60 → st.length = 25 →
        (∀ w ∈ wordsOf heap k n, (callOf w).1 ≤ 16) → a + 16 * (n - k) < 2 ^ 60 → q + 17 * (n - k) < 2 ^ 60 →
        r.arg0 = BitVec.ofNat 64 k → r.arg1 = BitVec.ofNat 64 n →
        r.carry = st ++ [BitVec.ofNat 64 a, BitVec.ofNat 64 q] →
        ReplaysFrom sponge (fun i => word heap (a + i)) (fun i => word heap (q + i)) ((wordsOf heap k n).map callOf) st 0 0 := by
  refine region_ind b heap sponge replayId "verifier_replay" 1 27 replayProg
    (fun src hs hid => (hsrc src hs hid).trans replaySrc_eq) _ ?_
  intro r _ _ _ E hE1 hE2 _ hder hIH htri k n a q st hkn hn hst hcalls ha hq ha0 ha1 hc
  let Hin : Prop := ∀ i < 2 + 27, E.w i = ([r.arg0, r.arg1] ++ r.carry).getD i 0#64
  obtain ⟨_, _, _, ⟨hlane, hin⟩, -⟩ := htri (fun n _ => Ids (List.range 29) n ∧ Hin)
    (fun _ _ _ => ReplayLane E ∧ Hin) (tri_frame E (tri_replayProg E) (fun _ _ => Hin) fun _ _ _ _ _ _ h => h)
    fun hin => ⟨fun x hx => List.mem_range.mp hx, hin⟩
  have h0 : E.w 0 = BitVec.ofNat 64 k := (hin 0 (by omega)).trans ha0
  have h1 : E.w 1 = BitVec.ofNat 64 n := (hin 1 (by omega)).trans ha1
  simp only [Hin, hc] at hin
  obtain ⟨hs, ht⟩ := carried_state E _ _ st [BitVec.ofNat 64 a, BitVec.ofNat 64 q] 27 hst rfl hin
  have h27 : E.w 27 = BitVec.ofNat 64 a := ht 0 (by simp)
  have h28 : E.w 28 = BitVec.ofNat 64 q := ht 1 (by simp)
  have hk1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := (BitVec.ofNat_add _ _).symm
  unfold ReplayLane at hlane
  dsimp only at hlane
  rw [hE1, hE2, h0, h1, h27, h28, hs, hk1, toNat_small k (by omega), toNat_small a (by omega), toNat_small q (by omega),
    toNat_small (k + 1) (by omega), toNat_small n (by omega), ← BitVec.ofNat_add] at hlane
  rw [wordsOf_cons heap k n hkn] at hcalls ⊢
  have hle : (word heap k).toNat % 256 ≤ 16 := hcalls _ List.mem_cons_self
  obtain ⟨st', hperm, hdraw, hnext, hlast⟩ := hlane hle
  have hs' : (BitVec.ofNat 64 q + if (word heap k).getLsbD 8 then 17#64 else 0#64) =
      BitVec.ofNat 64 (q + if (word heap k).getLsbD 8 then 17 else 0) := by
    rw [BitVec.ofNat_add]; split <;> rfl
  have hq' : (if (word heap k).getLsbD 8 then 17 else 0) ≤ 17 := by split <;> omega
  rw [hs'] at hnext hlast
  rw [List.map_cons]
  refine ⟨st', ?_, fun h i hi => ?_, ?_⟩
  · simpa only [Nat.zero_add] using hperm
  · simpa only [Nat.mul_zero, Nat.zero_add] using hdraw h i hi
  · have hmul : 17 * (if (word heap k).getLsbD 8 then 1 else 0) = if (word heap k).getLsbD 8 then 17 else 0 := by
      split <;> rfl
    refine replaysFrom_shift sponge (fun i => word heap (a + (word heap k).toNat % 256 + i)) _
      (fun i => word heap (q + (if (word heap k).getLsbD 8 then 17 else 0) + i)) _ _ st' 0 _ 0 _
      (fun i => congrArg (word heap) ?_) (fun i => congrArg (word heap) ?_) ?_
    · omega
    · simp only [Nat.zero_add, hmul]; omega
    · generalize (if (word heap k).getLsbD 8 then 17 else 0) = c at hq' hnext hlast ⊢
      by_cases hlt : k + 1 < n
      · obtain ⟨f, rep, hmem, hst0⟩ := hnext hlt
        exact hIH _ _ _ _ _ _ hmem rfl hst0 (k + 1) n _ _ st' hlt hn (permStep_length hperm)
          (fun w hw => hcalls w (List.mem_cons_of_mem _ hw)) (by omega) (by omega) rfl rfl rfl
      · obtain ⟨f, rep, hmem, hst0⟩ := hlast hlt
        have hnil : wordsOf heap (k + 1) n = [] := by
          unfold wordsOf; rw [show n - (k + 1) = 0 by omega]; rfl
        rw [hnil]
        intro i hi
        have := finish_words b heap sponge hfin _ (by omega) st' _ (hder _ _ _ _ _ _ hmem) rfl hst0 rfl rfl i hi
        simpa only [Nat.mul_zero, Nat.zero_add] using this

/-- **The child's duplex**, for every book, heap and sponge. -/
theorem replay_sound (b : SemBook) (heap : Heap) (sponge : Sponge) : ReplaySound b heap sponge :=
  fun hsrc hfin k n a q st r hkn hn hst hcalls ha hq hr =>
    replay_chain b heap sponge hsrc hfin r hr.derives hr.region hr.status k n a q st hkn hn hst hcalls ha hq hr.arg0
      hr.arg1 hr.carry

#assert_std_axioms replaysFrom_shift finish_words tri_padBodyI tri_replayProg replay_chain replay_sound

end PanZk.Zkvm.TransparentMachine
