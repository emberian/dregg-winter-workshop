-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.JsonAgentSegment

/-! # The path commitment for a single agent field -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SolanaSquared.KvLeg (bwp_forIn_range)
open PanZk.Zkvm.SolanaSquared.PublicHttps (readLinearD_bwp)
open PanZk.Zkvm.MlDsaBook
open PanZk.WitnessedCall.Text (streamBytes)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {H : Comp} {Q : Asked} {mem : Heap} {sp : SpongeRel} {C : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- The actual two digest queries for a segment, followed by the path
accumulator query. The parameter is the byte count in the key header. -/
def AgentField (H : Comp) (Q : Asked) (mem : Heap) (p : Word) (root : Dg) : Prop :=
  let k := streamBytes mem (p + 1#64) 0 (mem p).2.toNat
  let blocks : List Dg := [⟨1#64, (mem p).2, 0#64, 0#64⟩, keyBlock mem p]
  PathAt mem p [.key k] ∧ ChainIn H Q Dg.zero blocks ∧
    Q Dg.zero (chain H blocks) ∧ root = H Dg.zero (chain H blocks)

theorem checkPath_key_bwp (hs : IsComp H Q sp) {zero p count : U}
    (hz : zero.id < n) (hp : p.id < n) (hc : count.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sp C V g true n es (checkPathDigest zero p count) (fun out m _ => out.Lt m ∧
      (V count.id = 1#64 → (mem (V p.id)).1 = 1#64 →
        AgentField H Q mem (V p.id) (out.v V))) := by
  unfold checkPathDigest lit
  let I := fun j (a : DW) s => n ≤ s ∧ a.Lt s ∧
    (V count.id = 1#64 → (mem (V p.id)).1 = 1#64 →
      if j = 0 then a.v V = Dg.zero else AgentField H Q mem (V p.id) (a.v V))
  have vz : (zD zero).v V = Dg.zero := by simp only [zD, DW.v, z]; rfl
  refine (bwp_forIn_range 0 8 (zD zero) _ I
    ⟨Nat.le_refl _, ⟨hz,hz,hz,hz⟩, fun _ _ => vz⟩ ?_).step ?_
  · intro j a s _ _ hj ⟨le, ba, inv⟩
    dsimp only
    mstep i hi
    mstep enabled en
    mstep ptr ptrEq
    refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
    refine (bwp_consReadW (by widx)).weaken ?_
    intro ⟨tag, param⟩ _ _ _ ⟨_, bt, bp, read, _⟩
    dsimp only at bt bp read ⊢
    mstep keyPtr addr
    refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
    refine (readLinearD_bwp (by widx)).weaken ?_
    intro key _ _ _ ⟨_, bk, kb⟩
    refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
    refine (checkKey_bwp (by widx) (by widx) (by widx) (bk.mono (by omega)) z).weaken ?_
    intro _ _ _ _ checked
    refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
    refine (chainM_bwp hs _ (by unfold zD; dlt) (by dall)).weaken ?_
    intro seg _ _ _ ⟨_, bs, segment⟩
    refine bwp_withGuard_bind (by widx) fun _ _ _ _ _ => ?_
    refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
    intro next _ _ _ ⟨_, bn, update⟩
    refine (muxD_bwp (by widx) (by dlt) (by dlt)).step ?_
    intro result _ _ _ ⟨_, br, value⟩
    refine .pure fun _ _ _ => ⟨by omega, by omega, br, fun one tagEq => ?_⟩
    have first : (V enabled.id).getLsbD 0 = true ↔ j = 0 := by
      rw [en, maskOf_getLsbD_zero, decide_eq_true_eq, hi, one, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      change j < 1 ↔ j = 0
      omega
    rw [ite_eq_right (Nat.succ_ne_zero _), value]
    simp only [first]
    specialize inv one tagEq
    split
    next h =>
      subst j
      rw [ite_eq_left rfl] at inv
      have go : (true && (V enabled.id).getLsbD 0) = true := by rw [first.mpr rfl]; rfl
      have ptr0 : V ptr.id = V p.id := by simp [ptrEq]
      obtain ⟨tagVal, length⟩ := read go
      change V tag.id = (mem (V ptr.id)).1 at tagVal
      change V param.id = (mem (V ptr.id)).2 at length
      rw [ptr0, tagEq] at tagVal
      rw [ptr0] at length
      have data : key.v V = keyBlock mem (V p.id) := by rw [kb go, addr, ptr0]; rfl
      obtain ⟨len, words⟩ := checked go tagVal
      rw [length] at len words
      rw [data] at words
      obtain ⟨sg, queries⟩ := segment go
      have hd : (DW.mk tag param zero zero).v V =
          ⟨1#64, (mem (V p.id)).2, 0#64, 0#64⟩ := by rw [DW.v, tagVal, length, z]
      simp only [List.map_cons, List.map_nil, hd, data, vz] at sg queries
      have u := update go
      rw [inv, sg] at u
      exact ⟨agent_key_path tagEq len words, queries, u.2, u.1⟩
    next h =>
      rw [ite_eq_right h] at inv
      exact inv
  intro out _ _ _ ⟨_, _, bound, inv⟩
  exact .pure fun _ _ _ => ⟨bound, fun one tagEq => inv one tagEq⟩

#assert_std_axioms checkPath_key_bwp
#print axioms checkPath_key_bwp
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
