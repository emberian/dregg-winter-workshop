-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileSound
import PanZk.Zkvm.SolanaSquaredContractTook

/-!
# The commitment and return record of an Agile entry

The chain opens the implementation, root, three counters and steward in order.
The return cell names both a four-word commitment and a seventeen-word spine.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (comp asked B dw_cs spine_succ)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)

set_option autoImplicit false

def heldBlocks (impl root steward : Dg) (bounty in0 in1 : Word) : List Dg :=
  [impl, root, ⟨bounty, in0, in1, 0#64⟩, steward]

def OpensHeld (H : Sponge64) (Q : Block64 → Prop) (d impl root steward : Dg) (bounty in0 in1 : Word) : Prop :=
  d = chain (comp H) (heldBlocks impl root steward bounty in0 in1) ∧
  ChainIn (comp H) (asked Q) Dg.zero (heldBlocks impl root steward bounty in0 in1)

def outs (gain0 gain1 : Word) (tx : Dg) (nonce slot : Word) (key inst : Dg) : List Word :=
  [0#64, gain0, gain1] ++ tx.words ++ [nonce, slot] ++ key.words ++ inst.words

def Published (mem : Heap) (ret : Word) (post : Dg) (gain0 gain1 : Word) (tx : Dg) (nonce slot : Word) (key inst : Dg) : Prop :=
  recAt mem (mem ret).1 = post ∧
    ∀ (j : Nat) (x : Word), (outs gain0 gain1 tx nonce slot key inst)[j]? = some x → spineWord mem (mem ret).2 j = x

theorem outs_length (g0 g1 tx nonce slot key inst) :
    (outs g0 g1 tx nonce slot key inst).length = agileAbi.nouts := rfl

section
variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem heldComM_bwp (hs : IsComp (comp H) (asked Q) sponge)
    {zero : W .u64} {impl root steward : DW} {bounty in0 in1 : W .u64}
    (z0 : V zero.id = 0#64) (h0 : zero.id < n) (hi : impl.Lt n) (hr : root.Lt n) (hsw : steward.Lt n)
    (hb : bounty.id < n) (ha : in0.id < n) (hc : in1.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (heldComM zero impl root steward bounty in0 in1)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true →
        OpensHeld H Q (o.v V) (impl.v V) (root.v V) (steward.v V) (V bounty.id) (V in0.id) (V in1.id))) := by
  unfold heldComM
  refine (chainM_bwp hs _ (by dlt) (by dall)).weaken ?_
  intro o _ _ le ⟨_, ho, h⟩
  refine ⟨le, ho, fun t => ?_⟩
  have e := h t
  have v : DW.v V ⟨bounty, in0, in1, zero⟩ = ⟨V bounty.id, V in0.id, V in1.id, 0#64⟩ := by simp only [DW.v, z0]
  simp only [List.map_cons, List.map_nil, dw0 z0, v] at e
  exact e

theorem blockM_bwp (i : Nat) :
    SemBWP mem sponge CallOk V g true n es (blockM i) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = B mem i) := by
  unfold blockM
  bstep p h
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, e⟩
  exact ⟨by omega, ho, by rw [e rfl, h]; rfl⟩

theorem listM_bwp {t : W .u64} : ∀ (l : List (W .u64)) {n : Nat} {es : ESt}, t.id < n → (∀ x ∈ l, x.id < n) →
    SemBWP mem sponge CallOk V g true n es (listM t l) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ ∀ (j : Nat) (x : W .u64), l[j]? = some x → spineWord mem (V o.id) j = V x.id)
  | [], n, es, ht, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, ht, fun _ _ h => by simp at h⟩
  | x :: l, n, es, ht, hl => by
    unfold listM
    refine SemBWP.step (listM_bwp l ht fun y hy => hl y (List.mem_cons_of_mem _ hy)) ?_
    intro r n₁ _ _ ⟨_, _, e1⟩
    have := hl x List.mem_cons_self
    refine SemBWP.step (bwp_consAllocW (by omega) (by omega)) ?_
    intro c _ _ _ ⟨_, _, e2, _⟩
    have e2 := e2 rfl
    refine .pure fun _ _ _ => ⟨by omega, by wlt, fun j y hj => ?_⟩
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hj
      show (mem (V c.id)).1 = _
      rw [e2]
    | succ j =>
      have := e1 j y hj
      unfold spineWord at this ⊢
      show (mem (spinePtr mem (V c.id) (j + 1))).1 = _
      rw [spine_succ, e2]; exact this

/-- The tail of region 19. Its equality with that tail is checked at the use of the rule. -/
def publishM (zero gain0 gain1 : W .u64) (held' tx at_ me inst : DW) : SemM (W .u64) := do
  let post ← allocD held'
  let l ← listM zero ([zero, gain0, gain1] ++ tx.wires ++ [at_.a, at_.b] ++ me.wires ++ inst.wires)
  let ret ← consAllocW post.fromHashPtr l
  pure ret.fromConsPtr

theorem publishM_bwp {zero gain0 gain1 : W .u64} {after tx at_ me inst : DW}
    (z0 : V zero.id = 0#64) (h0 : zero.id < n) (ha : gain0.id < n) (hb : gain1.id < n)
    (h2 : after.Lt n) (h3 : tx.Lt n) (h4 : at_.Lt n) (h5 : me.Lt n) (h6 : inst.Lt n) :
    SemBWP mem sponge CallOk V g true n es (publishM zero gain0 gain1 after tx at_ me inst)
      (fun o _ _ => Published mem (V o.id) (after.v V) (V gain0.id) (V gain1.id)
        (tx.v V) (V at_.a.id) (V at_.b.id) (me.v V) (inst.v V)) := by
  unfold publishM
  bfrag allocD_bwp (by dlt) with post q2
  lts
  refine SemBWP.step (listM_bwp _ (by wlt) (by
    dsimp only [DW.wires, List.cons_append, List.nil_append]
    repeat first
      | exact fun _ h => absurd h List.not_mem_nil
      | refine List.forall_mem_cons.2 ⟨by wlt, ?_⟩)) ?_
  intro l _ _ _ ⟨_, _, q6⟩
  refine SemBWP.step (bwp_consAllocW (by wlt) (by wlt)) ?_
  intro ret _ _ _ ⟨_, _, q7, _⟩
  have q7 := q7 rfl
  refine .pure fun _ _ _ => ⟨?_, fun j x hj => ?_⟩
  · have e : (mem (V ret.id)).1 = V post.id := congrArg Prod.fst q7
    show recAt mem (mem (V ret.id)).1 = _
    rw [e, q2]
  · have e : (mem (V ret.id)).2 = V l.id := congrArg Prod.snd q7
    show spineWord mem (mem (V ret.id)).2 j = x
    rw [e]
    have hm : ([zero, gain0, gain1] ++ tx.wires ++ [at_.a, at_.b] ++ me.wires ++ inst.wires).map (fun w => V w.id) = outs (V gain0.id) (V gain1.id) (tx.v V) (V at_.a.id) (V at_.b.id) (me.v V) (inst.v V) := by
      simp only [DW.wires, List.cons_append, List.nil_append, List.map_cons, List.map_nil, z0]; rfl
    rw [← hm, List.getElem?_map] at hj
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hj
    exact q6 j w hw

end

#assert_std_axioms heldComM_bwp blockM_bwp outs_length publishM_bwp

end PanZk.Zkvm.SolanaSquared.Agile
