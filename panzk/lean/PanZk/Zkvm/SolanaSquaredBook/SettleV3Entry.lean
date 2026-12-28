-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Rules
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Lifts

/-!
# The custody book's entry meets its contract

`settleProg` in five parts, each with what it says of the words it leaves: the instance (`sv3d_instM_bwp`) and the ledger's count of
entries (`sv3d_openM_bwp`); the entries (`sv3d_C_bwp`); the exits (`sv3d_D_bwp`); the committee and the words returned (`sv3d_E_bwp`,
`sv3d_outs_bwp`). `sv3d_A`, `sv3d_B`, `sv3d_C`, `sv3d_D`, `sv3d_E` and `sv3d_outsM` are the program from there to its end, line by line
(`sv3d_parts`).
`sv3_settle_region_of` puts them together, on the rule of the lanes of a committee's members (`Sv3MembersRule`).
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}

/-- The rule of `membersM` among this book's contracts (`sv3_membersM_bwp`). -/
def Sv3MembersRule (H : Comp) (Q : Asked) (P : Permutation) (sponge : SpongeRel) : Prop :=
  ∀ {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {q k t : W .u64} {vk m : DW} {idx : W .u64} {most : Nat} (_ : most < 2 ^ 64) {acc target : DW} {here : W .u64 × W .u64 × W .u64}
    {inst : DW} {zero : W .u64} (_ : q.id < n) (_ : k.id < n) (_ : t.id < n) (_ : vk.Lt n) (_ : m.Lt n) (_ : idx.id < n) (_ : acc.Lt n)
    (_ : target.Lt n) (_ : here.1.id < n ∧ here.2.1.id < n ∧ here.2.2.id < n) (_ : inst.Lt n) (_ : zero.id < n) (_ : V zero.id = 0#64),
    SemBWP mem sponge (ContractCallOk (custodyContracts H Q P) mem) V g gVal n es (membersM q k t vk m idx most acc target here inst zero)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true → (V idx.id).toNat % 2 ^ keyDepth < most ∧ V t.id ≠ 0#64 ∧ ∃ ks : List Dg, vk.v V = quorumKey H (V t.id) ks ∧
        QuorumIn H Q (V t.id) ks ∧ Members H Q (V idx.id).toNat (m.v V) ks (V t.id).toNat))

/-! ## Fragments -/

section
variable {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

/-- What a guarded part leaves, where its condition is the mask of `b`. -/
theorem sv3d_guard {α : Type} {cond : W .mask} {body : SemM α} {b : Bool} {Post : α → Nat → Prop} (hc : cond.id < n) (e : V cond.id = maskOf b)
    (h : ∀ (g' : W .mask) (n₀ : Nat) (es₀ : ESt), n < n₀ → SemBWP mem sponge CallOk V g' b n₀ es₀ body (fun a n' _ => Post a n')) :
    SemBWP mem sponge CallOk V g true n es (withGuard cond body) (fun a n' _ => n ≤ n' ∧ Post a n') :=
  (bwp_withGuard_tail (Goal := fun a n' _ => Post a n') hc fun g' n₀ es₀ l _ => by
    rw [Bool.true_and, e, maskOf_getLsbD_zero]; exact h g' n₀ es₀ l).weaken fun _ _ _ l p => ⟨l, p⟩

theorem sv3d_readPair_bwp {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (readPair p) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true → o.v V = pairAt mem (V p.id))) := by
  unfold readPair
  bstep x e1
  bstep q e2
  bstep y e3
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by wlt⟩, fun t => ?_⟩
  have e1 := e1 t
  have e3 := e3 t
  dsimp only [W.toConsPtr] at e1 e3
  rw [e2] at e3
  exact Dg.ext e1.1 e1.2 e3.1 e3.2

theorem sv3d_someD_bwp {x : DW} (hx : x.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (someD x) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = maskOf (decide (x.v V ≠ Dg.zero))) := by
  obtain ⟨_, _, _, _⟩ := hx
  unfold someD
  bstep a h1
  bstep b h2
  bstep c h3
  refine (SemBWP.of_semWP (wp_neZeroW (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, lo, _, h4⟩
  refine ⟨by omega, lo, ?_⟩
  have : V c.id = 0#64 ↔ x.v V = Dg.zero := by
    rw [h3, h1, h2, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => Dg.ext a b c d, fun e => ⟨⟨congrArg Dg.a e, congrArg Dg.b e⟩, congrArg Dg.c e, congrArg Dg.d e⟩⟩
  exact h4.trans (congrArg maskOf (decide_eq_decide.2 (not_congr this)))

set_option maxHeartbeats 2000000 in
/-- **The instance of a vault** is made of the vault's key. -/
theorem sv3d_instM_bwp (hp : IsPerm P sponge) {p : W .u64} {vault : DW} {zero : W .u64} (h₁ : p.id < n) (h₂ : vault.Lt n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (instM p vault zero) (fun o n' _ => n ≤ n' ∧ (o.1.Lt n' ∧ o.2.1.id < n' ∧ o.2.2.1.id < n' ∧ o.2.2.2.id < n') ∧
      InstOf P (vault.v V) (o.1.v V) (V o.2.1.id, V o.2.2.1.id, V o.2.2.2.id)) := by
  obtain ⟨_, _, _, _⟩ := h₂
  unfold instM
  refine SemBWP.step (cellsM_bwp 10 h₁) ?_
  intro l _ _ _ ⟨_, len, hl⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, rfl⟩ := twenty len
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hl
  have t : List.take 7 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] = [a0, a1, a2, a3, a4, a5, a6] ∧
      List.take 7 (List.drop 7 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19]) = [a7, a8, a9, a10, a11, a12, a13] ∧
      List.drop 14 [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19] = [a14, a15, a16, a17, a18, a19] := ⟨rfl, rfl, rfl⟩
  dsimp only
  rw [t.1, t.2.1, t.2.2]
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  bstep w0 q3
  bstep w1 q4
  bstep w2 q5
  bstep w3 q6
  bstep w4 q7
  bstep w5 q8
  bstep w6 q9
  bstep small e0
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
  refine .pure fun _ _ _ => ⟨by omega, ⟨headD_lt lo ho, by wlt, by wlt, by wlt⟩, ?_⟩
  -- The words are those of the opening, and the identity's are the vault's.
  rw [e0] at q2
  rw [z] at q7 q8 q9
  let id : D50 := ⟨V a0.id, V a1.id, V a2.id, V a3.id, V a4.id, V a5.id, V a6.id⟩
  let ch : D50 := ⟨V a7.id, V a8.id, V a9.id, V a10.id, V a11.id, V a12.id, V a13.id⟩
  have eid : (⟨(vault.v V).a, (vault.v V).b, (vault.v V).c, (vault.v V).d, 0#64, 0#64, 0#64⟩ : D50) = id := by
    simp only [id, DW.v, q3, q4, q5, q6, q7, q8, q9]
  refine ⟨ch, [V a14.id, V a15.id, V a16.id, V a17.id, V a18.id, V a19.id], rfl, q2, rfl, ?_⟩
  rw [eid]
  dsimp only
  rw [headD_v lo, vo]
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

/-- The root `pre` is of a header with the count of entries that `openM` returns. -/
def Sv3dOpens (H : Comp) (Q : Asked) (pre : Dg) (i0 : Word) : Prop :=
  ∃ (acc done reg : Dg) (held fees slot bond : Word),
    ChainIn H Q Dg.zero [acc, done, ⟨fees, i0, 0#64, 0#64⟩] ∧
    ChainIn H Q Dg.zero [chain H [acc, done, ⟨fees, i0, 0#64, 0#64⟩], reg, ⟨held, slot, bond, 0#64⟩] ∧
    chain H [chain H [acc, done, ⟨fees, i0, 0#64, 0#64⟩], reg, ⟨held, slot, bond, 0#64⟩] = pre

theorem sv3d_openM_bwp (hs : IsComp H Q sponge) {pre : DW} {zero : W .u64} (h₁ : pre.Lt n) (hz : zero.id < n) (h0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g true n es (openM pre ⟨zero, zero, zero, zero⟩ zero) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      Sv3dOpens H Q (pre.v V) (V o.id)) := by
  unfold openM
  bfrag readD_bwp (by wlt) with acc h1
  bstep p1 h2
  bfrag readD_bwp (by wlt) with done h3
  bstep p2 h4
  bfrag readD_bwp (by wlt) with reg h5
  bstep p3 h6
  bstep x h7
  bstep p4 h8
  bstep y h9
  bstep p5 h10
  bstep b h11
  bfrag chainM_bwp hs _ (by dlt) (by dall) with a h12
  bfrag chainM_bwp hs _ (by dlt) (by dall) with r h13
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h14⟩
  refine .pure fun _ _ _ => ⟨by omega, by wlt, ?_⟩
  simp only [List.map_cons, List.map_nil, dw0 h0, dwv, h0] at h12 h13
  rw [h12.1] at h13
  exact ⟨acc.v V, done.v V, reg.v V, V x.1.id, V x.2.id, V y.2.id, V b.1.id, h12.2, h13.2, h13.1.symm.trans (h14 rfl)⟩

/-! ## The words returned -/

/-- The root after and the statement's twenty words, as `settleProg` ends. -/
def sv3d_outsM (root ref upTo : W .u64) (inbox com : DW) (total nexit : W .u64) (exits rot : DW) (zero : W .u64) : SemM (W .u64) := do
  let s19 ← consAllocW ref zero
  let s18 ← consAllocW upTo s19.fromConsPtr
  let s17 ← consAllocW inbox.d s18.fromConsPtr
  let s16 ← consAllocW inbox.c s17.fromConsPtr
  let s15 ← consAllocW inbox.b s16.fromConsPtr
  let s14 ← consAllocW inbox.a s15.fromConsPtr
  let s13 ← consAllocW com.d s14.fromConsPtr
  let s12 ← consAllocW com.c s13.fromConsPtr
  let s11 ← consAllocW com.b s12.fromConsPtr
  let s10 ← consAllocW com.a s11.fromConsPtr
  let s9 ← consAllocW total s10.fromConsPtr
  let s8 ← consAllocW nexit s9.fromConsPtr
  let s7 ← consAllocW exits.d s8.fromConsPtr
  let s6 ← consAllocW exits.c s7.fromConsPtr
  let s5 ← consAllocW exits.b s6.fromConsPtr
  let s4 ← consAllocW exits.a s5.fromConsPtr
  let s3 ← consAllocW rot.d s4.fromConsPtr
  let s2 ← consAllocW rot.c s3.fromConsPtr
  let s1 ← consAllocW rot.b s2.fromConsPtr
  let s0 ← consAllocW rot.a s1.fromConsPtr
  let ret ← consAllocW root s0.fromConsPtr
  pure ret.fromConsPtr

set_option maxHeartbeats 1000000 in
theorem sv3d_outs_bwp {root ref upTo : W .u64} {inbox com : DW} {total nexit : W .u64} {exits rot : DW} {zero : W .u64} (h1 : root.id < n) (h2 : ref.id < n)
    (h3 : upTo.id < n) (h4 : inbox.Lt n) (h5 : com.Lt n) (h6 : total.id < n) (h7 : nexit.id < n) (h8 : exits.Lt n) (h9 : rot.Lt n) (hz : zero.id < n) :
    SemBWP mem sponge CallOk V g true n es (sv3d_outsM root ref upTo inbox com total nexit exits rot zero) (fun r _ _ =>
      (mem (V r.id)).1 = V root.id ∧ (List.range 20).map (spineWord mem (mem (V r.id)).2) =
        (rot.v V).words ++ (exits.v V).words ++ [V nexit.id, V total.id] ++ (com.v V).words ++ (inbox.v V).words ++ [V upTo.id, V ref.id]) := by
  obtain ⟨_, _, _, _⟩ := h4
  obtain ⟨_, _, _, _⟩ := h5
  obtain ⟨_, _, _, _⟩ := h8
  obtain ⟨_, _, _, _⟩ := h9
  unfold sv3d_outsM
  dsimp only [W.fromConsPtr]
  bstep s19 f19
  bstep s18 f18
  bstep s17 f17
  bstep s16 f16
  bstep s15 f15
  bstep s14 f14
  bstep s13 f13
  bstep s12 f12
  bstep s11 f11
  bstep s10 f10
  bstep s9 f9
  bstep s8 f8
  bstep s7 f7
  bstep s6 f6
  bstep s5 f5
  bstep s4 f4
  bstep s3 f3
  bstep s2 f2
  bstep s1 f1
  bstep s0 f0
  bstep ret f
  refine .pure fun _ _ _ => ⟨by rw [f], ?_⟩
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, Dg.words, DW.v, List.cons_append, List.nil_append,
    f, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19]

/-- What the run ends with, of the statement `s`: the committee approved, or there is none and no successor, and the ledger's actions are `owes`; and the words. -/
def Sv3dEnded (H : Comp) (Q : Asked) (mem : Heap) (inst : Dg) (s : Settled) (acts owes root ret : Word) : Prop :=
  (s.committee ≠ Dg.zero → Approved H Q inst s) ∧ (s.committee = Dg.zero → s.rotation = Dg.zero ∧ acts = owes) ∧
    (mem ret).1 = root ∧ (List.range 20).map (spineWord mem (mem ret).2) = s.outs

/-! ## The committee -/

theorem sv3d_says_bwp (rule : Sv3MembersRule H Q P sponge) (hs : IsComp H Q sponge) {ctape nexit total upTo ref zero : W .u64} {pre post rot exits inbox com inst : DW}
    {here : W .u64 × W .u64 × W .u64} (v : Dg) (h0 : V zero.id = 0#64) (hz : zero.id < n) (h1 : ctape.id < n) (h2 : nexit.id < n) (h3 : total.id < n) (h4 : upTo.id < n) (h5 : ref.id < n)
    (h6 : pre.Lt n) (h7 : post.Lt n) (h8 : rot.Lt n) (h9 : exits.Lt n) (h10 : inbox.Lt n) (h11 : com.Lt n) (h12 : inst.Lt n)
    (hh : here.1.id < n ∧ here.2.1.id < n ∧ here.2.2.id < n) :
    SemBWP mem sponge (ContractCallOk (custodyContracts H Q P) mem) V g gVal n es (do
      let (nonce, _) ← consReadW ctape.toConsPtr
      let c₁ ← addKW ctape 1#64
      let (t, m) ← consReadW c₁.toConsPtr
      let c₂ ← addKW ctape 2#64
      let data ← readPair c₂
      let q ← addKW ctape 4#64
      let e ← constW 18#64
      let y ← chainM ⟨zero, zero, zero, zero⟩ [pre, post, rot, exits, ⟨nexit, total, upTo, ref⟩, inbox, data, ⟨e, nonce, zero, zero⟩]
      let msg ← sealM ⟨zero, zero, zero, zero⟩ y inst zero
      membersM q m t com msg nonce changeKeys ⟨zero, zero, zero, zero⟩ ⟨zero, zero, zero, zero⟩ here inst zero) (fun _ _ _ => gVal = true →
      Approved H Q (inst.v V) ⟨v, pre.v V, post.v V, rot.v V, exits.v V, V nexit.id, V total.id, com.v V, inbox.v V, V upTo.id, V ref.id⟩) := by
  obtain ⟨_, _, _⟩ := hh
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  bstep x e1
  bstep c₁ e2
  bstep w e3
  bstep c₂ e6
  bfrag sv3d_readPair_bwp (by wlt) with data hdata
  bstep q e4
  bstep e e5
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y hy
  bfrag sealM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) vz h0 with m hm
  refine (rule (by decide) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by wlt) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt) (by wlt) h0).weaken ?_
  intro _ _ _ _ ⟨_, says⟩ t
  obtain ⟨few, asks, ks, key, hk, ms⟩ := says t
  have hy := hy t
  have hm := hm t
  simp only [List.map_cons, List.map_nil, vz, dwv, e5, h0] at hy
  let s : Settled := ⟨v, pre.v V, post.v V, rot.v V, exits.v V, V nexit.id, V total.id, com.v V, inbox.v V, V upTo.id, V ref.id⟩
  have ey : y.v V = chain H (settleOf s (data.v V) (V x.1.id)) := hy.1
  rw [ey] at hm
  rw [hm.1] at ms
  exact ⟨data.v V, V x.1.id, few, hy.2, hm.2, .several (V w.1.id) ks asks key hk ms⟩

theorem sv3d_none_bwp {nrec calls acts zero : W .u64} {rot : DW} (h1 : nrec.id < n) (h2 : calls.id < n) (h3 : acts.id < n) (hz : zero.id < n) (h4 : rot.Lt n)
    (h0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (do
      sameD rot ⟨zero, zero, zero, zero⟩
      let owes ← nrec +w calls
      requireEqW acts owes) (fun _ _ _ => gVal = true → rot.v V = Dg.zero ∧ V acts.id = V nrec.id + V calls.id) := by
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, same⟩
  bstep o e1
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).weaken ?_
  intro _ _ _ _ ⟨_, _, h⟩ t
  exact ⟨(same t).trans (dw0 h0), (h t).trans e1⟩

/-- `settleProg` from the committee on. -/
def sv3d_E (zero nrec calls acts ctape nexit total upTo ref root : W .u64) (pre post rot exits inbox com inst : DW) (here : W .u64 × W .u64 × W .u64) :
    SemM (W .u64) := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let hasC ← someD com
  let noC ← ~w hasC
  withGuard noC (do
    sameD rot z
    let owes ← nrec +w calls
    requireEqW acts owes)
  let _ ← withGuard hasC (do
    let (nonce, _) ← consReadW ctape.toConsPtr
    let c₁ ← addKW ctape 1#64
    let (t, m) ← consReadW c₁.toConsPtr
    let c₂ ← addKW ctape 2#64
    let data ← readPair c₂
    let q ← addKW ctape 4#64
    let e ← constW 18#64
    let y ← chainM z [pre, post, rot, exits, ⟨nexit, total, upTo, ref⟩, inbox, data, ⟨e, nonce, zero, zero⟩]
    let msg ← sealM z y inst zero
    membersM q m t com msg nonce changeKeys z z here inst zero)
  sv3d_outsM root ref upTo inbox com total nexit exits rot zero

theorem sv3d_E_bwp (rule : Sv3MembersRule H Q P sponge) (hs : IsComp H Q sponge) (zero nrec calls acts ctape nexit total upTo ref root : W .u64)
    (pre post rot exits inbox com inst : DW) (here : W .u64 × W .u64 × W .u64) (v : Dg) (h0 : V zero.id = 0#64)
    (hw : zero.id < n ∧ nrec.id < n ∧ calls.id < n ∧ acts.id < n ∧ ctape.id < n ∧ nexit.id < n ∧ total.id < n ∧ upTo.id < n ∧ ref.id < n ∧ root.id < n)
    (hd : pre.Lt n ∧ post.Lt n ∧ rot.Lt n ∧ exits.Lt n ∧ inbox.Lt n ∧ com.Lt n ∧ inst.Lt n) (hh : here.1.id < n ∧ here.2.1.id < n ∧ here.2.2.id < n) :
    SemBWP mem sponge (ContractCallOk (custodyContracts H Q P) mem) V g true n es
      (sv3d_E zero nrec calls acts ctape nexit total upTo ref root pre post rot exits inbox com inst here) (fun r _ _ =>
        Sv3dEnded H Q mem (inst.v V) ⟨v, pre.v V, post.v V, rot.v V, exits.v V, V nexit.id, V total.id, com.v V, inbox.v V, V upTo.id, V ref.id⟩
          (V acts.id) (V nrec.id + V calls.id) (V root.id) (V r.id)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := hw
  obtain ⟨_, _, _, _, _, _, _⟩ := hd
  obtain ⟨_, _, _⟩ := hh
  unfold sv3d_E
  dsimp only
  bfrag sv3d_someD_bwp (by dlt) with hasC hc
  bstep noC hn
  rw [hc, maskOf_not_eq] at hn
  refine SemBWP.step (sv3d_guard (by wlt) hn fun _ _ _ _ => sv3d_none_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) h0) ?_
  intro _ _ _ _ ⟨_, none_⟩
  refine SemBWP.step (sv3d_guard (by wlt) hc fun _ _ _ _ => sv3d_says_bwp rule hs v h0 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩) ?_
  intro _ _ _ _ ⟨_, says⟩
  refine (sv3d_outs_bwp (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by wlt) (by wlt) (by dlt) (by dlt) (by wlt)).weaken ?_
  intro r _ _ _ ⟨o₁, o₂⟩
  refine ⟨fun ne => says (decide_eq_true ne), fun e => none_ ?_, o₁, o₂⟩
  have e : com.v V = Dg.zero := e
  rw [e]; rfl

/-! ## The exits -/

theorem sv3d_exitsBody_bwp {ko kn xtape nexit zero cap : W .u64} {pays vault : DW} (h0 : V zero.id = 0#64) (hko : V ko.id = BitVec.ofNat 64 rOut)
    (hkn : V kn.id = BitVec.ofNat 64 rNode) (hcap : V cap.id = 2048#64) (few : (V nexit.id).toNat ≤ 2048) (h1 : ko.id < n) (h2 : kn.id < n) (h3 : xtape.id < n) (h4 : nexit.id < n)
    (h5 : zero.id < n) (h6 : cap.id < n) (h7 : pays.Lt n) (h8 : vault.Lt n) :
    SemBWP mem sponge (ContractCallOk (custodyContracts H Q P) mem) V g gVal n es (do
      let s ← callW ko xtape nexit ((⟨zero, zero, zero, zero⟩ : DW).wires ++ pays.wires ++ [zero, zero])
      let tp ← callW kn zero cap ([xtape, nexit] ++ vault.wires)
      let t ← readD tp
      pure (s, t)) (fun o n' _ => (o.1.id < n' ∧ o.2.Lt n') ∧ (gVal = true → V nexit.id ≠ 0#64 →
        ChainIn H Q Dg.zero (outBlocks (crossingsAt mem (V nexit.id).toNat (V xtape.id))) ∧
        chain H (outBlocks (crossingsAt mem (V nexit.id).toNat (V xtape.id))) = pays.v V ∧
        (V o.1.id).toNat = solTotal ((crossingsAt mem (V nexit.id).toNat (V xtape.id)).map exitLeaf) ∧
        o.2.v V = treeRoot3 keccakF24 11 (leavesAt mem (vault.v V) (V nexit.id).toNat (V xtape.id)))) := by
  obtain ⟨_, _, _, _⟩ := h7
  obtain ⟨_, _, _, _⟩ := h8
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro s _ _ _ ⟨_, _, c1, _⟩
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro tp _ _ _ ⟨_, _, c2, _⟩
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro t _ _ _ ⟨_, _, ht⟩
  refine .pure fun _ _ _ => ⟨⟨by wlt, by dlt⟩, fun on ne => ?_⟩
  have c1 : outC H Q mem (V xtape.id) (V nexit.id) [V zero.id, V zero.id, V zero.id, V zero.id, V pays.a.id, V pays.b.id, V pays.c.id, V pays.d.id,
      V zero.id, V zero.id] (V s.id) := by
    have h := c1 on rfl
    dsimp only at h
    rw [hko] at h
    exact h
  have c2 : nodeC mem (V zero.id) (V cap.id) [V xtape.id, V nexit.id, V vault.a.id, V vault.b.id, V vault.c.id, V vault.d.id] (V tp.id) := by
    have h := c2 on rfl
    dsimp only at h
    rw [hkn] at h
    exact h
  obtain ⟨a1, a2, a3, _⟩ := c1.2 ne (by show (V zero.id).toNat < lim; rw [h0]; decide)
  have a1 : ChainIn H Q (DW.v V ⟨zero, zero, zero, zero⟩) (outBlocks (crossingsAt mem (V nexit.id).toNat (V xtape.id))) := a1
  have a2 : chainFrom H (DW.v V ⟨zero, zero, zero, zero⟩) (outBlocks (crossingsAt mem (V nexit.id).toNat (V xtape.id))) = pays.v V := a2
  have a3 : (V s.id).toNat = (V zero.id).toNat + solTotal ((crossingsAt mem (V nexit.id).toNat (V xtape.id)).map exitLeaf) := a3
  have b : recAt mem (V tp.id) = treeRoot3 keccakF24 11 ((leavesAt mem (vault.v V) (V nexit.id).toNat (V xtape.id)).drop (V zero.id).toNat) :=
    c2.2 few 11 (by decide) (by decide) (by rw [hcap]; rfl) (by rw [h0]; decide)
  rw [dw0 h0] at a1 a2
  rw [h0, show (0#64).toNat = 0 from rfl, Nat.zero_add] at a3
  rw [h0] at b
  exact ⟨a1, a2, a3, (ht on).trans b⟩

/-- `settleProg` from the exits on. -/
def sv3d_D (zero nrec calls acts xtape ctape nexit upTo ref root : W .u64) (pre post rot pays vault inbox com inst : DW) (here : W .u64 × W .u64 × W .u64) :
    SemM (W .u64) := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let cap ← constW 2048#64
  requireLeW nexit cap
  let someX ← neZeroW nexit
  let noneX ← ~w someX
  let ko ← constW (BitVec.ofNat 64 rOut)
  let kn ← constW (BitVec.ofNat 64 rNode)
  let (total₀, tree₀) ← withGuard someX (do
    let s ← callW ko xtape nexit (z.wires ++ pays.wires ++ [zero, zero])
    let tp ← callW kn zero cap ([xtape, nexit] ++ vault.wires)
    let t ← readD tp
    pure (s, t))
  withGuard noneX (sameD pays z)
  let total ← muxW someX total₀ zero
  let exits ← muxD someX tree₀ z
  sv3d_E zero nrec calls acts ctape nexit total upTo ref root pre post rot exits inbox com inst here

/-- What the statement `s` has of the exits, and how the run ends. -/
def Sv3dExits (H : Comp) (Q : Asked) (mem : Heap) (inst vault pre post rot com inbox pays : Dg) (xtape nexit upTo ref acts owes root ret : Word) : Prop :=
  ∃ (ex : Dg) (tot : Word), ChainIn H Q Dg.zero (outBlocks (crossingsAt mem nexit.toNat xtape)) ∧ chain H (outBlocks (crossingsAt mem nexit.toNat xtape)) = pays ∧
    (crossingsAt mem nexit.toNat xtape).length ≤ 2048 ∧ ex = exitRoot keccakF24 vault ((crossingsAt mem nexit.toNat xtape).map exitLeaf) ∧
    tot.toNat = solTotal ((crossingsAt mem nexit.toNat xtape).map exitLeaf) ∧
    Sv3dEnded H Q mem inst ⟨vault, pre, post, rot, ex, nexit, tot, com, inbox, upTo, ref⟩ acts owes root ret

set_option maxHeartbeats 1000000 in
theorem sv3d_D_bwp (rule : Sv3MembersRule H Q P sponge) (hs : IsComp H Q sponge) (zero nrec calls acts xtape ctape nexit upTo ref root : W .u64)
    (pre post rot pays vault inbox com inst : DW) (here : W .u64 × W .u64 × W .u64) (h0 : V zero.id = 0#64)
    (hw : zero.id < n ∧ nrec.id < n ∧ calls.id < n ∧ acts.id < n ∧ xtape.id < n ∧ ctape.id < n ∧ nexit.id < n ∧ upTo.id < n ∧ ref.id < n ∧ root.id < n)
    (hd : pre.Lt n ∧ post.Lt n ∧ rot.Lt n ∧ pays.Lt n ∧ vault.Lt n ∧ inbox.Lt n ∧ com.Lt n ∧ inst.Lt n) (hh : here.1.id < n ∧ here.2.1.id < n ∧ here.2.2.id < n) :
    SemBWP mem sponge (ContractCallOk (custodyContracts H Q P) mem) V g true n es
      (sv3d_D zero nrec calls acts xtape ctape nexit upTo ref root pre post rot pays vault inbox com inst here) (fun r _ _ =>
        Sv3dExits H Q mem (inst.v V) (vault.v V) (pre.v V) (post.v V) (rot.v V) (com.v V) (inbox.v V) (pays.v V) (V xtape.id) (V nexit.id) (V upTo.id) (V ref.id)
          (V acts.id) (V nrec.id + V calls.id) (V root.id) (V r.id)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := hw
  obtain ⟨_, _, _, _, _, _, _, _⟩ := hd
  obtain ⟨_, _, _⟩ := hh
  unfold sv3d_D
  dsimp only
  bstep cap hcap
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, few⟩
  have few : (V nexit.id).toNat ≤ 2048 := by
    have few := few rfl
    rw [hcap] at few; exact few
  bstep someX hx
  bstep noneX hn
  rw [hx, maskOf_not_eq] at hn
  bstep ko hko
  bstep kn hkn
  refine SemBWP.step (sv3d_guard (by wlt) hx fun _ _ _ _ => sv3d_exitsBody_bwp h0 hko hkn hcap few (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by dlt) (by dlt)) ?_
  intro o _ _ _ ⟨_, ⟨_, _⟩, some_⟩
  refine SemBWP.step (sv3d_guard (Post := fun _ _ => (!decide (V nexit.id ≠ 0#64)) = true → pays.v V = DW.v V ⟨zero, zero, zero, zero⟩) (by wlt) hn
    fun _ _ _ _ => (sameD_bwp (by dlt) (by dlt)).weaken fun _ _ _ _ h => h.2) ?_
  intro _ _ _ _ ⟨_, none_⟩
  bstep total ht
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with exits he
  refine (sv3d_E_bwp rule hs zero nrec calls acts ctape nexit total upTo ref root pre post rot exits inbox com inst here (vault.v V) h0
    ⟨by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt⟩ ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩
    ⟨by wlt, by wlt, by wlt⟩).weaken ?_
  intro r _ _ _ fin
  rw [hx, maskOf_getLsbD_zero] at ht he
  rw [dw0 h0] at he none_
  by_cases z : V nexit.id = 0#64
  · have ce : crossingsAt mem (V nexit.id).toNat (V xtape.id) = [] := by rw [z]; rfl
    have pz := none_ (by simp [z])
    refine ⟨exits.v V, V total.id, ?_, ?_, ?_, ?_, ?_, fin⟩
    · rw [ce]; exact True.intro
    · rw [ce, pz]; rfl
    · rw [ce]; exact Nat.zero_le _
    · rw [ce, he, ite_eq_right (by simp [z])]; exact (ite_eq_left rfl).symm
    · rw [ce, ht, ite_eq_right (by simp [z]), h0]; rfl
  · obtain ⟨a1, a2, a3, a4⟩ := some_ (decide_eq_true z) z
    have ne : (crossingsAt mem (V nexit.id).toNat (V xtape.id)).map exitLeaf ≠ [] := fun h => by
      have h := congrArg List.length h
      rw [List.length_map, crossingsAt_length] at h
      exact z (BitVec.eq_of_toNat_eq h)
    refine ⟨exits.v V, V total.id, a1, a2, ?_, ?_, ?_, fin⟩
    · rw [crossingsAt_length]; exact few
    · rw [he, ite_eq_left (decide_eq_true z), a4]; exact (ite_eq_right ne).symm
    · rw [ht, ite_eq_left (decide_eq_true z)]; exact a3

/-! ## The entries -/

theorem sv3d_entriesBody_bwp {kr rtape nrec i0 ref zero : W .u64} {took k0 : DW} (h0 : V zero.id = 0#64) (hkr : V kr.id = BitVec.ofNat 64 rRecord)
    (h1 : kr.id < n) (h2 : rtape.id < n) (h3 : nrec.id < n) (h4 : i0.id < n) (h5 : ref.id < n) (h6 : zero.id < n) (h7 : took.Lt n) (h8 : k0.Lt n) :
    SemBWP mem sponge (ContractCallOk (custodyContracts H Q P) mem) V g gVal n es (do
      let rr ← callW kr rtape nrec ((⟨zero, zero, zero, zero⟩ : DW).wires ++ took.wires ++ k0.wires ++ [i0, ref, zero, zero])
      let (a, t₁) ← consReadW rr.toConsPtr
      let (b, t₂) ← consReadW t₁.toConsPtr
      let (c, t₃) ← consReadW t₂.toConsPtr
      let (d, t₄) ← consReadW t₃.toConsPtr
      let (cl, _) ← consReadW t₄.toConsPtr
      pure ((⟨a, b, c, d⟩ : DW), cl)) (fun o n' _ => (o.1.Lt n' ∧ o.2.id < n') ∧ (gVal = true → V nrec.id ≠ 0#64 →
        ∃ ds : List Crossing, Taken H (V ref.id) (V i0.id) (recordsAt mem (V nrec.id).toNat (V rtape.id)) ds ∧
          (∀ r ∈ recordsAt mem (V nrec.id).toNat (V rtape.id), r.Carried Q) ∧ ChainIn H Q Dg.zero (inBlocks ds) ∧ chain H (inBlocks ds) = took.v V ∧
          o.1.v V = linked keccakF24 (k0.v V) (recordsAt mem (V nrec.id).toNat (V rtape.id)) ∧ V o.2.id = 0#64)) := by
  obtain ⟨_, _, _, _⟩ := h7
  obtain ⟨_, _, _, _⟩ := h8
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro w hw
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro rr _ _ _ ⟨_, _, c1, _⟩
  bstep a e1
  bstep b e2
  bstep c e3
  bstep d e4
  bstep cl e5
  refine .pure fun _ _ _ => ⟨⟨⟨by wlt, by wlt, by wlt, by wlt⟩, by wlt⟩, fun on ne => ?_⟩
  have c1 : recordC H Q mem (V rtape.id) (V nrec.id) [V zero.id, V zero.id, V zero.id, V zero.id, V took.a.id, V took.b.id, V took.c.id, V took.d.id,
      V k0.a.id, V k0.b.id, V k0.c.id, V k0.d.id, V i0.id, V ref.id, V zero.id, V zero.id] (V rr.id) := by
    have h := c1 on rfl
    dsimp only at h
    rw [hkr] at h
    exact h
  obtain ⟨ds, a1, a2, a3, a4, out⟩ := c1.2 ne
  have a3 : ChainIn H Q (DW.v V ⟨zero, zero, zero, zero⟩) (inBlocks ds) := a3
  have a4 : chainFrom H (DW.v V ⟨zero, zero, zero, zero⟩) (inBlocks ds) = took.v V := a4
  have out : (List.range 5).map (spineWord mem (V rr.id)) =
      (linked keccakF24 (k0.v V) (recordsAt mem (V nrec.id).toNat (V rtape.id))).words ++ [V zero.id] := out
  rw [dw0 h0] at a3 a4
  have e1 := e1 on
  have e2 := e2 on
  have e3 := e3 on
  have e4 := e4 on
  have e5 := e5 on
  dsimp only [W.toConsPtr] at e1 e2 e3 e4 e5
  refine ⟨ds, a1, a2, a3, a4, ?_⟩
  generalize linked keccakF24 (k0.v V) (recordsAt mem (V nrec.id).toNat (V rtape.id)) = l at out ⊢
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, Dg.words, List.cons_append, List.nil_append, List.cons.injEq, and_true] at out
  obtain ⟨o₀, o₁, o₂, o₃, o₄⟩ := out
  refine ⟨Dg.ext ?_ ?_ ?_ ?_, ?_⟩
  all_goals simp only [DW.v, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1]
  · exact o₀
  · exact o₁
  · exact o₂
  · exact o₃
  · exact o₄.trans h0

/-- `settleProg` from the entries on. -/
def sv3d_C (zero nrec acts rtape xtape ctape nexit i0 ref root : W .u64) (pre post rot k0 took pays vault com inst : DW) (here : W .u64 × W .u64 × W .u64) :
    SemM (W .u64) := do
  let z : DW := ⟨zero, zero, zero, zero⟩
  let someR ← neZeroW nrec
  let noneR ← ~w someR
  let kr ← constW (BitVec.ofNat 64 rRecord)
  let (kEnd, calls₀) ← withGuard someR (do
    let rr ← callW kr rtape nrec (z.wires ++ took.wires ++ k0.wires ++ [i0, ref, zero, zero])
    let (a, t₁) ← consReadW rr.toConsPtr
    let (b, t₂) ← consReadW t₁.toConsPtr
    let (c, t₃) ← consReadW t₂.toConsPtr
    let (d, t₄) ← consReadW t₃.toConsPtr
    let (cl, _) ← consReadW t₄.toConsPtr
    pure ((⟨a, b, c, d⟩ : DW), cl))
  withGuard noneR (sameD took z)
  let inbox ← muxD someR kEnd z
  let calls ← muxW someR calls₀ zero
  let upTo ← i0 +w nrec
  sv3d_D zero nrec calls acts xtape ctape nexit upTo ref root pre post rot pays vault inbox com inst here

/-- What the statement has of the entries, and the rest of it. -/
def Sv3dEntries (H : Comp) (Q : Asked) (mem : Heap) (inst vault pre post rot com took pays : Dg) (rtape nrec xtape nexit i0 ref acts root ret : Word) : Prop :=
  ∃ (ds : List Crossing) (prev : Dg), Taken H ref i0 (recordsAt mem nrec.toNat rtape) ds ∧ (∀ r ∈ recordsAt mem nrec.toNat rtape, r.Carried Q) ∧
    ChainIn H Q Dg.zero (inBlocks ds) ∧ chain H (inBlocks ds) = took ∧
    Sv3dExits H Q mem inst vault pre post rot com
      (if recordsAt mem nrec.toNat rtape = [] then Dg.zero else linked keccakF24 prev (recordsAt mem nrec.toNat rtape)) pays xtape nexit (i0 + nrec) ref
      acts nrec root ret

set_option maxHeartbeats 1000000 in
theorem sv3d_C_bwp (rule : Sv3MembersRule H Q P sponge) (hs : IsComp H Q sponge) (zero nrec acts rtape xtape ctape nexit i0 ref root : W .u64)
    (pre post rot k0 took pays vault com inst : DW) (here : W .u64 × W .u64 × W .u64) (h0 : V zero.id = 0#64)
    (hw : zero.id < n ∧ nrec.id < n ∧ acts.id < n ∧ rtape.id < n ∧ xtape.id < n ∧ ctape.id < n ∧ nexit.id < n ∧ i0.id < n ∧ ref.id < n ∧ root.id < n)
    (hd : pre.Lt n ∧ post.Lt n ∧ rot.Lt n ∧ k0.Lt n ∧ took.Lt n ∧ pays.Lt n ∧ vault.Lt n ∧ com.Lt n ∧ inst.Lt n)
    (hh : here.1.id < n ∧ here.2.1.id < n ∧ here.2.2.id < n) :
    SemBWP mem sponge (ContractCallOk (custodyContracts H Q P) mem) V g true n es
      (sv3d_C zero nrec acts rtape xtape ctape nexit i0 ref root pre post rot k0 took pays vault com inst here) (fun r _ _ =>
        Sv3dEntries H Q mem (inst.v V) (vault.v V) (pre.v V) (post.v V) (rot.v V) (com.v V) (took.v V) (pays.v V) (V rtape.id) (V nrec.id) (V xtape.id)
          (V nexit.id) (V i0.id) (V ref.id) (V acts.id) (V root.id) (V r.id)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := hw
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := hd
  obtain ⟨_, _, _⟩ := hh
  unfold sv3d_C
  dsimp only
  bstep someR hx
  bstep noneR hn
  rw [hx, maskOf_not_eq] at hn
  bstep kr hkr
  refine SemBWP.step (sv3d_guard (by wlt) hx fun _ _ _ _ => sv3d_entriesBody_bwp h0 hkr (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt)
    (by dlt) (by dlt)) ?_
  intro o _ _ _ ⟨_, ⟨_, _⟩, some_⟩
  refine SemBWP.step (sv3d_guard (Post := fun _ _ => (!decide (V nrec.id ≠ 0#64)) = true → took.v V = DW.v V ⟨zero, zero, zero, zero⟩) (by wlt) hn
    fun _ _ _ _ => (sameD_bwp (by dlt) (by dlt)).weaken fun _ _ _ _ h => h.2) ?_
  intro _ _ _ _ ⟨_, none_⟩
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with inbox hi
  bstep calls hc
  bstep upTo hu
  refine (sv3d_D_bwp rule hs zero nrec calls acts xtape ctape nexit upTo ref root pre post rot pays vault inbox com inst here h0
    ⟨by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt⟩
    ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩ ⟨by wlt, by wlt, by wlt⟩).weaken ?_
  intro r _ _ _ fin
  rw [hx, maskOf_getLsbD_zero] at hi hc
  rw [dw0 h0] at hi none_
  rw [hu] at fin
  by_cases z : V nrec.id = 0#64
  · have ce : recordsAt mem (V nrec.id).toNat (V rtape.id) = [] := by rw [z]; rfl
    have tz := none_ (by simp [z])
    rw [ite_eq_right (by simp [z])] at hi hc
    rw [hi, hc, h0, BitVec.add_zero] at fin
    refine ⟨[], Dg.zero, ?_, ?_, True.intro, ?_, ?_⟩
    · rw [ce]; exact .nil _
    · rw [ce]; exact fun _ m => absurd m List.not_mem_nil
    · rw [tz]; rfl
    · rw [ite_eq_left ce]; exact fin
  · obtain ⟨ds, a1, a2, a3, a4, a5, a6⟩ := some_ (decide_eq_true z) z
    have ne : recordsAt mem (V nrec.id).toNat (V rtape.id) ≠ [] := fun h => by
      have h := congrArg List.length h
      rw [recordsAt_length] at h
      exact z (BitVec.eq_of_toNat_eq h)
    rw [ite_eq_left (decide_eq_true z)] at hi hc
    rw [hi, hc, a5, a6, BitVec.add_zero] at fin
    exact ⟨ds, k0.v V, a1, a2, a3, a4, by rw [ite_eq_right ne]; exact fin⟩

/-- `settleProg` from the statement's own cells on. -/
def sv3d_B (zero names acts i0 root : W .u64) (pre post took pays vault inst : DW) (here : W .u64 × W .u64 × W .u64) : SemM (W .u64) := do
  let h ← addKW names 10#64
  let (nrec, nexit) ← consReadW h.toConsPtr
  let h₁ ← addKW names 11#64
  let (ref, rtape) ← consReadW h₁.toConsPtr
  let h₂ ← addKW names 12#64
  let (xtape, ctape) ← consReadW h₂.toConsPtr
  let h₃ ← addKW names 13#64
  let k0 ← readPair h₃
  let h₅ ← addKW names 15#64
  let com ← readPair h₅
  let h₇ ← addKW names 17#64
  let rot ← readPair h₇
  sv3d_C zero nrec acts rtape xtape ctape nexit i0 ref root pre post rot k0 took pays vault com inst here

theorem sv3d_B_bwp (rule : Sv3MembersRule H Q P sponge) (hs : IsComp H Q sponge) (zero names acts i0 root : W .u64) (pre post took pays vault inst : DW)
    (here : W .u64 × W .u64 × W .u64) (h0 : V zero.id = 0#64) (hw : zero.id < n ∧ names.id < n ∧ acts.id < n ∧ i0.id < n ∧ root.id < n)
    (hd : pre.Lt n ∧ post.Lt n ∧ took.Lt n ∧ pays.Lt n ∧ vault.Lt n ∧ inst.Lt n) (hh : here.1.id < n ∧ here.2.1.id < n ∧ here.2.2.id < n) :
    SemBWP mem sponge (ContractCallOk (custodyContracts H Q P) mem) V g true n es (sv3d_B zero names acts i0 root pre post took pays vault inst here) (fun r _ _ =>
      ∃ (rot com : Dg) (rtape nrec xtape nexit ref : Word), Sv3dEntries H Q mem (inst.v V) (vault.v V) (pre.v V) (post.v V) rot com (took.v V) (pays.v V)
        rtape nrec xtape nexit (V i0.id) ref (V acts.id) (V root.id) (V r.id)) := by
  obtain ⟨_, _, _, _, _⟩ := hw
  obtain ⟨_, _, _, _, _, _⟩ := hd
  obtain ⟨_, _, _⟩ := hh
  unfold sv3d_B
  bstep p₀ e0
  bstep x e1
  bstep p₁ e2
  bstep y e3
  bstep p₂ e4
  bstep u e5
  bstep p₃ e6
  bfrag sv3d_readPair_bwp (by wlt) with k0 e7
  bstep p₅ e8
  bfrag sv3d_readPair_bwp (by wlt) with com e9
  bstep p₇ e10
  bfrag sv3d_readPair_bwp (by wlt) with rot e11
  refine (sv3d_C_bwp rule hs zero x.1 acts y.2 u.1 u.2 x.2 i0 y.1 root pre post rot k0 took pays vault com inst here h0
    ⟨by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt⟩
    ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩ ⟨by wlt, by wlt, by wlt⟩).weaken ?_
  exact fun _ _ _ _ h => ⟨_, _, _, _, _, _, _, h⟩

end

/-! ## The entry -/

theorem sv3d_w64 (x : Word) : w64 x.toNat = x := by rw [w64, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The parts are what `Settles` says. -/
theorem sv3d_settles {mem : Heap} {pre vault inst post rot com : Dg} {here : Word × Word × Word} {x : Left} {i0 acts rtape nrec xtape nexit ref root ret : Word}
    (io : InstOf P vault inst here) (bs : BookStep H Q pre inst post x) (hin : zeroAc.In H Q x)
    (rest : ∃ named, RunsHere P inst named ∧ Rest H Q P inst named Dg.zero (chain H x.claims)) (opens : Sv3dOpens H Q pre i0) (ea : acts = w64 x.acts)
    (ep : post = recAt mem root)
    (h : Sv3dEntries H Q mem inst vault pre post rot com (chain H (inBlocks x.deposits)) (chain H (outBlocks x.exits)) rtape nrec xtape nexit i0 ref acts root ret) :
    Settles H Q P mem pre vault ret := by
  obtain ⟨ds, prev, a1, a2, a3, a4, ex, tot, b1, b2, b3, b4, b5, c1, c2, c3, c4⟩ := h
  have lr := recordsAt_length mem nrec.toNat rtape
  have lx := crossingsAt_length mem nexit.toNat xtape
  refine ⟨inst, here, x, i0, recordsAt mem nrec.toNat rtape, ds, crossingsAt mem nexit.toNat xtape, prev, _, io, bs, hin, rest, opens, a1, a2, a3, a4, b1, b2, b3,
    rfl, rfl, b4, ?_, b5, rfl, ?_, ?_, c1, fun e => ⟨(c2 e).1, ?_⟩, ?_, c4⟩
  · rw [lx, sv3d_w64]
  · rw [lr, sv3d_w64]
  · rw [lr]; exact nrec.isLt
  · rw [lr, sv3d_w64, ← ea]; exact (c2 e).2
  · rw [c3]; exact ep.symm

/-- `settleProg`, by its parts. -/
def sv3d_A : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let vault : DW := dwAt 6
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let nine ← constW 9#64
  let (_, names) ← consReadW nine.toConsPtr
  let (inst, here) ← instM names vault zero
  let kc ← constW (BitVec.ofNat 64 rClose3)
  let r ← callW kc zero zero (pre.wires ++ inst.wires)
  let (root, l) ← consReadW r.toConsPtr
  let (acts, l₁) ← consReadW l.toConsPtr
  let (_, l₂) ← consReadW l₁.toConsPtr
  let (_, l₃) ← consReadW l₂.toConsPtr
  let (_, l₄) ← consReadW l₃.toConsPtr
  let (_, l₅) ← consReadW l₄.toConsPtr
  let (d0, l₆) ← consReadW l₅.toConsPtr
  let (d1, l₇) ← consReadW l₆.toConsPtr
  let (d2, l₈) ← consReadW l₇.toConsPtr
  let (d3, l₉) ← consReadW l₈.toConsPtr
  let (x0, m₀) ← consReadW l₉.toConsPtr
  let (x1, m₁) ← consReadW m₀.toConsPtr
  let (x2, m₂) ← consReadW m₁.toConsPtr
  let (x3, _) ← consReadW m₂.toConsPtr
  let post ← readD root
  let i0 ← openM pre z zero
  sv3d_B zero names acts i0 root pre post ⟨d0, d1, d2, d3⟩ ⟨x0, x1, x2, x3⟩ vault inst here

/-- They are the program. -/
theorem sv3d_parts : settleProg = sv3d_A := by
  unfold settleProg settleProgWith sv3d_A sv3d_B sv3d_C sv3d_D sv3d_E sv3d_outsM
  simp only [pure_bind]

-- The region's number is read off its source, and not by running the program.
attribute [local irreducible] settleProg in
set_option maxHeartbeats 4000000 in
/-- **The custody book's entry meets its contract**, on the rule of the lanes of a committee's members. -/
theorem sv3_settle_region_of (rule : Sv3MembersRule H Q P sponge) (hs : IsComp H Q sponge) (hp : IsPerm P sponge) :
    RegionSatisfiesContract custodyBook sponge (custodyContracts H Q P) settleSrc := by
  refine regionSatisfiesContract_of_bwp custodyBook sponge (custodyContracts H Q P) 0 "ssq_settle" 1 8 settleProg ?_
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hpre : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hv : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ settleProg (fun r _ _ => cs.length = 8 ∧ Settles H Q P mem (dgAt cs 0) (dgAt cs 4) (V r.id))
  rw [← hpre, ← hv, sv3d_parts]
  unfold sv3d_A
  dsimp only
  bstep zero h0
  bstep nine h9
  bstep nm e9
  refine SemBWP.step (sv3d_instM_bwp hp (by wlt) (by dlt) (by wlt) h0) ?_
  intro ih _ _ _ ⟨_, ⟨_, _, _, _⟩, io⟩
  try dsimp only
  bstep k h1
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) fun w hw => ?_) ?_
  · rcases List.mem_append.1 hw with h | h
    · exact Nat.lt_of_lt_of_le (wires_lt (x := dwAt 2) (n := 11) ⟨by wlt, by wlt, by wlt, by wlt⟩ w h) (by omega)
    · exact Nat.lt_of_lt_of_le (wires_lt (by assumption) w h) (by omega)
  intro r _ _ _ ⟨_, _, step, _⟩
  have step := step rfl rfl
  dsimp only at step
  rw [h1] at step
  have step : Closes H Q P mem (DW.v V (dwAt 2)) (ih.1.v V) (V r.id) := step.2
  obtain ⟨x, bs, hin, rest, out⟩ := step
  bstep c0 e0
  bstep c1 e1
  bstep c2 e2
  bstep c3 e3
  bstep c4 e4
  bstep c5 e5
  bstep d0 e6
  bstep d1 e7
  bstep d2 e8
  bstep d3 e10
  bstep x0 e11
  bstep x1 e12
  bstep x2 e13
  bstep x3 e14
  bfrag readD_bwp (by wlt) with post ep
  refine SemBWP.step (sv3d_openM_bwp hs (by dlt) (by wlt) h0) ?_
  intro i0 _ _ _ ⟨_, _, opens⟩
  refine (sv3d_B_bwp rule hs zero nm.2 c1.1 i0 c0.1 (dwAt 2) post ⟨d0.1, d1.1, d2.1, d3.1⟩ ⟨x0.1, x1.1, x2.1, x3.1⟩ (dwAt 6) ih.1 ih.2 h0
    ⟨by wlt, by wlt, by wlt, by wlt, by wlt⟩ ⟨by dlt, by dlt, by dlt, by dlt, by dlt, by dlt⟩ ⟨by wlt, by wlt, by wlt⟩).weaken ?_
  intro ret _ _ _ ⟨rot, com, rtape, nrec, xtape, nexit, ref, h⟩
  refine ⟨hcs, ?_⟩
  dsimp only [W.toConsPtr] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e10 e11 e12 e13 e14
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, Ac.words, Ac.after, Dg.words, List.cons_append, List.nil_append,
    List.cons.injEq, and_true] at out
  obtain ⟨o₀, _, _, _, _, o₅, o₆, o₇, o₈, o₉, o₁₀, o₁₁, o₁₂⟩ := out
  have took : DW.v V ⟨d0.1, d1.1, d2.1, d3.1⟩ = chain H (inBlocks x.deposits) := by
    refine Dg.ext ?_ ?_ ?_ ?_
    all_goals simp only [DW.v, e0.2, e1.2, e2.2, e3.2, e4.2, e5.2, e6.1, e6.2, e7.1, e7.2, e8.1, e8.2, e10.1]
    · exact o₅
    · exact o₆
    · exact o₇
    · exact o₈
  have pays : DW.v V ⟨x0.1, x1.1, x2.1, x3.1⟩ = chain H (outBlocks x.exits) := by
    refine Dg.ext ?_ ?_ ?_ ?_
    all_goals simp only [DW.v, e0.2, e1.2, e2.2, e3.2, e4.2, e5.2, e6.2, e7.2, e8.2, e10.2, e11.1, e11.2, e12.1, e12.2, e13.1, e13.2, e14.1]
    · exact o₉
    · exact o₁₀
    · exact o₁₁
    · exact o₁₂
  have acts : V c1.1.id = w64 x.acts := by
    rw [e1.1, e0.2]; exact o₀.trans (BitVec.zero_add _)
  rw [took, pays] at h
  rw [← e0.1, ← ep] at bs
  exact sv3d_settles io bs hin rest opens acts ep h

/-- The lanes of a committee's members are as the entry takes them to be. -/
theorem sv3d_rule (hs : IsComp H Q sponge) : Sv3MembersRule H Q P sponge := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ few _ _ _ _ _ hq hk ht hv hm hi ha hta hh hin hz v0
  exact sv3_membersM_bwp hs few hq hk ht hv hm hi ha hta hh hin hz v0

attribute [local irreducible] settleProg in
/-- **The custody book's entry meets its contract.** -/
theorem sv3_settle_region {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel} (hs : IsComp H Q sponge) (hp : IsPerm P sponge)
    (hk : MlDsaBook.IsPerm sponge) : RegionSatisfiesContract custodyBook sponge (custodyContracts H Q P) settleSrc := by
  have _ := hk
  exact sv3_settle_region_of (sv3d_rule hs) hs hp

#assert_std_axioms sv3_settle_region_of sv3_settle_region

end PanZk.Zkvm.SolanaSquared.Book
