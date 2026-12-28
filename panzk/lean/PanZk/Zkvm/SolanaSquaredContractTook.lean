-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredContractEntry

/-!
# What an accepted run of a contract's book checked

`Took`: block by block of the heap, what the region `25` establishes when its lane is let through (`entry_bwp`). That every accepted run has it is in `PanZk.Zkvm.SolanaSquaredContractBook`.
-/

namespace PanZk.Zkvm.SolanaSquared.Contract

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)
open PanZk.ZkLean.SemVmBookSound (ScopedSemSponge)

set_option autoImplicit false

/-- The block `i` of a move. -/
def B (mem : Heap) (i : Nat) : Dg := recAt mem (BitVec.ofNat 64 (2 * i + 2))

/-- A transaction between two accounts and no exit, in either order. -/
def Between (H : Sponge64) (tx salt one other : Dg) : Prop :=
  tx = chain (comp H) [comp H salt Dg.zero, one, other] ∨ tx = chain (comp H) [comp H salt Dg.zero, other, one]

/-- What the salt of a move is of: the account and its key, its commitments before and after, its count and the lamports it gains (Rust `below::program_salt`). -/
def portSalt (H : Sponge64) (key vk before after : Dg) (nonce gain : Word) : Dg :=
  chain (comp H) [⟨portTag, 0#64, 0#64, 0#64⟩, key, vk, before, after, ⟨nonce, gain, 0#64, 0#64⟩]

/-- What a leg's proof states after the commitment: a word that is not read, the lamports and the amount gained, and where the leg is. -/
def outs (gain : Word) (tx : Dg) (nonce slot : Word) (key inst : Dg) : List Word := [0#64, gain, 0#64] ++ tx.words ++ [nonce, slot] ++ key.words ++ inst.words

/-- **What an accepted run checked.** The block `0` is the hash of the circuit in force; `1` has the counts and which move it is; `2` to `6` are the terms; `7` is the transaction; `8` has the account's count, the slot
and the move's two numbers; `9` and `10` are the account and the instance; `11` and `12` the other account and the transaction's salt; `18` the account's key. -/
structure Took (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) (cs : List Word) (ret : Word) : Prop where
  pre : dgAt cs 0 = comp H (B mem 0) ⟨(B mem 1).a, (B mem 1).b, (B mem 1).c, 0#64⟩ ∧ asked Q (B mem 0) ⟨(B mem 1).a, (B mem 1).b, (B mem 1).c, 0#64⟩
  terms : dgAt cs 4 = chain (comp H) [B mem 2, B mem 3, B mem 4, B mem 5, B mem 6] ∧ ChainIn (comp H) (asked Q) Dg.zero [B mem 2, B mem 3, B mem 4, B mem 5, B mem 6]
  small : (B mem 1).a.toNat < lim ∧ (B mem 1).b.toNat < lim ∧ (B mem 1).c.toNat < lim ∧ (B mem 8).c.toNat < lim ∧ (B mem 8).d.toNat < lim
  kind : (B mem 1).d.toNat ≤ 2
  funded : (B mem 1).d = 0#64 → ((B mem 8).c ≠ 0#64 → Whole H Q (B mem 0) (B mem 3) (B mem 1).a ((B mem 1).b + (B mem 8).c)) ∧
    ((B mem 8).d ≠ 0#64 → Earned H Q (B mem 0) (B mem 4).a ((B mem 1).c + (B mem 8).d))
  moved : ∃ (c' : Dg) (toP toB paid prize : Word),
    (toP = if (B mem 1).d = 0#64 then (B mem 8).c else 0#64) ∧ (toB = if (B mem 1).d = 0#64 then (B mem 8).d else 0#64) ∧ (paid = if (B mem 1).d = 1#64 then (B mem 8).c else 0#64) ∧
    paid.toNat ≤ (B mem 1).b.toNat ∧ ((B mem 1).a + paid).toNat < lim ∧ ((B mem 1).b + toP - paid).toNat < lim ∧ ((B mem 1).c + toB - prize).toNat < lim ∧
    (recAt mem (mem ret).1 = comp H c' ⟨(B mem 1).a + paid, (B mem 1).b + toP - paid, (B mem 1).c + toB - prize, 0#64⟩ ∧
      asked Q c' ⟨(B mem 1).a + paid, (B mem 1).b + toP - paid, (B mem 1).c + toB - prize, 0#64⟩) ∧
    (∀ (j : Nat) (x : Word), (outs (toP + toB - paid - prize) (B mem 7) (B mem 8).a (B mem 8).b (B mem 9) (B mem 10))[j]? = some x → spineWord mem (mem ret).2 j = x) ∧
    ((B mem 1).d = 1#64 → (B mem 8).c ≠ 0#64 ∧ B mem 11 = B mem 2 ∧
      PaidBy H Q (if (B mem 8).d = 0#64 then B mem 0 else B mem 3) (B mem 1).a ((B mem 1).a + paid)) ∧
    ((B mem 1).d = 2#64 → EnvIs H Q (B mem 5) (B mem 4).c (B mem 4).d (B mem 6).a → Bettered H Q (B mem 0) c' (B mem 4).a (B mem 1).c prize) ∧
    ((B mem 1).d ≠ 2#64 → c' = B mem 0 ∧ prize = 0#64) ∧
    ((B mem 1).d ≠ 0#64 → B mem 12 = portSalt H (B mem 9) (B mem 18) (dgAt cs 0) (recAt mem (mem ret).1) (B mem 8).a (toP + toB - paid - prize) ∧ Between H (B mem 7) (B mem 12) (B mem 9) (B mem 11))

section Entry
variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {blocks : List Block64}

theorem blockM_bwp {sponge : SpongeRel} (i : Nat) : SemBWP mem sponge (Known H Q sponge mem) V g true n es (blockM i) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = B mem i) := by
  unfold blockM
  bstep p h
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, e⟩
  exact ⟨by omega, ho, by rw [e rfl, h]; rfl⟩

theorem openM_bwp {sponge : SpongeRel} (hs : IsComp (comp H) (asked Q) sponge) {zero : W .u64} {circuit s owner first t er depth at_ : DW} (z0 : V zero.id = 0#64) (h0 : zero.id < n) (hn : 10 ≤ n) (h1 : circuit.Lt n)
    (h2 : s.Lt n) (h3 : owner.Lt n) (h4 : first.Lt n) (h5 : t.Lt n) (h6 : er.Lt n) (h7 : depth.Lt n) (h8 : at_.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g true n es (openM zero circuit s owner first t er depth at_) (fun _ n' _ => n ≤ n' ∧
      ((dwAt 2).v V = comp H (circuit.v V) ⟨V s.a.id, V s.b.id, V s.c.id, 0#64⟩ ∧ asked Q (circuit.v V) ⟨V s.a.id, V s.b.id, V s.c.id, 0#64⟩) ∧
      ((dwAt 6).v V = chain (comp H) [owner.v V, first.v V, t.v V, er.v V, depth.v V] ∧ ChainIn (comp H) (asked Q) Dg.zero [owner.v V, first.v V, t.v V, er.v V, depth.v V]) ∧
      ((V s.a.id).toNat < lim ∧ (V s.b.id).toNat < lim ∧ (V s.c.id).toNat < lim ∧ (V at_.c.id).toNat < lim ∧ (V at_.d.id).toNat < lim)) := by
  have ⟨_, _, _, _⟩ := h2
  have ⟨_, _, _, _⟩ := h8
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 z0
  have z : DW.v V ⟨s.a, s.b, s.c, zero⟩ = ⟨V s.a.id, V s.b.id, V s.c.id, 0#64⟩ := by simp only [DW.v, z0]
  unfold openM
  bfrag hashD_bwp hs (by dlt) (by dlt) with held e1
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e2⟩
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (by dall)) ?_
  intro terms _ _ _ ⟨_, _, e3⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, e4⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, l1⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, l2⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, l3⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, l4⟩
  refine (amountM_bwp (by wlt)).weaken ?_
  intro _ _ _ _ ⟨_, l5⟩
  have e3 := e3 rfl
  simp only [List.map_cons, List.map_nil, vz] at e3
  rw [z] at e1
  exact ⟨by omega, ⟨(e2 rfl).trans e1.1, e1.2⟩, ⟨(e4 rfl).trans e3.1, e3.2⟩, l1 rfl, l2 rfl, l3 rfl, l4 rfl, l5 rfl⟩

theorem agreeM_bwp {sponge : SpongeRel} (hs : IsComp (comp H) (asked Q) sponge) {zero flip nonce gain : W .u64} {alone : W .mask} {other me vk before after salt tx : DW} (z0 : V zero.id = 0#64)
    (h0 : zero.id < n) (h1 : alone.id < n) (h2 : flip.id < n) (h3 : nonce.id < n) (h4 : gain.id < n) (h5 : other.Lt n) (h6 : me.Lt n) (h7 : vk.Lt n) (h8 : before.Lt n) (h9 : after.Lt n) (h10 : salt.Lt n) (h11 : tx.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g true n es (agreeM zero alone flip nonce gain other me vk before after salt tx) (fun _ n' _ => n ≤ n' ∧
      ((V alone.id).getLsbD 0 = true → salt.v V = portSalt H (me.v V) (vk.v V) (before.v V) (after.v V) (V nonce.id) (V gain.id) ∧ Between H (tx.v V) (salt.v V) (me.v V) (other.v V))) := by
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 z0
  unfold agreeM
  bstep otherFirst o1
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with left o2
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with right o3
  bstep tag o6
  refine (withG_bwp (fun _ _ => True) (fun _ => salt.v V = portSalt H (me.v V) (vk.v V) (before.v V) (after.v V) (V nonce.id) (V gain.id) ∧
      tx.v V = chain (comp H) [comp H (salt.v V) Dg.zero, left.v V, right.v V]) (by wlt) ?_).weaken ?_
  · intro g' b' n₀ es₀ _ _
    refine SemBWP.step (chainM_bwp hs _ (by dlt) (by dall)) ?_
    intro c _ _ _ ⟨_, _, e4⟩
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, e5⟩
    bfrag hashD_bwp hs (by dlt) (by dlt) with salted e1
    refine SemBWP.step (chainM_bwp hs _ (by dlt) (by dall)) ?_
    intro c' _ _ _ ⟨_, _, e2⟩
    refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
    intro _ _ _ _ ⟨_, e3⟩
    refine ⟨by omega, trivial, fun tr => ⟨?_, ?_⟩⟩
    · rw [e5 tr, (e4 tr).1]
      have a : DW.v V ⟨tag, zero, zero, zero⟩ = ⟨portTag, 0#64, 0#64, 0#64⟩ := by simp only [DW.v, o6, z0]
      have b : DW.v V ⟨nonce, gain, zero, zero⟩ = ⟨V nonce.id, V gain.id, 0#64, 0#64⟩ := by simp only [DW.v, z0]
      simp only [List.map_cons, List.map_nil, vz, a, b]; rfl
    · rw [e3 tr, (e2 tr).1]
      simp only [List.map_cons, List.map_nil, (e1 tr).1, vz]; rfl
  intro _ _ _ _ ⟨_, _, o5⟩
  refine ⟨by omega, fun h => ?_⟩
  obtain ⟨p, r⟩ := o5 rfl h
  refine ⟨p, ?_⟩
  rw [o1, bit_mask] at o2 o3
  rw [o2, o3] at r
  by_cases f : V flip.id = 0#64
  · simp only [f, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at r; exact .inl r
  · simp only [f, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at r; exact .inr r

theorem resultM_bwp {sponge : SpongeRel} {zero gain : W .u64} {after tx at_ me inst : DW} (z0 : V zero.id = 0#64) (h0 : zero.id < n) (h1 : gain.id < n) (h2 : after.Lt n) (h3 : tx.Lt n) (h4 : at_.Lt n) (h5 : me.Lt n)
    (h6 : inst.Lt n) :
    SemBWP mem sponge (Known H Q sponge mem) V g true n es (resultM zero gain after tx at_ me inst) (fun o _ _ => recAt mem (mem (V o.id)).1 = after.v V ∧
      ∀ (j : Nat) (x : Word), (outs (V gain.id) (tx.v V) (V at_.a.id) (V at_.b.id) (me.v V) (inst.v V))[j]? = some x → spineWord mem (mem (V o.id)).2 j = x) := by
  unfold resultM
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
    have hm : ([zero, gain, zero] ++ tx.wires ++ [at_.a, at_.b] ++ me.wires ++ inst.wires).map (fun w => V w.id) = outs (V gain.id) (tx.v V) (V at_.a.id) (V at_.b.id) (me.v V) (inst.v V) := by
      simp only [DW.wires, List.cons_append, List.nil_append, List.map_cons, List.map_nil, z0]; rfl
    rw [← hm, List.getElem?_map] at hj
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hj
    exact q6 j w hw

set_option maxHeartbeats 8000000 in
theorem entry_bwp (hQ : ∀ x ∈ blocks, Q x) {cs : List Word} (hv : ∀ i < 8, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem (ScopedSemSponge H (· ∈ blocks)) (Known H Q (ScopedSemSponge H (· ∈ blocks)) mem) V ⟨10⟩ true 11 es entryProg (fun o _ _ => Took H Q mem cs (V o.id)) := by
  have hs := scoped_mono (H := H) hQ
  unfold entryProg
  bstep zero z0
  bstep one z1
  bstep two z2
  refine SemBWP.step (dictM_bwp hs) ?_
  intro _ _ _ _ ⟨_, dict⟩
  bfrag blockM_bwp 0 with circuit b0
  bfrag blockM_bwp 1 with s b1
  bfrag blockM_bwp 2 with owner b2
  bfrag blockM_bwp 3 with first b3
  bfrag blockM_bwp 4 with t b4
  bfrag blockM_bwp 5 with er b5
  bfrag blockM_bwp 6 with depth b6
  bfrag blockM_bwp 7 with tx b7
  bfrag blockM_bwp 8 with at_ b8
  bfrag blockM_bwp 9 with me b9
  bfrag blockM_bwp 10 with inst b10
  bfrag blockM_bwp 11 with other b11
  bfrag blockM_bwp 12 with salt b12
  bfrag blockM_bwp 13 with new _b13
  bfrag blockM_bwp 14 with newGates _b14
  bfrag blockM_bwp 15 with old _b15
  bfrag blockM_bwp 16 with oldGates _b16
  bfrag blockM_bwp 17 with hdr _b17
  bfrag blockM_bwp 18 with vk b18
  lts
  refine SemBWP.step (openM_bwp hs z0 (by wlt) (by omega) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, h1, h3, small⟩
  bfrag isZeroW_bwp (by wlt) with isFund k0
  bstep isPay k1
  bstep isBetter k2
  bfrag requireLeW_bwp (by wlt) (by wlt) with u3 k3
  bstep toP m1
  bstep toB m2
  bstep paid m3
  bfrag requireLeW_bwp (by wlt) (by wlt) with u4 m4
  bstep released m5
  refine SemBWP.step (withG_bwp (fun _ _ => True) (fun _ => Dict H Q mem → V at_.c.id ≠ 0#64 ∧ other.v V = owner.v V ∧
      PaidBy H Q (if V at_.d.id = 0#64 then circuit.v V else first.v V) (V s.a.id) (V released.id)) (by wlt)
    fun _ _ _ _ _ _ => payM_bwp hs (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, _, m6⟩
  refine SemBWP.step (withG_bwp (fun _ _ => True) (fun _ => Dict H Q mem → (V at_.c.id ≠ 0#64 → Whole H Q (circuit.v V) (first.v V) (V s.a.id) (V s.b.id + V at_.c.id)) ∧
      (V at_.d.id ≠ 0#64 → Earned H Q (circuit.v V) (V t.a.id) (V s.c.id + V at_.d.id))) (by wlt)
    fun _ _ _ _ _ _ => fundM_bwp hs (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, _, m9⟩
  refine SemBWP.step (withG_bwp (fun o n' => o.1.Lt n' ∧ o.2.id < n') (fun o => Dict H Q mem → EnvIs H Q (er.v V) (V t.c.id) (V t.d.id) (V depth.a.id) →
      Bettered H Q (circuit.v V) (o.1.v V) (V t.a.id) (V s.c.id) (V o.2.id)) (by wlt)
    fun _ _ _ _ _ _ => betterM_bwp hQ (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)) ?_
  intro b _ _ _ ⟨_, ⟨_, _⟩, m7⟩
  bstep prize m8
  bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with circuit' p1
  bstep x1 p2
  bstep principal' p3
  bstep x2 p4
  bstep bounty' p5
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, l6⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, l7⟩
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, l8⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with held' q1
  bstep g1 q3
  bstep g2 q4
  bstep gain q5
  bstep alone o4
  refine SemBWP.step (agreeM_bwp hs z0 (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, o5⟩
  refine (resultM_bwp z0 (by wlt) (by wlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt)).weaken ?_
  intro ret _ _ _ ⟨q2, q6⟩
  -- The heap's words, by their wires.
  have c1 : (B mem 1).a = V s.a.id ∧ (B mem 1).b = V s.b.id ∧ (B mem 1).c = V s.c.id ∧ (B mem 1).d = V s.d.id := by rw [← b1]; exact ⟨rfl, rfl, rfl, rfl⟩
  have c4 : (B mem 4).a = V t.a.id ∧ (B mem 4).c = V t.c.id ∧ (B mem 4).d = V t.d.id := by rw [← b4]; exact ⟨rfl, rfl, rfl⟩
  have c6 : (B mem 6).a = V depth.a.id := by rw [← b6]; rfl
  have c8 : (B mem 8).a = V at_.a.id ∧ (B mem 8).b = V at_.b.id ∧ (B mem 8).c = V at_.c.id ∧ (B mem 8).d = V at_.d.id := by rw [← b8]; exact ⟨rfl, rfl, rfl, rfl⟩
  have pre : (dwAt 2).v V = dgAt cs 0 := dw_cs hv 0 (by decide)
  have trm : (dwAt 6).v V = dgAt cs 4 := dw_cs hv 4 (by decide)
  have m6 := m6 rfl
  have m7 := m7 rfl
  have m9 := m9 rfl
  rw [k0, bit_mask] at m9
  rw [k0, bit_mask] at m1 m2
  rw [k1, z1, bit_mask] at m3 m6
  rw [k2, z2, bit_mask] at m7 m8 p1
  rw [o4, k0, mask_not, bit_mask] at o5
  rw [z0] at m1 m2 m3 m8
  rw [z2] at k3
  refine ⟨?_, ?_, ?_, ?_, ?_, circuit'.v V, V toP.id, V toB.id, V paid.id, V prize.id, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [c1.1, c1.2.1, c1.2.2.1, ← b0, ← pre]
    exact h1
  · rw [← trm, ← b2, ← b3, ← b4, ← b5, ← b6]
    exact h3
  · rw [c1.1, c1.2.1, c1.2.2.1, c8.2.2.1, c8.2.2.2]
    exact small
  · rw [c1.2.2.2]; exact k3
  · rw [c1.2.2.2, c1.1, c1.2.1, c1.2.2.1, c8.2.2.1, c8.2.2.2, c4.1, ← b0, ← b3]
    exact fun e => m9 (by simp [e]) dict
  · rw [m1, c1.2.2.2, c8.2.2.1]; simp only [decide_eq_true_eq]
  · rw [m2, c1.2.2.2, c8.2.2.2]; simp only [decide_eq_true_eq]
  · rw [m3, c1.2.2.2, c8.2.2.1]; simp only [decide_eq_true_eq]
  · rw [c1.2.1]; exact m4
  · rw [c1.1, ← m5]; exact l6 rfl
  · rw [c1.2.1, ← p2, ← p3]; exact l7 rfl
  · rw [c1.2.2.1, ← p4, ← p5]; exact l8 rfl
  · rw [c1.1, c1.2.1, c1.2.2.1, ← m5, ← p2, ← p3, ← p4, ← p5]
    have z : DW.v V ⟨released, principal', bounty', zero⟩ = ⟨V released.id, V principal'.id, V bounty'.id, 0#64⟩ := by simp only [DW.v, z0]
    rw [z] at q1
    rw [q2]
    exact q1
  · rw [c8.1, c8.2.1, ← b7, ← b9, ← b10, ← q3, ← q4, ← q5]
    exact q6
  · rw [c1.2.2.2, c8.2.2.1, c8.2.2.2, c1.1, ← m5, ← b0, ← b2, ← b3, ← b11]
    exact fun e => m6 (by simp [e]) dict
  · rw [c1.2.2.2, c1.2.2.1, c4.1, c4.2.1, c4.2.2, c6, ← b0, ← b5]
    intro e env
    have e' : decide (V s.d.id = 2#64) = true := by simp [e]
    have r := m7 e' dict env
    rw [e', ite_eq_left rfl] at m8 p1
    rw [m8, p1]; exact r
  · rw [c1.2.2.2, ← b0]
    intro e
    have e' : decide (V s.d.id = 2#64) = false := by simp [e]
    rw [e', ite_eq_right (by decide)] at m8 p1
    exact ⟨p1, m8⟩
  · rw [c1.2.2.2, c8.1, q2, ← pre, ← b7, ← b9, ← b11, ← b12, ← b18, ← q3, ← q4, ← q5]
    exact fun e => o5 (by simp [e])

end Entry

#assert_std_axioms entry_bwp

end PanZk.Zkvm.SolanaSquared.Contract
