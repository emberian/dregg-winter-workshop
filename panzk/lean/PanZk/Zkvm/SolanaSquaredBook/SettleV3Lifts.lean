-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3Rules

/-!
# The closed book's regions among the custody book's contracts

* `sv3_closed_regions`: a region of the closed book but its entry meets its contract here, no call of it passing eight carried words,
  sixteen, ten or six.
* `sv3_close3_region`: the closed book's entry, at region `34`.
* `sv3_membersM_bwp`: the call for the lanes of a key's members, under any guard.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}

/-! ## The regions but the entry -/

/-- What this book says of a call that passes other than eight words, sixteen, ten or six is what the closed book says. -/
theorem sv3_custody_call_lifts {mem : Heap} {c : SRec} (h : ContractCallOk (custodyContracts H Q P) mem c)
    (n : (c.carry.length != 8 && c.carry.length != 16 && c.carry.length != 10 && c.carry.length != 6) = true) :
    ContractCallOk (closedContracts H Q P) mem c := by
  intro ok
  have h := h ok
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at n
  dsimp only [custodyContracts] at h
  split at h
  · exact absurd h.1 n.1.1.1
  split at h
  · exact absurd h.1 n.1.1.1
  split at h
  · exact absurd h.1 n.1.1.2
  split at h
  · exact absurd h.1 n.1.2
  split at h
  · exact absurd h.1 n.2
  split at h
  · exact absurd h.1 n.2
  · exact h

/-- **A region of the closed book but its entry meets its contract among this book's.** -/
theorem sv3_custody_lifts {src : SemSrc} (low : 0 < src.regionId ∧ src.regionId < rClose3) (calls : src.ops.all closedCall = true)
    (h : RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) src) :
    RegionSatisfiesContract custodyBook sponge (custodyContracts H Q P) src := by
  intro mem a0 a1 fuel cs rs hcs st log
  rw [custody_low low.1 low.2]
  exact h mem a0 a1 fuel cs rs hcs st fun qr m =>
    ⟨(log qr m).1, fun c e => sv3_custody_call_lifts ((log qr m).2 c e) (evalSrc_calls src calls a0 a1 fuel cs rs qr m c e)⟩

set_option maxRecDepth 20000 in
theorem sv3_closed_calls : closedSrcs.all (fun s => decide (0 < s.regionId ∧ s.regionId < rClose3) && s.ops.all closedCall) = true := by
  decide +kernel

theorem sv3_closed_regions (hs : IsComp H Q sponge) (hp : IsPerm P sponge) :
    ∀ src ∈ closedSrcs, RegionSatisfiesContract custodyBook sponge (custodyContracts H Q P) src := by
  intro src m
  have c := List.all_eq_true.1 sv3_closed_calls src m
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  exact sv3_custody_lifts c.1 c.2 (closedStepBook_regions hs hp src (List.mem_cons_of_mem closeSrc m))

/-! ## What the calls of the entry's fragments say here -/

/-- The step book's entry. -/
theorem sv3c_entry {mem : Heap} {a0 a1 ret : Word} {cs : List Word} (h : custodyContracts H Q P (BitVec.ofNat 64 rEntry).toNat mem a0 a1 cs ret) :
    Entry H Q mem (dgAt cs 0) (dgAt cs 4) ret := by
  rw [show (BitVec.ofNat 64 rEntry).toNat = rEntry from rfl, custody_low (by decide) (by decide)] at h
  dsimp only [closedContracts] at h
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at h
  exact h.2

/-- A lane of claims: past the step book's entry, no region but these takes fifteen words. -/
theorem sv3c_rest {k : Word} {mem : Heap} {a0 a1 ret : Word} {cs : List Word} (big : rEntry < k.toNat) (len : cs.length = 15)
    (h : custodyContracts H Q P k.toNat mem a0 a1 cs ret) : Rest H Q P (dgAt cs 11) (hereAt cs) (dgAt cs 0) (dgAt cs 4) := by
  have h : closedContracts H Q P k.toNat mem a0 a1 cs ret :=
    sv3_custody_call_lifts (c := ⟨k, a0, a1, 0#64, ret, 0#64, 0#64, cs⟩) (fun _ => h) (by simp [len]) rfl
  dsimp only [closedContracts] at h
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h
  split at h
  · exact absurd h.1 (by omega)
  · exact h.2

/-- The lanes of a key's members. -/
theorem sv3c_member {mem : Heap} {a0 a1 ret : Word} {cs : List Word} (h : custodyContracts H Q P (BitVec.ofNat 64 rMember).toNat mem a0 a1 cs ret) :
    MembersLeft H Q P (dgAt cs 11) (hereAt cs) a1.toNat (dgAt cs 15) (dgAt cs 19) (dgAt cs 23) (cs.getD 27 0#64) (cs.getD 28 0#64) (dgAt cs 0) (dgAt cs 4) := by
  rw [show (BitVec.ofNat 64 rMember).toNat = rMember from rfl, custody_low (by decide) (by decide)] at h
  dsimp only [closedContracts] at h
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl] at h
  exact h.2

/-- Under a guard that is off there is nothing to show of what a program does. -/
theorem sv3c_off {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt} {α : Type} {m : SemM α} {R : α → Nat → Prop} :
    SemBWP mem sponge CallOk V g false n es m (fun a n' _ => n ≤ n' ∧ (false = true → R a n')) :=
  SemBWP.weaken (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => trivial⟩ fun _ _ _ l _ => ⟨l, fun h => absurd h (by decide)⟩

/-! ## The entry -/

section
variable {mem : Heap} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

/-- `nextM` among the custody book's contracts. -/
theorem sv3c_nextM_bwp {gVal : Bool} {p : W .u64} {acc target : DW} {here : W .u64 × W .u64 × W .u64} {inst : DW} (hp : p.id < n) (ha : acc.Lt n)
    (ht : target.Lt n) (hh : here.1.id < n ∧ here.2.1.id < n ∧ here.2.2.id < n) (hi : inst.Lt n) :
    SemBWP mem sponge (ContractCallOk (custodyContracts H Q P) mem) V g gVal n es (nextM p acc target here inst) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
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
  exact sv3c_rest big (by simp [DW.wires]) h

end

set_option maxHeartbeats 1000000 in
/-- The closed book's entry, at region `34`. -/
theorem sv3_close3_region (hp : IsPerm P sponge) : RegionSatisfiesContract custodyBook sponge (custodyContracts H Q P) close3Src := by
  have hperm := hp
  clear hp
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have hp : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hi : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ closeProg (fun r _ _ => cs.length = 8 ∧ Closes H Q P mem (dgAt cs 0) (dgAt cs 4) (V r.id))
  rw [← hp, ← hi]
  unfold closeProg
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  bstep zero h0
  bstep k h1
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) fun w hw => ?_) ?_
  · rcases List.mem_append.1 hw with h | h
    · exact Nat.lt_of_lt_of_le (wires_lt (x := dwAt 2) (n := 11) ⟨by wlt, by wlt, by wlt, by wlt⟩ w h) (by omega)
    · exact Nat.lt_of_lt_of_le (wires_lt (x := dwAt 6) (n := 11) ⟨by wlt, by wlt, by wlt, by wlt⟩ w h) (by omega)
  intro r _ _ _ ⟨_, _, step, _⟩
  have step := step rfl rfl
  dsimp only at step
  rw [h1] at step
  have step : Entry H Q mem (DW.v V (dwAt 2)) (DW.v V (dwAt 6)) (V r.id) := sv3c_entry step
  obtain ⟨x, bs, hin, out⟩ := entry_step step
  bstep c0 e0
  bstep c1 e1
  bstep c2 e2
  bstep c3 e3
  bstep c4 e4
  bstep c5 e5
  bstep nine h9
  bstep t e6
  refine SemBWP.step (hereM_bwp hperm (by wlt) (by dlt) (by wlt) h0) ?_
  intro here _ _ _ ⟨_, ⟨_, _, _⟩, names⟩
  refine SemBWP.step (sv3c_nextM_bwp (by wlt) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt)) ?_
  intro _ _ _ _ ⟨_, _, rest⟩
  have rest := rest rfl
  bstep s4 f4
  bstep s3 f3
  bstep s2 f2
  bstep s1 f1
  bstep s0 f0
  bstep ret f
  dsimp only [W.toConsPtr] at e0 e1 e2 e3 e4 e5
  refine .pure fun _ _ _ => ⟨hcs, x, ?_, hin, ?_, ?_⟩
  · rw [f]; exact e0.1 ▸ bs
  · -- The four words after the first are the digest of the claims.
    have claims : DW.v V ⟨c2.1, c3.1, c4.1, c5.1⟩ = chain H x.claims := by
      simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, Ac.words, Ac.after, Dg.words, List.cons_append, List.cons.injEq] at out
      obtain ⟨_, o₁, o₂, o₃, o₄, _⟩ := out
      refine Dg.ext ?_ ?_ ?_ ?_
      all_goals simp only [DW.v, e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]
      · exact o₁
      · exact o₂
      · exact o₃
      · exact o₄
    rw [dw0 h0, claims] at rest; exact ⟨_, names, rest⟩
  · simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, Ac.words, Ac.after, Dg.words, List.cons_append, List.cons.injEq] at out ⊢
    obtain ⟨o₀, _, _, _, _, o₅⟩ := out
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [f, f0, f1, f2, f3, f4, h0, e0.1, e0.2, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]
    · exact o₀
    · rfl
    · rfl
    · rfl
    · rfl
    · exact o₅

/-! ## The members, for region `0` -/

/-- `membersM` among the custody book's contracts, under any guard. -/
theorem sv3_membersM_bwp (hs : IsComp H Q sponge) {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {q k t : W .u64} {vk m : DW} {idx : W .u64} {most : Nat} (few : most < 2 ^ 64) {acc target : DW} {here : W .u64 × W .u64 × W .u64}
    {inst : DW} {zero : W .u64} (hq : q.id < n) (hk : k.id < n) (ht : t.id < n) (hv : vk.Lt n) (hm : m.Lt n) (hi : idx.id < n) (ha : acc.Lt n)
    (hta : target.Lt n) (hh : here.1.id < n ∧ here.2.1.id < n ∧ here.2.2.id < n) (hin : inst.Lt n) (hz : zero.id < n) (v0 : V zero.id = 0#64) :
    SemBWP mem sponge (ContractCallOk (custodyContracts H Q P) mem) V g gVal n es (membersM q k t vk m idx most acc target here inst zero)
      (fun _ n' _ => n ≤ n' ∧ (gVal = true → (V idx.id).toNat % 2 ^ keyDepth < most ∧ V t.id ≠ 0#64 ∧ ∃ ks : List Dg, vk.v V = quorumKey H (V t.id) ks ∧
        QuorumIn H Q (V t.id) ks ∧ Members H Q (V idx.id).toNat (m.v V) ks (V t.id).toNat)) := by
  cases gVal
  · exact sv3c_off
  obtain ⟨_, _, _⟩ := hh
  unfold membersM
  dsimp only
  bstep low hlow
  bstep place hplace
  bstep top htop
  refine (SemBWP.of_semWP (wp_requireLtW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, hless⟩
  have less := hless rfl
  rw [hplace, hlow, place_word, htop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt few] at less
  bstep some_ h1
  bstep u h2
  bstep asks a1
  bstep u' a2
  bstep tag h3
  bstep last h3'
  bfrag readD_bwp (by wlt) with inner h4
  refine SemBWP.step (chainM_bwp hs _ (by dlt) fun y hy => by
    rw [List.eq_of_mem_replicate hy]; exact ⟨by wlt, by wlt, by wlt, by wlt⟩) ?_
  intro key _ _ _ ⟨_, _, hkey⟩
  have hkey := hkey rfl
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, same⟩
  have same := same rfl
  bstep r h5
  bstep q' h6
  refine (bwp_callW (by wlt) (by wlt) (by wlt)
    (member_carry (qacc := ⟨tag, t, zero, zero⟩) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt) (by dlt) (by dlt) (by dlt) (by wlt)
      (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, h, _⟩
  refine ⟨by omega, fun _ => ⟨less, ne_of_mask a1 a2, ?_⟩⟩
  have h := h rfl rfl
  dsimp only at h
  rw [h5] at h
  have left : MembersLeft H Q P (inst.v V) (V here.1.id, V here.2.1.id, V here.2.2.id) (V k.id).toNat (DW.v V ⟨tag, t, zero, zero⟩) (m.v V)
      (inner.v V) (V idx.id) (V t.id) (acc.v V) (target.v V) := sv3c_member h
  have nz : (V k.id).toNat ≠ 0 := fun e => ne_of_mask h1 h2 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  obtain ⟨ks, _, hc, e, ms, _⟩ := left nz
  have headv : DW.v V ⟨tag, t, zero, zero⟩ = quorumHead (V t.id) := by simp only [DW.v, h3, v0]; rfl
  have tailv : DW.v V ⟨last, zero, zero, zero⟩ = tailBlock := by simp only [DW.v, h3', v0]; rfl
  rw [headv] at hc e
  rw [List.map_replicate, tailv, ← e] at hkey
  refine ⟨ks, ?_, ChainIn.append.2 ⟨hc, hkey.2⟩, ms⟩
  rw [quorumKey, chainFrom_append, ← same]
  exact hkey.1

#assert_std_axioms sv3_custody_call_lifts sv3_custody_lifts sv3_closed_calls sv3_closed_regions sv3_close3_region sv3_membersM_bwp

end PanZk.Zkvm.SolanaSquared.Book
