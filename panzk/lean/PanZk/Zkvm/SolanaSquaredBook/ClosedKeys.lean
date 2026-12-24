-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedRules

/-!
# The lanes of what a key says meet their contracts

* `consent_region`: the present key's one-time signature of a change of key, for the instance.
* `floor_region`: a key at its place in the list that is its floor.
* `legClaim_region`, `agreed_region`: a leg, and a change of key, under a key of several; each calls the lanes of the members.
* `member_region`: a member a lane. One that signs is counted, and the last lane has the chain of the members' keys be the key's digest before its tail, which
  the lane that called for them added, and nobody still to sign.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}

section
variable {mem : Heap} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

/-- `climbM_bwp`, among the closed book's contracts. -/
theorem climbC_bwp {sib idx : W .u64} {levels : Word} {v w : DW} (hs : sib.id < n) (hi : idx.id < n) (hv : v.Lt n) (hw : w.Lt n) :
    SemBWP mem sponge (ContractCallOk (closedContracts H Q P) mem) V g gVal n es (climbM sib idx levels v w) (fun o n' _ => n ≤ n' ∧
      (o.1.Lt n' ∧ o.2.Lt n') ∧
      (gVal = true → Climbs H Q (V idx.id).toNat levels.toNat (v.v V) (w.v V) (o.1.v V) (o.2.v V))) := by
  obtain ⟨_, _, _, _⟩ := hv
  obtain ⟨_, _, _, _⟩ := hw
  unfold climbM
  bstep one h1
  bstep m h2
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) ?_) ?_
  · intro x hx
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro p _ _ _ ⟨_, _, h3, _⟩
  bstep r h4
  bfrag readD_bwp (by wlt) with x h5
  bfrag readD_bwp (by wlt) with y h6
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by dlt⟩, fun t => ?_⟩
  subst t
  have h3 := h3 rfl rfl
  have h4 := h4 rfl
  dsimp only at h3
  rw [h1, h2, closed_low (k := (1#64).toNat) (by decide) (by decide)] at h3
  dsimp only
  rw [h5 rfl, h6 rfl, h4.1, h4.2]
  exact h3

/-- **A one-time signature that the lanes of `sig` and of the tree checked is one** (`SigOk`). -/
theorem signedM_bwp (hs : IsComp H Q sponge) {l vk : DW} {idx salt sig ksib zero : W .u64} (hl : l.Lt n) (hv : vk.Lt n) (hi : idx.id < n)
    (hsalt : salt.id < n) (hsig : sig.id < n) (hk : ksib.id < n) (hz : zero.id < n) (h0 : V zero.id = 0#64) :
    SemBWP mem sponge (ContractCallOk (closedContracts H Q P) mem) V g gVal n es (signedM l vk idx salt sig ksib zero) (fun _ n' _ => n ≤ n' ∧
      (gVal = true → ∃ s path, SigOk H Q (vk.v V) (V idx.id).toNat (l.v V) s path)) := by
  have ⟨_, _, _, _⟩ := hl
  have ⟨_, _, _, _⟩ := hv
  unfold signedM
  dsimp only
  bstep two h2
  bstep lanes h33
  bfrag hashD_bwp hs (by dlt) (by dlt) with msg hmsg
  refine SemBWP.step (bwp_callW (by wlt) (by wlt) (by wlt) (sig_carry (by dlt) (by dlt) (by wlt))) ?_
  intro o _ _ _ ⟨_, _, h34, _⟩
  bfrag readD_bwp (by wlt) with key hkey
  refine SemBWP.step (climbC_bwp (by wlt) (by wlt) (by dlt) (by dlt)) ?_
  intro x _ _ _ ⟨_, ⟨_, _⟩, hclimb⟩
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hsame⟩
  refine ⟨by omega, fun t => ?_⟩
  subst t
  have h34 := h34 rfl rfl
  dsimp only at h34
  rw [h2, h33, closed_low (k := (2#64).toNat) (by decide) (by decide)] at h34
  obtain ⟨xs, hn, hin, hch, open_, sum⟩ := sig_of_call (l := msg) (z := ⟨zero, zero, zero, zero⟩) (s := zero) h34 (by decide)
  obtain ⟨em, qm⟩ := hmsg rfl
  have salt_ : DW.v V ⟨salt, zero, zero, zero⟩ = saltOf (V salt.id) := by simp only [DW.v, h0]; rfl
  rw [salt_] at em qm
  rw [em] at hin
  rw [dw0 h0, em] at hch open_
  rw [h0, em] at sum
  obtain ⟨path, hp, up, _⟩ := hclimb rfl
  rw [hsame rfl, hkey rfl, ← open_] at up
  exact ⟨⟨V salt.id, xs⟩, path, hn, hp, qm, sum_of_word sum, hin, hch, up⟩

theorem consentM_bwp (hs : IsComp H Q sponge) {CallOk : SRec → Prop} {z vk key next : DW} {nonce zero : W .u64} (hz : z.Lt n) (hv : vk.Lt n)
    (hk : key.Lt n) (hx : next.Lt n) (hn : nonce.id < n) (h0 : zero.id < n) (vz : z.v V = Dg.zero) (v0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (consentM z vk key next nonce zero) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true →
      o.v V = chain H (consentOf (vk.v V) (chain H (handoverOf (key.v V) (next.v V) (V nonce.id)))) ∧
      ChainIn H Q Dg.zero (handoverOf (key.v V) (next.v V) (V nonce.id)) ∧
      ChainIn H Q Dg.zero (consentOf (vk.v V) (chain H (handoverOf (key.v V) (next.v V) (V nonce.id)))))) := by
  unfold consentM
  bstep three h3
  bstep four h4
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (by dall)) ?_
  intro u _ _ _ ⟨_, _, hu⟩
  refine (chainM_bwp hs _ (by dlt) (by dall)).weaken ?_
  intro y _ _ _ ⟨_, hy, hc⟩
  refine ⟨by omega, hy, fun t => ?_⟩
  have hu := hu t
  have hc := hc t
  simp only [List.map_cons, List.map_nil, vz, dwv, h3, h4, v0] at hu hc
  rw [hu.1] at hc
  exact ⟨hc.1, hu.2, hc.2⟩

theorem sealM_bwp (hs : IsComp H Q sponge) {CallOk : SRec → Prop} {z y inst : DW} {zero : W .u64} (hz : z.Lt n) (hy : y.Lt n) (hi : inst.Lt n)
    (h0 : zero.id < n) (vz : z.v V = Dg.zero) (v0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (sealM z y inst zero) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true →
      o.v V = chain H (sealOf (y.v V) (inst.v V)) ∧ ChainIn H Q Dg.zero (sealOf (y.v V) (inst.v V)))) := by
  unfold sealM
  bstep c hc
  refine (chainM_bwp hs _ (by dlt) (by dall)).weaken ?_
  intro o _ _ _ ⟨_, ho, h⟩
  refine ⟨by omega, ho, fun t => ?_⟩
  have h := h t
  simp only [List.map_cons, List.map_nil, vz, dwv, hc, v0] at h
  exact h

/-- The words a member's lane is handed. -/
theorem member_carry {acc target inst qacc m vk : DW} {a b c idx need : W .u64} {n : Nat} (h₁ : acc.Lt n) (h₂ : target.Lt n)
    (h₃ : a.id < n ∧ b.id < n ∧ c.id < n) (h₄ : inst.Lt n) (h₅ : qacc.Lt n) (h₆ : m.Lt n) (h₇ : vk.Lt n) (h₈ : idx.id < n) (h₉ : need.id < n) :
    ∀ w ∈ acc.wires ++ target.wires ++ [a, b, c] ++ inst.wires ++ qacc.wires ++ m.wires ++ vk.wires ++ [idx, need], w.id < n := by
  intro w hw
  simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  obtain ⟨_, _, _, _⟩ := h₁
  obtain ⟨_, _, _, _⟩ := h₂
  obtain ⟨_, _, _⟩ := h₃
  obtain ⟨_, _, _, _⟩ := h₄
  obtain ⟨_, _, _, _⟩ := h₅
  obtain ⟨_, _, _, _⟩ := h₆
  obtain ⟨_, _, _, _⟩ := h₇
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **The lanes of a key's members**: the key is of some one-time keys, as many of which as it asks sign, and the claims go on. -/
theorem membersM_bwp (hs : IsComp H Q sponge) {q k t : W .u64} {vk m : DW} {idx : W .u64} {acc target : DW} {here : W .u64 × W .u64 × W .u64}
    {inst : DW} {zero : W .u64} (hq : q.id < n) (hk : k.id < n) (ht : t.id < n) (hv : vk.Lt n) (hm : m.Lt n) (hi : idx.id < n) (ha : acc.Lt n)
    (hta : target.Lt n) (hh : here.1.id < n ∧ here.2.1.id < n ∧ here.2.2.id < n) (hin : inst.Lt n) (hz : zero.id < n) (v0 : V zero.id = 0#64) :
    SemBWP mem sponge (ContractCallOk (closedContracts H Q P) mem) V g true n es (membersM q k t vk m idx acc target here inst zero)
      (fun _ n' _ => n ≤ n' ∧ V t.id ≠ 0#64 ∧ ∃ ks : List Dg, vk.v V = quorumKey H (V t.id) ks ∧ QuorumIn H Q (V t.id) ks ∧
        Members H Q (V idx.id).toNat (m.v V) ks (V t.id).toNat ∧
        Rest H Q P (inst.v V) (V here.1.id, V here.2.1.id, V here.2.2.id) (acc.v V) (target.v V)) := by
  obtain ⟨_, _, _⟩ := hh
  unfold membersM
  dsimp only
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
  refine ⟨by omega, ne_of_mask a1 a2, ?_⟩
  have h := h rfl rfl
  dsimp only at h
  rw [h5] at h
  dsimp only [closedContracts] at h
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at h
  have left : MembersLeft H Q P (inst.v V) (V here.1.id, V here.2.1.id, V here.2.2.id) (V k.id).toNat (DW.v V ⟨tag, t, zero, zero⟩) (m.v V)
      (inner.v V) (V idx.id) (V t.id) (acc.v V) (target.v V) := h.2
  have nz : (V k.id).toNat ≠ 0 := fun e => ne_of_mask h1 h2 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  obtain ⟨ks, _, hc, e, ms, rest⟩ := left nz
  have headv : DW.v V ⟨tag, t, zero, zero⟩ = quorumHead (V t.id) := by simp only [DW.v, h3, v0]; rfl
  have tailv : DW.v V ⟨last, zero, zero, zero⟩ = tailBlock := by simp only [DW.v, h3', v0]; rfl
  rw [headv] at hc e
  rw [List.map_replicate, tailv, ← e] at hkey
  refine ⟨ks, ?_, ChainIn.append.2 ⟨hc, hkey.2⟩, ms, rest⟩
  rw [quorumKey, chainFrom_append, ← same]
  exact hkey.1

end

/-! ## The lanes -/

set_option maxHeartbeats 2000000 in
/-- **A lane of a signed change of key meets its contract.** -/
theorem consent_region (hs : IsComp H Q sponge) : RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) consentSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hh : (V 10, V 11, V 12) = hereAt cs := by rw [hereAt, ← hvc 8 (by decide), ← hvc 9 (by decide), ← hvc 10 (by decide)]
  have hi : DW.v V (dwAt 13) = dgAt cs 11 := Dg.ext (hvc 11 (by decide)) (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ consentProg (fun _ _ _ => cs.length = 15 ∧ Rest H Q P (dgAt cs 11) (hereAt cs) (dgAt cs 0) (dgAt cs 4))
  rw [← ha, ← ht, ← hh, ← hi]
  unfold consentProg
  dsimp only
  bstep p hp0
  bstep zero h0
  bfrag readD_bwp (by wlt) with vk i1
  bstep p₁ i2
  bfrag readD_bwp (by wlt) with key i3
  bstep p₂ i4
  bfrag readD_bwp (by wlt) with next i5
  bstep p₃ i6
  bstep x i7
  bstep p₄ i8
  bstep y i9
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  bfrag consentM_bwp hs (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) vz h0 with c hc
  bfrag sealM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) vz h0 with m hm
  refine SemBWP.step (signedM_bwp hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0) ?_
  intro _ _ _ _ ⟨_, says⟩
  obtain ⟨s, path, ok⟩ := says rfl
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' w9
  bstep q hq
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, _, rest⟩
  have rest := rest rfl
  refine ⟨hcs, ?_⟩
  dsimp only at rest
  rw [w9.1, hc.1] at rest
  have q9 := w9.2
  rw [hc.1] at q9
  rw [hm.1, hc.1] at ok
  have sealed := hm.2
  rw [hc.1] at sealed
  exact Rest.cons (.consent (vk.v V) (key.v V) (next.v V) (V x.1.id) hc.2.1 hc.2.2 sealed (.one s path ok)) q9 rest

set_option maxHeartbeats 2000000 in
/-- **A lane of a listed key meets its contract.** -/
theorem floor_region (hs : IsComp H Q sponge) : RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) floorSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hh : (V 10, V 11, V 12) = hereAt cs := by rw [hereAt, ← hvc 8 (by decide), ← hvc 9 (by decide), ← hvc 10 (by decide)]
  have hi : DW.v V (dwAt 13) = dgAt cs 11 := Dg.ext (hvc 11 (by decide)) (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ floorProg (fun _ _ _ => cs.length = 15 ∧ Rest H Q P (dgAt cs 11) (hereAt cs) (dgAt cs 0) (dgAt cs 4))
  rw [← ha, ← ht, ← hh, ← hi]
  unfold floorProg
  dsimp only
  bstep p hp0
  bstep zero h0
  bfrag readD_bwp (by wlt) with fl i1
  bstep p₁ i2
  bfrag readD_bwp (by wlt) with vk i3
  bstep p₂ i4
  bfrag readD_bwp (by wlt) with root i5
  bstep p₃ i6
  bstep x i7
  bstep c c14
  bstep five c5
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  bfrag chainM_bwp hs _ (by dlt) (by dall) with f hf
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, same⟩
  have same := same rfl
  refine SemBWP.step (climbC_bwp (by wlt) (by wlt) (by dlt) (by dlt)) ?_
  intro o _ _ _ ⟨_, ⟨_, _⟩, climb⟩
  obtain ⟨sibs, len, path, _⟩ := climb rfl
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, top⟩
  have top := top rfl
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y hy
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' w9
  bstep q hq
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, _, rest⟩
  have rest := rest rfl
  refine ⟨hcs, ?_⟩
  dsimp only at rest
  simp only [List.map_cons, List.map_nil, vz, dwv, c14, c5, h0] at hf hy
  have efl : fl.v V = chain H (listOf (root.v V)) := same.symm.trans hf.1
  rw [efl] at hy
  have ey : y.v V = chain H (floorOf (chain H (listOf (root.v V))) (vk.v V)) := hy.1
  rw [w9.1, ey] at rest
  have q9 := w9.2
  rw [ey] at q9
  rw [top] at path
  exact Rest.cons (.floor (root.v V) (vk.v V) (V x.1.id).toNat sibs len path hf.2 hy.2) q9 rest

set_option maxHeartbeats 2000000 in
/-- **A lane of a leg under a key of several meets its contract.** -/
theorem legClaim_region (hs : IsComp H Q sponge) : RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) legClaimSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hh : (V 10, V 11, V 12) = hereAt cs := by rw [hereAt, ← hvc 8 (by decide), ← hvc 9 (by decide), ← hvc 10 (by decide)]
  have hi : DW.v V (dwAt 13) = dgAt cs 11 := Dg.ext (hvc 11 (by decide)) (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ legClaimProg (fun _ _ _ => cs.length = 15 ∧ Rest H Q P (dgAt cs 11) (hereAt cs) (dgAt cs 0) (dgAt cs 4))
  rw [← ha, ← ht, ← hh, ← hi]
  unfold legClaimProg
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
  bstep y i9
  bstep p₅ i10
  bfrag readD_bwp (by wlt) with before i11
  bstep p₆ i12
  bfrag readD_bwp (by wlt) with vk i13
  bstep p₇ i14
  bstep u i15
  bstep p₈ i16
  bstep w i17
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  bfrag chainM_bwp hs _ (by dlt) (by dall) with l hl
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' w9
  bstep q hq
  refine (membersM_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by wlt) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt) (by wlt)
    h0).weaken ?_
  intro _ _ _ _ ⟨_, asks, ks, ek, hk, ms, rest⟩
  refine ⟨hcs, ?_⟩
  dsimp only at rest ms
  simp only [List.map_cons, List.map_nil, vz, dwv, h0, h1] at hl
  have el : l.v V = chain H (legOf (tx.v V) (key.v V) (com.v V) (V x.1.id) (V x.2.id) (V y.1.id) (before.v V) (vk.v V) (DW.v V (dwAt 13))
      (V u.1.id) (V u.2.id)) := hl.1
  have hashed : ChainIn H Q Dg.zero (legOf (tx.v V) (key.v V) (com.v V) (V x.1.id) (V x.2.id) (V y.1.id) (before.v V) (vk.v V) (DW.v V (dwAt 13))
      (V u.1.id) (V u.2.id)) := hl.2
  rw [w9.1, el] at rest
  have q9 := w9.2
  rw [el] at q9 ms
  exact Rest.cons (.leg (tx.v V) (key.v V) (com.v V) (V x.1.id) (V x.2.id) (V y.1.id) (before.v V) (vk.v V) (V u.1.id) (V u.2.id) hashed
    (.several (V w.1.id) ks asks ek hk ms)) q9 rest

set_option maxHeartbeats 2000000 in
/-- **A lane of a change of key that a key of several agrees to meets its contract.** -/
theorem agreed_region (hs : IsComp H Q sponge) : RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) agreedSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hh : (V 10, V 11, V 12) = hereAt cs := by rw [hereAt, ← hvc 8 (by decide), ← hvc 9 (by decide), ← hvc 10 (by decide)]
  have hi : DW.v V (dwAt 13) = dgAt cs 11 := Dg.ext (hvc 11 (by decide)) (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ agreedProg (fun _ _ _ => cs.length = 15 ∧ Rest H Q P (dgAt cs 11) (hereAt cs) (dgAt cs 0) (dgAt cs 4))
  rw [← ha, ← ht, ← hh, ← hi]
  unfold agreedProg
  dsimp only
  bstep p hp0
  bstep zero h0
  bfrag readD_bwp (by wlt) with vk i1
  bstep p₁ i2
  bfrag readD_bwp (by wlt) with key i3
  bstep p₂ i4
  bfrag readD_bwp (by wlt) with next i5
  bstep p₃ i6
  bstep x i7
  bstep p₄ i8
  bstep w i9
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  bfrag consentM_bwp hs (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) vz h0 with c hc
  bfrag sealM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) vz h0 with m hm
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' w9
  bstep q hq
  refine (membersM_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by dlt) (by wlt) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt) (by wlt)
    h0).weaken ?_
  intro _ _ _ _ ⟨_, asks, ks, ek, hk, ms, rest⟩
  refine ⟨hcs, ?_⟩
  dsimp only at rest ms
  rw [w9.1, hc.1] at rest
  have q9 := w9.2
  rw [hc.1] at q9
  rw [hm.1, hc.1] at ms
  have sealed := hm.2
  rw [hc.1] at sealed
  exact Rest.cons (.consent (vk.v V) (key.v V) (next.v V) (V x.1.id) hc.2.1 hc.2.2 sealed (.several (V w.1.id) ks asks ek hk ms)) q9 rest

set_option maxHeartbeats 4000000 in
/-- **A member's lane meets its contract.** -/
theorem member_region (hs : IsComp H Q sponge) : RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) memberSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hh : (V 10, V 11, V 12) = hereAt cs := by rw [hereAt, ← hvc 8 (by decide), ← hvc 9 (by decide), ← hvc 10 (by decide)]
  have hi : DW.v V (dwAt 13) = dgAt cs 11 := Dg.ext (hvc 11 (by decide)) (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide))
  have hq : DW.v V (dwAt 17) = dgAt cs 15 := Dg.ext (hvc 15 (by decide)) (hvc 16 (by decide)) (hvc 17 (by decide)) (hvc 18 (by decide))
  have hm : DW.v V (dwAt 21) = dgAt cs 19 := Dg.ext (hvc 19 (by decide)) (hvc 20 (by decide)) (hvc 21 (by decide)) (hvc 22 (by decide))
  have hk : DW.v V (dwAt 25) = dgAt cs 23 := Dg.ext (hvc 23 (by decide)) (hvc 24 (by decide)) (hvc 25 (by decide)) (hvc 26 (by decide))
  have hidx : V 29 = cs.getD 27 0#64 := hvc 27 (by decide)
  have hneed : V 30 = cs.getD 28 0#64 := hvc 28 (by decide)
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ memberProg (fun _ _ _ => cs.length = 29 ∧
    MembersLeft H Q P (dgAt cs 11) (hereAt cs) a1.toNat (dgAt cs 15) (dgAt cs 19) (dgAt cs 23) (cs.getD 27 0#64) (cs.getD 28 0#64) (dgAt cs 0)
      (dgAt cs 4))
  rw [← ha, ← ht, ← hh, ← hi, ← hq, ← hm, ← hk, ← hidx, ← hneed]
  unfold memberProg
  dsimp only
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro idx _ _ _ ⟨_, _, _, _, h3⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro need _ _ _ ⟨_, _, _, _, h4⟩
  (try dsimp only)
  bstep zero h0
  bstep one h5
  bfrag readD_bwp (by wlt) with k i1
  bstep p₁ i2
  bstep x i3
  bstep p₂ i4
  bstep y i5
  bfrag hashD_bwp hs (by dlt) (by dlt) with qacc' w1
  bstep signs s1
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  bstep owed s2
  refine (SemBWP.of_semWP (wp_requireW (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, s3⟩
  refine (signedM_bwp hs (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h0).weaken ?_
  intro _ _ _ _ ⟨_, s4⟩
  bstep less s5
  bstep need' s6
  bstep p' i6
  bstep n' i7
  bstep more m1
  bstep r r1
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt)
    (member_carry (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, c1, _⟩
  bstep last m2
  refine bwp_withGuard_bind (by wlt) fun g₃ _ _ _ _ => ?_
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, f1⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, f2⟩
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt)).weaken ?_
  intro e _ _ _ ⟨_, _, f3⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ _
  refine ⟨hcs, ?_⟩
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V idx.id = V 29 := by assumption
  have h4 : V need.id = V 30 := by assumption
  intro nz
  have z : a1 ≠ 0#64 := fun e => nz (by rw [e]; rfl)
  obtain ⟨j, hj, hj'⟩ := step_down z
  rw [h2, h5] at i7
  rw [← i7] at hj'
  -- The members after this one: none, and the last lane's checks; or what the next lane found.
  have tail : ∃ ks : List Dg, ks.length = j ∧ ChainIn H Q (qacc'.v V) ks ∧ chainFrom H (qacc'.v V) ks = DW.v V (dwAt 25) ∧
      Members H Q (V 29).toNat (DW.v V (dwAt 21)) ks (V need'.id).toNat ∧
      Rest H Q P (DW.v V (dwAt 13)) (V 10, V 11, V 12) (DW.v V (dwAt 2)) (DW.v V (dwAt 6)) := by
    by_cases z' : V n'.id = 0#64
    · have on : (V last.id).getLsbD 0 = true := by rw [m2, m1, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
      have j0 : j = 0 := by rw [← hj', z']; rfl
      subst j0
      refine ⟨[], rfl, trivial, f2 tt, ?_, f3 tt⟩
      rw [f1 tt, h0]
      exact .none
    · have on : (V more.id).getLsbD 0 = true := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
      have c := c1 tt rfl
      dsimp only at c
      rw [r1] at c
      dsimp only [closedContracts] at c
      rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)] at c
      have left : MembersLeft H Q P (DW.v V (dwAt 13)) (V 10, V 11, V 12) (V n'.id).toNat (qacc'.v V) (DW.v V (dwAt 21)) (DW.v V (dwAt 25))
          (V idx.id) (V need'.id) (DW.v V (dwAt 2)) (DW.v V (dwAt 6)) := c.2
      obtain ⟨ks, len, hc, e, ms, rest⟩ := left (fun e => z' (BitVec.eq_of_toNat_eq (by rw [e]; rfl)))
      rw [h3] at ms
      exact ⟨ks, by rw [len, hj'], hc, e, ms, rest⟩
  obtain ⟨ks, len, hc, e, ms, rest⟩ := tail
  rw [w1.1] at hc e
  refine ⟨k.v V :: ks, by rw [List.length_cons, len, hj], ⟨w1.2, hc⟩, e, ?_, rest⟩
  rw [← h4]
  by_cases sg : (V signs.id).getLsbD 0 = true
  · have tt : (true && (V signs.id).getLsbD 0) = true := by rw [sg]; rfl
    obtain ⟨c, hc1, hc2⟩ := step_down (ne_of_mask s2 (s3 tt))
    obtain ⟨s, path, ok⟩ := s4 tt
    rw [h3] at ok
    have en : V need'.id = V need.id - 1#64 := by rw [s6, ite_eq_left sg, s5, h5]
    rw [en, hc2] at ms
    rw [hc1]
    exact .signs _ _ _ s path ok ms
  · have en : V need'.id = V need.id := by rw [s6, ite_eq_right sg]
    rw [en] at ms
    exact .skips _ _ _ ms

#assert_std_axioms climbC_bwp signedM_bwp consentM_bwp sealM_bwp membersM_bwp consent_region floor_region legClaim_region agreed_region member_region

end PanZk.Zkvm.SolanaSquared.Book
