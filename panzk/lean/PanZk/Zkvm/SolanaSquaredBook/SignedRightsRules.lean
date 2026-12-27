-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SignedRights
import PanZk.Zkvm.SolanaSquaredBook.SignedOrders

/-!
# What the regions of the rights' book establish

The contracts of the regions of `SignedRights`, the fragment that makes a right's key, and the regions that are short. The lanes of an owner and of a cell are in `SignedRightsOwner` and `SignedRightsCell`.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}

/-! ## What the regions establish -/

/-- The account of the owner with the number `i`. -/
def ownerKey (mem : Heap) (i : Word) : Dg := recAt mem ((rOwnersAt mem).1 + i <<< 4)

/-- **The transaction `tx`** is of the digest `salt` of its rights' record, of what is owed of its exits, and of the accounts it names, whose chain begins here. -/
def txStart (H : Comp) (salt up : Dg) : Dg := H Dg.zero (H salt up)

/-- The last region's result: the chain of claims `acc` with the last account's, whose name ends the chain `names` in the transaction; a zero, and the transaction. -/
structure RightsEnd (H : Comp) (Q : Asked) (mem : Heap) (inst acc names : Dg) (ret : Word) : Prop where
  tx : H names (rightsHome H) = rTxAt mem
  named : Q names (rightsHome H)
  home : ChainIn H Q Dg.zero (homeOf false rightsKeyOf Dg.zero Dg.zero 0#64)
  leg : ChainIn H Q Dg.zero (lastLeg H (rTxAt mem) inst (rCountAt mem) (rSlotAt mem))
  asked : Q acc (chain H (lastLeg H (rTxAt mem) inst (rCountAt mem) (rSlotAt mem)))
  root : recAt mem (mem ret).1 = H acc (chain H (lastLeg H (rTxAt mem) inst (rCountAt mem) (rSlotAt mem)))
  outs : (List.range 5).map (spineWord mem (mem ret).2) = 0#64 :: (rTxAt mem).words

def cellClaims (H : Comp) (P : Permutation) (mem : Heap) (inst : Dg) (rs : List Row) : List Dg :=
  rs.map fun r => chain H (r.leg H P (rTxAt mem) inst (rSlotAt mem) (ownerKey mem r.who))
def cellNames (H : Comp) (P : Permutation) (mem : Heap) (rs : List Row) : List Dg := rs.map fun r => r.key H P (ownerKey mem r.who)

/-- The cells `rs` are good, their claims go on from the chain `acc` and their names from `names`, and their changes from the sum `s` of the right `k` of `h`. -/
structure CellsTo (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap) (inst acc names h : Dg) (k : Word) (s : Int) (rs : List Row) (ret : Word) : Prop where
  owned : ∀ r ∈ rs, r.who.toNat < (rOwnersAt mem).2.toNat
  good : ∀ r ∈ rs, r.Good H Q P (rTxAt mem) inst (rSlotAt mem) (ownerKey mem r.who)
  claims : ChainIn H Q acc (cellClaims H P mem inst rs)
  named : ChainIn H Q names (cellNames H P mem rs)
  sums : RightSums h k s rs
  ends : RightsEnd H Q mem inst (chainFrom H acc (cellClaims H P mem inst rs)) (chainFrom H names (cellNames H P mem rs)) ret

def allRows (mem : Heap) : List Row := rowsAt mem (rRowsAt mem).1 (rRowsAt mem).2.toNat
def programsOf (os : List RightOwner) : List RightOwner := os.filter fun o => !o.signs

/-- The owners `os`, whose numbers begin with `i`, are good, and in order after one that signed (`b`) or did not and whose address begins with `last`; their claims go on from `acc`, and are at `pre` when those of the
programs are over; the record goes on from `salt`, and the names from `names`; and then come the cells. -/
structure OwnersTo (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap) (inst pre acc salt names : Dg) (i last : Word) (b : Bool) (os : List RightOwner) (ret : Word) : Prop where
  good : OwnsGood H Q (rTxAt mem) inst (rSlotAt mem) (allRows mem) i os
  rising : Rising b last os
  claims : ChainIn H Q acc (ownClaims H (rTxAt mem) inst (rSlotAt mem) os)
  before : b = false → chainFrom H acc (ownClaims H (rTxAt mem) inst (rSlotAt mem) (programsOf os)) = pre
  record : ChainIn H Q salt (pairsOf H (allRows mem) i os)
  salted : chainFrom H salt (pairsOf H (allRows mem) i os) = rSaltAt mem
  named : ChainIn H Q names (os.map RightOwner.key)
  cells : CellsTo H Q P mem inst (chainFrom H acc (ownClaims H (rTxAt mem) inst (rSlotAt mem) os)) (chainFrom H names (os.map RightOwner.key)) Dg.zero 0#64 0 (allRows mem) ret

/-- What the entry finds: owners and cells, one or more of each. -/
structure RightsRun (H : Comp) (Q : Asked) (P : Permutation) (mem : Heap) (inst pre : Dg) (ret : Word) : Prop where
  rows : (rRowsAt mem).2 ≠ 0#64
  owners : (rOwnersAt mem).2 ≠ 0#64
  head : Q Dg.zero (recordHead (rNumberAt mem))
  salted : Q (rSaltAt mem) (rUpAt mem)
  started : Q Dg.zero (H (rSaltAt mem) (rUpAt mem))
  all : OwnersTo H Q P mem inst pre (rPriorAt mem) (H Dg.zero (recordHead (rNumberAt mem))) (txStart H (rSaltAt mem) (rUpAt mem)) 0#64 0#64 false
    (ownsAt mem (rOwnersAt mem).1 (rOwnersAt mem).2.toNat) ret

def rightsContracts (H : Comp) (Q : Asked) (P : Permutation) : BookContracts rightsBook
  | 0, mem, _, _, cs, ret => cs.length = 8 ∧ RightsRun H Q P mem (dgAt cs 4) (dgAt cs 0) ret
  | 1, mem, a0, a1, cs, ret => stepContracts H Q 1 mem a0 a1 cs ret
  | 2, mem, a0, a1, cs, ret => stepContracts H Q 2 mem a0 a1 cs ret
  | 3, mem, p, n, cs, ret => cs.length = 23 ∧ (n ≠ 0#64 → (rRowsAt mem).2 ≠ 0#64 →
      OwnersTo H Q P mem (dgAt cs 4) (dgAt cs 16) (dgAt cs 0) (dgAt cs 8) (dgAt cs 12) (cs.getD 20 0#64) (cs.getD 21 0#64) ((cs.getD 22 0#64).getLsbD 0) (ownsAt mem p n.toNat) ret)
  | 4, mem, _, _, cs, ret => cs.length = 12 ∧ RightsEnd H Q mem (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) ret
  | 5, mem, p, n, cs, ret => cs.length = 5 ∧ (n ≠ 0#64 → ChainIn H Q (dgAt cs 0) (rightsOf (cs.getD 4 0#64) (rowsAt mem p n.toNat)) ∧
      recAt mem ret = chainFrom H (dgAt cs 0) (rightsOf (cs.getD 4 0#64) (rowsAt mem p n.toNat)))
  | _ + 6, mem, p, n, cs, ret => cs.length = 18 ∧ (n ≠ 0#64 → Small (cs.getD 17 0#64) →
      CellsTo H Q P mem (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (dgAt cs 12) (cs.getD 16 0#64) (cs.getD 17 0#64).toInt (rowsAt mem p n.toNat) ret)

/-! ## The step book's regions -/

theorem step_region_of_rights {src : SemSrc} (id : src.regionId = 1 ∨ src.regionId = 2) (calls : src.ops.all (callsOf (· == 9)) = true)
    (h : RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) src) : RegionSatisfiesContract rightsBook sponge (rightsContracts H Q P) src := by
  intro mem a0 a1 fuel cs rs hcs st log
  have key := h mem a0 a1 fuel cs rs hcs st fun qr m => ⟨(log qr m).1, fun c e ok => by
    have nine := evalSrc_calls src calls a0 a1 fuel cs rs qr m c e
    have nine : c.carry.length = 9 := by simpa using nine
    have h := (log qr m).2 c e ok
    generalize c.region.toNat = k at h ⊢
    match k, h with
    | 0, h => exact absurd (nine.symm.trans h.1) (by decide)
    | 1, h => exact h
    | 2, h => exact h
    | 3, h => exact absurd (nine.symm.trans h.1) (by decide)
    | 4, h => exact absurd (nine.symm.trans h.1) (by decide)
    | 5, h => exact absurd (nine.symm.trans h.1) (by decide)
    | _ + 6, h => exact absurd (nine.symm.trans h.1) (by decide)⟩
  rcases id with id | id <;> rw [id] at key ⊢ <;> exact key

/-! ## The key of a right -/

section
variable {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem oneBlockM_bwp (hp : IsPerm P sponge) {l : List (W .u64)} {zero : W .u64} (len : l.length = 17) (hl : ∀ w ∈ l, w.id < n) (hz : zero.id < n)
    (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (oneBlockM l zero) (fun o n' _ => n ≤ n' ∧ (o.length = 25 ∧ ∀ w ∈ o, w.id < n') ∧
      o.map (fun w => V w.id) = oneBlock P (l.map fun w => V w.id)) := by
  unfold oneBlockM
  refine (permW_bwp hp (by simp [len]) ?_).weaken ?_
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact hl w hw
    · rw [(List.mem_replicate.1 hw).2]; exact hz
  intro o _ _ _ ⟨h, ho, e⟩
  exact ⟨h, ho, by rw [e]; simp only [oneBlock, List.map_append, List.map_replicate, z]⟩

theorem rightVkM_bwp (hp : IsPerm P sponge) {home : DW} {kind zero : W .u64} (h₁ : home.Lt n) (h₂ : kind.id < n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (rightVkM home kind zero) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = rightVk P (home.v V) (V kind.id)) := by
  unfold rightVkM
  bstep c0 e0
  bstep c1 e1
  bstep pad e2
  bstep top e3
  refine SemBWP.step (spillM_bwp 24 40 (by wlt) (l := home.wires ++ [zero]) ?_) ?_
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (wires_lt h₁ _ hw) (by omega)
    · rw [List.mem_singleton.1 hw]; wlt
  intro a _ _ _ ⟨_, ⟨la, ba⟩, va⟩
  refine SemBWP.step (spillM_bwp 40 24 (by wlt) (l := [kind, pad]) (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> omega)) ?_
  intro b _ _ _ ⟨_, ⟨lb, bb⟩, vb⟩
  refine SemBWP.step (oneBlockM_bwp hp (by simp [la, lb, DW.wires]) ?_ (by wlt) z) ?_
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with ((((rfl | hw) | rfl) | hw) | ⟨_, rfl⟩) | rfl
    all_goals first
      | omega
      | exact Nat.lt_of_lt_of_le (ba _ hw) (by omega)
      | exact bb _ hw
  intro x _ _ _ ⟨_, ⟨lx, bx⟩, vx⟩
  bstep d0 f0
  bstep d1 f1
  bstep d2 f2
  bstep d3 f3
  bstep d4 f4
  bstep d5 f5
  refine SemBWP.step (spillM_bwp 32 32 (by wlt) (l := home.wires ++ [zero]) ?_) ?_
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact Nat.lt_of_lt_of_le (wires_lt h₁ _ hw) (by omega)
    · rw [List.mem_singleton.1 hw]; wlt
  intro e _ _ _ ⟨_, ⟨le_, be⟩, ve⟩
  refine SemBWP.step (spillM_bwp 48 16 (by wlt) (l := [kind, pad]) (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; rcases hw with rfl | rfl <;> omega)) ?_
  intro f _ _ _ ⟨_, ⟨lf, bf⟩, vf⟩
  refine SemBWP.step (oneBlockM_bwp hp (by simp [le_, lf, DW.wires]) ?_ (by wlt) z) ?_
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with ((((((rfl | rfl | rfl | rfl | rfl) | hw) | (rfl | rfl)) | hw) | ⟨_, rfl⟩) | rfl)
    all_goals first
      | omega
      | exact Nat.lt_of_lt_of_le (be _ hw) (by omega)
      | exact bf _ hw
  intro y _ _ _ ⟨_, ⟨ly, by_⟩, vy⟩
  have hx := headD_lt lx bx
  have hy := headD_lt ly by_
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  bstep i ei
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by wlt⟩, ?_⟩
  have ex := headD_v (V := V) lx
  have ey := headD_v (V := V) ly
  have v1 : (home.wires ++ [zero]).map (fun w => V w.id) = (home.v V).words ++ [0#64] := by simp [DW.wires, DW.v, Dg.words, z]
  have v2 : [kind, pad].map (fun w => V w.id) = [V kind.id, 0x1f#64] := by simp [e2]
  rw [v1, e1] at va
  rw [v2, z] at vb vf
  rw [v1, z] at ve
  have kx : x.map (fun w => V w.id) = oneBlock P (rightBlock₁ (home.v V) (V kind.id)) := by
    rw [vx]; congr 1
    simp only [rightBlock₁, List.map_append, List.map_cons, List.map_nil, List.map_replicate, va, vb, e0, e3, z]
    rfl
  have ky : y.map (fun w => V w.id) = oneBlock P (rightBlock₂ (home.v V) (V kind.id)) := by
    rw [vy]; congr 1
    simp only [rightBlock₂, List.map_append, List.map_cons, List.map_nil, List.map_replicate, ve, vf, f0, f1, f2, f3, f4, f5, e3, z]
    rfl
  rw [kx] at ex
  rw [ky] at ey
  rw [rightVk, ← ex, ← ey]
  simp only [DW.v, ei, e3]

end

/-! ## The small regions -/

theorem rightsEnd_region (hs : IsComp H Q sponge) : RegionSatisfiesContract rightsBook sponge (rightsContracts H Q P) rightsEndSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hi : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hn : DW.v V (dwAt 10) = dgAt cs 8 := Dg.ext (hvc 8 (by decide)) (hvc 9 (by decide)) (hvc 10 (by decide)) (hvc 11 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ rightsEndProg (fun r _ _ => cs.length = 12 ∧ RightsEnd H Q mem (dgAt cs 4) (dgAt cs 0) (dgAt cs 8) (V r.id))
  rw [← ha, ← hi, ← hn]
  unfold rightsEndProg
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  bstep zero h0
  bstep one h1
  bstep four h4
  bstep five h5
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro tx _ _ _ ⟨_, ⟨_, _, _, _⟩, e1⟩
  have e1 : tx.v V = recAt mem (V zero.id) := e1 rfl
  bstep sl e2
  bstep co e3
  bstep k t1
  bstep plain t2
  bfrag chainM_bwp hs _ (by dlt) (by dall) with key k1
  bfrag hashD_bwp hs (by dlt) (by dlt) with x k2
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, k3⟩
  have k3 := k3 rfl
  bfrag chainM_bwp hs _ (by dlt) (by dall) with y k4
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' k5
  bfrag allocD_bwp (by dlt) with root e4
  bstep c4 q4
  bstep c3 q3
  bstep c2 q2
  bstep c1 q1
  bstep c0 q0
  bstep ret kr
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  have slot' : V sl.1.id = rSlotAt mem := by rw [e2.1]; show (mem (V four.id)).1 = _; rw [h4]; rfl
  have count' : V co.1.id = rCountAt mem := by rw [e3.1]; show (mem (V five.id)).1 = _; rw [h5]; rfl
  have tx' : tx.v V = rTxAt mem := by rw [e1, h0]; rfl
  simp only [List.map_cons, List.map_nil, vz, dwv, t1, t2, h0] at k1
  have ek : key.v V = rightsHome H := k1.1
  rw [ek] at k2
  simp only [List.map_cons, List.map_nil, vz, dwv, tx', ek, t1, h0, h1, slot', count'] at k4
  have ey : y.v V = chain H (lastLeg H (rTxAt mem) (DW.v V (dwAt 6)) (rCountAt mem) (rSlotAt mem)) := k4.1
  rw [ey] at k5
  refine .pure fun _ _ _ => ⟨hcs, ?_, k2.2, k1.2, k4.2, k5.2, ?_, ?_⟩
  · rw [← k2.1, k3, tx']
  · rw [kr, ← k5.1]; exact e4
  · rw [kr, ← tx']
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr, q0, q1, q2, q3, q4, h0]
    rfl

theorem owner_carry {N : Nat} {a b c d e : DW} {i k s : W .u64} (ha : a.Lt N) (hb : b.Lt N) (hc : c.Lt N) (hd : d.Lt N) (he : e.Lt N) (hi : i.id < N) (hk : k.id < N) (hs : s.id < N) :
    ∀ w ∈ a.wires ++ b.wires ++ c.wires ++ d.wires ++ e.wires ++ [i, k, s], w.id < N := by
  intro w hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with ((((hw | hw) | hw) | hw) | hw) | rfl | rfl | rfl
  · exact wires_lt ha _ hw
  · exact wires_lt hb _ hw
  · exact wires_lt hc _ hw
  · exact wires_lt hd _ hw
  · exact wires_lt he _ hw
  · exact hi
  · exact hk
  · exact hs

theorem cell_carry {N : Nat} {a b c d : DW} {k s : W .u64} (ha : a.Lt N) (hb : b.Lt N) (hc : c.Lt N) (hd : d.Lt N) (hk : k.id < N) (hs : s.id < N) :
    ∀ w ∈ a.wires ++ b.wires ++ c.wires ++ d.wires ++ [k, s], w.id < N := by
  intro w hw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (((hw | hw) | hw) | hw) | rfl | rfl
  · exact wires_lt ha _ hw
  · exact wires_lt hb _ hw
  · exact wires_lt hc _ hw
  · exact wires_lt hd _ hw
  · exact hk
  · exact hs

theorem rightsEntry_region (hs : IsComp H Q sponge) : RegionSatisfiesContract rightsBook sponge (rightsContracts H Q P) rightsEntrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hi : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ rightsEntryProg (fun r _ _ => cs.length = 8 ∧ RightsRun H Q P mem (dgAt cs 4) (dgAt cs 0) (V r.id))
  rw [← ha, ← hi]
  unfold rightsEntryProg
  dsimp only
  bstep zero h0
  bstep two h2
  bstep three h3
  bstep four h4
  bstep six h6
  bstep eight h8
  bstep ten h10
  bstep x e1
  bstep y e2
  bstep v e3
  bfrag readD_bwp (by wlt) with up e5
  bfrag readD_bwp (by wlt) with prior e4
  bfrag readD_bwp (by wlt) with salt e6
  bstep u u1
  bstep u' u2
  bstep w w1
  bstep w' w2
  bstep tag t1
  bfrag hashD_bwp hs (by dlt) (by dlt) with head t2
  bfrag hashD_bwp hs (by dlt) (by dlt) with h t3
  bfrag hashD_bwp hs (by dlt) (by dlt) with names t4
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (owner_carry (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt))).weaken ?_
  intro r _ _ _ ⟨_, _, c, _⟩
  have c := c rfl rfl
  dsimp only at c
  have ex : V x.2.id = (rRowsAt mem).2 := by rw [e1.2]; show (mem (V two.id)).2 = _; rw [h2]; rfl
  have m0 : (rRowsAt mem).2 ≠ 0#64 := by rw [← ex]; exact ne_of_mask u1 u2
  have ey1 : V y.1.id = (rOwnersAt mem).1 := by rw [e2.1]; show (mem (V three.id)).1 = _; rw [h3]; rfl
  have ey2 : V y.2.id = (rOwnersAt mem).2 := by rw [e2.2]; show (mem (V three.id)).2 = _; rw [h3]; rfl
  have n0 : (rOwnersAt mem).2 ≠ 0#64 := by rw [← ey2]; exact ne_of_mask w1 w2
  have ev : V v.2.id = rNumberAt mem := by rw [e3.2]; show (mem (V four.id)).2 = _; rw [h4]; rfl
  have ep : prior.v V = rPriorAt mem := by rw [e4, h8]; rfl
  have eu : up.v V = rUpAt mem := by rw [e5, h6]; rfl
  have es : salt.v V = rSaltAt mem := by rw [e6, h10]; rfl
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  rw [vz] at t2 t4
  simp only [dwv, h0, t1, ev] at t2
  rw [es, eu] at t3
  rw [t3.1] at t4
  rw [h3, ey1, ey2] at c
  have c : OwnersTo H Q P mem (DW.v V (dwAt 6)) (DW.v V (dwAt 2)) (prior.v V) (head.v V) (names.v V) (V zero.id) (V zero.id) ((V zero.id).getLsbD 0)
      (ownsAt mem (rOwnersAt mem).1 (rOwnersAt mem).2.toNat) (V r.id) := c.2 n0 m0
  rw [h0, ep, t2.1, t4.1] at c
  exact ⟨hcs, m0, n0, t2.2, t3.2, t4.2, c⟩

set_option maxHeartbeats 1000000 in
/-- **The changes of an owner.** -/
theorem vector_region (hs : IsComp H Q sponge) : RegionSatisfiesContract rightsBook sponge (rightsContracts H Q P) vectorSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have hv : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have hi : V 6 = cs.getD 4 0#64 := hvc 4 (by decide)
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ vectorProg (fun r _ _ => cs.length = 5 ∧ (a1 ≠ 0#64 →
    ChainIn H Q (dgAt cs 0) (rightsOf (cs.getD 4 0#64) (rowsAt mem a0 a1.toNat)) ∧
      recAt mem (V r.id) = chainFrom H (dgAt cs 0) (rightsOf (cs.getD 4 0#64) (rowsAt mem a0 a1.toNat))))
  rw [← hv, ← hi]
  unfold vectorProg
  dsimp only [W.fromHashPtr]
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro i _ _ _ ⟨_, _, _, _, h3⟩
  (try dsimp only)
  bstep zero h0
  bstep one h5
  bfrag readD_bwp (by wlt) with home i1
  bstep p₁ i2
  bstep x i3
  bstep p₂ i4
  bstep y i5
  bstep p₃ i6
  bstep u i7
  bstep d i8
  bfrag chainM_bwp hs _ (by dlt) (by dall) with w w1
  bstep own w2
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro v' _ _ _ ⟨_, hv', w3⟩
  bstep n' i9
  bstep more m1
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  bstep self r1
  bstep p' r2
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    have hv' := hv'
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain ⟨_, _, _, _⟩ := hv'
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
  intro r _ _ _ ⟨_, _, c1, _⟩
  bstep done m2
  refine bwp_withGuard_bind (by wlt) fun g₃ _ _ _ _ => ?_
  refine (allocD_bwp (by dlt)).weaken ?_
  intro e _ _ _ ⟨_, _, f1⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro out _ _ _ ⟨_, _, _, o1⟩
  refine ⟨hcs, fun z => ?_⟩
  have h1 : V p.id = a0 := h1.2.trans e0
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V i.id = V 6 := by assumption
  obtain ⟨j, hj, hj'⟩ := step_down z
  rw [h2, h5] at i9
  rw [← i9] at hj'
  rw [hj]
  let R := rowAt mem a0
  have rh : home.v V = R.home := by rw [i1, h1]; rfl
  have rk : V x.1.id = R.kind := by rw [i3.1]; show (mem (V p₁.id)).1 = _; rw [i2, h1]; rfl
  have rb : V x.2.id = R.before := by rw [i3.2]; show (mem (V p₁.id)).2 = _; rw [i2, h1]; rfl
  have ra : V y.1.id = R.after := by rw [i5.1]; show (mem (V p₂.id)).1 = _; rw [i4, h1]; rfl
  have rw_ : V u.1.id = R.who := by rw [i7.1]; show (mem (V p₃.id)).1 = _; rw [i6, h1]; rfl
  have rd : V d.id = R.units := by rw [i8, ra, rb]; rfl
  simp only [List.map_cons, List.map_nil, dwv, rh, rk, rd, h0] at w1
  rw [w2, maskOf_getLsbD_zero, rw_, h3] at w3
  -- The digest with this cell, if it is the owner's.
  have one_ : ChainIn H Q (DW.v V (dwAt 2)) (rightsOf (V 6) [R]) ∧ v'.v V = chainFrom H (DW.v V (dwAt 2)) (rightsOf (V 6) [R]) := by
    by_cases own_ : R.who = V 6
    · simp only [rightsOf, List.flatMap_cons, List.flatMap_nil, own_, ite_true, List.append_nil]
      rw [w3]; simp only [own_, decide_true, ite_true]
      exact ⟨w1.2, w1.1⟩
    · simp only [rightsOf, List.flatMap_cons, List.flatMap_nil, own_, ite_false, List.append_nil]
      rw [w3]; simp only [own_, decide_false]
      exact ⟨trivial, rfl⟩
  have cons_ : rightsOf (V 6) (rowsAt mem a0 (j + 1)) = rightsOf (V 6) [R] ++ rightsOf (V 6) (rowsAt mem (a0 + 6#64) j) := by
    simp [rightsOf, rowsAt, R]
  rw [cons_, ChainIn.append, chainFrom_append, ← one_.2]
  have tail : ChainIn H Q (v'.v V) (rightsOf (V 6) (rowsAt mem (a0 + 6#64) j)) ∧
      recAt mem (V out.id) = chainFrom H (v'.v V) (rightsOf (V 6) (rowsAt mem (a0 + 6#64) j)) := by
    by_cases z' : V n'.id = 0#64
    · have off : (V more.id).getLsbD 0 = false := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have on : (V done.id).getLsbD 0 = true := by rw [m2, m1, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z']
      have j0 : j = 0 := by rw [← hj', z']; rfl
      subst j0
      refine ⟨trivial, ?_⟩
      rw [o1, off]
      exact f1 (by rw [on]; rfl)
    · have on : (V more.id).getLsbD 0 = true := by rw [m1, maskOf_getLsbD_zero]; simp [z']
      have c := c1 (by rw [on]; rfl) rfl
      dsimp only at c
      rw [r1, r2, h1] at c
      have c := c.2 z'
      rw [hj'] at c
      rw [o1, on]
      have c : ChainIn H Q (v'.v V) (rightsOf (V i.id) (rowsAt mem (a0 + 6#64) j)) ∧
        recAt mem (V r.id) = chainFrom H (v'.v V) (rightsOf (V i.id) (rowsAt mem (a0 + 6#64) j)) := c
      rw [h3] at c
      exact c
  exact ⟨⟨one_.1, tail.1⟩, tail.2⟩

#assert_std_axioms step_region_of_rights rightVkM_bwp rightsEnd_region rightsEntry_region vector_region

end PanZk.Zkvm.SolanaSquared.Book
