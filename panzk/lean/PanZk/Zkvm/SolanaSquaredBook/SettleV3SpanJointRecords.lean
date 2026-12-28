-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettleV3SpanJointPadding

/-! A successful execution supplies both checked headers, the changed
accounts loop and the padded sponge run on the very same bytes. -/

namespace PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook (spongeC arrBytes)
open PanZk.WitnessedCall.Quorum (padWith)

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {sp : SpongeRel} {mem : Heap} {C : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

private theorem header_bwp (hs : IsComp H Q sp) {root acc done reg counts sums : DW} {zero : Wire}
    (hr : root.Lt n) (ha : acc.Lt n) (hd : done.Lt n) (hg : reg.Lt n) (hc : counts.Lt n)
    (hm : sums.Lt n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sp C V g true n es (headerM root acc done reg counts sums zero)
      (fun _ m _ => n ≤ m ∧ Keep.Header H Q (root.v V) (acc.v V) (done.v V) (reg.v V) (counts.v V) (sums.v V)) := by
  unfold headerM
  dsimp only
  bfrag chainM_bwp hs _ (by dlt) (by dall) with a h1
  bfrag chainM_bwp hs _ (by dlt) (by dall) with b h2
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, h3⟩
  simp only [List.map_cons, List.map_nil, dw0 z] at h1 h2
  rw [h1.1] at h2
  exact ⟨by omega, h1.2, h2.2, (h3 rfl).symm.trans h2.1⟩

private theorem before_bwp (hs : IsComp H Q sp) {pre : DW} {zero : Wire}
    (hr : pre.Lt n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sp C V g true n es (beforeM pre zero) (fun o m _ =>
      n ≤ m ∧ (o.1.Lt m ∧ o.2.id < m) ∧ o.1.v V = recAt mem 0#64 ∧ V o.2.id = (mem 7#64).1 ∧
      ∃ d r fees sums, Keep.Header H Q (pre.v V) (o.1.v V) d r ⟨fees, V o.2.id, 0, 0⟩ sums) := by
  unfold beforeM
  bfrag readD_bwp (by wlt) with a acc
  bstep p2 e2
  bfrag readD_bwp (by wlt) with d done
  bstep p4 e4
  bfrag readD_bwp (by wlt) with r reg
  bstep p6 e6
  bstep x ex
  bstep p7 e7
  bstep y ey
  bstep p8 e8
  bstep b eb
  refine (header_bwp hs (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) z).step ?_
  intro _ _ _ _ ⟨_, header⟩
  simp only [dwv, z] at header
  rw [z] at acc
  dsimp only [W.toConsPtr] at ey
  rw [e7] at ey
  exact .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt⟩, acc, ey.1, _, _, _, _, header⟩

private theorem after_bwp (hs : IsComp H Q sp) {post acc : DW} {p zero : Wire}
    (hr : post.Lt n) (ha : acc.Lt n) (hp : p.id < n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sp C V g true n es (afterM post acc p zero) (fun _ m _ =>
      n ≤ m ∧ (V p.id).toNat % 2 = 0 ∧ Keep.Header H Q (post.v V) (acc.v V)
        (recAt mem (V p.id)) (recAt mem (V p.id + 2#64))
        (recAt mem (V p.id + 4#64)) (recAt mem (V p.id + 6#64))) := by
  unfold afterM
  bstep odd ho
  bstep even he
  bstep check ok
  bfrag readD_bwp (by wlt) with d done
  bstep p2 e2
  bfrag readD_bwp (by wlt) with r reg
  bstep p4 e4
  bfrag readD_bwp (by wlt) with c counts
  bstep p6 e6
  bfrag readD_bwp (by wlt) with m sums
  refine (header_bwp hs (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) z).weaken ?_
  intro _ _ _ _ ⟨le, header⟩
  rw [done, reg, counts, sums, e2, e4, e6] at header
  refine ⟨by omega, ?_, header⟩
  rw [he, ho, maskOf_not_eq, maskOf_getLsbD_zero, DirectoryWebChild.bit0_nat] at ok
  have ne : (V p.id).toNat % 2 ≠ 1 := by simpa using ok
  omega

private theorem flags_offset (w : Word) : (w <<< 3) + (w <<< 2) = w64 (12 * w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, w64, BitVec.toNat_ofNat]
  omega

variable {bk : SemBook} {K : BookContracts bk}

private theorem updates_bwp (at22 : K 22 = Keep.runC H Q) {a b : DW} {p count witness zero : Wire}
    (ha : a.Lt n) (hb : b.Lt n) (hp : p.id < n) (hc : count.id < n)
    (hw : witness.id < n) (hz : zero.id < n) (z : V zero.id = 0#64) (before : a.v V = recAt mem 0#64) :
    SemBWP mem sp (ContractCallOk K mem) V g true n es (updatesM a b p count witness zero)
      (fun _ m _ => n ≤ m ∧ Keep.Updated H Q mem (V p.id) (V count.id) (a.v V) (b.v V)) := by
  unfold updatesM
  bstep start h1
  bstep x h2
  bstep y h3
  bstep size h4
  bstep flags h5
  bstep run hr
  bstep more hm
  refine bwp_withGuard_bind (by wlt) fun _ _ _ _ _ => ?_
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).weaken ?_
  · intro w hw
    obtain ⟨_, _, _, _⟩ := ha
    simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wlt
  intro ptr _ _ _ ⟨_, _, call, _⟩
  bstep last h6
  bfrag readD_bwp (by wlt) with actual h7
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, h8⟩
  have endAt := h7.symm.trans (h8 rfl)
  rw [h6, hm, maskOf_getLsbD_zero] at endAt
  refine ⟨by omega, ?_⟩
  unfold Keep.Updated
  split
  · rename_i empty
    simpa [empty, z, before] using endAt
  · rename_i nz
    have on : (true && (V more.id).getLsbD 0) = true := by
      rw [hm, maskOf_getLsbD_zero]; simp [nz]
    have sub := call on rfl
    dsimp only at sub
    have sz : V size.id = w64 (12 * (V count.id).toNat) := by
      rw [h4, h2, h3]; exact flags_offset _
    rw [hr, show (22#64).toNat = 22 from rfl, at22] at sub
    simp only [List.map_append, List.map_cons, List.map_nil, z, h5, h1, sz] at sub
    refine ⟨V witness.id, V ptr.id, sub, ?_⟩
    simpa [nz] using endAt

private theorem stride (blocks : Word) (pos : 0 < blocks.toNat) :
    let i := blocks - 1#64
    (i <<< 3) + (i <<< 1) + i = w64 (11 * (blocks.toNat - 1)) := by
  intro i
  have index : i.toNat = blocks.toNat - 1 := by
    unfold i
    have h : 1#64 ≤ blocks := by change 1 ≤ blocks.toNat; exact pos
    exact BitVec.toNat_sub_of_le h
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, index, w64, BitVec.toNat_ofNat]
  omega

private theorem absorb_bwp (at23 : K 23 = spongeC) {p blocks out zero : Wire}
    (hp : p.id < n) (hb : blocks.id < n) (ho : out.id < n) (hz : zero.id < n)
    (z : V zero.id = 0#64) (pos : 0 < (V blocks.id).toNat) :
    SemBWP mem sp (ContractCallOk K mem) V g true n es (absorbM p blocks out zero)
      (fun d m _ => n ≤ m ∧ d.Lt m ∧ (∃ ret, spongeC mem (V p.id) (V blocks.id) (Keep.carry (V out.id)) ret) ∧
        d.v V = pairAt mem (V out.id + w64 (11 * ((V blocks.id).toNat - 1)))) := by
  unfold absorbM
  bstep all ha
  bstep region hr
  refine (bwp_callW (by wlt) (by wlt) (by wlt) ?_).step ?_
  · intro w hw
    simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨_, rfl⟩ | rfl | rfl | rfl <;> wlt
  intro ret _ _ _ ⟨_, _, call, _⟩
  bstep one h1
  bstep i hi
  bstep x hx
  bstep y hy
  bstep ten ht
  bstep off hf
  bstep last hl
  refine (sv3d_readPair_bwp (by wlt)).weaken ?_
  intro d _ _ _ ⟨_, hd, v⟩
  have sub := call rfl rfl
  dsimp only at sub
  rw [hr, show (23#64).toNat = 23 from rfl, at23] at sub
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, z, ha] at sub
  refine ⟨by omega, hd, ⟨_, sub⟩, ?_⟩
  rw [v rfl, hl, hf, ht, hx, hy, hi, h1]
  exact congrArg (fun j => pairAt mem (V out.id + j)) (stride _ pos)

/-- Keep the concrete input slice and length so a receiver can also
decode it. The result pointer of the sponge is deliberately irrelevant. -/
def RecordRun (H : Comp) (Q : Asked) (mem : Heap) (ext : Word)
    (pre post digest : Dg) (cursor : Word) : Prop :=
  let p := (mem ext).1
  let count := (mem ext).2
  let out := (mem (ext + 1#64)).2
  let blocks := (mem (ext + 3#64)).1
  cursor = (mem 7#64).1 ∧ p.toNat % 2 = 0 ∧
  ∃ a b d r fees sums ret,
    Keep.Header H Q pre a d r ⟨fees, cursor, 0, 0⟩ sums ∧
    Keep.Header H Q post b (recAt mem p) (recAt mem (p + 2#64)) (recAt mem (p + 4#64)) (recAt mem (p + 6#64)) ∧
    Keep.Updated H Q mem p count a b ∧ spongeC mem p blocks (Keep.carry out) ret ∧
    (128 + 193 * count.toNat) / 136 + 1 = blocks.toNat ∧
    arrBytes mem p (136 * blocks.toNat) = padWith 1 136 (arrBytes mem p (128 + 193 * count.toNat)) ∧
    digest = pairAt mem (out + w64 (11 * (blocks.toNat - 1)))

theorem recordsM_bwp (hs : IsComp H Q sp) (at22 : K 22 = Keep.runC H Q)
    (at23 : K 23 = spongeC) (at25 : K 25 = padC) {pre post : DW} {ext zero : Wire}
    (hp : pre.Lt n) (hq : post.Lt n) (he : ext.id < n) (hz : zero.id < n) (z : V zero.id = 0#64) :
    SemBWP mem sp (ContractCallOk K mem) V g true n es (recordsM pre post ext zero)
      (fun o m _ => n ≤ m ∧ (o.1.Lt m ∧ o.2.id < m) ∧
        RecordRun H Q mem (V ext.id) (pre.v V) (post.v V) (o.1.v V) (V o.2.id)) := by
  unfold recordsM
  bstep pn e0
  bstep p1 h1
  bstep wo e1
  bstep p3 h3
  bstep bl e3
  refine (paddingM_bwp at25 (by wlt) (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, size, padding⟩
  refine (before_bwp hs (by dlt) (by wlt) z).step ?_
  intro ⟨a, cursor⟩ _ _ _ ⟨_, ⟨ha, hc⟩, old, inbox, d, r, fees, sums, first⟩
  dsimp only at ha hc old inbox first ⊢
  bfrag readD_bwp (by wlt) with b hb
  refine (after_bwp hs (by dlt) (by dlt) (by wlt) (by wlt) z).step ?_
  intro _ _ _ _ ⟨_, even, last⟩
  refine (updates_bwp at22 (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) z old).step ?_
  intro _ _ _ _ ⟨_, updated⟩
  refine (absorb_bwp at23 (by wlt) (by wlt) (by wlt) (by wlt) z (by omega)).step ?_
  intro digest _ _ _ ⟨_, hd, ⟨ret, hash⟩, got⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨hd, by wlt⟩, ?_⟩
  dsimp only [W.toConsPtr] at e0 e1 e3
  rw [h1] at e1
  rw [h3] at e3
  unfold RecordRun
  dsimp only
  rw [← e0.1, ← e0.2, ← e1.2, ← e3.1]
  exact ⟨inbox, even, _, _, _, _, _, _, ret, first, last, updated, hash, size, padding, got⟩

#assert_std_axioms recordsM_bwp

end PanZk.Zkvm.SolanaSquared.Book.SpanHistory.Joint.Caller
