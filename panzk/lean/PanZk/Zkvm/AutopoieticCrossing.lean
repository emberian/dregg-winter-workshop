-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AutopoieticSound
import PanZk.Zkvm.VenueFlowCrossing

/-! Identify the two signed public outputs under a physical interpretation
of the committed reserves and the three fee pots. Endowment and LP income
can be in either asset. Transferring between them changes neither total.
The balance interpretation and the pot transition are explicit premises;
`sound_balances` establishes `balances` for cells 60 and 62 directly from
an accepted run of `Autopoietic.book`. -/
namespace PanZk.Zkvm.GeneralVenueBook.Autopoietic
open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book VenueFlowCrossing

set_option autoImplicit false
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel}
  {r : SRec} {p q : Pots} {cash tokens n : Nat}

abbrev balances (m : Heap) (i cash tokens : Nat) (p : Pots) : Prop :=
  (recAt m (w64 i)).a = w64 (cash + p.all) ∧ (recAt m (w64 i)).b = w64 tokens

def returned (H : Comp) (m : Heap) (r : SRec) (money goods : Word) : Prop :=
  Paid m r.ret (chainFrom H (dgAt r.carry 4) (opening m 28 42 62)) (recAt m (w64 36)).a money goods

theorem difference {a b c : Nat} (h : a = b + c) : w64 a - w64 b = w64 c := by
  rw [h]
  unfold w64
  rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

theorem reverse_difference {a b c : Nat} (h : a = b + c) : w64 b - w64 a = - w64 c := by
  rw [← difference h]
  rw [BitVec.neg_sub, BitVec.add_comm, BitVec.add_neg_eq_sub]

/-- Orders sell n units of the base asset. After the fee split, only
the net proceeds leave as lamports. -/
theorem sale_outputs (hs : IsComp H Q sponge) (run : BookSem book mem sponge r)
    (start : r.region = 0#64) (ok : r.status = 0#64) {x : Sale} (split : p.after x.s = some q)
    (old : balances mem 60 (cash + x.raw) tokens p)
    (now : balances mem 62 cash (tokens + n) q) :
    returned H mem r (- w64 x.paid) (w64 n) := by
  have pay := (sound hs run start ok).2.2.2.2
  have fee := fee_is_somebodys split
  have sold := sale_paid x
  have eq : cash + x.raw + p.all = cash + q.all + x.paid := by omega
  rw [old.1,old.2,now.1,now.2,reverse_difference eq,difference (b := tokens) (c := n) rfl] at pay
  exact pay

/-- Orders buy n units of the base asset. The amount taken includes
the three fee credits and excludes the keeper rebate. -/
theorem purchase_outputs (hs : IsComp H Q sponge) (run : BookSem book mem sponge r)
    (start : r.region = 0#64) (ok : r.status = 0#64) {x : Purchase} (split : p.after x.s = some q)
    (old : balances mem 60 cash (tokens + n) p)
    (now : balances mem 62 (cash + x.raw) tokens q) :
    returned H mem r (w64 x.gave) (- w64 n) := by
  have pay := (sound hs run start ok).2.2.2.2
  have fee := fee_is_somebodys split
  have bought := purchase_gave x
  have eq : cash + x.raw + q.all = cash + p.all + x.gave := by omega
  rw [old.1,old.2,now.1,now.2,difference eq,reverse_difference (b := tokens) (c := n) rfl] at pay
  exact pay

/-! ## Establishing `balances` from `Autopoietic.book`'s `audit` region -/

/-- The three fee pots decoded from heap cell `at_ + 4` (`feePot = a`, `bounty = d`, `keeperPot = c`). -/
def potsOf (m : Heap) (at_ : Nat) : Pots :=
  let p := recAt m (w64 (at_ + 4))
  ⟨p.a.toNat, p.d.toNat, p.c.toNat⟩

/-- The non-pot cash total decoded from heap cells `8`, `at_`, `at_ + 2`, `at_ + 4`. -/
def cashOf (m : Heap) (at_ : Nat) : Nat :=
  let t := recAt m (w64 8)
  let v := recAt m (w64 at_)
  let e := recAt m (w64 (at_ + 2))
  let p := recAt m (w64 (at_ + 4))
  v.d.toNat + if t.c = 0#64 then e.c.toNat + p.b.toNat else 0

/-- The token total decoded from heap cells `8`, `at_`, `at_ + 2`, `at_ + 4`. -/
def tokensOf (m : Heap) (at_ : Nat) : Nat :=
  let t := recAt m (w64 8)
  let v := recAt m (w64 at_)
  let e := recAt m (w64 (at_ + 2))
  let p := recAt m (w64 (at_ + 4))
  v.c.toNat * t.b.toNat + if t.c = 0#64 then 0 else e.c.toNat + p.b.toNat

section BalanceBwp

variable {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {m : Nat} {es : ESt}

private theorem plus_bwp {a b : U} (ha : a.id < m) (hb : b.id < m) :
    SemBWP mem sponge CallOk V g true m es (plus a b)
      (fun c m' _ => m ≤ m' ∧ c.id < m' ∧ V c.id = V a.id + V b.id) := by
  unfold plus
  bstep c hc
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, _⟩
  exact .pure fun _ _ _ => ⟨by omega, by wlt, hc⟩

private theorem product_bwp {a b : U} (ha : a.id < m) (hb : b.id < m) :
    SemBWP mem sponge CallOk V g true m es (product a b)
      (fun c m' _ => m ≤ m' ∧ c.id < m' ∧ V c.id = w64 ((V a.id).toNat * (V b.id).toNat)) := by
  unfold product lit
  refine (SemBWP.of_semWP (ProofFission.Book.wp_mulW ha hb)).step ?_
  intro p _ _ _ ⟨_, ⟨_, _⟩, hp1, _⟩
  bstep _z _hz
  bstep _u _hu
  exact .pure fun _ _ _ => ⟨by omega, by wlt, hp1⟩

set_option maxHeartbeats 2000000 in
theorem balance_bwp (at_ idx : Nat) {totals : DW} (htot : totals.Lt m)
    (heq : totals.v V = recAt mem (w64 idx)) :
    SemBWP mem sponge CallOk V g true m es (balance at_ totals)
      (fun _ m' _ => m ≤ m' ∧ balances mem idx (cashOf mem at_) (tokensOf mem at_) (potsOf mem at_)) := by
  unfold balance lit
  refine (atD_bwp 8).step ?_
  intro t _ _ _ ⟨_, ⟨_, _, _, _⟩, ht⟩
  refine (atD_bwp at_).step ?_
  intro v _ _ _ ⟨_, ⟨_, _, _, _⟩, hv⟩
  refine (atD_bwp (at_ + 2)).step ?_
  intro e _ _ _ ⟨_, ⟨_, _, _, _⟩, he⟩
  refine (atD_bwp (at_ + 4)).step ?_
  intro p _ _ _ ⟨_, ⟨_, _, _, _⟩, hp⟩
  bstep z hz
  bstep nat_ hnat
  refine (plus_bwp (by wlt) (by wlt)).step ?_
  intro rew _ _ _ ⟨_, _, hrew⟩
  refine (plus_bwp (by wlt) (by wlt)).step ?_
  intro q1 _ _ _ ⟨_, _, hq1⟩
  refine (plus_bwp (by wlt) (by wlt)).step ?_
  intro q2 _ _ _ ⟨_, _, hq2⟩
  refine (plus_bwp (by wlt) (by wlt)).step ?_
  intro quote _ _ _ ⟨_, _, hquote⟩
  refine (product_bwp (by wlt) (by wlt)).step ?_
  intro base _ _ _ ⟨_, _, hbase⟩
  bstep mx1 hmx1
  refine (plus_bwp (by wlt) (by wlt)).step ?_
  intro cashW _ _ _ ⟨_, _, hcash⟩
  bstep mx2 hmx2
  refine (plus_bwp (by wlt) (by wlt)).step ?_
  intro tokW _ _ _ ⟨_, _, htok⟩
  refine (amountM_bwp (by wlt)).step ?_
  intro _ _ _ _ ⟨_, _⟩
  refine (amountM_bwp (by wlt)).step ?_
  intro _ _ _ _ ⟨_, _⟩
  refine (sameD_bwp (htot.mono (by omega)) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, hsame⟩
  have hsame := hsame rfl
  rw [heq] at hsame
  have hca : (recAt mem (w64 idx)).a = V cashW.id := congrArg Dg.a hsame
  have htb : (recAt mem (w64 idx)).b = V tokW.id := congrArg Dg.b hsame
  have hta : V t.c.id = (recAt mem (w64 8)).c := congrArg Dg.c ht
  have htb' : V t.b.id = (recAt mem (w64 8)).b := congrArg Dg.b ht
  have hvc : V v.c.id = (recAt mem (w64 at_)).c := congrArg Dg.c hv
  have hvd : V v.d.id = (recAt mem (w64 at_)).d := congrArg Dg.d hv
  have hec : V e.c.id = (recAt mem (w64 (at_ + 2))).c := congrArg Dg.c he
  have hpa : V p.a.id = (recAt mem (w64 (at_ + 4))).a := congrArg Dg.a hp
  have hpb : V p.b.id = (recAt mem (w64 (at_ + 4))).b := congrArg Dg.b hp
  have hpc : V p.c.id = (recAt mem (w64 (at_ + 4))).c := congrArg Dg.c hp
  have hpd : V p.d.id = (recAt mem (w64 (at_ + 4))).d := congrArg Dg.d hp
  have hbit : (V nat_.id).getLsbD 0 = decide ((recAt mem (w64 8)).c = 0#64) := by
    rw [hnat, maskOf_getLsbD_zero, hta, hz]
    rfl
  refine ⟨by omega, ?_, ?_⟩
  · rw [hca, hcash, hquote, hq1, hq2, hmx1, hbit, hrew, hz, hvd, hpa, hpc, hpd, hec, hpb]
    unfold cashOf potsOf Pots.all w64
    dsimp only
    by_cases hc0 : (recAt mem 8#64).c = 0#64
    · simp only [hc0, decide_true, ite_true]
      rw [show ((recAt mem (BitVec.ofNat 64 at_)).d.toNat +
          ((recAt mem (BitVec.ofNat 64 (at_ + 2))).c.toNat + (recAt mem (BitVec.ofNat 64 (at_ + 4))).b.toNat)) +
          ((recAt mem (BitVec.ofNat 64 (at_ + 4))).a.toNat + (recAt mem (BitVec.ofNat 64 (at_ + 4))).d.toNat +
            (recAt mem (BitVec.ofNat 64 (at_ + 4))).c.toNat) =
          (((recAt mem (BitVec.ofNat 64 at_)).d.toNat + (recAt mem (BitVec.ofNat 64 (at_ + 4))).a.toNat) +
            ((recAt mem (BitVec.ofNat 64 (at_ + 4))).c.toNat + (recAt mem (BitVec.ofNat 64 (at_ + 4))).d.toNat)) +
            ((recAt mem (BitVec.ofNat 64 (at_ + 2))).c.toNat + (recAt mem (BitVec.ofNat 64 (at_ + 4))).b.toNat) by omega]
      simp only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · simp only [hc0, decide_false, Bool.false_eq_true, ite_false, BitVec.add_zero]
      rw [show ((recAt mem (BitVec.ofNat 64 at_)).d.toNat + 0) +
          ((recAt mem (BitVec.ofNat 64 (at_ + 4))).a.toNat + (recAt mem (BitVec.ofNat 64 (at_ + 4))).d.toNat +
            (recAt mem (BitVec.ofNat 64 (at_ + 4))).c.toNat) =
          ((recAt mem (BitVec.ofNat 64 at_)).d.toNat + (recAt mem (BitVec.ofNat 64 (at_ + 4))).a.toNat) +
            ((recAt mem (BitVec.ofNat 64 (at_ + 4))).c.toNat + (recAt mem (BitVec.ofNat 64 (at_ + 4))).d.toNat) by omega]
      simp only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [htb, htok, hbase, hmx2, hbit, hrew, hz, hvc, htb', hec, hpb]
    unfold tokensOf w64
    dsimp only
    by_cases hc0 : (recAt mem 8#64).c = 0#64
    · simp only [hc0, decide_true, ite_true, Nat.add_zero, BitVec.add_zero]
    · simp only [hc0, decide_false, Bool.false_eq_true, ite_false,
        BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

set_option maxHeartbeats 4000000 in
theorem audit_bwp_balances :
    SemBWP mem sponge CallOk V g true m es audit
      (fun _ _ _ =>
        balances mem 60 (cashOf mem 18) (tokensOf mem 18) (potsOf mem 18) ∧
        balances mem 62 (cashOf mem 28) (tokensOf mem 28) (potsOf mem 28)) := by
  unfold audit lit
  bstep _z _hz
  refine (atD_bwp 8).step ?_
  intro _t _ _ _ ⟨_, ⟨_, _, _, _⟩, _⟩
  refine (atD_bwp 10).step ?_
  intro _cfg _ _ _ ⟨_, ⟨_, _, _, _⟩, _⟩
  refine (atD_bwp 12).step ?_
  intro _budget _ _ _ ⟨_, ⟨_, _, _, _⟩, _⟩
  refine (atD_bwp 14).step ?_
  intro _keeper _ _ _ ⟨_, ⟨_, _, _, _⟩, _⟩
  refine (atD_bwp 44).step ?_
  intro _a _ _ _ ⟨_, ⟨_, _, _, _⟩, _⟩
  bstep _c1 _h1
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, _⟩
  bstep _c2 _h2
  bstep _c3 _h3
  bstep _c4 _h4
  bstep _c5 _h5
  bstep _c6 _h6
  bstep _c7 _h7
  bstep _c8 _h8
  bstep _c9 _h9
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, _⟩
  bstep _c10 _h10
  bstep _c11 _h11
  bstep _c12 _h12
  refine (plus_bwp (by wlt) (by wlt)).step ?_
  intro _ _ _ _ ⟨_, _, _⟩
  bstep _c13 _h13
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, _⟩
  bstep _c14 _h14
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, _⟩
  refine (atD_bwp 60).step ?_
  intro t60 _ _ _ ⟨_, ht60, h60⟩
  refine (balance_bwp 18 60 ht60 h60).step ?_
  intro _ _ _ _ ⟨_, hb18⟩
  refine (atD_bwp 62).step ?_
  intro t62 _ _ _ ⟨_, ht62, h62⟩
  refine (balance_bwp 28 62 ht62 h62).step ?_
  intro _ _ _ _ ⟨_, hb28⟩
  exact ⟨fun _ _ _ _ _ _ => ⟨hb18, hb28⟩⟩

end BalanceBwp

private theorem auditId {src : SemSrc} (member : src ∈ book.srcs) (id : BitVec.ofNat 64 src.regionId = 1#64) :
    src = region 1 4 "audit" audit := by
  simp only [book, program, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : BitVec.ofNat 64 0 ≠ 1#64) id)
  · rfl
  · exact False.elim ((by decide : BitVec.ofNat 64 2 ≠ 1#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 3 ≠ 1#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 4 ≠ 1#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 5 ≠ 1#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 6 ≠ 1#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 7 ≠ 1#64) id)
  · exact False.elim ((by decide : BitVec.ofNat 64 8 ≠ 1#64) id)

/-- An accepted run of `Autopoietic.book` from entry region `0` (which runs `audit` on region `1`)
establishes `balances` for both the old (`60`) and new (`62`) committed balance sheets. -/
theorem sound_balances (hs : IsComp H Q sponge) {r : SRec} (run : BookSem book mem sponge r)
    (start : r.region = 0#64) (ok : r.status = 0#64) :
    balances mem 60 (cashOf mem 18) (tokensOf mem 18) (potsOf mem 18) ∧
    balances mem 62 (cashOf mem 28) (tokensOf mem 28) (potsOf mem 28) := by
  obtain ⟨fuel, _, _, auditRun⟩ := (sound hs run start ok).1
  cases auditRun with
  | mk _ calls did children =>
    obtain ⟨src, member, id, len, rs, _, _, status, logs, replies⟩ := did
    have atAudit := auditId member id
    subst src
    change (dgAt r.carry 4).words.length = 4 at len
    unfold region at status logs replies
    rw [← SemM.regionC_eq_regionCF] at status logs replies
    exact (SemM.evalSrcC_wp 1 "audit" 1 4 audit 0#64 0#64 fuel (dgAt r.carry 4).words len rs
      (fun _ lg => (∀ qr ∈ lg, EnvLogOk mem sponge (BookSem book mem sponge) qr) →
        balances mem 60 (cashOf mem 18) (tokensOf mem 18) (potsOf mem 18) ∧
        balances mem 62 (cashOf mem 28) (tokensOf mem 28) (potsOf mem 28))
      (fun v e _ _ _ _ => ⟨fun hl hg hv ag st lg => audit_bwp_balances.hold hl hg hv ag st lg⟩)
      status).2 fun qr h => ⟨replies qr h, fun c hc => children c (by
        rw [← logs]; exact List.mem_filterMap.mpr ⟨qr, h, hc⟩)⟩

#assert_std_axioms sale_outputs purchase_outputs balance_bwp audit_bwp_balances sound_balances
end PanZk.Zkvm.GeneralVenueBook.Autopoietic
