-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AutopoieticSound
import PanZk.Zkvm.GeneralVenueQ62
import PanZk.Zkvm.PartitionRightsSound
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

section Physical
open ProofFission.Book (wp_mulW low high)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

variable {V : Nat → Word} {g : W .mask} {N : Nat} {es : ESt} {CallOk : SRec → Prop}

theorem checkedProduct {a b : U} (ha : a.id < N) (hb : b.id < N) :
    SemBWP mem sponge CallOk V g true N es (product a b)
      (fun x n' _ => N ≤ n' ∧ x.id < n' ∧ (V x.id).toNat = (V a.id).toNat * (V b.id).toNat) := by
  unfold product lit
  refine (SemBWP.of_semWP (wp_mulW ha hb)).step ?_
  intro w _ _ _ ⟨_,⟨_,_⟩,lo,hi⟩
  bstep z hz
  bstep _check good
  refine .pure fun _ _ _ => ⟨by omega, by omega, ?_⟩
  rw [hi,hz] at good
  rw [lo,← Margin.product,good]
  simp [Margin.join,w64]

def lockedCash (m : Heap) (base : Nat) : Nat :=
  let v := recAt m (w64 base)
  let e := recAt m (w64 (base+2))
  let p := recAt m (w64 (base+4))
  v.d.toNat + (if (recAt m (w64 8)).c = 0#64 then e.c.toNat + p.b.toNat else 0)

def lockedTokens (m : Heap) (base : Nat) : Nat :=
  let t := recAt m (w64 8)
  let v := recAt m (w64 base)
  let e := recAt m (w64 (base+2))
  let p := recAt m (w64 (base+4))
  v.c.toNat * t.b.toNat + (if t.c = 0#64 then 0 else e.c.toNat + p.b.toNat)

def feePots (m : Heap) (base : Nat) : Pots :=
  let p := recAt m (w64 (base+4))
  ⟨p.a.toNat,p.d.toNat,p.c.toNat⟩

/-- The actual balance region checks both components of a bound LP
account, in ordinary natural-number arithmetic, before either subtraction. -/
theorem balance_bwp (base : Nat) {totals : DW} (valid : totals.Lt N) :
    SemBWP mem sponge CallOk V g true N es (balance base totals)
      (fun _ n' _ => N ≤ n' ∧
        ((totals.v V).a.toNat < lim ∧ (totals.v V).b.toNat < lim) ∧
        (totals.v V).a.toNat = lockedCash mem base + (feePots mem base).all ∧
        (totals.v V).b.toNat = lockedTokens mem base) := by
  unfold balance lit
  gread 8 t ht
  refine (atD_bwp base).step ?_
  intro v _ _ _ ⟨_,⟨_,_,_,_⟩,hv⟩
  refine (atD_bwp (base+2)).step ?_
  intro e _ _ _ ⟨_,⟨_,_,_,_⟩,he⟩
  refine (atD_bwp (base+4)).step ?_
  intro p _ _ _ ⟨_,⟨_,_,_,_⟩,hp⟩
  bstep z hz
  bstep native hn
  bfrag Ladder.plus_bwp (by wlt) (by wlt) with rewards hr
  bfrag Ladder.plus_bwp (by wlt) (by wlt) with vf hvf
  bfrag Ladder.plus_bwp (by wlt) (by wlt) with kb hkb
  bfrag Ladder.plus_bwp (by wlt) (by wlt) with quote hq
  bfrag checkedProduct (by wlt) (by wlt) with goods hg
  bstep inc₀ hi₀
  bfrag Ladder.plus_bwp (by wlt) (by wlt) with money hm
  bstep inc₁ hi₁
  bfrag Ladder.plus_bwp (by wlt) (by wlt) with units hu
  refine (amountM_bwp (by wlt)).step ?_
  intro _ _ _ _ ⟨_,boundedCash⟩
  refine (amountM_bwp (by wlt)).step ?_
  intro _ _ _ _ ⟨_,boundedUnits⟩
  refine (sameD_bwp (valid.mono (by omega)) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_,eq⟩
  refine ⟨by omega,?_⟩
  rw [eq rfl]
  refine ⟨⟨boundedCash rfl, boundedUnits rfl⟩,?_⟩
  unfold lockedCash lockedTokens feePots Pots.all
  rw [← ht,← hv,← he,← hp]
  simp only [DW.v,hm,hu,hg,hq,hvf,hkb,hi₀,hi₁,hn,hz,maskOf_getLsbD_zero,decide_eq_true_eq,w64]
  by_cases isNative : V t.c.id = 0#64
  · simp [isNative, hr] <;> omega
  · simp [isNative, hr] <;> omega

end Physical

abbrev balances (m : Heap) (i cash tokens : Nat) (p : Pots) : Prop :=
  (recAt m (w64 i)).a = w64 (cash + p.all) ∧ (recAt m (w64 i)).b = w64 tokens

theorem balances_of_checked {i base : Nat}
    (h : (recAt mem (w64 i)).a.toNat = lockedCash mem base + (feePots mem base).all ∧
      (recAt mem (w64 i)).b.toNat = lockedTokens mem base) :
    balances mem i (lockedCash mem base) (lockedTokens mem base) (feePots mem base) := by
  unfold balances w64 at *
  rw [← h.1, ← h.2]
  simp

#assert_std_axioms checkedProduct balance_bwp balances_of_checked


set_option maxHeartbeats 10000000
set_option maxRecDepth 18000

/-- Both openings in the accepted entry have the checked physical
reserves, and the cut fractions together are at most the fee. -/
def PhysicalOpening (m : Heap) : Prop :=
  balances m 60 (lockedCash m 18) (lockedTokens m 18) (feePots m 18) ∧
  balances m 62 (lockedCash m 28) (lockedTokens m 28) (feePots m 28) ∧
  (recAt m (w64 12)).c.toNat + (recAt m (w64 12)).d.toNat ≤ 10000 ∧
  (recAt m (w64 26)).a.toNat < lim ∧ (recAt m (w64 36)).a.toNat < lim ∧
  ((recAt m (w64 60)).a.toNat < lim ∧ (recAt m (w64 60)).b.toNat < lim) ∧
  ((recAt m (w64 62)).a.toNat < lim ∧ (recAt m (w64 62)).b.toNat < lim)

theorem physical_bwp
    {V : Nat → Word} {g : W .mask} {es : ESt} :
    SemBWP mem sponge (BookSem book mem sponge) V g true 7 es audit (fun _ _ _ => PhysicalOpening mem) := by
  unfold audit next lit
  bstep z hz
  gread 8 t ht
  gread 10 cfg hc
  gread 12 budget hb
  gread 14 keeper hk
  gread 44 act ha
  bstep four h4
  gle action
  bstep _a ba
  bstep _b bb
  bstep _native bn
  bstep _base bt
  refine (SemBWP.of_semWP (wp_orW (by wlt) (by wlt))).step ?_
  intro _good _ _ _ ⟨_,_,_⟩
  bstep _reward reward
  bstep _bins bins
  bstep bound hmax
  gle fits
  bstep _min some_
  bstep _period period
  bstep _target target
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with sum hsum
  bstep den hden
  gle parts
  bstep den' hden'
  gle rate
  gread 60 old old_
  refine (balance_bwp 18 (by dlt)).step ?_
  intro _ _ _ _ ⟨_,was⟩
  gread 62 now now_
  refine (balance_bwp 28 (by dlt)).step ?_
  intro _ _ _ _ ⟨_,is_⟩
  gread 18 v hv
  gread 28 w hw
  gread 26 d hd
  gread 36 f hf
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_,pre⟩
  refine (amountM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_,post⟩
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  rw [hsum,hden] at parts
  rw [old_] at was
  rw [now_] at is_
  refine ⟨balances_of_checked was.2, balances_of_checked is_.2, ?_, ?_, ?_, was.1, is_.1⟩
  · rw [← hb]
    exact parts
  · rw [← hd]
    exact pre rfl
  · rw [← hf]
    exact post rfl

theorem physical_of_audit {u : SRec} (run : BookSem book mem sponge u)
    (start : u.region = 1#64) (ok : u.status = 0#64) : PhysicalOpening mem := by
  cases run with
  | mk _ calls did children =>
    obtain ⟨src,member,id,len,rs,_,_,status,logs,replies⟩ := did
    have first : src = region 1 4 "audit" audit := by
      have at_ := id.trans start
      simp only [book,program,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim ((by decide : BitVec.ofNat 64 0 ≠ 1#64) at_)
      · rfl
      · exact False.elim ((by decide : BitVec.ofNat 64 2 ≠ 1#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 3 ≠ 1#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 4 ≠ 1#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 5 ≠ 1#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 6 ≠ 1#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 7 ≠ 1#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 8 ≠ 1#64) at_)
    subst src
    change u.carry.length = 4 at len
    unfold region at status logs replies
    rw [← SemM.regionC_eq_regionCF] at status logs replies
    refine (SemM.evalSrcC_wp 1 "audit" 1 4 audit u.arg0 u.arg1 u.fuelIn u.carry len rs
      (fun _ lg => (∀ qr ∈ lg, EnvLogOk mem sponge (BookSem book mem sponge) qr) → PhysicalOpening mem)
      (fun v e _ _ _ _ => ⟨fun hl hg hv ag st lg =>
        (physical_bwp (mem := mem) (V := v) (g := ⟨6⟩) (es := e)).hold hl hg hv ag st lg⟩)
      (status.trans ok)).2 ?_
    intro qr h
    refine ⟨replies qr h,fun c hc => children c ?_⟩
    rw [← logs]
    exact List.mem_filterMap.mpr ⟨qr,h,hc⟩

theorem physical_of_run (hs : IsComp H Q sponge) (run : BookSem book mem sponge r)
    (start : r.region = 0#64) (ok : r.status = 0#64) : PhysicalOpening mem := by
  obtain ⟨_,_,_,a⟩ := (sound hs run start ok).1
  exact physical_of_audit a rfl rfl

theorem exact_gains (hs : IsComp H Q sponge) (run : BookSem book mem sponge r)
    (start : r.region = 0#64) (ok : r.status = 0#64) :
    let old := recAt mem (w64 60)
    let now := recAt mem (w64 62)
    (now.a - old.a).toInt = (now.a.toNat : Int) - old.a.toNat ∧
    (now.b - old.b).toInt = (now.b.toNat : Int) - old.b.toNat := by
  obtain ⟨_,_,_,_,_,⟨x,y⟩,a,b⟩ := physical_of_run hs run start ok
  dsimp only
  simp only [BitVec.toInt_eq_toNat_cond,BitVec.toNat_sub,lim] at *
  constructor <;> split <;> omega

#assert_std_axioms exact_gains physical_bwp physical_of_audit physical_of_run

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
theorem balance_sheet_bwp (at_ idx : Nat) {totals : DW} (htot : totals.Lt m)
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
  refine (balance_sheet_bwp 18 60 ht60 h60).step ?_
  intro _ _ _ _ ⟨_, hb18⟩
  refine (atD_bwp 62).step ?_
  intro t62 _ _ _ ⟨_, ht62, h62⟩
  refine (balance_sheet_bwp 28 62 ht62 h62).step ?_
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

#assert_std_axioms sale_outputs purchase_outputs balance_sheet_bwp audit_bwp_balances sound_balances

/-! The fully paid Flow branch of claim_run::shielded.  The notes
claim has already checked the two deltas and the clearing fee. The
remaining order goes to the pool unless the transaction is the unique
pair named by the pool, asset, slot and count. The genesis check of the
LP account and the two legs' key checks are separate obligations. -/
def residualHome (H : Comp) (pool : Dg) (asset : Word) : Dg :=
  chainFrom H ⟨0x4c50464c4f5731, asset, 0, 0⟩
    [pool, ⟨915373690251448108, 7054734343182928762, 11042614247164033715, 1291710383576860259⟩]

def residualSalt (slot nonce : Word) : Dg := ⟨slot, 0x4c50464c4f5731, nonce, 0⟩

def residualTx (H : Comp) (pool notes : Dg) (asset slot nonce : Word) : Dg :=
  chain H [H (residualSalt slot nonce) Dg.zero, notes, residualHome H pool asset]

theorem residualSalt_inj {s n t m : Word} (same : residualSalt s n = residualSalt t m) :
    s = t ∧ n = m := ⟨congrArg Dg.a same, congrArg Dg.c same⟩

inductive FlowPhase where
  | idle
  | ordered (tx pool : Dg) (asset amount paid : Word)

/-- Only for the residual of a flow that has already passed the
no-subsidy and paid amount checks. Swaps do not take this branch. -/
def afterFlow (H : Comp) (tx pool notes : Dg) (asset slot nonce amount paid : Word) : FlowPhase :=
  if tx = residualTx H pool notes asset slot nonce then .idle
  else .ordered tx pool asset amount paid

theorem afterFlow_idle_iff (tx pool notes : Dg) (asset slot nonce amount paid : Word) :
    afterFlow H tx pool notes asset slot nonce amount paid = .idle ↔
      tx = H (H (H Dg.zero (H (residualSalt slot nonce) Dg.zero)) notes) (residualHome H pool asset) := by
  unfold afterFlow
  split <;> simp_all [residualTx, chain, chainFrom]

/-- The claim used to discharge the other account has the same
transaction word in its place, and sees the exact two gains. -/
theorem residual_purchase (hs : IsComp H Q sponge) (run : BookSem book mem sponge r)
    (start : r.region = 0#64) (ok : r.status = 0#64) {x : Purchase} (split : p.after x.s = some q)
    (old : balances mem 60 cash (tokens + n) p)
    (now : balances mem 62 (cash + x.raw) tokens q)
    {pool notes : Dg} {asset slot nonce : Word}
    (paired : afterFlow H (recAt mem 0#64) pool notes asset slot nonce (w64 x.gave) (w64 n) = .idle) :
    (List.range 17).map (spineWord mem (mem r.ret).2) =
      [(recAt mem (w64 36)).a, w64 x.gave, - w64 n] ++ (residualTx H pool notes asset slot nonce).words ++
        (recAt mem 2#64).words ++ (recAt mem 4#64).words ++ [(mem 6#64).1, (mem 6#64).2] ∧
      q.all + x.s.back = p.all + x.s.fee := by
  have link : recAt mem 0#64 = residualTx H pool notes asset slot nonce :=
    (afterFlow_idle_iff _ _ _ _ _ _ _ _).mp paired
  have eq := (purchase_outputs hs run start ok split old now).2.2.2
  rw [link] at eq
  exact ⟨eq, fee_is_somebodys split⟩

/-- The claim used to discharge the other account has the same
transaction word in its place, and sees the exact two gains. -/
theorem residual_sale (hs : IsComp H Q sponge) (run : BookSem book mem sponge r)
    (start : r.region = 0#64) (ok : r.status = 0#64) {x : Sale} (split : p.after x.s = some q)
    (old : balances mem 60 (cash + x.raw) tokens p)
    (now : balances mem 62 cash (tokens + n) q)
    {pool notes : Dg} {asset slot nonce : Word}
    (paired : afterFlow H (recAt mem 0#64) pool notes asset slot nonce (w64 n) (w64 x.paid) = .idle) :
    (List.range 17).map (spineWord mem (mem r.ret).2) =
      [(recAt mem (w64 36)).a, - w64 x.paid, w64 n] ++ (residualTx H pool notes asset slot nonce).words ++
        (recAt mem 2#64).words ++ (recAt mem 4#64).words ++ [(mem 6#64).1, (mem 6#64).2] ∧
      q.all + x.s.back = p.all + x.s.fee := by
  have link : recAt mem 0#64 = residualTx H pool notes asset slot nonce :=
    (afterFlow_idle_iff _ _ _ _ _ _ _ _).mp paired
  have eq := (sale_outputs hs run start ok split old now).2.2.2
  rw [link] at eq
  exact ⟨eq, fee_is_somebodys split⟩

#assert_std_axioms residualSalt_inj afterFlow_idle_iff residual_purchase residual_sale


section ShareMovements
open ProofFission.Book (wp_mulW)
open Margin (readWide join wideAdd_bwp)
set_option maxHeartbeats 12000000
variable {V : Nat → Word} {g : W .mask} {N : Nat} {es : ESt} {CallOk : SRec → Prop}

/-- Q62 for an incoming holder rounds up, for a leaving holder down.
Both words of each cumulative index participate in the product. -/
def charge (cum start : Nat) (units : Nat) (up : Bool) : Nat :=
  ((cum - start) * units + if up then 2^62 - 1 else 0) / 2^62

theorem earned_bwp {a b : Wide} {x : U} {up : W .mask}
    (ha : a.1.id < N) (ha' : a.2.id < N) (hb : b.1.id < N) (hb' : b.2.id < N)
    (hx : x.id < N) (hu : up.id < N) :
    SemBWP mem sponge CallOk V g true N es (earned a b x up) (fun y n' _ =>
      N ≤ n' ∧ y.id < n' ∧ (V y.id).toNat =
        charge (readWide V a) (readWide V b) (V x.id).toNat ((V up.id).getLsbD 0)) := by
  unfold earned lit
  refine (wideSub_bwp ha ha' hb hb').step ?_
  intro delta _ _ _ ⟨_,⟨_,_⟩,sub⟩
  bfrag checkedProduct (by vlt) (by vlt) with hi hh
  refine (SemBWP.of_semWP (wp_mulW (by vlt) (by vlt))).step ?_
  intro lo _ _ _ ⟨_,⟨_,_⟩,low,high⟩
  bstep z hz
  refine (wideAdd_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro prod _ _ _ ⟨_,⟨_,_⟩,hp⟩
  bstep k hk
  bstep zero hzero
  bstep round hr
  refine (Gauge.widen_bwp (by vlt)).step ?_
  intro rnd _ _ _ ⟨_,⟨_,_⟩,hwiden⟩
  refine (wideAdd_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro sum _ _ _ ⟨_,⟨_,_⟩,hs⟩
  refine (shr62_bwp (by vlt) (by vlt)).weaken ?_
  intro y _ _ _ ⟨_,hy,ey⟩
  refine ⟨by omega,hy,?_⟩
  have part : readWide V lo = (V delta.1.id).toNat * (V x.id).toNat := by
    unfold readWide
    rw [low,high,Margin.product]
  have full : readWide V prod = readWide V delta * (V x.id).toNat := by
    rw [hp,part]
    simp only [readWide, join, hh, hz, show (w64 0).toNat = 0 from rfl,
      Nat.zero_add,Nat.add_mul,Nat.mul_assoc]
  rw [ey,hs,full,hwiden,charge,← sub,Nat.add_sub_cancel]
  have bias : (V round.id).toNat = if (V up.id).getLsbD 0 then 2^62-1 else 0 := by
    rw [hr,hk,hzero]
    split <;> rfl
  rw [bias]

def Adjusted (up : Bool) (before units after : Nat) : Prop :=
  if up then after = before + units else before = after + units

theorem adjust_bwp {a x : U} {up : W .mask}
    (hu : up.id < N) (ha : a.id < N) (hx : x.id < N) :
    SemBWP mem sponge CallOk V g true N es (adjust up a x) (fun y n' _ =>
      N ≤ n' ∧ y.id < n' ∧ Adjusted ((V up.id).getLsbD 0) (V a.id).toNat (V x.id).toNat (V y.id).toNat) := by
  unfold adjust
  bstep more hm
  bstep less hl
  bstep y hy
  refine (SemBWP.of_semWP (wp_leW (by vlt) (by vlt))).step ?_
  intro grow _ _ _ ⟨_,_,_,hg⟩
  refine (SemBWP.of_semWP (wp_leW (by vlt) (by vlt))).step ?_
  intro shrink _ _ _ ⟨_,_,_,hs⟩
  bstep allowed he
  bstep _valid ok
  refine .pure fun _ _ _ => ⟨by omega,by omega,?_⟩
  have h₀ := (V a.id).isLt
  have h₁ := (V x.id).isLt
  cases h : (V up.id).getLsbD 0 <;>
    simp only [he,hg,hs,hy,hm,hl,h,Adjusted,Bool.false_eq_true,ite_false,ite_true,
      maskOf_getLsbD_zero,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_sub] at ok ⊢ <;> omega

/-- The same positive share count is added to (or removed from) both
depth and the selected cohort. Fees and income use the selected start. -/
def ShareMove (m : Heap) : Prop :=
  let a := recAt m (w64 44)
  let qty := recAt m (w64 52)
  let up := decide (a.a = w64 3)
  let cum := recAt m (w64 34)
  let first := recAt m (w64 50)
  let old := recAt m (w64 22)
  let now := recAt m (w64 32)
  0 < a.c.toNat ∧
  Adjusted up (recAt m (w64 26)).a.toNat a.c.toNat (recAt m (w64 36)).a.toNat ∧
  Adjusted up qty.a.toNat a.c.toNat qty.b.toNat ∧
  Adjusted up old.a.toNat
    (charge (join cum.a cum.b) (join first.a first.b) a.c.toNat up) now.a.toNat ∧
  Adjusted up (old.b.toNat + qty.d.toNat)
    (charge (join cum.c cum.d) (join first.c first.d) a.c.toNat up) now.b.toNat

theorem shares_bwp :
    SemBWP mem sponge CallOk V g true 5 es shares (fun _ _ _ => ShareMove mem) := by
  unfold shares lit
  dsimp only
  bstep z hz
  gread 44 a ha
  bstep three h3
  bstep up hup
  gread 18 v hv
  gread 28 w hw
  gread 26 d hd
  gread 36 f hf
  gread 52 qty hqty
  gread 30 epoch he
  refine Partition.bwp_skip.step ?_
  intro _ _ _ _ _
  refine Partition.bwp_skip.step ?_
  intro _ _ _ _ _
  bstep _positive pos
  refine Partition.bwp_skip.step ?_
  intro _ _ _ _ _
  bstep down hdown
  refine Partition.bwp_skip.step ?_
  intro _ _ _ _ _
  bfrag adjust_bwp (by vlt) (by vlt) (by vlt) with depth hdepth
  bstep _depth deq
  bfrag adjust_bwp (by vlt) (by vlt) (by vlt) with count hcount
  bstep _count ceq
  bstep live hlive
  refine Partition.bwp_skip.step ?_
  intro _ _ _ _ _
  bstep empty_ hempty
  refine Partition.bwp_skip.step ?_
  intro _ _ _ _ _
  gread 34 cum hcum
  gread 50 first hfirst
  bstep fresh hfresh
  refine Partition.bwp_skip.step ?_
  intro _ _ _ _ _
  bfrag earned_bwp (by vlt) (by vlt) (by vlt) (by vlt) (by vlt) (by vlt) with fees hfee
  bfrag earned_bwp (by vlt) (by vlt) (by vlt) (by vlt) (by vlt) (by vlt) with income hinc
  gread 22 pots hpots
  gread 32 now hnow
  bfrag adjust_bwp (by vlt) (by vlt) (by vlt) with f' fee
  bstep _fee feq
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with grown grow
  bfrag adjust_bwp (by vlt) (by vlt) (by vlt) with i' inc
  bstep _inc ieq
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  dsimp only [ShareMove]
  rw [← ha,← hd,← hf,← hqty,← hcum,← hfirst,← hpots,← hnow]
  simp only [hup,h3,maskOf_getLsbD_zero,hz,← deq,← ceq,← feq,← ieq,hfee,hinc,grow] at pos hdepth hcount fee inc
  exact ⟨pos,hdepth,hcount,fee,inc⟩


theorem shares_of_run {u : SRec} (run : BookSem book mem sponge u)
    (start : u.region = 5#64) (ok : u.status = 0#64) : ShareMove mem := by
  cases run with
  | mk _ calls did children =>
    obtain ⟨src,member,id,len,rs,_,_,status,logs,replies⟩ := did
    have first : src = region 5 2 "shares" shares := by
      have at_ := id.trans start
      simp only [book,program,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim ((by decide : BitVec.ofNat 64 0 ≠ 5#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 1 ≠ 5#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 2 ≠ 5#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 3 ≠ 5#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 4 ≠ 5#64) at_)
      · rfl
      · exact False.elim ((by decide : BitVec.ofNat 64 6 ≠ 5#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 7 ≠ 5#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 8 ≠ 5#64) at_)
    subst src
    change u.carry.length = 2 at len
    unfold region at status logs replies
    rw [← SemM.regionC_eq_regionCF] at status logs replies
    refine (SemM.evalSrcC_wp 5 "shares" 1 2 shares u.arg0 u.arg1 u.fuelIn u.carry len rs
      (fun _ lg => (∀ qr ∈ lg, EnvLogOk mem sponge (BookSem book mem sponge) qr) → ShareMove mem)
      (fun v e _ _ _ _ => ⟨fun hl hg hv ag st lg =>
        (shares_bwp (mem := mem) (V := v) (CallOk := BookSem book mem sponge) (g := ⟨4⟩) (es := e)).hold hl hg hv ag st lg⟩)
      (status.trans ok)).2 ?_
    intro qr h
    refine ⟨replies qr h,fun c hc => children c ?_⟩
    rw [← logs]
    exact List.mem_filterMap.mpr ⟨qr,h,hc⟩

#assert_std_axioms earned_bwp adjust_bwp shares_bwp shares_of_run
end ShareMovements


section PriceSteps
set_option maxHeartbeats 1500000
set_option Elab.async false
variable {V : Nat → Word} {g : W .mask} {N : Nat} {es : ESt} {CallOk : SRec → Prop}

/-- Cost of one price row. All depth before the cursor, sold depth at it,
and zero beyond it. The old and new walks use the very same price. -/
def rowCost (m : Heap) (base : Nat) (i x : Word) : Nat :=
  let v := recAt m (w64 base)
  let d := recAt m (w64 (base+8))
  (if i.toNat < v.a.toNat then d.a else if i = v.a then v.b else w64 0).toNat * x.toNat

def Priced (m : Heap) (s : SpongeRel) (i ptr last old now : Word) : Prop :=
  let x := (recAt m ptr).a
  0 < x.toNat ∧ last.toNat ≤ x.toNat ∧
  ∃ child, BookSem book m s child ∧ child.status = 0#64 ∧ child.arg0 = i+1#64 ∧
    child.arg1 = ptr+2#64 ∧ child.region = (if (i+1#64).toNat < (recAt m (w64 8)).d.toNat then w64 2 else w64 3) ∧
    child.carry.getD 8 0#64 = x ∧
    (child.carry.getD 9 0#64).toNat = old.toNat + rowCost m 18 i x ∧
    (child.carry.getD 10 0#64).toNat = now.toNat + rowCost m 28 i x

theorem rowCost_bwp (k : Nat) {acc x z : U} (ha : acc.id < N) (hx : x.id < N)
    (hz : z.id < N) (zero : V z.id = w64 0) (_i : 0 < N) :
    SemBWP mem sponge CallOk V g true N es (do
      let v ← atD k
      let d ← atD (k+8)
      let n ← muxW (← (⟨0⟩ : U) <w v.a) d.a (← muxW (← (⟨0⟩ : U) === v.a) v.b z)
      plus acc (← product n x)) (fun y n' _ =>
        N ≤ n' ∧ y.id < n' ∧ (V y.id).toNat = (V acc.id).toNat + rowCost mem k (V 0) (V x.id)) := by
  refine (atD_bwp k).step ?_
  intro v _ _ _ ⟨_,⟨_,_,_,_⟩,hv⟩
  refine (atD_bwp (k+8)).step ?_
  intro d _ _ _ ⟨_,⟨_,_,_,_⟩,hd⟩
  bstep full hfull
  bstep part hpart
  bstep rest hrest
  bstep n hn
  bfrag checkedProduct (by vlt) (by vlt) with prod hprod
  refine (Ladder.plus_bwp (by vlt) (by vlt)).weaken ?_
  intro _ _ _ _ ⟨_,bound,sum⟩
  refine ⟨by omega,bound,?_⟩
  rw [sum,hprod,hn,hrest,hpart,hfull,zero]
  unfold rowCost
  rw [← hv,← hd]
  simp only [maskOf_getLsbD_zero,decide_eq_true_eq,DW.v]
  rfl

theorem price_bwp (hs : IsComp H Q sponge) :
    SemBWP mem sponge (BookSem book mem sponge) V g true 14 es price
      (fun _ _ _ => Priced mem sponge (V 0) (V 1) (V 10) (V 11) (V 12)) := by
  unfold price lit
  dsimp only
  bstep z hz
  gread 8 t ht
  refine (readD_bwp (by vlt)).step ?_
  intro x _ _ _ ⟨_,⟨_,_,_,_⟩,hx⟩
  have hx := hx rfl
  bstep _pos pos
  gle sorted
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro h _ _ _ ⟨_,⟨_,_,_,_⟩,_⟩
  bfrag rowCost_bwp 18 (by vlt) (by vlt) (by vlt) hz (by omega) with old hold
  bfrag rowCost_bwp 28 (by vlt) (by vlt) (by vlt) hz (by omega) with now hnow
  bstep j hj
  bstep more hm
  bstep two h2
  bstep three h3
  bstep go hg
  bstep next_ hnext
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro w hw
    simp only [dwAt,DW.wires,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro _ _ _ _ ⟨_,_,call,_⟩
  have step := call rfl
  rw [hg,hm,hj,h2,h3,hnext,maskOf_getLsbD_zero] at step
  simp only [decide_eq_true_eq] at step
  rw [hz] at pos
  dsimp only [Priced]
  rw [← hx,← ht]
  refine ⟨pos,sorted,_,step,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · exact hold
  · exact hnow

theorem subReserve_bwp {a b : U} (ha : a.id < N) (hb : b.id < N) :
    SemBWP mem sponge CallOk V g true N es (minus a b) (fun y n' _ =>
      N ≤ n' ∧ y.id < n' ∧ (V y.id).toNat + (V b.id).toNat = (V a.id).toNat) := by
  unfold minus
  gle enough
  refine (SemBWP.of_semWP (wp_subW (by vlt) (by vlt))).weaken ?_
  intro _ _ _ _ ⟨_,hy,_,eq⟩
  refine ⟨by omega,hy,?_⟩
  rw [eq,BitVec.toNat_sub]
  have := (V a.id).isLt
  omega

/-- The reserve test first ensures both costs can be subtracted. -/
theorem owed_bwp {v : DW} {depth bins cost : U} (hv : v.Lt N) (hd : depth.id < N)
    (hb : bins.id < N) (hc : cost.id < N) :
    SemBWP mem sponge CallOk V g true N es (owed v depth bins cost)
      (fun x n' _ => N ≤ n' ∧ x.id < n' ∧
        (V x.id).toNat ≤ (V v.c.id).toNat ∧ (V cost.id).toNat ≤ (V v.d.id).toNat ∧
        (V x.id).toNat + (V v.b.id).toNat = (V bins.id - V v.a.id).toNat * (V depth.id).toNat) := by
  obtain ⟨_,_,_,_⟩ := hv
  unfold owed lit
  bstep z hz
  bstep partial_ h₀
  bstep before h₁
  bstep both he
  bstep eq heq
  bstep ok hok
  bstep _check good
  bstep remaining hr
  bfrag checkedProduct (by vlt) (by vlt) with value hv
  refine (subReserve_bwp (by vlt) (by vlt)).step ?_
  intro x _ _ _ ⟨_,_,amount⟩
  gle base
  gle cash
  refine .pure fun _ _ _ => ⟨by omega,by omega,base,cash,?_⟩
  rw [amount,hv,hr]

def FairSweep (m : Heap) (old now : Word) : Prop :=
  let v := recAt m (w64 18)
  let w := recAt m (w64 28)
  let d := recAt m (w64 26)
  let f := recAt m (w64 36)
  let bins := (recAt m (w64 8)).d
  old.toNat ≤ v.d.toNat ∧ now.toNat ≤ w.d.toNat ∧
  ((recAt m (w64 44)).a = w64 2 →
    v.d.toNat + now.toNat = w.d.toNat + old.toNat ∧
    v.c.toNat + v.b.toNat + (bins - w.a).toNat * f.a.toNat =
      w.c.toNat + w.b.toNat + (bins - v.a).toNat * d.a.toNat)

theorem surplus_eq (u v x y : Word) (xu : x.toNat ≤ u.toNat) (yv : y.toNat ≤ v.toNat)
    (eq : u-x = v-y) :
    u.toNat + y.toNat = v.toNat + x.toNat := by
    have ed := congrArg BitVec.toNat eq
    rw [BitVec.toNat_sub,BitVec.toNat_sub] at ed
    have hu := u.isLt
    have hv := v.isLt
    omega

end PriceSteps

theorem price_of_run (hs : IsComp H Q sponge) {u : SRec} (run : BookSem book mem sponge u)
    (start : u.region = 2#64) (ok : u.status = 0#64) : Priced mem sponge u.arg0 u.arg1 (u.carry.getD 8 0#64) (u.carry.getD 9 0#64) (u.carry.getD 10 0#64) := by
  cases run with
  | mk _ calls did children =>
    obtain ⟨src,member,id,len,rs,_,_,status,logs,replies⟩ := did
    have first : src = region 2 11 "price" price := by
      have at_ := id.trans start
      simp only [book,program,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim ((by decide : BitVec.ofNat 64 0 ≠ 2#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 1 ≠ 2#64) at_)
      · rfl
      · exact False.elim ((by decide : BitVec.ofNat 64 3 ≠ 2#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 4 ≠ 2#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 5 ≠ 2#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 6 ≠ 2#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 7 ≠ 2#64) at_)
      · exact False.elim ((by decide : BitVec.ofNat 64 8 ≠ 2#64) at_)
    subst src
    change u.carry.length = 11 at len
    unfold region at status logs replies
    rw [← SemM.regionC_eq_regionCF] at status logs replies
    refine (SemM.evalSrcC_wp 2 "price" 1 11 price u.arg0 u.arg1 u.fuelIn u.carry len rs
      (fun _ lg => (∀ qr ∈ lg, EnvLogOk mem sponge (BookSem book mem sponge) qr) → Priced mem sponge u.arg0 u.arg1 (u.carry.getD 8 0#64) (u.carry.getD 9 0#64) (u.carry.getD 10 0#64))
      (fun v e arg ptr cs _ => ⟨fun hl hg hv ag st lg => by
        rw [← arg,← ptr,← cs 8 (by decide),← cs 9 (by decide),← cs 10 (by decide)]
        exact (price_bwp (mem := mem) (V := v) (g := ⟨13⟩) (es := e) hs).hold hl hg hv ag st lg⟩)
      (status.trans ok)).2 ?_
    intro qr h
    refine ⟨replies qr h,fun c hc => children c ?_⟩
    rw [← logs]
    exact List.mem_filterMap.mpr ⟨qr,h,hc⟩

#assert_std_axioms surplus_eq rowCost_bwp price_bwp owed_bwp price_of_run subReserve_bwp

end PanZk.Zkvm.GeneralVenueBook.Autopoietic
