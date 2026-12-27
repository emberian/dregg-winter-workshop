-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GeneralVenueQ62

/-! A transaction of a variable-width dealer, from the regions of the
emitted state book. All sums over the matrix are natural numbers. -/
namespace PanZk.Zkvm.GeneralVenueBook.Dealer

open SemVmRegionsEmit SemVmRegionsEmit.SemReg SemDsl SemVmState SemVmRefine SemBookWP
open SolanaSquared.Book
open ProofFission.Book (low high wp_mulW minM_bwp sub_word)
open Margin (join readWide product wideAdd_bwp wideLt_bwp wideMux_bwp)

set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

def param (m : Heap) := recAt m (w64 8)
def state (m : Heap) := recAt m (w64 10)
def advice (m : Heap) := recAt m (w64 12)
def issuer (m : Heap) : Dg :=
  let a := recAt m (w64 2)
  let b := recAt m (w64 4)
  ⟨a.c,a.d,b.a,b.b⟩

def firstTx (H : Comp) (m : Heap) (rights : Dg) :=
  let holder := recAt m (w64 20)
  let salt := chainFrom H Dg.zero [⟨w64 26,(recAt m (w64 18)).b,0#64,0#64⟩, issuer m, rights, holder, recAt m (w64 22)]
  chainFrom H Dg.zero [H salt Dg.zero,issuer m,holder]

def reserved (H : Comp) : Dg :=
  chainFrom H Dg.zero [⟨28#64,0#64,0#64,0#64⟩, Dg.zero,Dg.zero,⟨tagPlain,0#64,0#64,0#64⟩]

def finishAt (H : Comp) (m : Heap) (r : Word) (post tx : Dg) (fee gain : Word) : Prop :=
  H tx (reserved H) = recAt m (w64 0) ∧ Paid m r post fee gain 0#64

def legPtr (i : Word) := 24#64 + 6#64 * i

/-- The suffix of the transaction after the two owners. Every changed
kind adds its two cell keys and the reserved account always comes last.
SignedRights checks the cells in that same transaction. -/
inductive Names (H : Comp) (m : Heap) (r : Word) (post : Dg) (fee gain : Word) :
    Bool → Word → Word → Dg → Prop
  | done {i p tx} (last : finishAt H m r post tx fee gain) : Names H m r post fee gain false i p tx
  | step {i p : Word} {tx : Dg}
      (later : let l := recAt m p
               let both := H (H tx (recAt m (p+2#64))) (recAt m (p+4#64))
               Names H m r post fee gain (decide ((i+1#64).toNat < (param m).d.toNat))
                 (i+1#64) (p+6#64) (if l.c = l.d then tx else both)) :
      Names H m r post fee gain true i p tx

/-- State during projection. b and a in the field names denote before
and after. Both inventories read one and the same matrix. -/
structure Projection where
  matrix : Dg
  row : Word
  mass : Nat
  dotB : Nat
  dotA : Nat
  sumB : Nat
  sumA : Nat
  minB : Nat
  minA : Nat

def projected (cs : List Word) : Projection :=
  ⟨dgAt cs 4,cs.getD 12 0#64,(cs.getD 14 0#64).toNat,
   join (cs.getD 15 0#64) (cs.getD 16 0#64),join (cs.getD 17 0#64) (cs.getD 18 0#64),
   join (cs.getD 19 0#64) (cs.getD 20 0#64),join (cs.getD 21 0#64) (cs.getD 22 0#64),
   (cs.getD 23 0#64).toNat,(cs.getD 24 0#64).toNat⟩

def projectionV (v : Nat → Word) : Projection :=
  ⟨(dwAt 6).v v,v 14,(v 16).toNat,join (v 17) (v 18),join (v 19) (v 20),
   join (v 21) (v 22),join (v 23) (v 24),(v 25).toNat,(v 26).toNat⟩

def initial (matrix : Dg) : Projection := ⟨matrix,0#64,0,0,0,0,0,2^62,2^62⟩

def Closed (H : Comp) (m : Heap) (terms post rights : Dg) (r : Word) (s : Projection) : Prop :=
  let a := state m
  let u := advice m
  let b := (param m).a.toNat
  let before := a.b.toNat + s.minB
  let after := a.c.toNat + s.minA
  let kb := charge b s.sumB
  let ka := charge b s.sumA
  terms = s.matrix ∧ u.a.toNat = s.minB ∧ u.b.toNat = s.minA ∧ kb ≤ before ∧ ka ≤ after ∧
  before - kb + u.d.toNat ≤ after - ka ∧
  Names H m r post u.d (a.c - a.b - a.d) true 0#64 24#64 (firstTx H m rights)

/-- A separate phase for summing a payoff row, and for taking the
exponentials of its two projections. Minima are checked at the end. -/
inductive Rows (H : Comp) (m : Heap) (terms post rights : Dg) (r : Word) :
    Nat → Word → Projection → Prop
  | cell {j : Word} {s : Projection} (x : Word)
      (next : let inv := m (legPtr j)
              Rows H m terms post rights r (if (j+1#64).toNat < (param m).d.toNat then 3 else 4) (j+1#64)
                { s with matrix := H s.matrix ⟨s.row,j,x,0#64⟩, mass := s.mass + x.toNat,
                         dotB := s.dotB + x.toNat * inv.1.toNat, dotA := s.dotA + x.toNat * inv.2.toNat }) :
      Rows H m terms post rights r 3 j s
  | row {j : Word} {s : Projection} (unity : s.mass = 2^62)
      (minima : (advice m).a.toNat ≤ s.dotB / 2^62 ∧ (advice m).b.toNat ≤ s.dotA / 2^62)
      (next : let a := s.dotA / 2^62
              let b := s.dotB / 2^62
              let exp := ScoringDealer.exp2Neg (param m).a.toNat
              Rows H m terms post rights r (if (s.row+1#64).toNat < (state m).a.toNat then 3 else 5) 0#64
                ⟨s.matrix,s.row+1#64,0,0,0,s.sumB + exp (b - (advice m).a.toNat),
                 s.sumA + exp (a - (advice m).b.toNat),min s.minB b,min s.minA a⟩) :
      Rows H m terms post rights r 4 j s
  | done {j s} (closed : Closed H m terms post rights r s) : Rows H m terms post rights r 5 j s

def InRange (m : Heap) (s : Projection) : Prop :=
  (state m).a.toNat ≤ 512 ∧ s.row.toNat ≤ 512 ∧
  s.sumB ≤ s.row.toNat * (2^64-1) ∧ s.sumA ≤ s.row.toNat * (2^64-1)

def progress (H : Comp) (m : Heap) (terms post rights : Dg) (r : Word) (phase : Nat) (j : Word) (s : Projection) : Prop :=
  TableAt m → InRange m s → (phase ≠ 5 → s.row.toNat < (state m).a.toNat) → Rows H m terms post rights r phase j s

structure Inventory where
  matrix : Dg
  before : Dg
  after : Dg
  total : Nat
  dev : Nat
  lo : Nat
  hi : Nat
  minB : Nat
  minA : Nat
  rights : Dg

def inventories (cs : List Word) : Inventory :=
  ⟨dgAt cs 8,dgAt cs 12,dgAt cs 16,join (cs.getD 20 0#64) (cs.getD 21 0#64),join (cs.getD 22 0#64) (cs.getD 23 0#64),
   (cs.getD 24 0#64).toNat,(cs.getD 25 0#64).toNat,(cs.getD 26 0#64).toNat,(cs.getD 27 0#64).toNat,dgAt cs 28⟩

def invV (v : Nat → Word) : Inventory :=
  ⟨(dwAt 10).v v,(dwAt 14).v v,(dwAt 18).v v,join (v 22) (v 23),join (v 24) (v 25),
   (v 26).toNat,(v 27).toNat,(v 28).toNat,(v 29).toNat,(dwAt 30).v v⟩

def expected (m : Heap) := join (recAt m (w64 16)).a (recAt m (w64 16)).b

def settled (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) (s : Inventory) : Prop :=
  let t := param m
  let a := advice m
  pre = s.before ∧ s.minB = 0 ∧ s.minA = 0 ∧ s.total = expected m ∧
  s.dev / t.d.toNat = a.c.toNat ∧
  a.c.toNat * t.b.toNat + (s.hi - s.lo) * t.c.toNat < (a.d.toNat + 1) * 10000 ∧
  Rows H m terms s.after s.rights r 3 0#64 (initial s.matrix)

/-- A biased delta, the L1 deviation of K times that delta from the
sum, and the interval from least to greatest. The common bias drops
out of both quantities. -/
inductive Legs (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) :
    Bool → Word → Word → Inventory → Prop
  | done {i p s} (check : settled H m pre terms r s) : Legs H m pre terms r false i p s
  | leg {i p : Word} {s : Inventory} (l : Dg) (read : l = recAt m p)
      (bounds : l.a.toNat < 2^62 ∧ l.b.toNat < 2^62 ∧ l.c.toNat < 2^62 ∧ l.d.toNat < 2^62)
      (physical : l.a + l.c = l.b + l.d + (state m).d)
      (later : let delta := 2^62 + l.b.toNat - l.a.toNat
               let kd := (param m).d.toNat * delta
               let dev := if kd < expected m then expected m - kd else kd - expected m
               let rights := if l.c - l.d ≠ 0#64 then H (H s.rights (issuer m)) ⟨i,l.c-l.d,0#64,0#64⟩ else s.rights
               Legs H m pre terms r (decide ((i+1#64).toNat < (param m).d.toNat)) (i+1#64) (p+6#64)
                 ⟨s.matrix,H s.before ⟨i,l.a,0#64,0#64⟩,H s.after ⟨i,l.b,0#64,0#64⟩,
                  s.total+delta,s.dev+dev,min s.lo delta,max s.hi delta,
                  min s.minB l.a.toNat,min s.minA l.b.toNat,rights⟩) :
      Legs H m pre terms r true i p s

def start (H : Comp) (m : Heap) : Inventory :=
  let t := param m
  let a := state m
  ⟨H (H ⟨w64 0x4445414c455231,a.a,(recAt m (w64 18)).a,0#64⟩ t) (recAt m (w64 14)),
   H t ⟨a.b,0#64,0#64,0#64⟩,H t ⟨a.c,0#64,0#64,0#64⟩,
   0,0,2^64-1,0,2^62,2^62,Dg.zero⟩

def Accepted (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) : Prop :=
  let t := param m
  let a := state m
  0 < t.a.toNat ∧ t.a.toNat ≤ 2^62 ∧ 2 ≤ t.d.toNat ∧ t.d.toNat ≤ 64 ∧
  0 < a.a.toNat ∧ a.a.toNat ≤ 512 ∧ a.b.toNat < 2^62 ∧ a.c.toNat < 2^62 ∧ Small a.d ∧
  Legs H m pre terms r true 0#64 24#64 (start H m)

def legStep (H : Comp) (m : Heap) (pre terms : Dg) (r : Word) (more : Bool) (i p : Word) (s : Inventory) :=
  TableAt m → 0 < (state m).a.toNat → (state m).a.toNat ≤ 512 → (more = false → s.lo ≤ s.hi) →
  Legs H m pre terms r more i p s

def contracts (H : Comp) : BookContracts book
  | 0, m, _, _, cs, r => Accepted H m (dgAt cs 0) (dgAt cs 4) r
  | 1, m, i, p, cs, r => legStep H m (dgAt cs 0) (dgAt cs 4) r true i p (inventories cs)
  | 2, m, i, p, cs, r => legStep H m (dgAt cs 0) (dgAt cs 4) r false i p (inventories cs)
  | 3, m, j, _, cs, r => progress H m (dgAt cs 0) (dgAt cs 8) (dgAt cs 25) r 3 j (projected cs)
  | 4, m, j, _, cs, r => progress H m (dgAt cs 0) (dgAt cs 8) (dgAt cs 25) r 4 j (projected cs)
  | 5, m, j, _, cs, r => progress H m (dgAt cs 0) (dgAt cs 8) (dgAt cs 25) r 5 j (projected cs)
  | 6, m, i, p, cs, r => Names H m r (dgAt cs 0) (cs.getD 8 0#64) (cs.getD 9 0#64) true i p (dgAt cs 4)
  | 7, m, _, _, cs, r => finishAt H m r (dgAt cs 0) (dgAt cs 4) (cs.getD 8 0#64) (cs.getD 9 0#64)
  | 8, m, i, f, cs, r => TableAt m → i.toNat < 31 → r.toNat = fracSteps (cs.getD 0 0#64).toNat f (2 * i.toNat) (62 - 2 * i.toNat)
  | 9, _, i, x, cs, r => i.toNat < 31 → r = logSteps x (cs.getD 0 0#64) (62 - 2 * i.toNat)
  | 10, _, a, b, _, r => r.toNat = a.toNat * b.toNat / 2^62
  | 11, m, a, b, _, r => join (m r).1 (m r).2 = a.toNat * b.toNat
  | _, _, _, _, _, _ => True

theorem namesInputs {cs : List Word} (hv : ∀ i < 10, V (2+i) = cs.getD i 0#64) :
    (dwAt 2).v V = dgAt cs 0 ∧ (dwAt 6).v V = dgAt cs 4 ∧ V 10 = cs.getD 8 0#64 ∧ V 11 = cs.getD 9 0#64 :=
  ⟨Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)),Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide)),hv 8 (by decide),hv 9 (by decide)⟩

theorem settle_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 7 10 "settle" settle) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e _ _ hv
  obtain ⟨x,y,a,b⟩ := namesInputs hv
  simp only [contracts,← x,← y,← a,← b]
  exact settle_bwp hs (by decide)

theorem touched_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 6 10 "touched" touched) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e hi hptr hv
  obtain ⟨x,y,a,b⟩ := namesInputs hv
  show SemBWP m sponge _ v _ true _ e touched (fun r _ _ => Names H m (v r.id) (dgAt cs 0)
    (cs.getD 8 0#64) (cs.getD 9 0#64) true i p (dgAt cs 4))
  rw [← x,← y,← a,← b,← hi,← hptr]
  unfold touched lit
  dsimp only
  refine (readD_bwp (by vlt)).step ?_
  intro l _ _ _ ⟨_,⟨_,_,_,_⟩,hl⟩
  gread 8 t ht
  bstep xp hx
  bfrag readD_bwp (by vlt) with x1 h1
  bstep yp hy
  bfrag readD_bwp (by vlt) with y1 h2
  bfrag chainM_bwp hs _ (by dlt) (by dall) with both hb
  bstep eq he
  refine (muxD_bwp (by vlt) (by dlt) (by dlt)).step ?_
  intro tx _ _ _ ⟨_,⟨_,_,_,_⟩,htx⟩
  bstep j hj
  bstep lt hlt
  bstep six h6
  bstep seven h7
  bstep go hg
  bstep ptr hpt
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_,_,call,_⟩
  have c := call rfl rfl
  dsimp only at c
  rw [hg,hlt,maskOf_getLsbD_zero,h6,h7] at c
  have more : Names H m (v r.id) ((dwAt 2).v v) (v 10) (v 11)
      (decide ((v j.id).toNat < (v t.d.id).toNat)) (v j.id) (v ptr.id) (tx.v v) := by
    cases h : decide ((v j.id).toNat < (v t.d.id).toNat) <;> rw [h] at c
    · exact .done c
    · exact c
  rw [hj,hpt,htx,he,maskOf_getLsbD_zero,hb.1] at more
  simp only [decide_eq_true_eq,List.map_cons,List.map_nil,h1,h2,hx,hy] at more
  apply Names.step
  unfold param
  rw [← ht,← hl rfl]
  exact more

#assert_std_axioms settle_region touched_region

theorem rowInputs {cs : List Word} (hv : ∀ i < 29, V (2+i) = cs.getD i 0#64) :
    (dwAt 2).v V = dgAt cs 0 ∧ (dwAt 10).v V = dgAt cs 8 ∧ (dwAt 27).v V = dgAt cs 25 ∧ projectionV V = projected cs := by
  refine ⟨Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)),Dg.ext (hv 8 (by decide)) (hv 9 (by decide)) (hv 10 (by decide)) (hv 11 (by decide)),Dg.ext (hv 25 (by decide)) (hv 26 (by decide)) (hv 27 (by decide)) (hv 28 (by decide)),?_⟩
  have hm : (dwAt 6).v V = dgAt cs 4 := Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide))
  unfold projectionV projected
  rw [hm]
  simp only [show V 14 = cs.getD 12 0#64 from hv 12 (by decide),
    show V 16 = cs.getD 14 0#64 from hv 14 (by decide),
    show V 17 = cs.getD 15 0#64 from hv 15 (by decide),
    show V 18 = cs.getD 16 0#64 from hv 16 (by decide),
    show V 19 = cs.getD 17 0#64 from hv 17 (by decide),
    show V 20 = cs.getD 18 0#64 from hv 18 (by decide),
    show V 21 = cs.getD 19 0#64 from hv 19 (by decide),
    show V 22 = cs.getD 20 0#64 from hv 20 (by decide),
    show V 23 = cs.getD 21 0#64 from hv 21 (by decide),
    show V 24 = cs.getD 22 0#64 from hv 22 (by decide),
    show V 25 = cs.getD 23 0#64 from hv 23 (by decide),
    show V 26 = cs.getD 24 0#64 from hv 24 (by decide)]


theorem close_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 5 29 "close" close) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v e _ _ hv
  obtain ⟨x,y,rights,proj⟩ := rowInputs hv
  show SemBWP m sponge _ v _ true _ e close (fun r _ _ => progress H m (dgAt cs 0) (dgAt cs 8) (dgAt cs 25)
    (v r.id) 5 i (projected cs))
  rw [← x,← y,← rights,← proj]
  unfold close next lit
  gread 8 t ht
  gread 10 a ha
  gread 12 u hu
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,same⟩
  bstep _b prev
  bstep _a later
  have hLog9 : ∀ x f r fl0 fl1,
      ContractCallOk (contracts H) m ⟨9#64, 0#64, x, fl0, r, fl1, 0#64, [f]⟩ → r = logSteps x f 62 := by
    intro x f r fl0 fl1 hc
    have h := hc rfl
    simpa [contracts] using h (by decide : (0#64 : Word).toNat < 31)
  have hMul11 : ∀ x y ptr fl0 fl1,
      ContractCallOk (contracts H) m ⟨11#64, x, y, fl0, ptr, fl1, 0#64, []⟩ → join (m ptr).1 (m ptr).2 = x.toNat * y.toNat := by
    intro x y ptr fl0 fl1 hc; exact hc rfl
  bfrag cost_bwp (by vlt) (by vlt) (by vlt) hLog9 hMul11 with kb hkb
  bfrag cost_bwp (by vlt) (by vlt) (by vlt) hLog9 hMul11 with ka hka
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with before hb
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with after haf
  gle hasB
  gle hasA
  bstep old ho
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with including hfee
  bstep new hn
  gle solvent
  bstep diff hd
  bstep gain hg
  bstep z hz
  gread 2 place hplace
  gread 4 middle hmid
  gread 20 holder hhold
  gread 22 theirs htheir
  gread 18 number hnum
  bstep tag htag
  bfrag chainM_bwp hs _ (by dlt) (by dall) with salt hsalt
  bfrag hashD_bwp hs (by dlt) (by dlt) with start hstart
  refine (chainM_bwp hs _ (by dlt) (by dall)).step ?_
  intro tx _ _ _ ⟨_,⟨_,_,_,_⟩,htx⟩
  bstep ptr hptr
  bstep six h6
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_,_,call,_⟩
  intro _htab range _
  apply Rows.done
  have c := call rfl rfl
  dsimp only at c
  rw [h6,hz,hptr] at c
  change Names H m (v r.id) ((dwAt 10).v v) (v u.d.id) (v gain.id) true 0#64 24#64 (tx.v v) at c
  rw [(htx rfl).1] at c
  simp only [List.map_cons,List.map_nil,hstart.1,hsalt.1,hg,hd] at c
  simp only [DW.v,hz,htag] at c
  have cap : ∀ x k : Nat, k ≤ 512 → x ≤ k * (2^64-1) → x < 2^73 := by
    intro x k le bound
    -- The exponential of every row fits in a word strictly.
    omega
  simp only [InRange,projectionV] at range
  have bval := hkb (cap _ _ range.2.1 range.2.2.1)
  have aval := hka (cap _ _ range.2.1 range.2.2.2)
  rw [ho,sub_word hasB] at hfee
  rw [hfee,hn,sub_word hasA] at solvent
  rw [prev] at hb
  rw [later] at haf
  rw [hb,bval] at hasB
  rw [haf,aval] at hasA
  rw [hb,haf,bval,aval] at solvent
  unfold Closed state param advice firstTx issuer
  rw [← ht,← ha,← hu,← hplace,← hmid,← hhold,← htheir,← hnum]
  exact ⟨same rfl,congrArg BitVec.toNat prev,congrArg BitVec.toNat later,hasB,hasA,solvent,c⟩

#assert_std_axioms close_region

/-- One further word per row suffices to maintain the bound needed by
the logarithm normalizer. No bound on the sum is assumed at entry. -/
theorem advance {m : Heap} {s : Projection} (ok : InRange m s)
    (left : s.row.toNat < (state m).a.toNat)
    (x y : Word) (u : Projection) (idx : u.row = s.row + 1#64)
    (b : u.sumB = s.sumB + x.toNat) (a : u.sumA = s.sumA + y.toNat) :
    InRange m u := by
  unfold InRange at *
  rw [idx,b,a,ProofFission.Book.add_word (by change s.row.toNat + 1 < 18446744073709551616; omega), show (1#64).toNat = 1 from rfl]
  omega

theorem row_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 4 29 "row" row) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m j p cs _ v es₁ _ _ hv
  obtain ⟨x,y,rights,proj⟩ := rowInputs hv
  show SemBWP m sponge _ v _ true _ es₁ row (fun r _ _ => progress H m (dgAt cs 0) (dgAt cs 8) (dgAt cs 25)
    (v r.id) 4 j (projected cs))
  rw [← x,← y,← rights,← proj]
  unfold row lit
  dsimp only
  gread 8 t ht
  gread 10 a ha
  gread 12 u hu
  bstep z hz
  bstep unity hone
  bstep _ok mass
  bfrag shr62_bwp (by vlt) (by vlt) with old ho
  bfrag shr62_bwp (by vlt) (by vlt) with new hn
  gle minB
  gle minA
  bstep left hl
  bstep ptr hptr
  bstep right hr
  bstep db hdb
  have hFrac8 : ∀ f x r fl0 fl1,
      ContractCallOk (contracts H) m ⟨8#64, 0#64, f, fl0, r, fl1, 0#64, [x]⟩ →
      TableAt m → r.toNat = fracSteps x.toNat f 0 62 := by
    intro f x r fl0 fl1 hc htab
    have h := hc rfl
    simpa [contracts] using h htab (by decide : (0#64 : Word).toNat < 31)
  have hMul11 : ∀ x y ptr fl0 fl1,
      ContractCallOk (contracts H) m ⟨11#64, x, y, fl0, ptr, fl1, 0#64, []⟩ → join (m ptr).1 (m ptr).2 = x.toNat * y.toNat := by
    intro x y ptr fl0 fl1 hc; exact hc rfl
  bfrag expM_bwp (by vlt) (by vlt) (by vlt) (by vlt) hFrac8 hMul11 with e he
  bstep da hda
  bfrag expM_bwp (by vlt) (by vlt) (by vlt) (by vlt) hFrac8 hMul11 with f hf
  refine (Gauge.widen_bwp (by vlt)).step ?_
  intro we _ _ _ ⟨_,⟨_,_⟩,hwe⟩
  refine (wideAdd_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro sumB _ _ _ ⟨_,⟨_,_⟩,hsb⟩
  refine (Gauge.widen_bwp (by vlt)).step ?_
  intro wf _ _ _ ⟨_,⟨_,_⟩,hwf⟩
  refine (wideAdd_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro sumA _ _ _ ⟨_,⟨_,_⟩,hsa⟩
  bstep i hi
  bstep more hm
  bstep three h3
  bstep five h5
  bstep go hg
  bstep ptr' hp'
  bfrag minM_bwp (by vlt) (by vlt) with lb hminB
  bfrag minM_bwp (by vlt) (by vlt) with la hminA
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_,_,call,_⟩ htab range open_
  have c := call rfl rfl
  dsimp only at c
  rw [hg,hm,maskOf_getLsbD_zero,h3,h5] at c
  let next : Projection := ⟨(dwAt 6).v v,v i.id,(v z.id).toNat,join (v z.id) (v z.id),join (v z.id) (v z.id),
      readWide v sumB,readWide v sumA,(v lb.id).toNat,(v la.id).toNat⟩
  let k := if (v i.id).toNat < (v a.a.id).toNat then 3 else 5
  have cont : progress H m ((dwAt 2).v v) ((dwAt 10).v v) ((dwAt 27).v v) (v r.id) k (v z.id) next := by
    simp only [decide_eq_true_eq] at c
    unfold k
    by_cases lt : (v i.id).toNat < (v a.a.id).toNat
    · rw [ite_eq_left lt] at c ⊢
      exact c
    · rw [ite_eq_right lt] at c ⊢
      exact c
  rw [hwe] at hsb
  rw [hwf] at hsa
  have live := open_ (by decide)
  have bound := advance range live (v e.id) (v f.id) next hi hsb hsa
  have run := cont htab bound (by
    unfold k next state
    rw [← ha]
    intro kdiff
    exact Classical.byContradiction fun no => kdiff (ite_eq_right no))
  have he := he htab
  have hf := hf htab
  rw [hone] at mass
  rw [hdb,sub_word minB,ho] at he
  rw [hda,sub_word minA,hn] at hf
  rw [ho] at minB hminB
  rw [hn] at minA hminA
  refine Rows.row (by change (v 16).toNat = _; rw [mass]; rfl) ?_ ?_
  · unfold advice
    rw [← hu]
    exact ⟨minB,minA⟩
  · unfold state advice param
    rw [← ha,← hu,← ht]
    unfold next k at run
    rw [hi,hz,hsb,hsa,he,hf,hminB,hminA] at run
    exact run

#assert_std_axioms row_region

theorem legPtr_step (i : Word) : legPtr (i+1#64) = legPtr i + 6#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [legPtr,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat]
  omega

theorem legPtr_read (i : Word) :
    (i <<< (1 : UInt8).toNat) + (i <<< (2 : UInt8).toNat) + 24#64 = legPtr i := by
  apply BitVec.eq_of_toNat_eq
  simp only [legPtr,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, show (1 : UInt8).toNat = 1 from rfl,show (2 : UInt8).toNat = 2 from rfl]
  omega

theorem cell_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 3 29 "cell" cell) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m j p cs _ v es₁ hj _ hv
  obtain ⟨x,y,rights,proj⟩ := rowInputs hv
  show SemBWP m sponge _ v _ true _ es₁ cell (fun r _ _ => progress H m (dgAt cs 0) (dgAt cs 8) (dgAt cs 25)
    (v r.id) 3 j (projected cs))
  rw [← x,← y,← rights,← proj,← hj]
  unfold cell lit
  dsimp only
  gread 8 t ht
  bstep z hz
  bstep w hw
  bstep twice h2
  bstep four h4
  bstep six h6
  bstep pos hp
  bstep inv hrow
  bfrag Ladder.plus_bwp (by vlt) (by vlt) with mass hm
  have hMul11 : ∀ x y ptr fl0 fl1,
      ContractCallOk (contracts H) m ⟨11#64, x, y, fl0, ptr, fl1, 0#64, []⟩ → join (m ptr).1 (m ptr).2 = x.toNat * y.toNat := by
    intro x y ptr fl0 fl1 hc; exact hc rfl
  refine (mulD_bwp (by vlt) (by vlt) hMul11).step ?_
  intro pb _ _ _ ⟨_,⟨_,_⟩,b⟩
  refine (wideAdd_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro old _ _ _ ⟨_,⟨_,_⟩,ho⟩
  refine (mulD_bwp (by vlt) (by vlt) hMul11).step ?_
  intro pa _ _ _ ⟨_,⟨_,_⟩,a⟩
  refine (wideAdd_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro new _ _ _ ⟨_,⟨_,_⟩,hn⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro digest _ _ _ ⟨_,⟨_,_,_,_⟩,hd⟩
  bstep k hk
  bstep more hmore
  bstep three h3
  bstep four_ h4_
  bstep go hg
  bstep ptr hptr
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_,_,call,_⟩ htab range bound
  have c := call rfl rfl
  dsimp only at c
  rw [hg,hmore,maskOf_getLsbD_zero,h3,h4_] at c
  let u : Projection := ⟨digest.v v,v 14,(v mass.id).toNat,readWide v old,readWide v new,
      join (v 21) (v 22),join (v 23) (v 24),(v 25).toNat,(v 26).toNat⟩
  let phase := if (v k.id).toNat < (v t.d.id).toNat then 3 else 4
  have cont : progress H m ((dwAt 2).v v) ((dwAt 10).v v) ((dwAt 27).v v) (v r.id) phase (v k.id) u := by
    simp only [decide_eq_true_eq] at c
    unfold phase
    by_cases lt : (v k.id).toNat < (v t.d.id).toNat
    · rw [ite_eq_left lt] at c ⊢
      exact c
    · rw [ite_eq_right lt] at c ⊢
      exact c
  have run := cont htab range (fun _ => bound (by decide))
  have digest_ : digest.v v = H ((dwAt 6).v v) ⟨v 14,v 0,v w.1.id,0#64⟩ := by
    rw [(hd rfl).1]; simp only [DW.v,hz]; try rfl
  dsimp only [W.toConsPtr] at hrow
  rw [hp,h6,h2,h4,legPtr_read] at hrow
  unfold u phase at run
  rw [digest_,hk,hm,ho,hn,b,a,hrow.1,hrow.2] at run
  apply Rows.cell (v w.1.id)
  unfold param
  rw [← ht]
  exact run

#assert_std_axioms cell_region

theorem legInputs {cs : List Word} (hv : ∀ i < 32, V (2+i) = cs.getD i 0#64) :
    (dwAt 2).v V = dgAt cs 0 ∧ (dwAt 6).v V = dgAt cs 4 ∧ invV V = inventories cs := by
  refine ⟨Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide)),Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide)),?_⟩
  have hm8 : (dwAt 10).v V = dgAt cs 8 := Dg.ext (hv 8 (by decide)) (hv 9 (by decide)) (hv 10 (by decide)) (hv 11 (by decide))
  have hm12 : (dwAt 14).v V = dgAt cs 12 := Dg.ext (hv 12 (by decide)) (hv 13 (by decide)) (hv 14 (by decide)) (hv 15 (by decide))
  have hm16 : (dwAt 18).v V = dgAt cs 16 := Dg.ext (hv 16 (by decide)) (hv 17 (by decide)) (hv 18 (by decide)) (hv 19 (by decide))
  have hm28 : (dwAt 30).v V = dgAt cs 28 := Dg.ext (hv 28 (by decide)) (hv 29 (by decide)) (hv 30 (by decide)) (hv 31 (by decide))
  unfold invV inventories
  rw [hm8,hm12,hm16,hm28]
  simp only [show V 22 = cs.getD 20 0#64 from hv 20 (by decide),
    show V 23 = cs.getD 21 0#64 from hv 21 (by decide),
    show V 24 = cs.getD 22 0#64 from hv 22 (by decide),
    show V 25 = cs.getD 23 0#64 from hv 23 (by decide),
    show V 26 = cs.getD 24 0#64 from hv 24 (by decide),
    show V 27 = cs.getD 25 0#64 from hv 25 (by decide),
    show V 28 = cs.getD 26 0#64 from hv 26 (by decide),
    show V 29 = cs.getD 27 0#64 from hv 27 (by decide)]

theorem fees_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 2 32 "fees" fees) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v es₁ _ _ hv
  obtain ⟨x,y,inv⟩ := legInputs hv
  show SemBWP m sponge _ v _ true _ es₁ fees (fun r _ _ => legStep H m (dgAt cs 0) (dgAt cs 4)
    (v r.id) false i p (inventories cs))
  rw [← x,← y,← inv]
  unfold fees next lit
  bstep z hz
  gread 8 t ht
  gread 12 u hu
  gread 16 s hs
  bstep _sum1 s1
  bstep _sum2 s2
  bstep _min1 m1
  bstep _min2 m2
  have hMul11 : ∀ x y ptr fl0 fl1,
      ContractCallOk (contracts H) m ⟨11#64, x, y, fl0, ptr, fl1, 0#64, []⟩ → join (m ptr).1 (m ptr).2 = x.toNat * y.toNat := by
    intro x y ptr fl0 fl1 hc; exact hc rfl
  refine (checkDivD_bwp (by vlt) (by vlt) (by vlt) (by vlt) hMul11).step ?_
  intro _ _ _ _ ⟨_,_,gross⟩
  refine (mulD_bwp (by vlt) (by vlt) hMul11).step ?_
  intro g _ _ _ ⟨_,⟨_,_⟩,hg_prod⟩
  bstep span hspan
  refine (mulD_bwp (by vlt) (by vlt) hMul11).step ?_
  intro r _ _ _ ⟨_,⟨_,_⟩,hr_prod⟩
  refine (wideAdd_bwp (by vlt) (by vlt) (by vlt) (by vlt)).step ?_
  intro fee _ _ _ ⟨_,⟨_,_⟩,hf⟩
  bstep cap hcap
  bstep _limit small
  bstep successor hsucc
  bstep denom hden
  refine (mulD_bwp (by vlt) (by vlt) hMul11).step ?_
  intro limit _ _ _ ⟨_,⟨_,_⟩,hl_prod⟩
  bfrag wideLt_bwp (by vlt) (by vlt) (by vlt) (by vlt) with lt hlt
  bstep _lt paid
  refine (sameD_bwp (by dlt) (by dlt)).step ?_
  intro _ _ _ _ ⟨_,pre⟩
  bstep one h1
  bstep other h2
  bstep three h3
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro ret _ _ _ ⟨_,_,call,_⟩ htab positive bound interval
  have c := call rfl rfl
  dsimp only at c
  rw [h3] at c
  change progress H m ((dwAt 6).v v) ((dwAt 18).v v) ((dwAt 30).v v) (v ret.id) 3 (v z.id)
    ⟨(dwAt 10).v v,v z.id,(v z.id).toNat,join (v z.id) (v z.id),join (v z.id) (v z.id),
      join (v z.id) (v z.id),join (v z.id) (v z.id),(v one.id).toNat,(v other.id).toNat⟩ at c
  rw [hz,h1,h2] at c
  have rows := c htab (by exact ⟨bound,by change 0 ≤ 512; decide, by simp [join,w64], by simp [join,w64]⟩) (fun _ => positive)
  have spanOK : (v 26).toNat ≤ (v 27).toNat := interval rfl
  have ltFee := hlt.mp paid
  rw [hf, hg_prod, hr_prod, hl_prod, hspan, sub_word spanOK, hsucc, hden] at ltFee
  rw [hcap] at small
  have small' : (v u.d.id).toNat < 2^62 := small
  rw [ProofFission.Book.add_word (by change (v u.d.id).toNat + 1 < 18446744073709551616; omega)] at ltFee
  apply Legs.done
  unfold settled param advice expected
  rw [← ht,← hu,← hs]
  refine ⟨pre rfl,?_,?_,?_,gross,ltFee,rows⟩
  · change (v 28).toNat = 0
    rw [m1,hz]; rfl
  · change (v 29).toNat = 0
    rw [m2,hz]; rfl
  · simp only [invV,s1,s2,DW.v]

#assert_std_axioms fees_region

theorem entry_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract book sponge (contracts H) (region 0 8 "entry" entry) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i p cs _ v es₁ _ _ hv
  obtain ⟨x,y⟩ := Bands.inputs hv
  show SemBWP m sponge _ v _ true _ es₁ entry (fun r _ _ => Accepted H m (dgAt cs 0) (dgAt cs 4) (v r.id))
  rw [← x,← y]
  unfold entry next lit
  gread 8 t ht
  gread 10 a ha
  bstep z hz
  bstep one hu
  bstep _positive lp
  gle ub
  bstep two h2
  gle few
  bstep maxK h64
  gle many
  bstep _states nonempty
  bstep maxRows h512
  gle rows
  bstep _cash1 cb
  bstep _cash2 ca
  refine (smallM_bwp (by vlt)).step ?_
  intro _ _ _ _ ⟨_,retired⟩
  bstep k7 hk7
  bstep tabPtr htabPtr
  refine (checkTable_bwp (by vlt) 31).step ?_
  intro _ _ _ _ ⟨_, htable⟩
  bstep tag htag
  gread 18 serial hnum
  gread 14 market hmarket
  refine (chainM_bwp hs _ (by dlt) (by dall)).step ?_
  intro digest _ _ _ ⟨_,⟨_,_,_,_⟩,hm⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro b _ _ _ ⟨_,⟨_,_,_,_⟩,hb⟩
  refine (hashD_bwp hs (by dlt) (by dlt)).step ?_
  intro after _ _ _ ⟨_,⟨_,_,_,_⟩,haf⟩
  bstep ptr hptr
  bstep high_ hhigh
  bstep first h1
  refine (bwp_callW (by vlt) (by vlt) (by vlt) ?_).weaken ?_
  · intro wire hw
    simp only [DW.wires,dwAt,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;> vlt
  intro r _ _ _ ⟨_,_,call,_⟩
  have c := call rfl rfl
  dsimp only at c
  rw [h1] at c
  change legStep H m ((dwAt 2).v v) ((dwAt 6).v v) (v r.id) true (v z.id) (v ptr.id)
    ⟨digest.v v,b.v v,after.v v,join (v z.id) (v z.id),join (v z.id) (v z.id),(v high_.id).toNat,
      (v z.id).toNat,(v one.id).toNat,(v one.id).toNat,⟨v z.id,v z.id,v z.id,v z.id⟩⟩ at c
  rw [(hm rfl).1,(hb rfl).1,(haf rfl).1,hz,hptr,hhigh,hu] at c
  simp only [List.map_cons,List.map_nil,DW.v,htag,hz] at c
  rw [hz] at lp nonempty
  rw [hu] at ub cb ca
  rw [h2] at few
  rw [h64] at many
  rw [h512] at rows
  unfold Accepted start param state
  rw [← ht,← ha,← hnum,← hmarket]
  have htab : TableAt m := by
    unfold TableAt
    have hp7 : v tabPtr.1.id = (m (w64 7)).1 := by
      have := htabPtr.1; dsimp only [W.toConsPtr] at this; rw [hk7] at this; exact this
    rw [← hp7]
    exact htable
  refine ⟨lp,ub,few,many,nonempty,rows,cb,ca,retired rfl,c htab ?_ ?_ (fun h => by contradiction)⟩
  · unfold state; rw [← ha]; exact nonempty
  · unfold state; rw [← ha]; exact rows

theorem frac_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 8 1 "frac" fracLoop) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i f cs _ v e hi hf hv
  have hx : v 2 = cs.getD 0 0#64 := hv 0 (by decide)
  show SemBWP m sponge _ v _ true _ e fracLoop (fun r _ _ =>
    TableAt m → i.toNat < 31 → (v r.id).toNat = fracSteps (cs.getD 0 0#64).toNat f (2 * i.toNat) (62 - 2 * i.toNat))
  rw [← hi, ← hf, ← hx]
  unfold fracLoop next lit
  dsimp only
  bstep k7 hk7
  bstep pPair hpPair
  bstep idx hidx
  bstep cPair hcPair
  have hMul10 : ∀ a b r fl0 fl1,
      ContractCallOk (contracts H) m ⟨10#64, a, b, fl0, r, fl1, 0#64, []⟩ → r.toNat = a.toNat * b.toNat / 2^62 := by
    intro a b r fl0 fl1 hc; exact hc rfl
  bfrag fracPair_bwp (by vlt) (by vlt) (by vlt) hMul10 with a ha
  bstep f1 hf1
  bfrag fracPair_bwp (by vlt) (by vlt) (by vlt) hMul10 with b hb
  bstep j hj
  bstep k31 hk31
  bstep more hmore
  refine bwp_withGuard_bind (by vlt) fun g' _ _ _ _ => ?_
  bstep f2 hf2
  bstep k8 hk8
  refine (bwp_callW (carry := [b]) (by vlt) (by vlt) (by vlt) (by intro w hw; simp at hw; subst hw; vlt)).weaken ?_
  intro r _ _ _ ⟨_, _, hcall, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by vlt) (by vlt) (by vlt))).weaken ?_
  intro out _ _ _ ⟨_, hout, _, eout⟩
  intro htab hilt
  have hp7 : v pPair.1.id = (m (w64 7)).1 := by
    have := hpPair.1; dsimp only [W.toConsPtr] at this; rw [hk7] at this; exact this
  have hiw : v 0 = w64 (v 0).toNat := by apply BitVec.eq_of_toNat_eq; simp [w64]
  have haddr : v idx.id = (m (w64 7)).1 + w64 (v 0).toNat := by
    dsimp only at hidx; rw [hidx, hp7, ← hiw]
  have hc1 : v cPair.1.id = w64 (ScoringDealer.table (2 * (v 0).toNat + 1)) := by
    have h1 := hcPair.1; dsimp only [W.toConsPtr] at h1; rw [h1, haddr]
    exact (htab (v 0).toNat hilt).1
  have hc2 : v cPair.2.id = w64 (ScoringDealer.table (2 * (v 0).toNat + 2)) := by
    have h2 := hcPair.2; dsimp only [W.toConsPtr] at h2; rw [h2, haddr]
    exact (htab (v 0).toNat hilt).2
  have hmod1 : (w64 (ScoringDealer.table (2 * (v 0).toNat + 1))).toNat = ScoringDealer.table (2 * (v 0).toNat + 1) := by
    rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (table_range _ (by omega))]
  have hmod2 : (w64 (ScoringDealer.table (2 * (v 0).toNat + 2))).toNat = ScoringDealer.table (2 * (v 0).toNat + 2) := by
    rw [w64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (table_range _ (by omega))]
  dsimp only at ha hb hf1 hj
  rw [hc1, hmod1] at ha
  rw [hc2, hmod2, hf1, show (1 : UInt8).toNat = 1 from rfl] at hb
  have hsh2 : (v 1 <<< (1 : Nat)) <<< (1 : Nat) = v 1 <<< (2 : UInt8).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : UInt8).toNat = 2 from rfl]
    rw [Nat.mod_mul_mod, Nat.mul_assoc]
  have hrem : 62 - 2 * (v 0).toNat = (62 - 2 * ((v 0).toNat + 1)) + 2 := by omega
  have hj_nat : (v j.id).toNat = (v 0).toNat + 1 := by
    rw [hj, ProofFission.Book.add_word (by change (v 0).toNat + 1 < 2^64; omega)]; rfl
  rw [hrem]
  unfold fracSteps
  dsimp only
  rw [← ha]
  unfold fracSteps
  dsimp only
  rw [show 2 * (v 0).toNat + 1 + 1 = 2 * (v 0).toNat + 2 by omega, ← hb, hsh2]
  rw [eout, hmore, maskOf_getLsbD_zero, hk31, hj_nat]
  by_cases hlt31 : (v 0).toNat + 1 < 31
  · rw [ite_eq_left (by simpa [w64] using hlt31)]
    have hgt : (true && (v more.id).getLsbD 0) = true := by
      rw [hmore, maskOf_getLsbD_zero, hk31, hj_nat]; simpa [w64] using hlt31
    have hc8 := hcall hgt rfl
    simp only [List.map_cons, List.map_nil, hk8, hf2] at hc8
    change TableAt m → (v j.id).toNat < 31 →
      (v r.id).toNat = fracSteps (v b.id).toNat (v 1 <<< (2 : UInt8).toNat) (2 * (v j.id).toNat) (62 - 2 * (v j.id).toNat) at hc8
    have hres := hc8 htab (by rw [hj_nat]; exact hlt31)
    rw [hj_nat] at hres
    simpa only [show 2 * ((v 0).toNat + 1) = 2 * (v 0).toNat + 2 by omega] using hres
  · rw [ite_eq_right (by simpa [w64] using hlt31)]
    have h0 : 62 - 2 * ((v 0).toNat + 1) = 0 := by omega
    rw [h0]; rfl

theorem log_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 9 1 "log" logLoop) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m i x cs _ v e hi hx hv
  have hf : v 2 = cs.getD 0 0#64 := hv 0 (by decide)
  show SemBWP m sponge _ v _ true _ e logLoop (fun r _ _ =>
    i.toNat < 31 → v r.id = logSteps x (cs.getD 0 0#64) (62 - 2 * i.toNat))
  rw [← hi, ← hx, ← hf]
  unfold logLoop next lit
  dsimp only
  have hMul10 : ∀ a b r fl0 fl1,
      ContractCallOk (contracts H) m ⟨10#64, a, b, fl0, r, fl1, 0#64, []⟩ → r.toNat = a.toNat * b.toNat / 2^62 := by
    intro a b r fl0 fl1 hc; exact hc rfl
  refine (logPair_bwp (by vlt) (by vlt) hMul10).step ?_
  intro a _ _ _ ⟨_, ⟨_, _⟩, ha⟩
  refine (logPair_bwp (by vlt) (by vlt) hMul10).step ?_
  intro b _ _ _ ⟨_, ⟨_, _⟩, hb⟩
  bstep j hj
  bstep k31 hk31
  bstep more hmore
  refine bwp_withGuard_bind (by vlt) fun g' _ _ _ _ => ?_
  bstep k9 hk9
  refine (bwp_callW (carry := [b.2]) (by vlt) (by vlt) (by vlt) (by intro w hw; simp at hw; subst hw; vlt)).weaken ?_
  intro r _ _ _ ⟨_, _, hcall, _⟩
  refine (SemBWP.of_semWP (wp_muxW (by vlt) (by vlt) (by vlt))).weaken ?_
  intro out _ _ _ ⟨_, hout, _, eout⟩
  intro hilt
  dsimp only at hj
  have hj_nat : (v j.id).toNat = (v 0).toNat + 1 := by
    rw [hj, ProofFission.Book.add_word (by change (v 0).toNat + 1 < 2^64; omega)]; rfl
  have hrem : 62 - 2 * (v 0).toNat = (62 - 2 * ((v 0).toNat + 1)) + 2 := by omega
  rw [hrem]
  unfold logSteps
  dsimp only
  rw [← ha]
  unfold logSteps
  dsimp only
  rw [← hb]
  dsimp only
  rw [eout, hmore, maskOf_getLsbD_zero, hk31, hj_nat]
  by_cases hlt31 : (v 0).toNat + 1 < 31
  · rw [ite_eq_left (by simpa [w64] using hlt31)]
    have hgt : (true && (v more.id).getLsbD 0) = true := by
      rw [hmore, maskOf_getLsbD_zero, hk31, hj_nat]; simpa [w64] using hlt31
    have hc9 := hcall hgt rfl
    simp only [List.map_cons, List.map_nil, hk9] at hc9
    change (v j.id).toNat < 31 → v r.id = logSteps (v b.1.id) (v b.2.id) (62 - 2 * (v j.id).toNat) at hc9
    have hres := hc9 (by rw [hj_nat]; exact hlt31)
    rw [hj_nat] at hres
    exact hres
  · rw [ite_eq_right (by simpa [w64] using hlt31)]
    have h0 : 62 - 2 * ((v 0).toNat + 1) = 0 := by omega
    rw [h0]; rfl

theorem mulShr62_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 10 0 "mul_shr62" mulShr62) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m a b _ _ v e ha hb _
  show SemBWP m sponge _ v _ true _ e mulShr62 (fun r _ _ => (v r.id).toNat = a.toNat * b.toNat / 2^62)
  rw [← ha, ← hb]
  unfold mulShr62
  refine (mul64Pure_bwp (by vlt) (by vlt)).step ?_
  intro p _ _ _ ⟨_, ⟨_, _⟩, hp⟩
  refine (shr62_bwp (by vlt) (by vlt)).weaken ?_
  intro r _ _ _ ⟨_, _, hr⟩
  rw [hr, hp]

theorem mulPair_region (H : Comp) :
    RegionSatisfiesContract book sponge (contracts H) (region 11 0 "mul_pair" mulPair) := by
  unfold region
  rw [← SemM.regionC_eq_regionCF]
  apply regionSatisfiesContract_of_bwp
  intro m a b _ _ v e ha hb _
  show SemBWP m sponge _ v _ true _ e mulPair (fun r _ _ => join (m (v r.id)).1 (m (v r.id)).2 = a.toNat * b.toNat)
  rw [← ha, ← hb]
  unfold mulPair
  refine (mul64Pure_bwp (by vlt) (by vlt)).step ?_
  intro p _ _ _ ⟨_, ⟨_, _⟩, hp⟩
  refine (bwp_consAllocW (by vlt) (by vlt)).step ?_
  intro cell _ _ _ ⟨_, _, hcell, _⟩
  refine .pure fun _ _ _ => ?_
  have hc := hcell rfl
  dsimp only [W.fromConsPtr]
  rw [hc]
  exact hp

#assert_std_axioms entry_region frac_region log_region mulShr62_region mulPair_region

end PanZk.Zkvm.GeneralVenueBook.Dealer
