-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.Limbs
import PanZk.Zkvm.ProofFission.Regions
import PanZk.Zkvm.ProofFission.Venue

/-!
# The parts a lane of a venue's book ends an order with

`feeInM` takes the fee from what comes in, `settleM` puts what the venue answers with through its fees and decides whether the order
is filled, and `slipM` adds the order with what it was paid to the digest. Each is proved once to be the function of `Venue.lean`.
-/

namespace PanZk.Zkvm.ProofFission.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

/-- The fee on `n` that comes in, and `n` without it; `u` is the fee before its cap. -/
def feeInM (d : W .u64) (sell : W .mask) (t : DW) (n u : W .u64) : SemM (W .u64 × W .u64) := do
  let r ← muxW sell t.c t.a
  let c ← muxW sell t.d t.b
  let _ ← restM n r u d d
  let i ← minM u c
  let net ← n -w i
  pure (i, net)

/-- The end of an order that puts `net` in beside the fee `i` and is owed `gross`, when `fin`: the pool after, what is paid, and
whether it is filled. `v` is the fee on `gross` before its cap. -/
def settleM (zero d lim : W .u64) (sell fin : W .mask) (pool t : DW) (i net least gross v : W .u64) : SemM (DW × W .u64 × W .mask) := do
  let a ← muxW sell pool.b pool.a
  let ea ← muxW sell pool.d pool.c
  let b ← muxW sell pool.a pool.b
  let eb ← muxW sell pool.c pool.d
  let ro ← muxW sell t.a t.c
  let co ← muxW sell t.b t.d
  let _ ← restM gross ro v d d
  let f ← minM v co
  let out ← gross -w f
  let a₁ ← a +w net
  let ea₁ ← ea +w i
  let all ← a₁ +w ea₁
  let fits ← all <w lim
  let enough ← least <=w out
  let some_ ← neZeroW out
  let covers ← gross <=w b
  let ok₁ ← fits &&w enough
  let ok₂ ← ok₁ &&w some_
  let ok₃ ← ok₂ &&w covers
  let ok ← fin &&w ok₃
  let b₁ ← b -w gross
  let eb₁ ← eb +w f
  let a' ← muxW ok a₁ a
  let ea' ← muxW ok ea₁ ea
  let b' ← muxW ok b₁ b
  let eb' ← muxW ok eb₁ eb
  let paid ← muxW ok out zero
  let px ← muxW sell b' a'
  let py ← muxW sell a' b'
  let fx ← muxW sell eb' ea'
  let fy ← muxW sell ea' eb'
  pure (⟨px, py, fx, fy⟩, paid, ok)

/-- The balances and the terms are in range: what the pool holds in all of each asset. -/
def balancesM (d lim : W .u64) (pool t : DW) : SemM (W .u64 × W .u64) := do
  requireLeW t.a d
  requireLeW t.c d
  requireLtW pool.a lim
  requireLtW pool.b lim
  requireLtW pool.c lim
  requireLtW pool.d lim
  let s0 ← pool.a +w pool.c
  let s1 ← pool.b +w pool.d
  requireLtW s0 lim
  requireLtW s1 lim
  pure (s0, s1)

/-- The digest `acc` with the block `x` more, and `y` when there are two; as it was unless `done`. -/
def slipM (done two : W .mask) (acc x y : DW) : SemM DW := do
  let h₁ ← withGuard done (hashD acc x)
  let both ← done &&w two
  let h₂ ← withGuard both (hashD h₁ y)
  let h ← muxD two h₂ h₁
  muxD done h acc


section
variable {H : Comp} {Q : Asked} {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem feeInM_bwp {d m u : W .u64} {sell : W .mask} {t : DW} {sb : Bool} (hd : V d.id = den) (es' : V sell.id = maskOf sb)
    (h0 : d.id < n) (h1 : sell.id < n) (ht : t.Lt n) (h2 : m.id < n) (h3 : u.id < n) (ok : (termsOf (t.v V)).Ok) :
    SemBWP mem sponge CallOk V g true n es (feeInM d sell t m u) (fun r n' _ => n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧
      (V r.1.id).toNat = (if sb then (termsOf (t.v V)).transfer else (termsOf (t.v V)).fee).of (V m.id).toNat ∧
      (V r.2.id).toNat = (V m.id).toNat - (V r.1.id).toNat ∧ (V r.1.id).toNat ≤ (V m.id).toNat) := by
  obtain ⟨_, _, _, _⟩ := ht
  unfold feeInM
  bstep r e1
  bstep c e2
  bfrag restM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) with w r1
  bfrag minM_bwp (by wlt) (by wlt) with i e3
  bstep net e4
  rw [es', maskOf_getLsbD_zero] at e1 e2
  rw [hd] at r1
  have cov : Covers ((V m.id).toNat * (V r.id).toNat) (V u.id).toNat := r1
  have fee : (V i.id).toNat = (if sb then (termsOf (t.v V)).transfer else (termsOf (t.v V)).fee).of (V m.id).toNat := by
    rw [e3, cov.eq, e1, e2]; cases sb <;> rfl
  have le : (V i.id).toNat ≤ (V m.id).toNat := by
    rw [fee]; cases sb
    · exact Rate.of_le ok.fee _
    · exact Rate.of_le ok.transfer _
  exact .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, fee, by rw [e4]; exact sub_word le, le⟩

/-- What the words of an order's end are, on the two sides of the pool. -/
theorem settled_words {a ea b eb i net least gross f out a₁ ea₁ all : Word} {ri ci ro co amount : Nat}
    (hi : i.toNat = Rate.of ⟨ri, ci⟩ amount) (hle : i.toNat ≤ amount) (hn : net.toNat = amount - i.toNat)
    (hf : f.toNat = Rate.of ⟨ro, co⟩ gross.toNat) (ho : ro ≤ parts) (hout : out = gross - f) (h1 : a₁ = a + net) (h2 : ea₁ = ea + i)
    (h3 : all = a₁ + ea₁) (ha : a.toNat + ea.toNat < lim) (hb : b.toNat + eb.toNat < lim) (am : amount < lim) :
    let ok := ((decide (all.toNat < lim) && decide (least.toNat ≤ out.toNat)) && decide (out ≠ 0#64)) && decide (gross.toNat ≤ b.toNat)
    settled ⟨ri, ci⟩ ⟨ro, co⟩ ⟨a.toNat, ea.toNat⟩ ⟨b.toNat, eb.toNat⟩ amount gross.toNat least.toNat =
      (⟨(if ok then a₁ else a).toNat, (if ok then ea₁ else ea).toNat⟩,
       ⟨(if ok then b - gross else b).toNat, (if ok then eb + f else eb).toNat⟩, (if ok then out else 0#64).toNat) ∧
    (ok = true ↔ (settled ⟨ri, ci⟩ ⟨ro, co⟩ ⟨a.toNat, ea.toNat⟩ ⟨b.toNat, eb.toNat⟩ amount gross.toNat least.toNat).2.2 ≠ 0) := by
  intro ok
  have fl : f.toNat ≤ gross.toNat := by rw [hf]; exact Rate.of_le ho _
  have o₁ : out.toNat = gross.toNat - f.toNat := by rw [hout]; exact sub_word fl
  unfold lim at ha hb am
  have a₂ : a₁.toNat = a.toNat + (amount - i.toNat) := by rw [h1, add_word (by omega), hn]
  have e₂ : ea₁.toNat = ea.toNat + i.toNat := by rw [h2, add_word (by omega)]
  have all₁ : all.toNat = a.toNat + ea.toNat + amount := by rw [h3, add_word (by omega)]; omega
  have nz : out ≠ 0#64 ↔ gross.toNat - f.toNat ≠ 0 := by
    rw [← o₁, ne_eq, ne_eq, ← BitVec.toNat_inj]; exact Iff.rfl
  have okv : ok = true ↔ a.toNat + ea.toNat + amount < lim ∧ least.toNat ≤ gross.toNat - f.toNat ∧ gross.toNat - f.toNat ≠ 0 ∧ gross.toNat ≤ b.toNat := by
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq, all₁, nz, o₁, and_assoc]
  simp only [settled, Half.held, ← hi, ← hf]
  by_cases c : a.toNat + ea.toNat + amount < lim ∧ least.toNat ≤ gross.toNat - f.toNat ∧ gross.toNat - f.toNat ≠ 0 ∧ gross.toNat ≤ b.toNat
  · have t := okv.2 c
    rw [ite_eq_left c]
    have b₁ : (b - gross).toNat = b.toNat - gross.toNat := sub_word c.2.2.2
    have b₂ : (eb + f).toNat = eb.toNat + f.toNat := add_word (by omega)
    simp only [t, ite_true, a₂, e₂, b₁, b₂, o₁, true_iff]
    exact ⟨trivial, c.2.2.1⟩
  · have t : ok = false := by
      cases h : ok
      · rfl
      · exact absurd (okv.1 h) c
    rw [ite_eq_right c]
    simp only [t, Bool.false_eq_true, ite_false, false_iff]
    exact ⟨rfl, fun h => h rfl⟩

set_option maxHeartbeats 800000 in
theorem settleM_bwp {zero d lim_ i net least gross v m : W .u64} {sell fin : W .mask} {pool t : DW} {sb fb : Bool} (z : V zero.id = 0#64)
    (hd : V d.id = den) (hl : V lim_.id = 0x4000000000000000#64) (es' : V sell.id = maskOf sb) (ef : V fin.id = maskOf fb)
    (h0 : zero.id < n) (h1 : d.id < n) (h2 : lim_.id < n) (h3 : sell.id < n) (h4 : fin.id < n) (hp : pool.Lt n) (ht : t.Lt n)
    (h5 : i.id < n) (h6 : net.id < n) (h7 : least.id < n) (h8 : gross.id < n) (h9 : v.id < n)
    (okt : (termsOf (t.v V)).Ok) (okp : (poolOf (pool.v V)).Ok) (am : (V m.id).toNat < lim)
    (hi : (V i.id).toNat = (if sb then (termsOf (t.v V)).transfer else (termsOf (t.v V)).fee).of (V m.id).toNat)
    (hn : (V net.id).toNat = (V m.id).toNat - (V i.id).toNat) (hle : (V i.id).toNat ≤ (V m.id).toNat) :
    SemBWP mem sponge CallOk V g true n es (settleM zero d lim_ sell fin pool t i net least gross v) (fun r n' _ => n ≤ n' ∧
      (r.1.Lt n' ∧ r.2.1.id < n' ∧ r.2.2.id < n') ∧
      (let w := swapped (termsOf (t.v V)) (poolOf (pool.v V)) sb (V m.id).toNat (V gross.id).toNat (V least.id).toNat
       let ok := fb && decide (w.2 ≠ 0)
       V r.2.2.id = maskOf ok ∧ poolOf (r.1.v V) = (if ok then w.1 else poolOf (pool.v V)) ∧ (V r.2.1.id).toNat = if ok then w.2 else 0)) := by
  obtain ⟨_, _, _, _⟩ := hp
  obtain ⟨_, _, _, _⟩ := ht
  unfold settleM
  bstep a e1
  bstep ea e2
  bstep b e3
  bstep eb e4
  bstep ro e5
  bstep co e6
  bfrag restM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) with w r1
  bfrag minM_bwp (by wlt) (by wlt) with f e7
  bstep out e8
  bstep a₁ e9
  bstep ea₁ e10
  bstep all e11
  bone (wp_ltW (by wlt) (by wlt)) with fits e12
  bone (wp_leW (by wlt) (by wlt)) with enough e13
  bstep some_ e14
  bone (wp_leW (by wlt) (by wlt)) with covers e15
  bstep ok₁ e16
  bstep ok₂ e17
  bstep ok₃ e18
  bstep ok e19
  bstep b₁ e20
  bstep eb₁ e21
  bstep a' e22
  bstep ea' e23
  bstep b' e24
  bstep eb' e25
  bstep paid e26
  bstep px e27
  bstep py e28
  bstep fx e29
  bstep fy e30
  refine .pure fun _ _ _ => ⟨by omega, ⟨by dlt, by wlt, by wlt⟩, ?_⟩
  rw [es', maskOf_getLsbD_zero] at e1 e2 e3 e4 e5 e6 e27 e28 e29 e30
  rw [hd] at r1
  rw [e18, e17, e16, e15, e14, e13, e12, hl, ef, maskOf_and_val', maskOf_and_val', maskOf_and_val', maskOf_and_val'] at e19
  have cov : Covers ((V gross.id).toNat * (V ro.id).toNat) (V v.id).toNat := r1
  have hf : (V f.id).toNat = Rate.of ⟨(V ro.id).toNat, (V co.id).toNat⟩ (V gross.id).toNat := by rw [e7, cov.eq]; rfl
  have sides : (V a.id).toNat + (V ea.id).toNat < lim ∧ (V b.id).toNat + (V eb.id).toNat < lim := by
    rw [e1, e2, e3, e4]; cases sb
    · exact ⟨okp.sol, okp.token⟩
    · exact ⟨okp.token, okp.sol⟩
  have hro : (V ro.id).toNat ≤ parts := by rw [e5]; cases sb; exact okt.transfer; exact okt.fee
  have key := fun ri ci (h : (V i.id).toNat = Rate.of ⟨ri, ci⟩ (V m.id).toNat) =>
    settled_words (least := V least.id) h hle hn hf hro e8 e9 e10 e11 sides.1 sides.2 am
  have lim_eq : (0x4000000000000000#64 : Word).toNat = lim := rfl
  rw [lim_eq] at e19
  have conv : ∀ c : Bool, (maskOf c).getLsbD 0 = c := maskOf_getLsbD_zero
  rw [e19, conv] at e22 e23 e24 e25 e26
  rw [z] at e26
  rw [e20] at e24
  rw [e21] at e25
  dsimp only
  cases sb with
  | true =>
    simp only [ite_true] at e1 e2 e3 e4 e5 e6 e27 e28 e29 e30 hi
    obtain ⟨k₁, k₂⟩ := key _ _ hi
    generalize hok : (((decide ((V all.id).toNat < lim) && decide ((V least.id).toNat ≤ (V out.id).toNat)) && decide (V out.id ≠ 0#64)) &&
      decide ((V gross.id).toNat ≤ (V b.id).toNat)) = okb at *
    simp only [swapped, ite_true]
    generalize hres : settled (termsOf (t.v V)).transfer (termsOf (t.v V)).fee (poolOf (pool.v V)).token (poolOf (pool.v V)).sol (V m.id).toNat
        (V gross.id).toNat (V least.id).toNat = res
    rw [e5, e6] at k₁ k₂
    have ok2 : decide (res.2.2 ≠ 0) = okb := by
      have : okb = true ↔ res.2.2 ≠ 0 := by rw [← hres]; rw [e1, e2, e3, e4] at k₂; exact k₂
      cases okb
      · simpa using this
      · simpa using this
    have side := k₁
    rw [e1, e2, e3, e4] at side
    have side := hres.symm.trans side
    rw [ok2]
    refine ⟨e19, ?_, ?_⟩
    · rw [side]
      simp only [DW.v, poolOf, e27, e28, e29, e30, e22, e23, e24, e25]
      cases fb <;> cases okb <;>
        simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, Pool.of, e1, e2, e3, e4]
    · rw [side, e26]
      cases fb <;> cases okb <;> simp
  | false =>
    simp only [Bool.false_eq_true, ite_false] at e1 e2 e3 e4 e5 e6 e27 e28 e29 e30 hi
    obtain ⟨k₁, k₂⟩ := key _ _ hi
    generalize hok : (((decide ((V all.id).toNat < lim) && decide ((V least.id).toNat ≤ (V out.id).toNat)) && decide (V out.id ≠ 0#64)) &&
      decide ((V gross.id).toNat ≤ (V b.id).toNat)) = okb at *
    simp only [swapped, Bool.false_eq_true, ite_false]
    generalize hres : settled (termsOf (t.v V)).fee (termsOf (t.v V)).transfer (poolOf (pool.v V)).sol (poolOf (pool.v V)).token (V m.id).toNat
        (V gross.id).toNat (V least.id).toNat = res
    rw [e5, e6] at k₁ k₂
    have ok2 : decide (res.2.2 ≠ 0) = okb := by
      have : okb = true ↔ res.2.2 ≠ 0 := by rw [← hres]; rw [e1, e2, e3, e4] at k₂; exact k₂
      cases okb
      · simpa using this
      · simpa using this
    have side := k₁
    rw [e1, e2, e3, e4] at side
    have side := hres.symm.trans side
    rw [ok2]
    refine ⟨e19, ?_, ?_⟩
    · rw [side]
      simp only [DW.v, poolOf, e27, e28, e29, e30, e22, e23, e24, e25]
      cases fb <;> cases okb <;>
        simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true, ite_false, ite_true, Pool.of, e1, e2, e3, e4]
    · rw [side, e26]
      cases fb <;> cases okb <;> simp

theorem balancesM_bwp {d lim_ : W .u64} {pool t : DW} (hd : V d.id = den) (hl : V lim_.id = 0x4000000000000000#64) (h0 : d.id < n)
    (h1 : lim_.id < n) (hp : pool.Lt n) (ht : t.Lt n) :
    SemBWP mem sponge CallOk V g true n es (balancesM d lim_ pool t) (fun r n' _ => n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧
      (poolOf (pool.v V)).Ok ∧ (termsOf (t.v V)).Ok ∧ V r.1.id = V pool.a.id + V pool.c.id ∧ V r.2.id = V pool.b.id + V pool.d.id) := by
  obtain ⟨_, _, _, _⟩ := hp
  obtain ⟨_, _, _, _⟩ := ht
  unfold balancesM
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, t1⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, t2⟩
  bstep u l1
  bstep u l2
  bstep u l3
  bstep u l4
  bstep s0 h3
  bstep s1 h4
  bstep u l5
  bstep u l6
  rw [hl] at l1 l2 l3 l4 l5 l6
  have l1 : (V pool.a.id).toNat < 4611686018427387904 := l1
  have l2 : (V pool.b.id).toNat < 4611686018427387904 := l2
  have l3 : (V pool.c.id).toNat < 4611686018427387904 := l3
  have l4 : (V pool.d.id).toNat < 4611686018427387904 := l4
  rw [h3, add_word (by omega)] at l5
  rw [h4, add_word (by omega)] at l6
  have t1 := t1 rfl
  have t2 := t2 rfl
  rw [hd] at t1 t2
  exact .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, ⟨l5, l6⟩, ⟨t1, t2⟩, h3, h4⟩

theorem slipM_bwp (hs : IsComp H Q sponge) {done two : W .mask} {acc x y : DW} {db tb : Bool} (ed : V done.id = maskOf db)
    (et : V two.id = maskOf tb) (h0 : done.id < n) (h1 : two.id < n) (ha : acc.Lt n) (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g true n es (slipM done two acc x y) (fun r n' _ => n ≤ n' ∧ r.Lt n' ∧
      (db = false → r.v V = acc.v V) ∧
      (db = true → r.v V = chainFrom H (acc.v V) (if tb then [x.v V, y.v V] else [x.v V]) ∧
        ChainIn H Q (acc.v V) (if tb then [x.v V, y.v V] else [x.v V]))) := by
  have db' : (V done.id).getLsbD 0 = db := by rw [ed, maskOf_getLsbD_zero]
  have tb' : (V two.id).getLsbD 0 = tb := by rw [et, maskOf_getLsbD_zero]
  unfold slipM
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro h₁ _ _ _ ⟨_, _, e1⟩
  bstep both e2
  rw [ed, et, maskOf_and_val'] at e2
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro h₂ _ _ _ ⟨_, _, e3⟩
  refine (muxD_bwp (by wlt) (by dlt) (by dlt)).step ?_
  intro h _ _ _ ⟨_, _, e4⟩
  refine (muxD_bwp (by wlt) (by dlt) (by dlt)).weaken ?_
  intro r _ _ _ ⟨_, hr, e5⟩
  rw [db'] at e5
  rw [tb'] at e4
  rw [Bool.true_and, db'] at e1
  rw [Bool.true_and, e2, maskOf_getLsbD_zero] at e3
  refine ⟨by omega, hr, fun f => ?_, fun f => ?_⟩
  · rw [e5, f]; rfl
  · subst f
    have e1 := e1 rfl
    rw [e5, ite_eq_left rfl, e4]
    cases tb with
    | false => exact ⟨e1.1, e1.2, trivial⟩
    | true =>
      have e3 := e3 rfl
      rw [e1.1] at e3
      exact ⟨e3.1, e1.2, e3.2, trivial⟩
end

#assert_std_axioms feeInM_bwp settled_words settleM_bwp balancesM_bwp slipM_bwp

end PanZk.Zkvm.ProofFission.Book
