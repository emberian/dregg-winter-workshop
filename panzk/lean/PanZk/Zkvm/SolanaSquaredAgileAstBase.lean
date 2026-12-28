-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileSound
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramWords

/-!
# The dictionary and numeral calls of the agile verifier

The dictionary check runs in the entry region. The numeral rules carry its conclusion as a
condition on the same heap. All hashes retain the blocks the machine queried. Region 11
shifts all four words and checks the final remainder, including when the bit count is zero.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile.Ast

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Contract (Nm comp asked Flat flat_bits flat_index)
open PanZk.ZkLean (Expr)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64 exprBounded64)
open PanZk.ZkLean.KernelPrelude (bitsE indexE)
open PanZk.ZkLean.VaultFloor (Bits bitsOf)
open PanZk.ZkLean.AgileVerifier (bitsVal)

set_option autoImplicit false

open PanZk.Zkvm.SolanaSquared.Contract
  (dg blk plain_nm appM_bwp withG_bwp bit_mask mask_not shr1 low_bit arg1W_bwp)
open PanZk.ZkLean.SemVmBook (domLvlNode domExprNode lvlHash lvlListHash hashPair)
open PanZk.ZkLean.SemVmBookSound (exprHashBlocks lvlHashBlocks lvlListHashBlocks)

/-- The actual 33 entries read by the Agile book, including the instantiated equality. -/
def Dict (H : Sponge64) (Q : Block64 → Prop) (mem : Heap) : Prop :=
  ∀ c : K, Nm H Q (recAt mem (BitVec.ofNat 64 (dict + 2 * c.at))) c.term

variable {H : Sponge64} {Q : Block64 → Prop} {mem : Heap} {sponge : SpongeRel}
  {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem constV_bwp (c : K) : SemBWP mem sponge CallOk V g gVal n es (constK c) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
    (gVal = true → o.v V = recAt mem (BitVec.ofNat 64 (dict + 2 * c.at)))) := by
  unfold constK
  bstep p h
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, e⟩
  exact ⟨by omega, ho, fun t => by rw [e t, h]⟩

theorem constK_bwp (c : K) : SemBWP mem sponge CallOk V g gVal n es (constK c) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
    (gVal = true → Dict H Q mem → Nm H Q (o.v V) c.term)) :=
  (constV_bwp c).weaken fun _ _ _ _ ⟨a, b, e⟩ => ⟨a, b, fun t d => by rw [e t]; exact d c⟩

theorem plainM_bwp (hs : IsComp (comp H) (asked Q) sponge) {expr three zero : W .u64} {none_ : DW} (he : V expr.id = domExprNode) (ht : V three.id = 3#64) (hz : V zero.id = 0#64)
    (hn : none_.v V = dg (lvlListHash H [])) (q₀ : Q (domLvlNode, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)) : ∀ (l : List K) {n : Nat} {es : ESt}, expr.id < n → three.id < n → zero.id < n → none_.Lt n →
    SemBWP mem sponge CallOk V g true n es (plainM expr three zero none_ l) (fun _ n' _ => n ≤ n' ∧
      ∀ c ∈ l, Nm H Q (recAt mem (BitVec.ofNat 64 (dict + 2 * c.at))) c.constE)
  | [], n, es, _, _, _, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, fun _ h => absurd h List.not_mem_nil⟩
  | c :: l, n, es, h1, h2, h3, h4 => by
    unfold plainM
    bstep i e1
    bfrag hashD_bwp hs (by dlt) (by dlt) with x e2
    bfrag constV_bwp c with y e4
    refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
    intro _ _ _ _ ⟨_, e5⟩
    have e5 := e5 rfl
    refine (plainM_bwp hs he ht hz hn q₀ l (by omega) (by omega) (by omega) (by dlt)).weaken ?_
    intro _ _ _ _ ⟨_, rest⟩
    refine ⟨by omega, fun c' hc' => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · have e2 := e2
      simp only [dwv, he, ht, hz, e1] at e2
      rw [← e4, e5, e2.1]
      exact plain_nm hn q₀ e2.2
    · exact rest c' hc'

theorem plain_all (c : K) (h : c ≠ .eqBits) : c ∈ plain ∧ c.term = c.constE := by cases c <;> first | exact absurd rfl h | exact ⟨by decide, rfl⟩

set_option maxHeartbeats 1000000 in
theorem dictM_bwp (hs : IsComp (comp H) (asked Q) sponge) :
    SemBWP mem sponge CallOk V g true n es dictM (fun _ n' _ => n ≤ n' ∧ True ∧ Dict H Q mem) := by
  unfold dictM
  bstep zero h0
  bstep one h1
  bstep three h3
  bstep five h5
  bstep six h6
  bstep lvl hl
  bstep expr he
  bfrag hashD_bwp hs (by dlt) (by dlt) with none_ hn
  simp only [dwv, h0, h5, hl] at hn
  have q₀ : Q (domLvlNode, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64) := hn.2
  have hn' : none_.v V = dg (lvlListHash H []) := hn.1
  refine SemBWP.step (plainM_bwp hs he h3 h0 hn' q₀ plain (by wlt) (by wlt) (by wlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, hp⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with l0 e0
  lts
  bfrag hashD_bwp hs (by dlt) (by dlt) with l1 e1
  bfrag hashD_bwp hs (by dlt) (by dlt) with p ep
  lts
  bfrag hashD_bwp hs (by dlt) (by dlt) with us eu
  lts
  bstep eq h7
  bfrag hashD_bwp hs (by dlt) (by dlt) with e ee
  bstep bits h8
  bfrag hashD_bwp hs (by dlt) (by dlt) with b eb
  bfrag appM_bwp hs (by dlt) (by dlt) with x ex
  bfrag constV_bwp .eqBits with y ey
  refine (sameD_bwp (by dlt) (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, exy⟩
  have exy := exy rfl
  simp only [dwv, h0, h1, h3, h6, hl, he, h7, h8] at e0 e1 eu ee eb
  have b0 : l0.v V = dg (lvlHash H .zero) := e0.1
  have b1 : l1.v V = dg (lvlHash H (.succ .zero)) := by
    rw [e1.1, show V l0.a.id = (l0.v V).a from rfl, show V l0.b.id = (l0.v V).b from rfl, show V l0.c.id = (l0.v V).c from rfl, show V l0.d.id = (l0.v V).d from rfl, b0]; rfl
  have b2 : p.v V = dg (hashPair H (lvlHash H (.succ .zero)) (lvlListHash H [])) := by rw [ep.1, b1, hn']; rfl
  have b3 : us.v V = dg (lvlListHash H [.succ .zero]) := by
    rw [eu.1, show V p.a.id = (p.v V).a from rfl, show V p.b.id = (p.v V).b from rfl, show V p.c.id = (p.v V).c from rfl, show V p.d.id = (p.v V).d from rfl, b2]; rfl
  have nEq : Nm H Q (e.v V) (.const 1 [.succ .zero]) := by
    refine ⟨by rw [ee.1, b3]; rfl, fun x hx => ?_⟩
    simp only [exprHashBlocks, lvlListHashBlocks, lvlHashBlocks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | (rfl | rfl) | rfl
    · have q := ee.2; rw [b3] at q; exact q
    · have q := eu.2
      rw [show V p.a.id = (p.v V).a from rfl, show V p.b.id = (p.v V).b from rfl, show V p.c.id = (p.v V).c from rfl, show V p.d.id = (p.v V).d from rfl, b2] at q; exact q
    · have q := ep.2; rw [b1, hn'] at q; exact q
    · have q := e1.2
      rw [show V l0.a.id = (l0.v V).a from rfl, show V l0.b.id = (l0.v V).b from rfl, show V l0.c.id = (l0.v V).c from rfl, show V l0.d.id = (l0.v V).d from rfl, b0] at q; exact q
    · exact e0.2
    · exact q₀
  have nBits : Nm H Q (b.v V) (.const 19 []) := by rw [eb.1]; exact plain_nm hn' q₀ eb.2
  refine ⟨by omega, trivial, fun c => ?_⟩
  by_cases h : c = .eqBits
  · subst h
    rw [← ey, exy]
    exact ex _ _ rfl rfl nEq nBits
  · obtain ⟨m, t⟩ := plain_all c h
    rw [t]; exact hp c m

/-! ## Numerals -/

def NatC (H : Sponge64) (Q : Block64 → Prop) : RegionContract := fun mem x _ _ ret =>
  Dict H Q mem → Nm H Q (recAt mem ret) (indexE x.toNat)

/-- Region 11, specialized to its canonical integer mode. The finder uses a different mode. -/
def Canon (H : Sponge64) (Q : Block64 → Prop) (n : Word) (x d : Dg) : Prop :=
  Nm H Q d (bitsE (bitsOf x.nat)) ∧ (n ≠ 0#64 → x.nat ≠ 0)

def BitsC (H : Sponge64) (Q : Block64 → Prop) : RegionContract := fun mem n mode cs ret =>
  Dict H Q mem → mode ≠ 0#64 → Canon H Q n (dgAt cs 0) (recAt mem ret)

/-- The ordinary call rule with the contract selected by the actual region word. -/
def Gives (mem : Heap) (CallOk : SRec → Prop) (i : Nat) (C : RegionContract) : Prop :=
  ∀ r, CallOk r → r.region = BitVec.ofNat 64 i → r.status = 0#64 →
    C mem r.arg0 r.arg1 r.carry r.ret

theorem call_bwp {i : Nat} {C : RegionContract} (hc : Gives mem CallOk i C)
    {callee a0 a1 : W .u64} {carry : List (W .u64)} (e : V callee.id = BitVec.ofNat 64 i)
    (hk : callee.id < n) (h0 : a0.id < n) (h1 : a1.id < n) (hb : ∀ w ∈ carry, w.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (callW callee a0 a1 carry)
      (fun r n' _ => n ≤ n' ∧ r.id < n' ∧
        (gVal = true → C mem (V a0.id) (V a1.id) (carry.map fun w => V w.id) (V r.id))) :=
  (bwp_callW hk h0 h1 hb).weaken fun _ _ _ _ ⟨a, b, c, _⟩ =>
    ⟨Nat.le_of_lt a, b, fun t => hc _ (c t) e rfl⟩

theorem nat_bwp (hs : IsComp (comp H) (asked Q) sponge)
    (ih : Gives mem CallOk natId (NatC H Q)) :
    SemBWP mem sponge CallOk V ⟨2⟩ true 3 es natProg (fun o _ _ => NatC H Q mem (V 0) (V 1) [] (V o.id)) := by
  unfold natProg
  bstep v h1
  bstep zero h2
  bstep one h2'
  bstep self h3
  bstep more h4
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun o => V v.id ≠ 0#64 → Dict H Q mem → Nm H Q (recAt mem (V o.id)) (indexE (V v.id).toNat)) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bstep h e1
    refine SemBWP.step (call_bwp ih h3 (by wlt) (by wlt) (by wlt) (fun _ h => absurd h List.not_mem_nil)) ?_
    intro r _ _ _ ⟨_, _, e2⟩
    bfrag readD_bwp (by wlt) with t e3
    bfrag constK_bwp (H := H) (Q := Q) .natSucc with f e5
    bfrag appM_bwp hs (by dlt) (by dlt) with x e8
    refine (allocD_bwp (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, ho, e9⟩
    refine ⟨by omega, ho, fun tr nz d => ?_⟩
    have e2 : Nm H Q (recAt mem (V r.id)) (indexE (V h.id).toNat) := e2 tr d
    have pos : (V v.id).toNat ≠ 0 := fun z => nz (BitVec.eq_of_toNat_eq z)
    have e : (V v.id).toNat = (V h.id).toNat + 1 := by
      have := (V v.id).isLt
      rw [e1, h2', BitVec.toNat_sub]; show _ = (2 ^ 64 - 1 + _) % 2 ^ 64 + 1; omega
    rw [← e3 tr] at e2
    rw [e9 tr, e]
    exact e8 tr _ _ (K.flat .natSucc) (flat_index _) (e5 tr d) e2
  intro r _ _ _ ⟨_, _, hr⟩
  bstep last h5
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n') (fun o => Dict H Q mem → Nm H Q (recAt mem (V o.id)) K.natZero.term) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bfrag constK_bwp (H := H) (Q := Q) .natZero with x e1
    refine (allocD_bwp (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, ho, e2⟩
    exact ⟨by omega, ho, fun tr d => by rw [e2 tr]; exact e1 tr d⟩
  intro e _ _ _ ⟨_, _, he⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, ho⟩ d
  rw [ho, h4, bit_mask]
  have he := he rfl
  rw [h5, h4, mask_not, bit_mask] at he
  have hr := hr rfl
  rw [h4, bit_mask] at hr
  rw [← h1.2]
  by_cases z : V v.id = 0#64
  · simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at he ⊢
    exact he trivial d
  · simp only [z, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hr ⊢
    exact hr trivial trivial d

private theorem shr1_or (x y : Word) :
    (x >>> 1 ||| y <<< 63).toNat = x.toNat / 2 + y.toNat % 2 * 2 ^ 63 := by
  have hx := x.isLt
  have e : (y <<< 63).toNat = (y.toNat % 2) <<< 63 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_or, e, shr_toNat, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  exact Nat.add_comm _ _

theorem shr1_nat (x : Dg) : (shr1 x).nat = x.nat / 2 := by
  simp only [shr1, Dg.nat, shr1_or, shr_toNat]
  omega

private theorem next_nonzero {n : Word} {x d : Dg} (nz : n ≠ 0#64)
    (last : n = 1#64 → x.a.getLsbD 0 = true) (h : Canon H Q (n - 1#64) (shr1 x) d) :
    x.nat ≠ 0 := by
  intro z
  by_cases one : n = 1#64
  · have e := last one
    rw [low_bit, nat_low, z] at e
    contradiction
  · have h' := h.2 (by
      intro e
      apply one
      have := n.isLt
      have ne : n.toNat ≠ 0 := fun eq => nz (BitVec.eq_of_toNat_eq eq)
      have e' := congrArg BitVec.toNat e
      rw [BitVec.toNat_sub] at e'
      apply BitVec.eq_of_toNat_eq
      change (2 ^ 64 - 1 + n.toNat) % 2 ^ 64 = 0 at e'
      change n.toNat = 1
      omega)
    rw [shr1_nat, z] at h'
    exact h' rfl

private theorem digit (x : Dg) : x.a.getLsbD 0 = decide (x.nat % 2 = 1) := by
  rw [low_bit, nat_low, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]

set_option maxHeartbeats 1800000 in
theorem bits_bwp (hs : IsComp (comp H) (asked Q) sponge)
    (ih : Gives mem CallOk bitsId (BitsC H Q)) {cs : List Word}
    (hv : ∀ i < 4, V (2 + i) = cs.getD i 0#64) :
    SemBWP mem sponge CallOk V ⟨6⟩ true 7 es bits256Prog
      (fun o _ _ => BitsC H Q mem (V 0) (V 1) cs (V o.id)) := by
  have hx : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  unfold bits256Prog
  bstep v h1
  bfrag arg1W_bwp (by wlt) with mode hm
  bstep zero h0
  bstep one ho
  bstep self hk
  bstep more h4
  let x := (dwAt 2).v V
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n')
    (fun o => V v.id ≠ 0#64 → Dict H Q mem → V mode.id ≠ 0#64 →
      Canon H Q (V v.id) x (recAt mem (V o.id))) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bstep isOne hOne
    bstep isCanon hc
    bstep checkMsb hmsb
    bstep odd e4
    refine SemBWP.step (withG_bwp (fun _ _ => True) (fun _ => (V odd.id).getLsbD 0 = true)
      (by wlt) ?_) ?_
    · intro _ _ _ _ _ _
      exact (SemBWP.of_semWP (wp_requireW (by wlt))).weaken
        fun _ _ _ _ ⟨l, _, h⟩ => ⟨Nat.le_of_lt l, trivial, h⟩
    intro _ _ _ _ ⟨_, _, hodd⟩
    bstep a1 a1e
    bstep a2 a2e
    bstep a3 a3e
    bstep b1 b1e
    bstep b2 b2e
    bstep b3 b3e
    bstep c1 c1e
    bstep c2 c2e
    bstep c3 c3e
    bstep d1 d1e
    bstep j e1
    refine SemBWP.step (call_bwp ih hk (by wlt) (by wlt) (by wlt) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> wlt)) ?_
    intro r _ _ _ ⟨_, _, e2⟩
    bfrag readD_bwp (by wlt) with t e3
    bfrag constK_bwp (H := H) (Q := Q) .bitsB1 with yes e5
    bfrag constK_bwp (H := H) (Q := Q) .bitsB0 with no e6
    bfrag muxD_bwp (by wlt) (by dlt) (by dlt) with f e7
    bfrag appM_bwp hs (by dlt) (by dlt) with out e8
    refine (allocD_bwp (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, hout, e9⟩
    refine ⟨by omega, hout, fun tr nz d canon => ?_⟩
    have htail : Canon H Q (V j.id) ⟨V a3.id, V b3.id, V c3.id, V d1.id⟩
        (recAt mem (V r.id)) := e2 tr d canon
    have sh : (⟨V a3.id, V b3.id, V c3.id, V d1.id⟩ : Dg) = shr1 x := by
      rw [a3e, a1e, a2e, b3e, b1e, b2e, c3e, c1e, c2e, d1e]; rfl
    rw [← e3 tr, sh, e1, ho] at htail
    have last : V v.id = 1#64 → x.a.getLsbD 0 = true := by
      intro hone
      have hm' := hodd tr (by rw [hmsb, hOne, hc, ho, hone, decide_eq_true canon]; rfl)
      rw [e4, bit_mask] at hm'
      exact hm'
    have pos := next_nonzero nz last htail
    refine ⟨?_, fun _ => pos⟩
    have ht := htail.1
    rw [shr1_nat] at ht
    rw [e9 tr, Contract.bits_step pos]
    refine e8 tr _ _ (by split <;> rfl) (flat_bits _) ?_ ht
    rw [e7, e4, bit_mask]
    change Nm H Q (if x.a.getLsbD 0 then _ else _) _
    rw [digit]
    by_cases q : x.nat % 2 = 1
    · simp only [q, decide_true, ↓reduceIte]; exact e5 tr d
    · simp only [q, decide_false, Bool.false_eq_true, ↓reduceIte]; exact e6 tr d
  intro r _ _ _ ⟨_, _, hr⟩
  bstep last h5
  refine SemBWP.step (withG_bwp (fun o n' => o.id < n')
    (fun o => Dict H Q mem → Canon H Q 0#64 x (recAt mem (V o.id))) (by wlt) ?_) ?_
  · intro g' b n₀ es₀ _ _
    bstep a ha
    bstep ab hab
    bstep hi hhi
    bstep _u hu
    bfrag constK_bwp (H := H) (Q := Q) .bitsNil with nilV hn
    refine (allocD_bwp (by dlt)).weaken ?_
    intro o _ _ _ ⟨_, hout, hh⟩
    refine ⟨by omega, hout, fun tr d => ⟨?_, fun h => absurd rfl h⟩⟩
    have h := hu tr
    rw [hhi, hab, ha, h0, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff] at h
    have z : x = Dg.zero := Dg.ext h.1.1.1 h.1.1.2 h.1.2 h.2
    rw [hh tr, z, nat_zero, show bitsOf 0 = .nil by rw [bitsOf]; rfl]
    exact hn tr d
  intro e _ _ _ ⟨_, _, he⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, hv'⟩ d canon
  have he := he rfl
  have hr := hr rfl
  rw [h5, h4, mask_not, bit_mask] at he
  rw [h4, bit_mask] at hr
  rw [hv', h4, bit_mask, ← h1.2, ← hx]
  by_cases z : V v.id = 0#64
  · simp only [z, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at he ⊢
    exact he trivial d
  · simp only [z, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hr ⊢
    exact hr trivial trivial d (hm.symm ▸ canon)

theorem natHashM_bwp (ih : Gives mem CallOk natId (NatC H Q)) {v : W .u64} (hv : v.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (natHashM v)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
        (gVal = true → Dict H Q mem → Nm H Q (o.v V) (indexE (V v.id).toNat))) := by
  unfold natHashM
  bstep zero h0
  bstep k hk
  bfrag call_bwp ih hk (by wlt) (by wlt) (by wlt) (fun _ h => absurd h List.not_mem_nil) with r hr
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, e⟩
  exact ⟨by omega, ho, fun t d => by rw [e t]; exact hr t d⟩

theorem bitsHashM_bwp (ih : Gives mem CallOk bitsId (BitsC H Q))
    {len mode : W .u64} {x : DW} (hl : len.id < n) (hm : mode.id < n) (hx : x.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (bitsHashM len mode x)
      (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true → Dict H Q mem → V mode.id = 1#64 →
        Nm H Q (o.v V) (bitsE (bitsOf (x.v V).nat)))) := by
  unfold bitsHashM
  bstep k hk
  bfrag call_bwp ih hk (by wlt) (by wlt) (by wlt) (by wall) with r hr
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, ho, e⟩
  refine ⟨by omega, ho, fun t d one => ?_⟩
  rw [e t]
  exact (hr t d (by rw [one]; decide)).1

#assert_std_axioms dictM_bwp nat_bwp bits_bwp natHashM_bwp bitsHashM_bwp

end PanZk.Zkvm.SolanaSquared.Agile.Ast
