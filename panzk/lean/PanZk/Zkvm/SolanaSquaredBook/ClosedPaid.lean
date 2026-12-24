-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedRules

/-! # The lane of an ordered transfer of tokens meets its contract -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

variable {H : Comp} {Q : Asked} {P : Permutation} {sponge : SpongeRel}

section
variable {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem twelve {α : Type} {l : List α} (h : l.length = 12) : ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11, l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, rfl⟩

set_option maxHeartbeats 1000000 in
/-- **The digest of a Token account's data**, which is of an account that is live. -/
theorem dataM_bwp (hp : IsPerm P sponge) {mint owner : DW} {r : List (W .u64)} {zero one : W .u64} (h₁ : mint.Lt n) (h₂ : owner.Lt n) (len : r.length = 12)
    (hr : ∀ w ∈ r, w.id < n) (hz : zero.id < n) (z : V zero.id = 0#64) (ho : one.id < n) (v1 : V one.id = 1#64) :
    SemBWP mem sponge CallOk V g true n es (dataM mint owner r zero one) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (⟨mint.v V, owner.v V, r.map fun w => V w.id⟩ : TokenData).Live ∧ o.v V = (⟨mint.v V, owner.v V, r.map fun w => V w.id⟩ : TokenData).digest P) := by
  unfold dataM
  refine (SemBWP.of_semWP (wp_shrW (getD_lt hr hz 4))).step ?_
  intro u _ _ _ ⟨_, _, _, e1⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, q1⟩
  bstep low e2
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le (getD_lt hr hz 5) (by omega)) (by omega))).step ?_
  intro v _ _ _ ⟨_, _, _, e3⟩
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, q2⟩
  bstep five e4
  refine (SemBWP.of_semWP (wp_requireLtW (Nat.lt_of_lt_of_le (getD_lt hr hz 11) (by omega)) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, q3⟩
  bstep c0 k0
  bstep c1 k1
  bstep c2 k2
  bstep c3 k3
  bstep c4 k4
  bstep c5 k5
  bstep c6 k6
  bstep c7 k7
  bstep c8 k8
  bstep c9 k9
  bstep c10 k10
  refine SemBWP.step (spillM_bwp 16 48 (by wlt) ?_) ?_
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((hw | hw) | rfl) | hw
    · exact Nat.lt_of_lt_of_le (wires_lt h₁ _ hw) (by omega)
    · exact Nat.lt_of_lt_of_le (wires_lt h₂ _ hw) (by omega)
    · omega
    · exact Nat.lt_of_lt_of_le (hr _ hw) (by omega)
  intro s _ _ _ ⟨_, ⟨ls, hs⟩, vs⟩
  have ls : s.length = 21 := by rw [ls]; simp [DW.wires, len]
  bstep pad e5
  refine (SemBWP.of_semWP (wp_xorW (Nat.lt_of_lt_of_le (getD_lt hs (by omega) 20) (by omega)) (by omega))).step ?_
  intro t _ _ _ ⟨_, _, _, e6⟩
  bstep top e7
  refine SemBWP.step (twoBlocksM_bwp hp (by simp [ls]) ?_ (by wlt) z) ?_
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hw) | rfl) | (rfl | rfl)
    all_goals first
      | omega
      | exact Nat.lt_of_lt_of_le (hs _ (List.mem_of_mem_take hw)) (by omega)
  intro o _ _ _ ⟨_, ⟨lo, ho'⟩, vo⟩
  refine .pure fun _ _ _ => ⟨by omega, headD_lt lo ho', ⟨by simp [len], ?_, ?_, ?_⟩, ?_⟩
  · have := q1 rfl; rw [e1, v1, getD_v V z] at this; exact this
  · have := q2 rfl; rw [e3, e2, z, getD_v V z] at this; exact this
  · have := q3 rfl; rw [e4, getD_v V z] at this; exact this
  · rw [headD_v lo, vo]
    have e : (mint.wires ++ owner.wires ++ [zero] ++ r).map (fun w => V w.id) =
        (mint.v V).words ++ (owner.v V).words ++ [0#64] ++ r.map fun w => V w.id := by
      simp only [List.map_append, List.map_cons, List.map_nil, z]; rfl
    simp only [TokenData.digest, TokenData.blocks, List.map_append, List.map_cons, List.map_nil, List.map_take, vs, e, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, e5, e6,
      e7, z, getD_v V z]
    rfl

theorem paidSaltM_bwp (hp : IsPerm P sponge) {payer src dst t life : DW} {a zero : W .u64} (h₁ : payer.Lt n) (h₂ : src.Lt n) (h₃ : dst.Lt n) (h₄ : t.Lt n)
    (h₅ : life.Lt n) (ha : a.id < n) (hz : zero.id < n) (z : V zero.id = 0#64) (vt : t.v V = tokenKey) (p : Paid) (e₁ : p.payer = payer.v V) (e₂ : p.src = src.v V)
    (e₃ : p.dst = dst.v V) (e₄ : p.life = life.v V) (e₅ : p.n = V a.id) :
    SemBWP mem sponge CallOk V g gVal n es (paidSaltM payer src dst t life a zero) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ o.v V = (Order.tokens p).salt P) := by
  unfold paidSaltM
  bstep c0 k0
  bstep c1 k1
  bstep c2 k2
  bstep c3 k3
  bstep c4 k4
  bstep c5 k5
  bstep c6 k6
  bstep c7 k7
  refine SemBWP.step (twoBlocksM_bwp hp (by simp [DW.wires]) ?_ (by wlt) z) ?_
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hw
    rcases hw with ((((rfl | rfl | rfl | rfl | rfl) | hw) | hw) | hw) | ((((hw | hw) | (rfl | rfl | rfl)) | ⟨_, rfl⟩) | rfl)
    all_goals first
      | omega
      | exact Nat.lt_of_lt_of_le (wires_lt h₁ _ hw) (by omega)
      | exact Nat.lt_of_lt_of_le (wires_lt h₂ _ hw) (by omega)
      | exact Nat.lt_of_lt_of_le (wires_lt h₃ _ hw) (by omega)
      | exact Nat.lt_of_lt_of_le (wires_lt h₄ _ hw) (by omega)
      | exact Nat.lt_of_lt_of_le (wires_lt h₅ _ hw) (by omega)
  intro o _ _ _ ⟨_, ⟨lo, ho⟩, vo⟩
  refine .pure fun _ _ _ => ⟨by omega, headD_lt lo ho, ?_⟩
  rw [headD_v lo, vo]
  simp only [Order.salt, Paid.blocks, e₁, e₂, e₃, e₄, e₅, ← vt, List.map_append, List.map_cons, List.map_nil, List.map_replicate, DW.wires, DW.v, Dg.words, k0, k1, k2, k3,
    k4, k5, k6, k7, z]

theorem tokensM_bwp (hs : IsComp H Q sponge) {z k x : DW} {two lam a m : W .u64} (hz : z.Lt n) (hk : k.Lt n) (hx : x.Lt n) (h2 : two.id < n) (hl : lam.id < n)
    (ha : a.id < n) (hm : m.id < n) (vz : z.v V = Dg.zero) (v2 : V two.id = 2#64) :
    SemBWP mem sponge CallOk V g gVal n es (tokensM z k x two lam a m) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → o.v V = leafOf H (k.v V) (some (tokens (V lam.id) (V a.id) (V m.id) (x.v V))) ∧
        ChainIn H Q Dg.zero (enc (wide (k.v V)) (tokens (V lam.id) (V a.id) (V m.id) (x.v V))))) := by
  unfold tokensM
  refine (chainM_bwp hs _ (by dlt) ?_).weaken ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro y (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hk
    · exact hx
    · exact ⟨h2, hl, ha, hm⟩
    all_goals exact hz
  intro o _ _ _ ⟨l, ho, h⟩
  refine ⟨l, ho, fun t => ?_⟩
  have h := h t
  have w : DW.v V ⟨two, lam, a, m⟩ = ⟨2#64, w64 (V lam.id).toNat, V a.id, w64 (V m.id).toNat⟩ := by simp only [DW.v, v2, w64_of]
  simp only [List.map_cons, List.map_nil, vz, w] at h
  simpa only [leafOf, tokens, enc, nar_wide, chain] using h

theorem less {a b c : Word} (ha : a.toNat < lim) (hb : b.toNat < lim) (h : c = a - b) (hc : c.toNat < lim) : b.toNat ≤ a.toNat := by
  subst h
  have ha := lt_lim ha; have hb := lt_lim hb; have hc := lt_lim hc
  rw [BitVec.toNat_sub] at hc
  omega

/-- Every amount is one, and what each has after. -/
structure AmountsOk (n l a ls b ld l₁ a₁ b₁ : Word) : Prop where
  small : n.toNat < lim ∧ l.toNat < lim ∧ a.toNat < lim ∧ ls.toNat < lim ∧ b.toNat < lim ∧ ld.toNat < lim
  fee : feeW.toNat ≤ l.toNat
  covers : n.toNat ≤ a.toNat
  fits : b.toNat + n.toNat < lim
  after : l₁ = l - feeW ∧ a₁ = a - n ∧ b₁ = b + n
  some : n ≠ 0#64 ∧ ls ≠ 0#64 ∧ ld ≠ 0#64

theorem paidAmountsM_bwp {m l a ls b ld fee : W .u64} (h₁ : m.id < n) (h₂ : l.id < n) (h₃ : a.id < n) (h₄ : ls.id < n) (h₅ : b.id < n) (h₆ : ld.id < n)
    (h₇ : fee.id < n) (vf : V fee.id = feeW) :
    SemBWP mem sponge CallOk V g true n es (paidAmountsM m l a ls b ld fee) (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.1.id < n' ∧ o.2.2.id < n') ∧
      AmountsOk (V m.id) (V l.id) (V a.id) (V ls.id) (V b.id) (V ld.id) (V o.1.id) (V o.2.1.id) (V o.2.2.id)) := by
  unfold paidAmountsM
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a1⟩; have a1 := a1 rfl
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a2⟩; have a2 := a2 rfl
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a3⟩; have a3 := a3 rfl
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a4⟩; have a4 := a4 rfl
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a5⟩; have a5 := a5 rfl
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a6⟩; have a6 := a6 rfl
  bstep l₁ e1
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a7⟩; have a7 := a7 rfl
  bstep a₁ e2
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a8⟩; have a8 := a8 rfl
  bstep b₁ e3
  refine SemBWP.step (amountM_bwp (by wlt)) ?_
  intro _ _ _ _ ⟨_, a9⟩; have a9 := a9 rfl
  bstep s₁ f1
  bstep u1 f2
  bstep s₂ f3
  bstep u2 f4
  bstep s₃ f5
  bstep u3 f6
  rw [f1, maskOf_getLsbD_zero, decide_eq_true_eq] at f2
  rw [f3, maskOf_getLsbD_zero, decide_eq_true_eq] at f4
  rw [f5, maskOf_getLsbD_zero, decide_eq_true_eq] at f6
  rw [vf] at e1
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt⟩, ⟨a1, a2, a3, a4, a5, a6⟩, less a2 (by decide) e1 a7, less a3 a1 e2 a8, ?_, ⟨e1, e2, e3⟩, f2, f4, f6⟩
  have := a9; rw [e3, BitVec.toNat_add] at this
  have x := lt_lim a1; have y := lt_lim a5
  rwa [Nat.mod_eq_of_lt (by omega)] at this

end

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
/-- **A lane of a transfer of tokens meets its contract.** -/
theorem paid_region (hs : IsComp H Q sponge) (hp : IsPerm P sponge) :
    RegionSatisfiesContract closedStepBook sponge (closedContracts H Q P) paidSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have ha : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ht : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hh : (V 10, V 11, V 12) = hereAt cs := by rw [hereAt, ← hvc 8 (by decide), ← hvc 9 (by decide), ← hvc 10 (by decide)]
  have hi : DW.v V (dwAt 13) = dgAt cs 11 := Dg.ext (hvc 11 (by decide)) (hvc 12 (by decide)) (hvc 13 (by decide)) (hvc 14 (by decide))
  clear hvc
  show SemBWP mem sponge _ V _ true _ es₁ paidProg (fun _ _ _ => cs.length = 15 ∧ Rest H Q P (dgAt cs 11) (hereAt cs) (dgAt cs 0) (dgAt cs 4))
  rw [← ha, ← ht, ← hh, ← hi]
  unfold paidProg
  dsimp only
  bstep p hp0
  bstep zero h0
  bstep one h1
  bstep two h2
  bfrag readD_bwp (by wlt) with payer i1
  bstep p₁ i2
  bfrag readD_bwp (by wlt) with src i3
  bstep p₂ i4
  bfrag readD_bwp (by wlt) with dst i5
  bstep p₃ i6
  bfrag readD_bwp (by wlt) with life i7
  rename_i hlife
  have ⟨_, _, _, _⟩ := hlife
  bstep u1 l0
  bstep u2 l1
  bstep u3 l2
  bstep p₄ i8
  bstep x i9
  bstep p₅ i10
  bstep y i11
  bstep p₆ i12
  bstep w i13
  bstep p₇ i14
  bstep s i15
  bstep p₈ i16
  bfrag readD_bwp (by wlt) with mint i17
  bstep p₉ i18
  refine SemBWP.step (cellsM_bwp 6 (by wlt)) ?_
  intro r _ _ _ ⟨_, lr, hr⟩
  bstep q₀ i19
  bfrag readD_bwp (by wlt) with owner i20
  bstep q₁ i21
  refine SemBWP.step (cellsM_bwp 6 (by wlt)) ?_
  intro r' _ _ _ ⟨_, lr', hr'⟩
  bstep fee h3
  refine SemBWP.step (paidAmountsM_bwp (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) h3) ?_
  intro ⟨l₁, a₁, b₁⟩ _ _ _ ⟨_, ⟨o1, o2, o3⟩, am⟩
  dsimp only at o1 o2 o3 am
  refine SemBWP.step (apartM_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, n1⟩; have n1 := n1 rfl
  refine SemBWP.step (apartM_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, n2⟩; have n2 := n2 rfl
  refine SemBWP.step (apartM_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, n3⟩; have n3 := n3 rfl
  bstep t0 k0
  bstep t1 k1
  bstep t2 k2
  bstep t3 k3
  have vt : DW.v V ⟨t0, t1, t2, t3⟩ = tokenKey := by simp only [DW.v, k0, k1, k2, k3]
  refine SemBWP.step (apartM_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, n4⟩; have n4 := n4 rfl
  refine SemBWP.step (apartM_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, n5⟩; have n5 := n5 rfl
  rw [vt] at n4 n5
  refine SemBWP.step (dataM_bwp hp (by dlt) (by dlt) lr (fun w hw => Nat.lt_of_lt_of_le (hr w hw) (by omega)) (by wlt) h0 (by wlt) h1) ?_
  intro d _ _ _ ⟨_, _, live, vd⟩
  refine SemBWP.step (dataM_bwp hp (by dlt) (by dlt) lr' (fun w hw => Nat.lt_of_lt_of_le (hr' w hw) (by omega)) (by wlt) h0 (by wlt) h1) ?_
  intro d' _ _ _ ⟨_, _, live', vd'⟩
  bstep low q1
  refine (SemBWP.of_semWP (wp_andW (Nat.lt_of_lt_of_le (getD_lt hr (by omega) 0) (by omega)) (by omega))).step ?_
  intro free _ _ _ ⟨_, _, _, q2⟩
  bstep u5 q3
  rw [q2, q1, h0, getD_v V h0] at q3
  let t : Paid := ⟨payer.v V, src.v V, dst.v V, life.v V, V x.1.id, V x.2.id, V y.1.id, V y.2.id, V w.1.id, V w.2.id, V s.1.id,
    ⟨mint.v V, payer.v V, r.map fun w => V w.id⟩, ⟨mint.v V, owner.v V, r'.map fun w => V w.id⟩⟩
  have vz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := dw0 h0
  bfrag chainM_bwp hs _ (by dlt) (by dall) with mi vm
  rename_i hmi
  have ⟨_, _, _, _⟩ := hmi
  have c2 : DW.v V ⟨two, zero, zero, zero⟩ = ⟨2#64, 0#64, 0#64, 0#64⟩ := by simp only [DW.v, h2, h0]
  simp only [List.map_cons, List.map_nil, vz, c2] at vm
  have asset : V mi.a.id = t.asset H := congrArg Dg.a vm.1
  bstep some_ h4
  bstep u4 h5
  rw [h4, maskOf_getLsbD_zero, decide_eq_true_eq, asset] at h5
  refine SemBWP.step (paidSaltM_bwp hp (by dlt) (by dlt) (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) h0 vt t rfl rfl rfl rfl rfl) ?_
  intro salt _ _ _ ⟨_, _, hsalt⟩
  bfrag hashD_bwp hs (by dlt) (by dlt) with s₁ hs1
  bfrag chainM_bwp hs _ (by dlt) (by dall) with tx htx
  bstep e0 j0
  bstep e1 j1
  bstep e2 j2
  bstep e3 j3
  have ve : DW.v V ⟨e0, e1, e2, e3⟩ = emptyData := by simp only [DW.v, j0, j1, j2, j3]
  bfrag walletM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) vz ve h1 with a w1
  bfrag walletM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) vz ve h1 with a' w2
  bfrag tokensM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) vz h2 with b w3
  bfrag tokensM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) vz h2 with b' w4
  bfrag tokensM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) vz h2 with c w5
  bfrag tokensM_bwp hs (by dlt) (by dlt) (by dlt) (by wlt) (by wlt) (by wlt) (by wlt) vz h2 with c' w6
  bfrag chainM_bwp hs _ (by dlt) (by dall) with u w7
  bfrag chainM_bwp hs _ (by dlt) (by dall) with v w8
  bfrag chainM_bwp hs _ (by dlt) (by dall) with v' w9
  bstep ten t10
  bstep six t6
  bstep nine t9
  bfrag chainM_bwp hs _ (by dlt) (by dall) with ev w10
  bfrag hashD_bwp hs (by dlt) (by dlt) with acc' w11
  bstep q hq
  refine (nextM_bwp (by wlt) (by dlt) (by dlt) ⟨by wlt, by wlt, by wlt⟩ (by dlt)).weaken ?_
  intro _ _ _ _ ⟨_, _, rest⟩
  have rest := rest rfl
  refine ⟨hcs, ?_⟩
  dsimp only at rest
  rw [w11.1] at rest
  -- The words are those of the transfer `t`.
  simp only [List.map_cons, List.map_nil, vz, hs1.1, hsalt] at htx
  have etx : tx.v V = (Order.tokens t).tx H P := htx.1
  rw [am.after.1] at w2; rw [am.after.2.1] at w4; rw [am.after.2.2] at w6
  rw [asset, vd] at w3 w4; rw [asset, vd'] at w5 w6
  simp only [List.map_cons, List.map_nil, vz, w1.1, w2.1] at w7
  simp only [List.map_cons, List.map_nil, vz, w3.1, w4.1] at w8
  simp only [List.map_cons, List.map_nil, vz, w5.1, w6.1] at w9
  have c10 : DW.v V ⟨ten, zero, zero, zero⟩ = posted := by simp only [DW.v, t10, h0, posted]
  have c6 : DW.v V ⟨six, zero, zero, zero⟩ = ⟨6#64, 0#64, 0#64, 0#64⟩ := by simp only [DW.v, t6, h0]
  have c9 : DW.v V ⟨nine, fee, s.1, zero⟩ = evEnd feeW t.slot := by simp only [DW.v, t9, h3, h0, evEnd]; rfl
  simp only [List.map_cons, List.map_nil, vz, etx, c10, c6, c9, w7.1, w8.1, w9.1] at w10
  have claim : ev.v V = (Order.tokens t).claim H P := w10.1
  have q11 := w11.2
  rw [claim] at rest q11
  refine Rest.cons (.order (.tokens t) ?_ ?_ ?_) q11 rest
  · exact ⟨am.fee, am.small.2.1, am.some.1, am.covers, am.small.2.2.1, am.small.2.2.2.2.1, am.fits, ⟨am.small.2.2.2.1, am.small.2.2.2.2.2⟩, am.some.2, ⟨live, live'⟩, rfl, q3, rfl, h5, ⟨n1, n2, n3⟩, ⟨n4, n5⟩⟩
  · simp only [Order.here, t, DW.v, l0, l1, l2]
  · refine ⟨by rw [← hsalt, ← vz]; exact hs1.2, htx.2, ?_, w10.2⟩
    intro i hi
    simp only [Order.items, Paid.items, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · trivial
    · exact ⟨w7.2, w2.2, fun a e => by obtain rfl := Option.some.inj e; exact w1.2⟩
    · exact ⟨w8.2, w4.2, fun a e => by obtain rfl := Option.some.inj e; exact w3.2⟩
    · exact ⟨w9.2, w6.2, fun a e => by obtain rfl := Option.some.inj e; exact w5.2⟩

#assert_std_axioms dataM_bwp paidSaltM_bwp tokensM_bwp paidAmountsM_bwp paid_region

end PanZk.Zkvm.SolanaSquared.Book
