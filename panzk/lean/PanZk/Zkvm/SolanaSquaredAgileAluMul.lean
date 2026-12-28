-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileAluWord

/-!
# Region 20 multiplies two carried cells

A pair of product words and a sum with its carry have the same place-value
equation. The only unchecked additions combine at most five carry bits.
The first zero test excludes products above limb 3. The second excludes
every carry into limb 4, including carries while forming the high word
of the middle column.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (wp_mulW)

set_option autoImplicit false

private def Places (s c : Word) (p : Nat) : Prop := s.toNat + 2^64 * c.toNat = p

private theorem add_places (a b : Word) :
    let c := if (a + b).toNat < a.toNat then 1#64 else 0#64
    c.toNat ≤ 1 ∧ Places (a + b) c (a.toNat + b.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [Places, BitVec.toNat_add, Nat.reducePow] at *
  split <;> simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] <;> omega

private theorem two_bits {a b : Word} (ha : a.toNat ≤ 1) (hb : b.toNat ≤ 1) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

private theorem five_bits {a b c d e : Word} (ha : a.toNat ≤ 1) (hb : b.toNat ≤ 1)
    (hc : c.toNat ≤ 1) (hd : d.toNat ≤ 1) (he : e.toNat ≤ 1) :
    (a + b + (c + d + e)).toNat ≤ 5 ∧
    (a + b + (c + d + e)).toNat = a.toNat + b.toNat + c.toNat + d.toNat + e.toNat := by
  simp only [BitVec.toNat_add, Nat.reducePow]
  omega

private theorem mul_left (x : Dg) (m : Nat) :
    x.nat * m = x.a.toNat * m + 2^64 * (x.b.toNat * m + 2^64 *
      (x.c.toNat * m + 2^64 * (x.d.toNat * m))) := by
  simp only [Dg.nat, Nat.add_mul, Nat.mul_assoc]

private theorem mul_right (m : Nat) (y : Dg) :
    m * y.nat = m * y.a.toNat + 2^64 * (m * y.b.toNat + 2^64 *
      (m * y.c.toNat + 2^64 * (m * y.d.toNat))) := by
  rw [Nat.mul_comm, mul_left, Nat.mul_comm _ m, Nat.mul_comm y.b.toNat m,
    Nat.mul_comm y.c.toNat m, Nat.mul_comm y.d.toNat m]

private theorem Places.last {s c : Word} {p : Nat} (h : Places s c p) (z : c = 0#64) :
    s.toNat = p := by
  simpa [Places, z] using h

private theorem Places.empty {s c : Word} {p : Nat} (h : Places s c p)
    (z : s = 0#64) (w : c = 0#64) : p = 0 := by
  simpa [z] using (h.last w).symm

-- The high halves in this column still have a full word of weight in
-- the next column. Their two carries have weight 2^192.
private theorem column1 {p q : Nat} {a b c d h u v k l s t i j m : Word}
    (hp : Places a b p) (hq : Places c d q)
    (hu : Places u s (h.toNat + a.toNat)) (hv : Places v t (u.toNat + c.toNat))
    (hl : Places l i (b.toNat + d.toNat)) (hk : Places k j (l.toNat + m.toNat))
    (hm : m.toNat = s.toNat + t.toNat) :
    v.toNat + 2^64 * (k.toNat + 2^64 * (i.toNat + j.toNat)) = h.toNat + p + q := by
  simp only [Places, Nat.reducePow] at *
  omega

private theorem column2 {p q r : Nat} {a b c d e f k u v w i j s t l m o y z : Word}
    (hp : Places a b p) (hq : Places c d q) (hr : Places e f r)
    (hu : Places u s (k.toNat + a.toNat)) (hv : Places v t (u.toNat + c.toNat))
    (hw : Places w l (v.toNat + e.toNat))
    (hy : y.toNat = b.toNat + d.toNat) (hz : z.toNat = y.toNat + f.toNat)
    (ho : o.toNat = z.toNat + m.toNat)
    (hm : m.toNat = i.toNat + j.toNat + s.toNat + t.toNat + l.toNat) :
    w.toNat + 2^64 * o.toNat = k.toNat + p + q + r + 2^64 * (i.toNat + j.toNat) := by
  simp only [Places, Nat.reducePow] at *
  omega

private theorem column3 {p q r s : Nat} {k a b c d u v w z : Word}
    (hp : a.toNat = p) (hq : b.toNat = q) (hr : c.toNat = r) (hs : d.toNat = s)
    (hu : u.toNat = k.toNat + a.toNat) (hv : v.toNat = u.toNat + b.toNat)
    (hw : w.toNat = v.toNat + c.toNat) (hz : z.toNat = w.toNat + d.toNat) :
    z.toNat = k.toNat + p + q + r + s := by
  rw [hz, hw, hv, hu, hp, hq, hr, hs]

private theorem combine_columns (x y out : Dg) {h k l i j : Word}
    (h0 : Places out.a h (x.a.toNat * y.a.toNat))
    (h1 : out.b.toNat + 2^64 * (k.toNat + 2^64 * (i.toNat + j.toNat)) =
      h.toNat + x.a.toNat * y.b.toNat + x.b.toNat * y.a.toNat)
    (h2 : out.c.toNat + 2^64 * l.toNat = k.toNat + x.a.toNat * y.c.toNat +
      x.b.toNat * y.b.toNat + x.c.toNat * y.a.toNat + 2^64 * (i.toNat + j.toNat))
    (h3 : out.d.toNat = l.toNat + x.a.toNat * y.d.toNat + x.b.toNat * y.c.toNat +
      x.c.toNat * y.b.toNat + x.d.toNat * y.a.toNat)
    (h13 : x.b.toNat * y.d.toNat = 0) (h22 : x.c.toNat * y.c.toNat = 0)
    (h31 : x.d.toNat * y.b.toNat = 0) (h23 : x.c.toNat * y.d.toNat = 0)
    (h32 : x.d.toNat * y.c.toNat = 0) (h33 : x.d.toNat * y.d.toNat = 0) :
    out.nat = x.nat * y.nat := by
  rw [mul_left x]
  simp only [mul_right, h13, h22, h31, h23, h32, h33]
  simp only [Places, Dg.nat, Nat.reducePow] at h0 h1 h2 ⊢
  omega

variable {mem : Heap} {sponge : SpongeRel} {K : SRec → Prop} {V : Nat → Word}
  {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

private theorem partial_bwp {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge K V g gVal n es (ProofFission.Book.mulW a b) (fun p n' _ =>
      n < n' ∧ (p.1.id < n' ∧ p.2.id < n') ∧
      Places (V p.1.id) (V p.2.id) ((V a.id).toNat * (V b.id).toNat)) :=
  (SemBWP.of_semWP (wp_mulW ha hb)).weaken fun _ _ _ _ ⟨l, bnd, e₁, e₂⟩ =>
    ⟨l, bnd, by rw [e₁, e₂]; exact mul64_split _ _⟩

private theorem addC_bwp {zero one a b : W .u64} (h0 : V zero.id = 0#64) (h1 : V one.id = 1#64)
    (hz : zero.id < n) (ho : one.id < n) (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge K V g gVal n es (do
      let s ← a +w b
      let c ← muxW (← s <w a) one zero
      pure (s, c)) (fun p n' _ =>
        n ≤ n' ∧ (p.1.id < n' ∧ p.2.id < n') ∧ (V p.2.id).toNat ≤ 1 ∧
        Places (V p.1.id) (V p.2.id) ((V a.id).toNat + (V b.id).toNat)) := by
  bstep s hs
  bstep lt hl
  bstep c hc
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, ?_⟩
  simp only [hc, hl, maskOf_getLsbD_zero, decide_eq_true_eq, h1, h0, hs]
  exact add_places _ _

local macro "partial_step" p:ident h:ident : tactic => `(tactic| (
  refine (partial_bwp (by wlt) (by wlt)).step ?_
  intro $p _ _ _ ⟨_, ⟨_, _⟩, $h⟩))

local macro "carry_step" z:ident o:ident s:ident c:ident b:ident h:ident : tactic => `(tactic| (
  refine (addC_bwp $z $o (by wlt) (by wlt) (by wlt) (by wlt)).step ?_
  intro ⟨$s, $c⟩ _ _ _ ⟨_, ⟨hs, hc⟩, $b, $h⟩
  dsimp only at hs hc $b $h
  try dsimp only))

local macro "or_bounds" : tactic => `(tactic| repeat first
  | exact fun _ h => absurd h List.not_mem_nil
  | refine List.forall_mem_cons.2 ⟨by wlt, ?_⟩)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem mul256M_bwp {zero : W .u64} {x y : DW} (hz : zero.id < n) (h0 : V zero.id = 0#64)
    (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge K V g gVal n es (mul256M zero x y)
      (fun r n' _ => n ≤ n' ∧ r.Lt n' ∧
        (gVal = true → (r.v V).nat = (x.v V).nat * (y.v V).nat)) := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  unfold mul256M
  partial_step p00 h00
  partial_step p01 h01
  partial_step p10 h10
  partial_step p02 h02
  partial_step p11 h11
  partial_step p20 h20
  partial_step p03 h03
  partial_step p12 h12
  partial_step p21 h21
  partial_step p30 h30
  partial_step q13 h13
  partial_step q22 h22
  partial_step q31 h31
  partial_step q23 h23
  partial_step q32 h32
  partial_step q33 h33
  bfrag aluOr_bwp (by wlt) (by or_bounds) with bad ebad
  bstep req hi
  bstep one h1
  carry_step h0 h1 l1a c1a b1a s1a
  carry_step h0 h1 l1 c1b b1b s1b
  carry_step h0 h1 k1a c1c b1c s1c
  bstep lower elower
  carry_step h0 h1 k1 c1d b1d s1d
  carry_step h0 h1 l2a c2a b2a s2a
  carry_step h0 h1 l2b c2b b2b s2b
  carry_step h0 h1 l2 c2c b2c s2c
  bstep u eu
  bstep v ev
  bstep w ew
  bstep bits ebits
  carry_step h0 h1 k2a c2d b2d s2d
  carry_step h0 h1 k2b c2e b2e s2e
  carry_step h0 h1 k2 c2f b2f s2f
  carry_step h0 h1 l3a c3a b3a s3a
  carry_step h0 h1 l3b c3b b3b s3b
  carry_step h0 h1 l3c c3c b3c s3c
  carry_step h0 h1 l3 c3d b3d s3d
  bfrag aluOr_bwp (by wlt) (by or_bounds) with top etop
  bstep req' carry
  refine .pure fun _ _ _ => ⟨by omega, by dlt, fun t => ?_⟩
  have lo := two_bits b1a b1b
  rw [← elower] at lo
  have small := five_bits b1c b1d b2a b2b b2c
  rw [← eu, ← ev, ← ew, ← ebits] at small
  have z := hi t
  have c := carry t
  simp only [ebad, etop, h0, List.foldl_cons, List.foldl_nil, BitVec.or_eq_zero_iff, and_assoc] at z c
  obtain ⟨a13, b13, a22, b22, a31, b31, a23, b23, a32, b32, a33, b33, z03, z12, z21, z30⟩ := z
  obtain ⟨z2d, z2e, z2f, z3a, z3b, z3c, z3d⟩ := c
  have col1 := column1 h01 h10 s1a s1b s1c s1d lo
  have col2 := column2 h02 h11 h20 s2a s2b s2c (s2d.last z2d) (s2e.last z2e) (s2f.last z2f) small.2
  have col3 := column3 (h03.last z03) (h12.last z12) (h21.last z21) (h30.last z30)
    (s3a.last z3a) (s3b.last z3b) (s3c.last z3c) (s3d.last z3d)
  exact combine_columns (x.v V) (y.v V) (DW.v V ⟨p00.1, l1, l2, l3⟩)
    h00 col1 col2 col3 (h13.empty a13 b13) (h22.empty a22 b22) (h31.empty a31 b31)
    (h23.empty a23 b23) (h32.empty a32 b32) (h33.empty a33 b33)

/-- A successful region 20 record allocates the exact product at its
return pointer, so a product of 2^256 or greater cannot pass. -/
theorem mul256_region {r : SRec} (sem : BookSem agileBook mem sponge r)
    (hr : r.region = BitVec.ofNat 64 mul256Id) (ok : r.status = 0#64) :
    (recAt mem r.ret).nat = (dgAt r.carry 0).nat * (dgAt r.carry 4).nat := by
  refine mulRegion_of_bwp mul256Id "ssq_agile_mul" 8 mul256Prog rfl
    (fun _ _ cs ret => (recAt mem ret).nat = (dgAt cs 0).nat * (dgAt cs 4).nat) ?_ sem hr ok
  intro _ _ cs _ V s _ _ hv
  have x : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hv 0 (by decide)) (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
  have y : (dwAt 6).v V = dgAt cs 4 :=
    Dg.ext (hv 4 (by decide)) (hv 5 (by decide)) (hv 6 (by decide)) (hv 7 (by decide))
  unfold mul256Prog
  bstep zero h0
  bfrag mul256M_bwp (by wlt) h0 (by dlt) (by dlt) with p hp
  bfrag allocD_bwp (by dlt) with ptr hptr
  refine .pure fun _ _ _ => ?_
  rw [x, y] at hp
  exact (congrArg Dg.nat hptr).trans hp

theorem mul256_overflow {r : SRec} (sem : BookSem agileBook mem sponge r)
    (hr : r.region = BitVec.ofNat 64 mul256Id)
    (large : 2^256 ≤ (dgAt r.carry 0).nat * (dgAt r.carry 4).nat) : r.status ≠ 0#64 := by
  intro ok
  rw [← mul256_region sem hr ok] at large
  exact Nat.not_le_of_lt (Dg.nat_lt _) large

-- A product has no external source of a status code. The only effect
-- other than a possible trap is the final allocation.
private def productOp : SOp → Bool
  | .const .. | .mul .. | .add .. | .ltu .. | .mux .. | .or .. | .xor ..
  | .isZero .. | .not .. | .and .. | .trap .. | .hashAlloc .. => true
  | _ => false

private theorem product_status (ops : List SOp) (h : ops.all productOp = true)
    (p : ESt × List Dsig.BinField.BinExt320) :
    (ops.foldl estepX p).1.status = p.1.status ∨
    (p.1.status = 0#64 ∧ (ops.foldl estepX p).1.status = 2#64) := by
  induction ops generalizing p with
  | nil => exact .inl rfl
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨ok, rest⟩ := h
    have step : (estepX p op).1.status = p.1.status ∨
        (p.1.status = 0#64 ∧ (estepX p op).1.status = 2#64) := by
      cases op <;> simp only [productOp, Bool.false_eq_true] at ok <;> first | exact .inl rfl | contradiction | skip
      · simp only [estepX, estep, trapOp]
        split
        · rename_i e
          simp only [ESt.runs, Bool.and_eq_true, decide_eq_true_eq] at e
          exact .inr ⟨e.1, rfl⟩
        · exact .inl rfl
      · simp only [estepX, estep, allocOp]
        split <;> exact .inl rfl
    rw [List.foldl_cons]
    rcases step with e | ⟨e, t⟩
    · simpa only [e] using ih rest (estepX p op)
    · rcases ih rest (estepX p op) with f | ⟨f, _⟩
      · exact .inr ⟨e, f.trans t⟩
      · exact absurd (f.symm.trans t) (by decide)

/-- A numeric overflow reports a trap (2). The only competing failure
is an empty fuel budget (1), which prevents execution. -/
theorem mul256_overflow_status {r : SRec} (sem : BookSem agileBook mem sponge r)
    (hr : r.region = BitVec.ofNat 64 mul256Id)
    (large : 2^256 ≤ (dgAt r.carry 0).nat * (dgAt r.carry 4).nat) :
    r.status = if r.fuelIn.toNat < 1 then 1#64 else 2#64 := by
  have fail := mul256_overflow sem hr large
  cases sem with
  | mk r calls run _ =>
    obtain ⟨src, hs, hid, _, rs, _, _, st, _⟩ := run
    have eq := agile_lookup mul256Id mul256Src rfl src hs (hid.trans hr)
    subst src
    have ops : mul256Src.ops.all productOp = true := by decide +kernel
    have h := product_status _ ops (einit mul256Src r.arg0 r.arg1 r.fuelIn r.carry rs, [])
    change (mul256Src.ops.foldl estepX (einit mul256Src r.arg0 r.arg1 r.fuelIn r.carry rs, [])).1.status = r.status at st
    rw [st] at h
    have cost : mul256Src.cost = 1 := rfl
    simp only [einit, cost] at h
    split
    · rename_i l
      simp [l] at h
      exact h
    · rename_i l
      simp [l, fail] at h
      exact h

/-- The actual guarded multiplication body of evalTmProg, including the
eight input wires, the call and the read of the returned cell. -/
theorem mul256_call_bwp {zero : W .u64} {x y : DW} (hz : zero.id < n) (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (do
      let k ← constW (BitVec.ofNat 64 mul256Id)
      readD (← callW k zero zero (x.wires ++ y.wires)))
      (fun r n' _ => n ≤ n' ∧ r.Lt n' ∧
        (gVal = true → (r.v V).nat = (x.v V).nat * (y.v V).nat)) := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  bstep k hk
  refine (bwp_callW (by wlt) (by wlt) (by wlt) (by
    simp only [DW.wires, List.cons_append, List.nil_append]
    or_bounds)).step ?_
  intro ptr _ _ _ ⟨_, _, call, _⟩
  refine (readD_bwp (by wlt)).weaken ?_
  intro o _ _ _ ⟨_, bnd, read⟩
  refine ⟨by omega, bnd, fun t => ?_⟩
  rw [read t]
  exact mul256_region (call t) hk rfl

#assert_std_axioms mul256M_bwp mul256_region mul256_overflow mul256_overflow_status mul256_call_bwp

end PanZk.Zkvm.SolanaSquared.Agile
