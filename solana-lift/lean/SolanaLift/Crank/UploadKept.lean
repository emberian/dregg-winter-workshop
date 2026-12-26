-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Crank.Upload
import SolanaLift.Vault.Dispatch
import SolanaLift.Vault.Trace
import SolanaLift.Ran.Plain
import Dsig.Tooth

/-!
# What a piece of a proof does to its check

`write_wrote`: a call of `write` that is taken writes the piece it names, inside the check's account and after its first forty words, and sets its mark; and where the mark was set it writes no account at all. So a
word of a proof that is there is what it was when its piece came. `open_wrote`: opening writes the first forty words of the check and no other account.
-/

namespace SolanaLift.Crank
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-- The words of the heap that opening and writing keep their numbers in. -/
def upW : List (Nat × Nat) := [(V 1 0, 256)]

section
variable {S : Runtime} {fs : List Stm} {n d : Nat} {g0 g g' m : GuestMem} {c D l : Nat} {A L : Nat → Nat}

/-- The accounts lie in the input, before the instruction's data. -/
theorem began_small (B : Began g0 g c A L D l) {i : Nat} (hi : i < c) : input ≤ A i ∧ A i + aData + L i + growth ≤ D ∧ D + l < 2 ^ 40 := by
  have h1 := B.walked.walk.low i hi; have h2 := B.walked.walk.top i hi; have h3 := B.walked.low
  simp only [span] at h2
  exact ⟨by omega, by omega, B.walked.high⟩

theorem ofNat_plus {a o : Nat} (h : o < 32768) : UInt64.ofNat a + off (.ofNat o) = .ofNat (a + o) := by rw [off_nat h, UInt64.ofNat_add]

/-- A field of an account, whatever was written to the heap's words since. -/
theorem acct_ld (B : Began g0 g c A L D l) (K : Keeps upW g m) {i : Nat} (hi : i < c) (w : MemWidth) {o : Nat} (ho : o < 32768) :
    (E.ld w (acct i) o).val m = g.load w (.ofNat (A i + o)) := by
  have few := B.walked.few
  have low := B.walked.walk.low i hi
  have sm := began_small B hi
  have i0 : input = 17179869184 := rfl
  have t0 : table = 12884901920 := rfl
  have v0 : V 1 0 = 12884905088 := rfl
  have t : wd m (table + 8 * i) = some (.ofNat (A i)) := by
    rw [K.wd B.flat (by omega) (fun x hx => by cases List.mem_singleton.1 hx; simp only [v0]; omega)]; exact B.walked.walk.table i hi
  show (E.ld w (at_ (table + 8 * i)) o).val m = _
  rw [ld_at t, ofNat_plus ho]
  exact K.load B.flat (fun x hx => by cases List.mem_singleton.1 hx; rw [lit_toNat (by omega)]; simp only [v0]; omega)

/-- A field of the instruction's data. -/
theorem data_ld (B : Began g0 g c A L D l) (K : Keeps upW g m) (w : MemWidth) {o : Nat} (ho : o < 32768) : (E.ld w ixd o).val m = g.load w (.ofNat (D + o)) := by
  have low := B.walked.low; have high := B.walked.high
  have i0 : input = 17179869184 := rfl
  have t0 : dataAt = 12884901896 := rfl
  have v0 : V 1 0 = 12884905088 := rfl
  have t : wd m dataAt = some (.ofNat D) := by
    rw [K.wd B.flat (by omega) (fun x hx => by cases List.mem_singleton.1 hx; simp only [v0]; omega)]; exact B.walked.data
  show (E.ld w (at_ dataAt) o).val m = _
  rw [ld_at t, ofNat_plus ho]
  exact K.load B.flat (fun x hx => by cases List.mem_singleton.1 hx; rw [lit_toNat (by omega)]; simp only [v0]; omega)

theorem table_wd (B : Began g0 g c A L D l) (K : Keeps upW g m) {p : Nat} (hp : p + 8 ≤ heap + 288) : wd m p = wd g p := by
  have h0 : heap = 12884901888 := rfl
  have v0 : V 1 0 = 12884905088 := rfl
  exact K.wd B.flat (by omega) (fun x hx => by cases List.mem_singleton.1 hx; simp only [v0]; omega)

/-- A number of `write` put, which leaves the others. -/
theorem num_ok {i : Nat} (hi : i < 32) {e : E} {a b : GuestMem} (F : Flat a) (h : (put (V 1 i) e).eval S fs (n + 1) d a = .ok b) :
    ∃ v, e.val a = some v ∧ wd b (V 1 i) = some v ∧ Keeps upW a b ∧ ∀ j, j < 32 → j ≠ i → wd b (V 1 j) = wd a (V 1 j) := by
  have v0 : ∀ j, V 1 j = 12884905088 + 8 * j := fun j => by unfold V own heap; omega
  obtain ⟨v, hv, w, k⟩ := put_word (by rw [v0]; omega) F h
  refine ⟨v, hv, w, k.widen fun x hx => ⟨_, List.mem_singleton_self _, ?_⟩, fun j hj ne => k.wd F (by rw [v0]; omega) fun x hx => ?_⟩
  · cases List.mem_singleton.1 hx; simp only [v0]; omega
  · cases List.mem_singleton.1 hx; simp only [v0]; omega

/-- A check that went through held, and left the memory. -/
theorem must_is {r : Nat} {t : Test} {a b : GuestMem} (h : (must r t).eval S fs (n + 1) d a = .ok b) : t.val a = some true ∧ a = b := ⟨(must_ok h).1, (must_ok h).2.symm⟩

theorem opened_same {p c : E} {a b : GuestMem} (h : (opened p c).eval S fs (n + 1) d a = .ok b) : a = b := by
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain ⟨m4, h4, h⟩ := all_ok h
  have e1 := (same_words h1).1; have e2 := (must_ok h2).2; have e3 := (must_ok h3).2; have e4 := (must_ok h4).2; have e5 := (same_words h).1
  exact (e5.trans (e4.trans (e3.trans (e2.trans e1)))).symm

/-- What a call of `write` has found once it asked everything: the check's words `W`, the proof's `P`, the first that is its payer's `f`, the piece's number `i`, and that the piece is one of this proof. -/
structure Piece (g : GuestMem) (c D l W P f i : Nat) : Prop where
  words : ∃ x, wd g (c + aLen) = some x ∧ W = x.toNat / 8
  proof : wd g (c + Settle.cw cProof) = some (.ofNat P)
  first : wd g (c + Settle.cw cFrom) = some (.ofNat f)
  number : ∃ x, g.load .b4 (.ofNat (D + 9)) = some x ∧ i = x.toNat
  fits : P ≤ W ∧ f ≤ P
  after : cLen ≤ W - P + f
  there : i * piece < 8 * (P - f)
  long : l = 13 + min (8 * (P - f) - i * piece) piece
  few : i < maxPieces

/-- The first byte of the piece in the check's account, and its mark's word. -/
def pieceAt (c W P f i : Nat) : Nat := c + aData + 8 * (W - P + f) + i * piece
def markAt (c i : Nat) : Nat := c + Settle.cw cMarks + 8 * (i / 64)

theorem shr3 (x : UInt64) : (Bop.rsh.val x 3).toNat = x.toNat / 8 := by
  show (x >>> (3 &&& 63)).toNat = _
  rw [UInt64.toNat_shiftRight, show (3 &&& 63 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftRight_eq_div_pow]
theorem shl3 {x : UInt64} (h : x.toNat < 2 ^ 60) : (Bop.lsh.val x 3).toNat = 8 * x.toNat := by
  show (x <<< (3 &&& 63)).toNat = _
  rw [UInt64.toNat_shiftLeft, show (3 &&& 63 : UInt64).toNat % 64 = 3 from rfl, Nat.shiftLeft_eq]; omega

/-- **What is asked is that it is a piece of the proof**, and nothing but numbers of the heap is written. -/
theorem asks_ok (B : Began g0 g c A L D l) (h : writeAsks.eval S fs (n + 1) d g = .ok m) : c = 2 ∧ ∃ W P f i, Piece g (A 1) D l W P f i ∧ Keeps upW g m ∧
    wd m yFrom = some (.ofNat (W - P + f)) ∧ wd m yAt = some (.ofNat (i * piece)) ∧ wd m yN = some (.ofNat (min (8 * (P - f) - i * piece) piece)) ∧ wd m yI = some (.ofNat i) ∧
    wd m yMark = some (.ofNat (markAt (A 1) i)) := by
  have low := B.walked.low; have high := B.walked.high; have few := B.walked.few; have most := B.walked.most
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have pc : piece = 3600 := rfl
  have ml : maxLen = 16777216 := rfl
  have w5 : Settle.cw cFrom = 336 := rfl
  have w6 : Settle.cw cProof = 168 := rfl
  have w7 : Settle.cw cMarks = 344 := rfl
  have mp : maxPieces = 512 := rfl
  have cl : cLen = 40 := rfl
  have self {p : Nat} {x : UInt64} {q : GuestMem} (e : wd q p = some x) : (at_ p).val q = some x := by rw [at_val, e]
  have un {x : UInt64} : UInt64.ofNat x.toNat = x := UInt64.ofNat_toNat
  obtain ⟨m1, h1, h⟩ := all_ok h
  obtain ⟨t1, rfl⟩ := must_is h1
  obtain ⟨x, ex, ex'⟩ := eq_held t1
  rw [at_val, B.walked.count] at ex
  have c2 : c = 2 := by
    have := congrArg UInt64.toNat (Option.some.inj (ex.trans ex'.symm))
    rwa [lit_toNat (by omega), show (UInt64.ofNat 2).toNat = 2 from rfl] at this
  subst c2
  have h1c : (1 : Nat) < 2 := by decide
  obtain ⟨m2, h2, h⟩ := all_ok h
  obtain ⟨t2, rfl⟩ := must_is h2
  obtain ⟨x, y, ex, ey, long⟩ := lt_held t2
  rw [show ixl = at_ lenAt from rfl, at_val, B.walked.long] at ey; cases ey; cases ex
  rw [lit_toNat (n := l) (by omega)] at long; replace long : 13 < l := long
  obtain ⟨m3, h3, h⟩ := all_ok h
  obtain rfl := opened_same h3
  obtain ⟨m4, h4, h⟩ := all_ok h
  obtain ⟨-, rfl⟩ := must_is h4
  have sm := began_small B h1c
  have K0 : Keeps upW g g := .refl B.flat
  -- The check's words.
  obtain ⟨m5, h5, h⟩ := all_ok h
  obtain ⟨w, ew, w1, k1, o1⟩ := num_ok (i := 0) (by decide) B.flat h5
  have K1 := k1
  obtain ⟨xl, el, rfl⟩ : ∃ x, wd g (A 1 + aLen) = some x ∧ w = Bop.rsh.val x 3 := by
    simp only [shr, E.val, w8] at ew
    rw [show ((acct 1).val g).bind (fun a => g.load .b8 (a + off (.ofNat aLen))) = (E.ld .b8 (acct 1) aLen).val g from rfl, acct_ld B K0 h1c .b8 (by decide)] at ew
    rw [show g.load .b8 (.ofNat (A 1 + aLen)) = wd g (A 1 + aLen) from rfl] at ew
    cases e : wd g (A 1 + aLen) with
    | none => rw [e] at ew; cases ew
    | some x => rw [e] at ew; cases ew; exact ⟨x, rfl, rfl⟩
  have lenv := B.walked.walk.len 1 h1c
  rw [el] at lenv; cases lenv
  have mo := B.walked.walk.most 1 h1c
  have Wv : (Bop.rsh.val (.ofNat (L 1)) 3).toNat = L 1 / 8 := by rw [shr3, lit_toNat (by omega)]
  -- The proof's.
  obtain ⟨m6, h6, h⟩ := all_ok h
  obtain ⟨t6, rfl⟩ := must_is h6
  obtain ⟨p, y, ep, ey, lp⟩ := le_held t6
  rw [show w8 (acct 1) (Settle.cw cProof) = E.ld .b8 (acct 1) (Settle.cw cProof) from rfl, acct_ld B K1 h1c .b8 (by decide)] at ep
  rw [self w1] at ey; cases ey; rw [Wv] at lp
  obtain ⟨m7, h7, h⟩ := all_ok h
  obtain ⟨b, eb, w2, k2, o2⟩ := num_ok (i := 7) (by decide) K1.flat h7
  have K2 := K1.trans k2
  have eb : b = Bop.rsh.val (.ofNat (L 1)) 3 - p := by
    have q := (acct_ld B K1 h1c .b8 (o := Settle.cw cProof) (by decide)).trans ep
    have : (at_ yW - w8 (acct 1) (Settle.cw cProof)).val m5 = ((at_ yW).val m5).bind fun a => ((w8 (acct 1) (Settle.cw cProof)).val m5).map (a - ·) := rfl
    rw [this, self w1, show (w8 (acct 1) (Settle.cw cProof)).val m5 = _ from q] at eb; exact (Option.some.inj eb).symm
  have bv : b.toNat = L 1 / 8 - p.toNat := by rw [eb, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, Wv]; exact lp), Wv]
  have w1' : wd m7 yW = _ := (o2 0 (by decide) (by decide)).trans w1
  -- The first word that is the payer's.
  obtain ⟨m8, h8, h⟩ := all_ok h
  obtain ⟨t8, rfl⟩ := must_is h8
  obtain ⟨f, y, ef, ey, lf⟩ := le_held t8
  rw [show w8 (acct 1) (Settle.cw cFrom) = E.ld .b8 (acct 1) (Settle.cw cFrom) from rfl, acct_ld B K2 h1c .b8 (by decide)] at ef
  have : (at_ yW - at_ yBase).val m7 = ((at_ yW).val m7).bind fun a => ((at_ yBase).val m7).map (a - ·) := rfl
  rw [this, self w1', self w2] at ey; cases ey
  have pv : (Bop.rsh.val (.ofNat (L 1)) 3 - b).toNat = p.toNat := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, Wv, bv]; omega), Wv, bv]; omega
  rw [pv] at lf
  obtain ⟨m9, h9, h⟩ := all_ok h
  obtain ⟨r, er, w3, k3, o3⟩ := num_ok (i := 3) (by decide) K2.flat h9
  have K3 := K2.trans k3
  have er : r = b + f := by
    have q := (acct_ld B K2 h1c .b8 (o := Settle.cw cFrom) (by decide)).trans ef
    have : (at_ yBase + w8 (acct 1) (Settle.cw cFrom)).val m7 = ((at_ yBase).val m7).bind fun a => ((w8 (acct 1) (Settle.cw cFrom)).val m7).map (a + ·) := rfl
    rw [this, self w2, show (w8 (acct 1) (Settle.cw cFrom)).val m7 = _ from q] at er; exact (Option.some.inj er).symm
  have rv : r.toNat = L 1 / 8 - p.toNat + f.toNat := by rw [er, UInt64.toNat_add, bv]; omega
  have w1'' : wd m9 yW = _ := (o3 0 (by decide) (by decide)).trans w1'
  obtain ⟨m10, h10, h⟩ := all_ok h
  obtain ⟨t10, rfl⟩ := must_is h10
  obtain ⟨x, y, ex, ey, la⟩ := le_held t10
  rw [self w3] at ey; cases ey; cases ex; rw [lit_toNat (by decide), rv] at la
  -- Its bytes, and the piece's number and place.
  obtain ⟨m11, h11, h⟩ := all_ok h
  obtain ⟨z, ez, w4, k4, o4⟩ := num_ok (i := 4) (by decide) K3.flat h11
  have K4 := K3.trans k4
  have : (shl (at_ yW - at_ yFrom) 3).val m9 = (((at_ yW).val m9).bind fun a => ((at_ yFrom).val m9).map (a - ·)).bind fun a => some (Bop.lsh.val a 3) := rfl
  rw [this, self w1'', self w3] at ez
  have ez : z = Bop.lsh.val (Bop.rsh.val (.ofNat (L 1)) 3 - r) 3 := (Option.some.inj ez).symm
  have dv : (Bop.rsh.val (.ofNat (L 1)) 3 - r).toNat = p.toNat - f.toNat := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, Wv, rv]; omega), Wv, rv]; omega
  have zv : z.toNat = 8 * (p.toNat - f.toNat) := by rw [ez, shl3 (by rw [dv]; omega), dv]
  obtain ⟨m12, h12, h⟩ := all_ok h
  obtain ⟨i, ei, w5, k5, o5⟩ := num_ok (i := 2) (by decide) K4.flat h12
  have K5 := K4.trans k5
  rw [show Kit.w4 ixd 9 = E.ld .b4 ixd 9 from rfl, data_ld B K4 .b4 (by decide)] at ei
  have il : i.toNat < 2 ^ 32 := by
    obtain ⟨-, e⟩ := load_some B.flat ei
    rw [e]; exact UInt32.toNat_lt _
  obtain ⟨m13, h13, h⟩ := all_ok h
  obtain ⟨a, ea, w6, k6, o6⟩ := num_ok (i := 5) (by decide) K5.flat h13
  have K6 := K5.trans k6
  have : (at_ yI * lit piece).val m12 = ((at_ yI).val m12).bind fun a => some (a * .ofNat piece) := rfl
  rw [this, self w5] at ea
  have av : a.toNat = i.toNat * piece := by rw [← Option.some.inj ea, UInt64.toNat_mul, lit_toNat (by decide)]; simp only [pc]; omega
  have w4' : wd m13 yLen = some z := ((o6 4 (by decide) (by decide)).trans (o5 4 (by decide) (by decide))).trans w4
  obtain ⟨m14, h14, h⟩ := all_ok h
  obtain ⟨t14, rfl⟩ := must_is h14
  obtain ⟨x, y, ex, ey, lt⟩ := lt_held t14
  rw [self w6] at ex; rw [self w4'] at ey; cases ex; cases ey; rw [av, zv] at lt
  -- How long it is.
  obtain ⟨m15, h15, h⟩ := all_ok h
  obtain ⟨n1, j1, j2⟩ := Res.bind_ok (show ((put yN (at_ yLen - at_ yAt)).eval S fs (n + 1) d m13).bind (fun g => (Stm.unless (Kit.le (at_ yN) (lit piece)) (put yN (lit piece))).eval S fs (n + 1) d g) = .ok m15 from h15)
  obtain ⟨u, eu, w7a, k7, o7⟩ := num_ok (i := 1) (by decide) K6.flat j1
  have : (at_ yLen - at_ yAt).val m13 = ((at_ yLen).val m13).bind fun a => ((at_ yAt).val m13).map (a - ·) := rfl
  rw [this, self w4', self w6] at eu
  have uv : u.toNat = 8 * (p.toNat - f.toNat) - i.toNat * piece := by rw [← Option.some.inj eu, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, av, zv]; omega), av, zv]
  obtain ⟨v, w7, vv, k8, o8⟩ : ∃ v, wd m15 yN = some v ∧ v.toNat = min (8 * (p.toNat - f.toNat) - i.toNat * piece) piece ∧ Keeps upW n1 m15 ∧ ∀ j, j < 32 → j ≠ 1 → wd m15 (V 1 j) = wd n1 (V 1 j) := by
    rcases unless_ok j2 with ⟨t, rfl⟩ | ⟨t, j2⟩
    · obtain ⟨x, y, ex, ey, le⟩ := le_held t
      rw [self w7a] at ex; cases ex; cases ey; rw [lit_toNat (by decide), uv] at le
      exact ⟨u, w7a, by rw [uv]; omega, .refl k7.flat, fun _ _ _ => rfl⟩
    · obtain ⟨v, ev, wv, kv, ov⟩ := num_ok (i := 1) (by decide) k7.flat j2
      cases ev
      refine ⟨_, wv, ?_, kv, ov⟩
      simp only [Test.val, Kit.le, self w7a, Option.bind_some, evalJcc64] at t
      have t : ¬ u.toNat ≤ piece := by
        have := of_decide_eq_false (show decide (u ≤ UInt64.ofNat piece) = false from Option.some.inj t)
        rwa [UInt64.le_iff_toNat_le, lit_toNat (show piece < 2 ^ 64 by decide)] at this
      rw [uv] at t
      rw [lit_toNat (by decide)]; omega
  have K8 := (K6.trans k7).trans k8
  obtain ⟨m16, h16, h⟩ := all_ok h
  obtain ⟨t16, rfl⟩ := must_is h16
  obtain ⟨x, ex, ey⟩ := eq_held t16
  rw [self w7] at ex; cases ex
  have : (ixl - 13).val m15 = ((at_ lenAt).val m15).bind fun a => some (a - 13) := rfl
  rw [this, at_val, table_wd B K8 (p := lenAt) (by decide), B.walked.long] at ey
  have lv : v.toNat = l - 13 := by rw [← Option.some.inj ey, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, lit_toNat (by omega)]; exact Nat.le_of_lt long), lit_toNat (by omega)]; rfl
  obtain ⟨m17, h17, h⟩ := all_ok h
  obtain ⟨t17, rfl⟩ := must_is h17
  have w5' : wd m15 yI = some i := (((o8 2 (by decide) (by decide)).trans (o7 2 (by decide) (by decide))).trans (o6 2 (by decide) (by decide))).trans w5
  obtain ⟨x, y, ex, ey, lm⟩ := lt_held t17
  rw [self w5'] at ex; cases ex; cases ey; rw [lit_toNat (by decide)] at lm
  -- Where its mark is.
  obtain ⟨q, eq_, w9, k9, o9⟩ := num_ok (i := 6) (by decide) K8.flat h
  have K9 := K8.trans k9
  have : (acct 1 + lit (Settle.cw cMarks) + shl (shr (at_ yI) 6) 3).val m15 = ((acct 1).val m15).bind fun a => ((at_ yI).val m15).map fun b => a + .ofNat (Settle.cw cMarks) + Bop.lsh.val (Bop.rsh.val b 6) 3 := by
    simp only [E.val, shl, shr, lit, HAdd.hAdd, Add.add, Bop.val]
    cases (acct 1).val m15 <;> cases (at_ yI).val m15 <;> rfl
  rw [this, self w5', show acct 1 = at_ (table + 8 * 1) from rfl, at_val, table_wd B K8 (p := table + 8 * 1) (by decide), B.walked.walk.table 1 h1c] at eq_
  have s6 : (Bop.rsh.val i 6).toNat = i.toNat / 64 := by
    show (i >>> (6 &&& 63)).toNat = _
    rw [UInt64.toNat_shiftRight, show (6 &&& 63 : UInt64).toNat % 64 = 6 from rfl, Nat.shiftRight_eq_div_pow]
  have qv : q.toNat = markAt (A 1) i.toNat := by
    rw [← Option.some.inj eq_, UInt64.toNat_add, UInt64.toNat_add, shl3 (by rw [s6]; omega), s6, lit_toNat (by omega), lit_toNat (by decide)]
    unfold markAt; omega
  have back {j : Nat} (h2 : j < 32) (n6 : j ≠ 6) (n1 : j ≠ 1) : wd m (V 1 j) = wd m13 (V 1 j) := ((o9 j h2 n6).trans (o8 j h2 n1)).trans (o7 j h2 n1)
  refine ⟨rfl, L 1 / 8, p.toNat, f.toNat, i.toNat, ⟨⟨_, el, by rw [lit_toNat (by omega)]⟩, by rw [un]; exact ep, by rw [un]; exact ef, ⟨i, ei, rfl⟩, ⟨lp, lf⟩, la, lt, ?_, lm⟩, K9, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← vv, lv]; omega
  · rw [show yFrom = V 1 3 from rfl, back (by decide) (by decide) (by decide), o6 3 (by decide) (by decide), o5 3 (by decide) (by decide), o4 3 (by decide) (by decide), ← rv, un]; exact w3
  · rw [show yAt = V 1 5 from rfl, back (by decide) (by decide) (by decide), ← av, un]; exact w6
  · rw [show yN = V 1 1 from rfl, o9 1 (by decide) (by decide), ← vv, un]; exact w7
  · rw [show yI = V 1 2 from rfl, o9 2 (by decide) (by decide), un]; exact w5'
  · rw [← qv, un]; exact w9

/-- A successful copy reads the full source and replaces the destination
with exactly those bytes. The frame alone would permit a no-op. -/
def Copies (S : Runtime) : Prop :=
  ∀ a b n g r g', Flat g → S Vault.sysMemcpy [a, b, n] g = some (r, g') →
    Readable g b n.toNat ∧ Readable g' a n.toNat ∧
    bytesAt g' a n.toNat = bytesAt g b n.toNat

/-- The runtime used for sBPF runs meets the copy contract for every
clock, rent schedule and invocation handler. -/
theorem runtime_copies (clock : Svm.ClockSysvar) (rent : Svm.RentSysvar)
    (inv : List UInt64 → GuestMem → Option (UInt64 × GuestMem)) :
    Copies (Ran.runtimeOf clock rent inv) := by
  intro a b n g r g' F h
  replace h := (Ran.runtime_some (by decide) h).2
  rw [Ran.plain_copy, Ran.doCopy] at h
  split at h
  · rename_i good
    have w := (Ran.wrote h).2
    obtain ⟨k, e⟩ := Vault.write_ok F w
    obtain ⟨f, high⟩ := write_fill w
    have rd := (fill_ok _ F high f).2.1
    rw [UInt64.ofNat_toNat, bytesAt_length] at rd
    rw [bytesAt_length] at e
    exact ⟨good.1, by unfold Readable; rw [k.rd]; exact rd, e⟩
  · cases h

/-- The whole piece is readable at both ends, and each marked byte is
the submitted byte, even after storing the mark. -/
structure Uploaded (g g' : GuestMem) (src dst len : Nat) : Prop where
  source : Readable g (.ofNat src) len
  destination : Readable g' (.ofNat dst) len
  byte : ∀ j, j < len → (memOf g').byte (.ofNat (dst + j)) = (memOf g).byte (.ofNat (src + j))

#tooth tooth_changed_piece_byte : ∀ {g g' : GuestMem} {src dst len j : Nat},
    j < len → (memOf g').byte (.ofNat (dst + j)) ≠ (memOf g).byte (.ofNat (src + j)) →
    ¬ Uploaded g g' src dst len := fun hj ne u => ne (u.byte _ hj)

/-- A repeated write preserves the mark word and every byte of the previous
piece. A fresh write copies each payload byte into the check and sets its mark.
The piece lies in the account data after the first forty words. -/
theorem write_wrote (T : Tidy' S) (C : Copies S) (B : Began g0 g c A L D l) (h : write.eval S fs (n + 1) d g = .ok g') : c = 2 ∧ ∃ W P f i m0, Piece g (A 1) D l W P f i ∧ wd g (markAt (A 1) i) = some m0 ∧
    A 1 + aData + 8 * cLen ≤ pieceAt (A 1) W P f i ∧ pieceAt (A 1) W P f i + (l - 13) ≤ A 1 + aData + L 1 ∧
    ((m0 >>> UInt64.ofNat (i % 64) &&& 1 = 1 ∧ Keeps upW g g' ∧
      wd g' (markAt (A 1) i) = some m0 ∧
      ∀ j, j < l - 13 → (memOf g').byte (.ofNat (pieceAt (A 1) W P f i + j)) =
        (memOf g).byte (.ofNat (pieceAt (A 1) W P f i + j))) ∨
     (m0 >>> UInt64.ofNat (i % 64) &&& 1 ≠ 1 ∧ Keeps (upW ++ [(pieceAt (A 1) W P f i, l - 13), (markAt (A 1) i, 8)]) g g' ∧
      wd g' (markAt (A 1) i) = some (m0 ||| (1 : UInt64) <<< UInt64.ofNat (i % 64)) ∧
      Uploaded g g' (D + 13) (pieceAt (A 1) W P f i) (l - 13))) := by
  obtain ⟨m, h1, h2⟩ := Res.bind_ok (show (writeAsks.eval S fs (n + 1) d g).bind (fun g => (Stm.unless _ _).eval S fs (n + 1) d g) = .ok g' from h)
  obtain ⟨rfl, W, P, f, i, p, K, e1, e2, e3, e4, e5⟩ := asks_ok B h1
  have h1c : (1 : Nat) < 2 := by decide
  have sm := began_small B h1c
  have high := B.walked.high; have mo := B.walked.walk.most 1 h1c
  have i0 : input = 17179869184 := rfl
  have pc : piece = 3600 := rfl
  have ml : maxLen = 16777216 := rfl
  have w7 : Settle.cw cMarks = 344 := rfl
  have mp : maxPieces = 512 := rfl
  have cl : cLen = 40 := rfl
  have ad : aData = 88 := rfl
  have v0 : V 1 0 = 12884905088 := rfl
  have self {p : Nat} {x : UInt64} {q : GuestMem} (e : wd q p = some x) : (at_ p).val q = some x := by rw [at_val, e]
  have Wl : W = L 1 / 8 := by
    obtain ⟨x, e, rfl⟩ := p.words
    rw [B.walked.walk.len 1 h1c] at e; cases e; rw [lit_toNat (by omega)]
  have q1 := p.fits; have q2 := p.after; have q3 := p.there; have q4 := p.long; have q5 := p.few
  rw [pc] at q3 q4
  have atv : pieceAt (A 1) W P f i = A 1 + 88 + 8 * (W - P + f) + i * 3600 := rfl
  have mav : markAt (A 1) i = A 1 + 344 + 8 * (i / 64) := rfl
  -- The mark's word is as it was.
  have off_ : Off upW (markAt (A 1) i) 8 := fun x hx => by cases List.mem_singleton.1 hx; simp only [v0]; omega
  have same : wd m (markAt (A 1) i) = wd g (markAt (A 1) i) := K.wd B.flat (by omega) off_
  have low6 : (UInt64.ofNat i &&& 63) = .ofNat (i % 64) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, lit_toNat (by omega), lit_toNat (by omega), show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have mask : (UInt64.ofNat (i % 64) &&& 63) = .ofNat (i % 64) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, lit_toNat (by omega), show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have markv (q : GuestMem) (e4 : wd q yI = some (.ofNat i)) (e5 : wd q yMark = some (.ofNat (markAt (A 1) i))) :
      (band (shr (w8 (at_ yMark)) (band (at_ yI) 63)) 1).val q = (wd q (markAt (A 1) i)).map fun x => x >>> .ofNat (i % 64) &&& 1 := by
    have a1 : (w8 (at_ yMark)).val q = wd q (markAt (A 1) i) := by rw [show w8 (at_ yMark) = E.ld .b8 (at_ yMark) 0 from rfl, ld_at e5, off_zero, UInt64.add_zero]; rfl
    have a2 : (band (at_ yI) 63).val q = some (.ofNat (i % 64)) := by
      show ((at_ yI).val q).bind (fun a => some (a &&& 63)) = _
      rw [self e4, Option.bind_some, low6]
    show (((w8 (at_ yMark)).val q).bind fun a => ((band (at_ yI) 63).val q).map (Bop.rsh.val a)).bind (fun a => some (a &&& 1)) = _
    rw [a1, a2]
    cases wd q (markAt (A 1) i) with
    | none => rfl
    | some x => show some ((x >>> (UInt64.ofNat (i % 64) &&& 63)) &&& 1) = _; rw [mask]; rfl
  have t := markv m e4 e5
  obtain ⟨m0, hm⟩ : ∃ m0, wd g (markAt (A 1) i) = some m0 := by
    cases e : wd g (markAt (A 1) i) with
    | some x => exact ⟨x, rfl⟩
    | none =>
      rw [same, e] at t
      rcases unless_ok h2 with ⟨u, -⟩ | ⟨u, -⟩ <;>
      · simp only [Test.val, Kit.eq] at u; rw [show (band (shr (w8 (at_ yMark)) (band (at_ yI) 63)) 1).val m = none from t] at u; cases u
  rw [same, hm] at t
  refine ⟨rfl, W, P, f, i, m0, p, hm, by rw [atv]; omega, by rw [atv]; omega, ?_⟩
  rcases unless_ok h2 with ⟨u, e⟩ | ⟨u, h3⟩
  · obtain rfl := e.symm
    obtain ⟨x, ex, ey⟩ := eq_held u
    rw [show (band (shr (w8 (at_ yMark)) (band (at_ yI) 63)) 1).val m = _ from t] at ex
    cases ey
    refine .inl ⟨Option.some.inj ex, K, same.trans hm, fun j hj => K.byte _ ?_⟩
    rintro ⟨x, hx, _, h⟩
    cases List.mem_singleton.1 hx
    simp only [v0] at h
    rw [lit_toNat (by omega)] at h
    omega
  · obtain ⟨x, y, ex, ey, ne⟩ := eq_false u
    rw [show (band (shr (w8 (at_ yMark)) (band (at_ yI) 63)) 1).val m = _ from t] at ex
    cases ey; cases ex
    refine .inr ⟨ne, ?_⟩
    obtain ⟨m', h4, h5⟩ := Res.bind_ok (show ((copyN (acct 1 + lit aData + shl (at_ yFrom) 3 + at_ yAt) (ixd + 13) (at_ yN)).eval S fs (n + 1) d m).bind (fun g => (Stm.st .b8 (at_ yMark) 0 _).eval S fs (n + 1) d g) = .ok g' from h3)
    -- The piece.
    obtain ⟨K1, src, dst, copied⟩ : Keeps [(pieceAt (A 1) W P f i, l - 13)] m m' ∧
        Readable m (.ofNat (D + 13)) (l - 13) ∧
        Readable m' (.ofNat (pieceAt (A 1) W P f i)) (l - 13) ∧
        bytesAt m' (.ofNat (pieceAt (A 1) W P f i)) (l - 13) = bytesAt m (.ofNat (D + 13)) (l - 13) := by
      have h4 := Res.of_ok h4
      obtain ⟨vs, hv, ⟨r, q⟩, hs, h4⟩ : ∃ vs, vals m [acct 1 + lit aData + shl (at_ yFrom) 3 + at_ yAt, ixd + 13, at_ yN] = some vs ∧ ∃ x, S Vault.sysMemcpy vs m = some x ∧ (if x.1 = 0 then some x.2 else none) = some m' := by
        simpa only [Option.bind_eq_some_iff] using h4
      dsimp only at h4
      split at h4
      · cases h4
        simp only [vals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hv
        obtain ⟨a, ha, _, ⟨b, hb, _, ⟨k, hk, _, z0, z1⟩, z2⟩, z3⟩ := hv
        cases z0; subst z1 z2 z3
        rw [self e3] at hk; cases hk
        have ha : a = .ofNat (A 1) + .ofNat aData + Bop.lsh.val (.ofNat (W - P + f)) 3 + .ofNat (i * piece) := by
          have z : (acct 1).val m = some (.ofNat (A 1)) := by rw [show acct 1 = at_ (table + 8 * 1) from rfl, at_val, table_wd B K (p := table + 8 * 1) (by decide)]; exact B.walked.walk.table 1 h1c
          have : (acct 1 + lit aData + shl (at_ yFrom) 3 + at_ yAt).val m = ((((acct 1).val m).bind fun a => some (a + .ofNat aData)).bind fun a => (((at_ yFrom).val m).bind fun b => some (Bop.lsh.val b 3)).map (a + ·)).bind
              fun a => ((at_ yAt).val m).map (a + ·) := rfl
          rw [this, z, self e1, self e2] at ha; exact (Option.some.inj ha).symm
        have av : a.toNat = pieceAt (A 1) W P f i := by
          rw [ha, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, shl3 (by rw [lit_toNat (by omega)]; omega), lit_toNat (by omega), lit_toNat (by omega), lit_toNat (by omega), lit_toNat (by simp only [pc]; omega), atv, ad, pc]
          omega
        have bv : b = UInt64.ofNat (D + 13) := by
          have q : (ixd + 13).val m = ((at_ dataAt).val m).map (· + 13) := by
            show ((at_ dataAt).val m).bind (fun x => some (x + 13)) = _
            cases (at_ dataAt).val m <;> rfl
          rw [q, at_val, table_wd B K (p := dataAt) (by decide), B.walked.data] at hb
          exact (Option.some.inj hb).symm.trans (ofNat_add D 13)
        have moved := T.moves _ _ _ _ _ _ _ (.inr rfl) K.flat hs
        have bytes := C _ _ _ _ _ _ K.flat hs
        have len : (UInt64.ofNat (min (8 * (P - f) - i * piece) piece)).toNat = l - 13 := by
          rw [lit_toNat (by omega), pc]; omega
        rw [av, len] at moved
        rw [len, bv, show a = .ofNat (pieceAt (A 1) W P f i) by rw [← av, UInt64.ofNat_toNat]] at bytes
        exact ⟨moved, bytes⟩
      · cases h4
    -- The mark.
    have o1 : ∀ x ∈ [(pieceAt (A 1) W P f i, l - 13)], input ≤ x.1 := fun x hx => by cases List.mem_singleton.1 hx; simp only [atv]; omega
    have num {j : Nat} (hj : j < 32) : wd m' (V 1 j) = wd m (V 1 j) := by
      have : V 1 j = 12884905088 + 8 * j := by unfold V own heap; omega
      exact K1.wd K.flat (by omega) fun x hx => by have := o1 x hx; omega
    have e4' : wd m' yI = some (.ofNat i) := (num (j := 2) (by decide)).trans e4
    have e5' : wd m' yMark = some (.ofNat (markAt (A 1) i)) := (num (j := 6) (by decide)).trans e5
    have same' : wd m' (markAt (A 1) i) = some m0 := by
      rw [K1.wd K.flat (by omega) (fun x hx => by cases List.mem_singleton.1 hx; simp only [atv, mav]; omega), same, hm]
    have h5 := Res.of_ok h5
    have : (bor (w8 (at_ yMark)) (shl 1 (band (at_ yI) 63))).val m' = some (m0 ||| (1 : UInt64) <<< UInt64.ofNat (i % 64)) := by
      have a1 : (w8 (at_ yMark)).val m' = some m0 := by rw [show w8 (at_ yMark) = E.ld .b8 (at_ yMark) 0 from rfl, ld_at e5', off_zero, UInt64.add_zero]; exact same'
      have a2 : (band (at_ yI) 63).val m' = some (.ofNat (i % 64)) := by
        show ((at_ yI).val m').bind (fun a => some (a &&& 63)) = _
        rw [self e4', Option.bind_some, low6]
      show ((w8 (at_ yMark)).val m').bind (fun a => (((band (at_ yI) 63).val m').map (Bop.lsh.val 1)).map (a ||| ·)) = _
      rw [a1, a2]; show some (m0 ||| 1 <<< (UInt64.ofNat (i % 64) &&& 63)) = _; rw [mask]
    rw [self e5', this] at h5
    simp only [Option.bind_some, off_zero, UInt64.add_zero] at h5
    have ks := store_keeps K1.flat h5
    rw [lit_toNat (by omega)] at ks
    refine ⟨((K.mono fun x hx => List.mem_append_left _ hx).trans (K1.mono fun x hx => ?_)).trans (ks.mono fun x hx => ?_), store_load K1.flat h5, ?_⟩
    · cases List.mem_singleton.1 hx; simp
    · cases List.mem_singleton.1 hx; simp [size]
    · refine ⟨by unfold Readable at src; rw [K.rd] at src; exact src,
        by unfold Readable; rw [ks.rd]; exact dst, fun j hj => ?_⟩
      have at_j := congrArg (fun xs : List UInt8 => xs[j]?) copied
      simp only [Vault.bytesAt, List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.some.injEq, ofNat_add] at at_j
      have s0 : ¬ In upW (UInt64.ofNat (D + 13 + j)).toNat := by
        rintro ⟨x, hx, _, h⟩
        cases List.mem_singleton.1 hx
        simp only [v0] at h
        rw [lit_toNat (by omega)] at h
        omega
      have d0 : ¬ In [(markAt (A 1) i, 8)] (UInt64.ofNat (pieceAt (A 1) W P f i + j)).toNat := by
        rintro ⟨x, hx, _, h⟩
        cases List.mem_singleton.1 hx
        simp only [mav, atv] at h
        rw [lit_toNat (by omega)] at h
        omega
      exact (ks.byte _ d0).trans (at_j.trans (K.byte _ s0))
end

/-! ## Opening -/

/-- The words of the heap past the tables of the accounts. -/
def pastTables : Nat × Nat := (heap + 288, 32480)

/-- A text that writes to those words, and to the first forty words of the check that is account 2, and calls nobody but the function that looks at a key. -/
def _root_.SolanaLift.Vault.Stm.opens : Stm → Bool
  | .seq a b => a.opens && b.opens
  | .st w a o v => (a == acct 2 && aData ≤ o && o + size w ≤ aData + 8 * cLen) || inHeap (.st w a o v)
  | .call f => f == fSound
  | s => inHeap s
where inHeap (s : Stm) : Bool := match s.foot with
  | some W => W.all fun x => pastTables.1 ≤ x.1 && x.1 + x.2 ≤ pastTables.1 + pastTables.2
  | none => false

theorem heap_only {S : Runtime} {fs : List Stm} (T : Tidy S) {n d : Nat} {s : Stm} {a b : GuestMem} (q : Stm.opens.inHeap s = true) (F : Flat a) (h : s.eval S fs n d a = .ok b) : Keeps [pastTables] a b := by
  unfold Stm.opens.inHeap at q
  split at q
  · rename_i W hW
    exact (foot_keeps T n d s W hW a b F h).widen fun x hx => ⟨_, List.mem_singleton_self _, by simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp q x hx⟩
  · cases q

section
variable {S : Runtime} {fs : List Stm} {g0 g : GuestMem} {c D l : Nat} {A L : Nat → Nat}

theorem opens_ok (T : Tidy S) (hf : fs[fSound]? = some soundF) (hs : Stm.opens.inHeap soundF = true) (B : Began g0 g c A L D l) (h2 : 2 < c) {n : Nat} : ∀ (s : Stm) (d : Nat) {a b : GuestMem}, s.opens = true →
    Keeps [pastTables, (A 2 + aData, 8 * cLen)] g a → s.eval S fs (n + 1) d a = .ok b → Keeps [pastTables, (A 2 + aData, 8 * cLen)] g b := by
  have few := B.walked.few
  have low := B.walked.walk.low 2 h2
  have sm := began_small B h2
  have i0 : input = 17179869184 := rfl
  have h0 : heap = 12884901888 := rfl
  have t0 : table = 12884901920 := rfl
  have wide {x y : GuestMem} (k : Keeps [pastTables] x y) : Keeps [pastTables, (A 2 + aData, 8 * cLen)] x y := k.mono fun w hw => by cases List.mem_singleton.1 hw; simp
  intro s
  induction s with
  | seq x y ihx ihy =>
    intro d a b o K h
    simp only [Stm.opens, Bool.and_eq_true] at o
    obtain ⟨m, h1, h2⟩ := Res.bind_ok (show (x.eval S fs (n + 1) d a).bind (fun g => y.eval S fs (n + 1) d g) = .ok b from h)
    exact ihy d o.2 (ihx d o.1 K h1) h2
  | st w e o' v =>
    intro d a b o K h
    simp only [Stm.opens, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at o
    rcases o with ⟨⟨rfl, o1⟩, o2⟩ | o
    · have h := Res.of_ok h
      have t : (acct 2).val a = some (.ofNat (A 2)) := by
        have away : Off [pastTables, (A 2 + aData, 8 * cLen)] (table + 8 * 2) 8 := fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact .inl (by decide)
          · exact .inl (Nat.le_trans (show table + 8 * 2 + 8 ≤ input by decide) (Nat.le_trans sm.1 (Nat.le_add_right _ _)))
        rw [show acct 2 = at_ (table + 8 * 2) from rfl, at_val]
        exact (K.wd B.flat (by omega) away).trans (B.walked.walk.table 2 h2)
      simp only [t, Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨u, -, h⟩ := h
      have := size_pos w
      have cl : cLen = 40 := rfl
      have ad : aData = 88 := rfl
      have k := store_keeps K.flat h
      rw [ofNat_plus (by omega), lit_toNat (by omega)] at k
      exact K.trans (k.widen fun x hx => ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by cases List.mem_singleton.1 hx; simp only; omega⟩)
    · exact K.trans (wide (heap_only T o K.flat h))
  | call f =>
    intro d a b o K h
    simp only [Stm.opens, beq_iff_eq] at o
    subst o
    have h : (if d < 63 then match fs[fSound]? with | some b => Stm.eval S fs n (d + 1) b a | none => .no else .no) = .ok b := h
    split at h
    · rw [hf] at h; exact K.trans (wide (heap_only T hs K.flat h))
    · cases h
  | _ => intro d a b o K h; exact K.trans (wide (heap_only T (by simpa only [Stm.opens] using o) K.flat h))

theorem sound_quiet : Stm.opens.inHeap soundF = true := by decide +kernel
theorem open_opens : Stm.opens open_ = true := by decide +kernel

/-- **What opening a check does**: it writes no account but the check's, and of that the first forty words alone. -/
theorem open_wrote (T : Tidy S) (hf : fs[fSound]? = some soundF) (B : Began g0 g c A L D l) (h2 : 2 < c) {n d : Nat} {g' : GuestMem} (h : open_.eval S fs (n + 1) d g = .ok g') :
    Keeps [pastTables, (A 2 + aData, 8 * cLen)] g g' := opens_ok T hf sound_quiet B h2 open_ d open_opens (.refl B.flat) h
end

#assert_std_axioms runtime_copies tooth_changed_piece_byte write_wrote open_wrote

end SolanaLift.Crank
