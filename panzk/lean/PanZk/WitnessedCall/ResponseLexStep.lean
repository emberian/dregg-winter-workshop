import PanZk.WitnessedCall.ResponseLex

/-! # `PanZk.WitnessedCall.ResponseLexStep` — one lexer lane's word program

The parts of a `json_lex` lane's word program (`ResponseLexLane.lexStepW`): the byte's classes
(`lexClsW`), the state's tag and flags (`lexTagW`), whether the byte is refused (`lexBadW`) and the
next state's words with what the lane lays (`lexNextW`, `ResponseLexNext`), each with the words it
computes on every heap. -/

namespace PanZk.WitnessedCall.Resp

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text
open scoped LexBounds

set_option autoImplicit false

/-! ## The lane's word programs -/

/-- The byte classes a lane reads. -/
structure LexCls where
  ws : W .mask
  q : W .mask
  bsl : W .mask
  st : W .mask
  ctl : W .mask
  u : W .mask
  sl : W .mask
  sh : W .mask
  lf : W .mask
  hd : W .mask
  d : W .u64

def lexClsW (x : W .u64) : SemM LexCls := do
  let ws ← inW x [32, 9, 10, 13]
  let q ← eqKW x 34
  let bsl ← eqKW x 92
  let st ← inW x [91, 93, 123, 125, 58, 44]
  let ctl ← ltKW x 32
  let u ← eqKW x 117
  let sl ← eqKW x 47
  let sh ← inW x [34, 92, 98, 102, 110, 114, 116]
  let lf ← inW x [10, 13]
  let hx ← hexW x
  pure ⟨ws, q, bsl, st, ctl, u, sl, sh, lf, hx.1, hx.2⟩

theorem bwp_lexClsW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {g : W .mask} {n : Nat} {es : ESt} {x : W .u64} (hx : x.id < n) :
    SemBWP mem sponge CallOk V g true n es (lexClsW x) (fun c n' _ =>
      n < n' ∧ c.ws.id < n' ∧ c.q.id < n' ∧ c.bsl.id < n' ∧ c.st.id < n' ∧ c.ctl.id < n' ∧ c.u.id < n' ∧
      c.sl.id < n' ∧ c.sh.id < n' ∧ c.lf.id < n' ∧ c.hd.id < n' ∧ c.d.id < n' ∧
      (V c.ws.id).getLsbD 0 = decide ((V x.id).toNat ∈ [32, 9, 10, 13]) ∧
      (V c.q.id).getLsbD 0 = decide ((V x.id).toNat = 34) ∧
      (V c.bsl.id).getLsbD 0 = decide ((V x.id).toNat = 92) ∧
      (V c.st.id).getLsbD 0 = decide ((V x.id).toNat ∈ [91, 93, 123, 125, 58, 44]) ∧
      (V c.ctl.id).getLsbD 0 = decide ((V x.id).toNat < 32) ∧
      (V c.u.id).getLsbD 0 = decide ((V x.id).toNat = 117) ∧
      (V c.sl.id).getLsbD 0 = decide ((V x.id).toNat = 47) ∧
      (V c.sh.id).getLsbD 0 = decide ((V x.id).toNat ∈ [34, 92, 98, 102, 110, 114, 116]) ∧
      (V c.lf.id).getLsbD 0 = decide ((V x.id).toNat ∈ [10, 13]) ∧
      (V c.hd.id).getLsbD 0 = (hexAny (V x.id).toNat).isSome ∧
      V c.d.id = BitVec.ofNat 64 ((hexAny (V x.id).toNat).getD 0)) := by
  unfold lexClsW
  refine (bwp_inW _ _ _ (by decide) hx).step ?_
  intro ws n1 _ _ ⟨hn1, hws, hwsv⟩
  refine (bwp_eqKW 34 (by decide) (by lex_lt)).step ?_
  intro q n2 _ _ ⟨hn2, hq, hqv⟩
  refine (bwp_eqKW 92 (by decide) (by lex_lt)).step ?_
  intro bsl n3 _ _ ⟨hn3, hbsl, hbslv⟩
  refine (bwp_inW _ _ _ (by decide) (by lex_lt)).step ?_
  intro st n4 _ _ ⟨hn4, hst, hstv⟩
  refine (bwp_ltKW 32 (by decide) (by lex_lt)).step ?_
  intro ctl n5 _ _ ⟨hn5, hctl, hctlv⟩
  refine (bwp_eqKW 117 (by decide) (by lex_lt)).step ?_
  intro u n6 _ _ ⟨hn6, hu, huv⟩
  refine (bwp_eqKW 47 (by decide) (by lex_lt)).step ?_
  intro sl n7 _ _ ⟨hn7, hsl, hslv⟩
  refine (bwp_inW _ _ _ (by decide) (by lex_lt)).step ?_
  intro sh n8 _ _ ⟨hn8, hsh, hshv⟩
  refine (bwp_inW _ _ _ (by decide) (by lex_lt)).step ?_
  intro lf n9 _ _ ⟨hn9, hlf, hlfv⟩
  refine (bwp_hexW (by lex_lt)).step ?_
  intro hx n10 _ _ ⟨hn10, hhd, hd, hhdv, hdv⟩
  exact SemBWP.pure (fun _ _ _ => ⟨by lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt,
    by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt,
    by dsimp only; lex_lt, hhd, hd, hwsv, hqv, hbslv, hstv, hctlv, huv, hslv, hshv, hlfv, hhdv, hdv⟩)

/-- The tag and flag masks a lane reads off its state words. -/
structure LexTag where
  tO : W .mask
  tS : W .mask
  tB : W .mask
  tH : W .mask
  tL : W .mask
  tHi : W .mask
  tU : W .mask
  wf : W .mask
  gf : W .mask
  kl : W .mask
  hn : W .mask

def lexTagW (t w g k h : W .u64) : SemM LexTag := do
  let tO ← eqKW t 0
  let tS ← eqKW t 1
  let tB ← eqKW t 2
  let tH ← eqKW t 3
  let tL ← eqKW t 4
  let tHi ← geKW t 4
  let tU ← geKW t 5
  let wf ← neZeroW w
  let gf ← neZeroW g
  let kl ← ltKW k 3
  let hn ← eqKW h 0
  pure ⟨tO, tS, tB, tH, tL, tHi, tU, wf, gf, kl, hn⟩

theorem bwp_lexTagW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {gd : W .mask} {n : Nat} {es : ESt} {t w g k h : W .u64} (ht : t.id < n) (hw : w.id < n) (hg : g.id < n)
    (hk : k.id < n) (hh : h.id < n) :
    SemBWP mem sponge CallOk V gd true n es (lexTagW t w g k h) (fun o n' _ =>
      n < n' ∧ o.tO.id < n' ∧ o.tS.id < n' ∧ o.tB.id < n' ∧ o.tH.id < n' ∧ o.tL.id < n' ∧ o.tHi.id < n' ∧
      o.tU.id < n' ∧ o.wf.id < n' ∧ o.gf.id < n' ∧ o.kl.id < n' ∧ o.hn.id < n' ∧
      (V o.tO.id).getLsbD 0 = decide ((V t.id).toNat = 0) ∧ (V o.tS.id).getLsbD 0 = decide ((V t.id).toNat = 1) ∧
      (V o.tB.id).getLsbD 0 = decide ((V t.id).toNat = 2) ∧ (V o.tH.id).getLsbD 0 = decide ((V t.id).toNat = 3) ∧
      (V o.tL.id).getLsbD 0 = decide ((V t.id).toNat = 4) ∧ (V o.tHi.id).getLsbD 0 = decide (4 ≤ (V t.id).toNat) ∧
      (V o.tU.id).getLsbD 0 = decide (5 ≤ (V t.id).toNat) ∧ (V o.wf.id).getLsbD 0 = decide (V w.id ≠ 0#64) ∧
      (V o.gf.id).getLsbD 0 = decide (V g.id ≠ 0#64) ∧ (V o.kl.id).getLsbD 0 = decide ((V k.id).toNat < 3) ∧
      (V o.hn.id).getLsbD 0 = decide ((V h.id).toNat = 0)) := by
  unfold lexTagW
  refine (bwp_eqKW 0 (by decide) ht).step ?_
  intro tO n1 _ _ ⟨hn1, htO, htOv⟩
  refine (bwp_eqKW 1 (by decide) (by lex_lt)).step ?_
  intro tS n2 _ _ ⟨hn2, htS, htSv⟩
  refine (bwp_eqKW 2 (by decide) (by lex_lt)).step ?_
  intro tB n3 _ _ ⟨hn3, htB, htBv⟩
  refine (bwp_eqKW 3 (by decide) (by lex_lt)).step ?_
  intro tH n4 _ _ ⟨hn4, htH, htHv⟩
  refine (bwp_eqKW 4 (by decide) (by lex_lt)).step ?_
  intro tL n5 _ _ ⟨hn5, htL, htLv⟩
  refine (bwp_geKW 4 (by decide) (by lex_lt)).step ?_
  intro tHi n6 _ _ ⟨hn6, htHi, htHiv⟩
  refine (bwp_geKW 5 (by decide) (by lex_lt)).step ?_
  intro tU n7 _ _ ⟨hn7, htU, htUv⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by lex_lt))).step ?_
  intro wf n8 _ _ ⟨hn8, hwf, _, hwfv⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by lex_lt))).step ?_
  intro gf n9 _ _ ⟨hn9, hgf, _, hgfv⟩
  refine (bwp_ltKW 3 (by decide) (by lex_lt)).step ?_
  intro kl n10 _ _ ⟨hn10, hkl, hklv⟩
  refine (bwp_eqKW 0 (by decide) (by lex_lt)).step ?_
  intro hn n11 _ _ ⟨hn11, hhn, hhnv⟩
  exact SemBWP.pure (fun _ _ _ => ⟨by lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt,
    by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt,
    by dsimp only; lex_lt, by dsimp only; lex_lt, hhn, htOv, htSv, htBv, htHv, htLv, htHiv, htUv,
    by dsimp only; rw [hwfv, maskOf_getLsbD_zero], by dsimp only; rw [hgfv, maskOf_getLsbD_zero], hklv, hhnv⟩)

/-- The mask of "the lexer refuses the byte" (`LaneW.bad`); `ln` is line mode (no line feed or
carriage return). -/
def lexBadW (c : LexCls) (tg : LexTag) (cuLo ln : W .mask) : SemM (W .mask) := do
  let o1 ← orW c.ws c.q
  let o2 ← orW o1 c.st
  let no2 ← notW o2
  let b1a ← andW tg.tO tg.wf
  let b1b ← andW b1a tg.gf
  let b1 ← andW b1b no2
  let b2 ← andW tg.tS c.ctl
  let o3 ← orW c.u c.sl
  let o4 ← orW o3 c.sh
  let no4 ← notW o4
  let b3 ← andW tg.tB no4
  let nhd ← notW c.hd
  let nkl ← notW tg.kl
  let x1 ← andW tg.hn cuLo
  let nhn ← notW tg.hn
  let ncuLo ← notW cuLo
  let x2 ← andW nhn ncuLo
  let x3 ← orW x1 x2
  let x4 ← andW nkl x3
  let x5 ← orW nhd x4
  let b4 ← andW tg.tH x5
  let nbsl ← notW c.bsl
  let b5 ← andW tg.tL nbsl
  let nu ← notW c.u
  let b6 ← andW tg.tU nu
  let lf0 ← andW c.lf ln
  let z1 ← orW lf0 b1
  let z2 ← orW z1 b2
  let z3 ← orW z2 b3
  let z4 ← orW z3 b4
  let z5 ← orW z4 b5
  orW z5 b6

/-- The bit of a mask. -/
abbrev bitOf (V : Nat → BitVec 64) (m : W .mask) : Bool := (V m.id).getLsbD 0

theorem bwp_lexBadW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {gd : W .mask} {n : Nat} {es : ESt} {c : LexCls} {tg : LexTag} {cuLo ln : W .mask}
    (h1 : c.ws.id < n) (h2 : c.q.id < n) (h3 : c.bsl.id < n) (h4 : c.st.id < n) (h5 : c.ctl.id < n)
    (h6 : c.u.id < n) (h7 : c.sl.id < n) (h8 : c.sh.id < n) (h9 : c.lf.id < n) (h10 : c.hd.id < n)
    (h11 : tg.tO.id < n) (h12 : tg.tS.id < n) (h13 : tg.tB.id < n) (h14 : tg.tH.id < n) (h15 : tg.tL.id < n)
    (h16 : tg.tU.id < n) (h17 : tg.wf.id < n) (h18 : tg.gf.id < n) (h19 : tg.kl.id < n) (h20 : tg.hn.id < n)
    (h21 : cuLo.id < n) (h22 : ln.id < n) :
    SemBWP mem sponge CallOk V gd true n es (lexBadW c tg cuLo ln) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ bitOf V o =
        ((bitOf V c.lf && bitOf V ln) || (bitOf V tg.tO && bitOf V tg.wf && bitOf V tg.gf &&
            !(bitOf V c.ws || bitOf V c.q || bitOf V c.st)) ||
          (bitOf V tg.tS && bitOf V c.ctl) || (bitOf V tg.tB && !(bitOf V c.u || bitOf V c.sl || bitOf V c.sh)) ||
          (bitOf V tg.tH && (!bitOf V c.hd || (!bitOf V tg.kl && ((bitOf V tg.hn && bitOf V cuLo) ||
            (!bitOf V tg.hn && !bitOf V cuLo))))) ||
          (bitOf V tg.tL && !bitOf V c.bsl) || (bitOf V tg.tU && !bitOf V c.u))) := by
  unfold lexBadW
  refine (SemBWP.of_semWP (wp_orW h1 h2)).step ?_
  intro o1 n1 _ _ ⟨hn1, ho1, _, ho1v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro o2 n2 _ _ ⟨hn2, ho2, _, ho2v⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro no2 n3 _ _ ⟨hn3, hno2, _, hno2v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro b1a n4 _ _ ⟨hn4, hb1a, _, hb1av⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro b1b n5 _ _ ⟨hn5, hb1b, _, hb1bv⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro b1 n6 _ _ ⟨hn6, hb1, _, hb1v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro b2 n7 _ _ ⟨hn7, hb2, _, hb2v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro o3 n8 _ _ ⟨hn8, ho3, _, ho3v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro o4 n9 _ _ ⟨hn9, ho4, _, ho4v⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro no4 n10 _ _ ⟨hn10, hno4, _, hno4v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro b3 n11 _ _ ⟨hn11, hb3, _, hb3v⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro nhd n12 _ _ ⟨hn12, hnhd, _, hnhdv⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro nkl n13 _ _ ⟨hn13, hnkl, _, hnklv⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro x1 n14 _ _ ⟨hn14, hx1, _, hx1v⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro nhn n15 _ _ ⟨hn15, hnhn, _, hnhnv⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro ncuLo n16 _ _ ⟨hn16, hncuLo, _, hncuLov⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro x2 n17 _ _ ⟨hn17, hx2, _, hx2v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro x3 n18 _ _ ⟨hn18, hx3, _, hx3v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro x4 n19 _ _ ⟨hn19, hx4, _, hx4v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro x5 n20 _ _ ⟨hn20, hx5, _, hx5v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro b4 n21 _ _ ⟨hn21, hb4, _, hb4v⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro nbsl n22 _ _ ⟨hn22, hnbsl, _, hnbslv⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro b5 n23 _ _ ⟨hn23, hb5, _, hb5v⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro nu n24 _ _ ⟨hn24, hnu, _, hnuv⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro b6 n25 _ _ ⟨hn25, hb6, _, hb6v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro lf0 n25' _ _ ⟨hn25', hlf0, _, hlf0v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro z1 n26 _ _ ⟨hn26, hz1, _, hz1v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro z2 n27 _ _ ⟨hn27, hz2, _, hz2v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro z3 n28 _ _ ⟨hn28, hz3, _, hz3v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro z4 n29 _ _ ⟨hn29, hz4, _, hz4v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro z5 n30 _ _ ⟨hn30, hz5, _, hz5v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).weaken ?_
  intro o n' _ _ ⟨hn', ho, _, hov⟩
  refine ⟨by lex_lt, ho, ?_⟩
  simp only [bitOf]
  rw [hov, BitVec.getLsbD_or, hz5v, BitVec.getLsbD_or, hz4v, BitVec.getLsbD_or, hz3v, BitVec.getLsbD_or, hz2v,
    BitVec.getLsbD_or, hz1v, BitVec.getLsbD_or, hlf0v, BitVec.getLsbD_and, hb1v, BitVec.getLsbD_and, hb1bv, BitVec.getLsbD_and, hb1av,
    BitVec.getLsbD_and, hno2v, not_bit, ho2v, BitVec.getLsbD_or, ho1v, BitVec.getLsbD_or, hb2v,
    BitVec.getLsbD_and, hb3v, BitVec.getLsbD_and, hno4v, not_bit, ho4v, BitVec.getLsbD_or, ho3v,
    BitVec.getLsbD_or, hb4v, BitVec.getLsbD_and, hx5v, BitVec.getLsbD_or, hnhdv, not_bit, hx4v,
    BitVec.getLsbD_and, hnklv, not_bit, hx3v, BitVec.getLsbD_or, hx1v, BitVec.getLsbD_and, hx2v,
    BitVec.getLsbD_and, hnhnv, not_bit, hncuLov, not_bit, hb5v, BitVec.getLsbD_and, hnbslv, not_bit, hb6v,
    BitVec.getLsbD_and, hnuv, not_bit]

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.bwp_lexClsW PanZk.WitnessedCall.Resp.bwp_lexBadW
