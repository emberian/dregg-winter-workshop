import PanZk.WitnessedCall.ResponseLex

/-! # `PanZk.WitnessedCall.ResponseLexLane` — the `json_lex` region

`json_lex` on `(rp, cp)`, carried `[rb, cb, re, t, w, g, k, a, h]` (`ResponseLex` has the design):
one lane reads the raw byte at `rp`, computes `laneW` of its state words and the byte
(`lexStepW`, whose words `bwp_lexStepW` shows are `laneW`'s), refuses what `laneW` refuses, lays
what the lexer writes at `cp` (`layW`, or `json_cp` for a code point) and calls itself on the next
byte with the next state's words. At `re` the state must be outside a string. `lex_satisfies`: a
status-`0` run satisfies `lexC`, so from the start state (all words zero) the raw run and the laid
bytes are a run of the lexer (`LexRun`), and `jsonLex_of_lexRun` turns that into `jsonLex`. -/

namespace PanZk.WitnessedCall.Resp

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text

set_option autoImplicit false

/-! ## 1. The lane's word programs -/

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
  let ws ← inW x [32, 9]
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
      (V c.ws.id).getLsbD 0 = decide ((V x.id).toNat ∈ [32, 9]) ∧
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
  refine (bwp_eqKW 34 (by decide) (by omega)).step ?_
  intro q n2 _ _ ⟨hn2, hq, hqv⟩
  refine (bwp_eqKW 92 (by decide) (by omega)).step ?_
  intro bsl n3 _ _ ⟨hn3, hbsl, hbslv⟩
  refine (bwp_inW _ _ _ (by decide) (by omega)).step ?_
  intro st n4 _ _ ⟨hn4, hst, hstv⟩
  refine (bwp_ltKW 32 (by decide) (by omega)).step ?_
  intro ctl n5 _ _ ⟨hn5, hctl, hctlv⟩
  refine (bwp_eqKW 117 (by decide) (by omega)).step ?_
  intro u n6 _ _ ⟨hn6, hu, huv⟩
  refine (bwp_eqKW 47 (by decide) (by omega)).step ?_
  intro sl n7 _ _ ⟨hn7, hsl, hslv⟩
  refine (bwp_inW _ _ _ (by decide) (by omega)).step ?_
  intro sh n8 _ _ ⟨hn8, hsh, hshv⟩
  refine (bwp_inW _ _ _ (by decide) (by omega)).step ?_
  intro lf n9 _ _ ⟨hn9, hlf, hlfv⟩
  refine (bwp_hexW (by omega)).step ?_
  intro hx n10 _ _ ⟨hn10, hhd, hd, hhdv, hdv⟩
  exact SemBWP.pure (fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, hhd, hd, hwsv, hqv, hbslv, hstv, hctlv, huv, hslv, hshv, hlfv, hhdv, hdv⟩)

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
  refine (bwp_eqKW 1 (by decide) (by omega)).step ?_
  intro tS n2 _ _ ⟨hn2, htS, htSv⟩
  refine (bwp_eqKW 2 (by decide) (by omega)).step ?_
  intro tB n3 _ _ ⟨hn3, htB, htBv⟩
  refine (bwp_eqKW 3 (by decide) (by omega)).step ?_
  intro tH n4 _ _ ⟨hn4, htH, htHv⟩
  refine (bwp_eqKW 4 (by decide) (by omega)).step ?_
  intro tL n5 _ _ ⟨hn5, htL, htLv⟩
  refine (bwp_geKW 4 (by decide) (by omega)).step ?_
  intro tHi n6 _ _ ⟨hn6, htHi, htHiv⟩
  refine (bwp_geKW 5 (by decide) (by omega)).step ?_
  intro tU n7 _ _ ⟨hn7, htU, htUv⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro wf n8 _ _ ⟨hn8, hwf, _, hwfv⟩
  refine (SemBWP.of_semWP (wp_neZeroW (by omega))).step ?_
  intro gf n9 _ _ ⟨hn9, hgf, _, hgfv⟩
  refine (bwp_ltKW 3 (by decide) (by omega)).step ?_
  intro kl n10 _ _ ⟨hn10, hkl, hklv⟩
  refine (bwp_eqKW 0 (by decide) (by omega)).step ?_
  intro hn n11 _ _ ⟨hn11, hhn, hhnv⟩
  exact SemBWP.pure (fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, hhn, htOv, htSv, htBv, htHv, htLv, htHiv, htUv,
    by dsimp only; rw [hwfv, maskOf_getLsbD_zero], by dsimp only; rw [hgfv, maskOf_getLsbD_zero], hklv, hhnv⟩)

/-- The mask of "the lexer refuses the byte" (`LaneW.bad`). -/
def lexBadW (c : LexCls) (tg : LexTag) (cuLo : W .mask) : SemM (W .mask) := do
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
  let z1 ← orW c.lf b1
  let z2 ← orW z1 b2
  let z3 ← orW z2 b3
  let z4 ← orW z3 b4
  let z5 ← orW z4 b5
  orW z5 b6

/-- The bit of a mask. -/
abbrev bitOf (V : Nat → BitVec 64) (m : W .mask) : Bool := (V m.id).getLsbD 0

theorem bwp_lexBadW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {gd : W .mask} {n : Nat} {es : ESt} {c : LexCls} {tg : LexTag} {cuLo : W .mask}
    (h1 : c.ws.id < n) (h2 : c.q.id < n) (h3 : c.bsl.id < n) (h4 : c.st.id < n) (h5 : c.ctl.id < n)
    (h6 : c.u.id < n) (h7 : c.sl.id < n) (h8 : c.sh.id < n) (h9 : c.lf.id < n) (h10 : c.hd.id < n)
    (h11 : tg.tO.id < n) (h12 : tg.tS.id < n) (h13 : tg.tB.id < n) (h14 : tg.tH.id < n) (h15 : tg.tL.id < n)
    (h16 : tg.tU.id < n) (h17 : tg.wf.id < n) (h18 : tg.gf.id < n) (h19 : tg.kl.id < n) (h20 : tg.hn.id < n)
    (h21 : cuLo.id < n) :
    SemBWP mem sponge CallOk V gd true n es (lexBadW c tg cuLo) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ bitOf V o =
        (bitOf V c.lf || (bitOf V tg.tO && bitOf V tg.wf && bitOf V tg.gf &&
            !(bitOf V c.ws || bitOf V c.q || bitOf V c.st)) ||
          (bitOf V tg.tS && bitOf V c.ctl) || (bitOf V tg.tB && !(bitOf V c.u || bitOf V c.sl || bitOf V c.sh)) ||
          (bitOf V tg.tH && (!bitOf V c.hd || (!bitOf V tg.kl && ((bitOf V tg.hn && bitOf V cuLo) ||
            (!bitOf V tg.hn && !bitOf V cuLo))))) ||
          (bitOf V tg.tL && !bitOf V c.bsl) || (bitOf V tg.tU && !bitOf V c.u))) := by
  unfold lexBadW
  refine (SemBWP.of_semWP (wp_orW h1 h2)).step ?_
  intro o1 n1 _ _ ⟨hn1, ho1, _, ho1v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro o2 n2 _ _ ⟨hn2, ho2, _, ho2v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro no2 n3 _ _ ⟨hn3, hno2, _, hno2v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b1a n4 _ _ ⟨hn4, hb1a, _, hb1av⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b1b n5 _ _ ⟨hn5, hb1b, _, hb1bv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b1 n6 _ _ ⟨hn6, hb1, _, hb1v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b2 n7 _ _ ⟨hn7, hb2, _, hb2v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro o3 n8 _ _ ⟨hn8, ho3, _, ho3v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro o4 n9 _ _ ⟨hn9, ho4, _, ho4v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro no4 n10 _ _ ⟨hn10, hno4, _, hno4v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b3 n11 _ _ ⟨hn11, hb3, _, hb3v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nhd n12 _ _ ⟨hn12, hnhd, _, hnhdv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nkl n13 _ _ ⟨hn13, hnkl, _, hnklv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro x1 n14 _ _ ⟨hn14, hx1, _, hx1v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nhn n15 _ _ ⟨hn15, hnhn, _, hnhnv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro ncuLo n16 _ _ ⟨hn16, hncuLo, _, hncuLov⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro x2 n17 _ _ ⟨hn17, hx2, _, hx2v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro x3 n18 _ _ ⟨hn18, hx3, _, hx3v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro x4 n19 _ _ ⟨hn19, hx4, _, hx4v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro x5 n20 _ _ ⟨hn20, hx5, _, hx5v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b4 n21 _ _ ⟨hn21, hb4, _, hb4v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nbsl n22 _ _ ⟨hn22, hnbsl, _, hnbslv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b5 n23 _ _ ⟨hn23, hb5, _, hb5v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nu n24 _ _ ⟨hn24, hnu, _, hnuv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro b6 n25 _ _ ⟨hn25, hb6, _, hb6v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro z1 n26 _ _ ⟨hn26, hz1, _, hz1v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro z2 n27 _ _ ⟨hn27, hz2, _, hz2v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro z3 n28 _ _ ⟨hn28, hz3, _, hz3v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro z4 n29 _ _ ⟨hn29, hz4, _, hz4v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro z5 n30 _ _ ⟨hn30, hz5, _, hz5v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).weaken ?_
  intro o n' _ _ ⟨hn', ho, _, hov⟩
  refine ⟨by omega, ho, ?_⟩
  simp only [bitOf]
  rw [hov, BitVec.getLsbD_or, hz5v, BitVec.getLsbD_or, hz4v, BitVec.getLsbD_or, hz3v, BitVec.getLsbD_or, hz2v,
    BitVec.getLsbD_or, hz1v, BitVec.getLsbD_or, hb1v, BitVec.getLsbD_and, hb1bv, BitVec.getLsbD_and, hb1av,
    BitVec.getLsbD_and, hno2v, not_bit, ho2v, BitVec.getLsbD_or, ho1v, BitVec.getLsbD_or, hb2v,
    BitVec.getLsbD_and, hb3v, BitVec.getLsbD_and, hno4v, not_bit, ho4v, BitVec.getLsbD_or, ho3v,
    BitVec.getLsbD_or, hb4v, BitVec.getLsbD_and, hx5v, BitVec.getLsbD_or, hnhdv, not_bit, hx4v,
    BitVec.getLsbD_and, hnklv, not_bit, hx3v, BitVec.getLsbD_or, hx1v, BitVec.getLsbD_and, hx2v,
    BitVec.getLsbD_and, hnhnv, not_bit, hncuLov, not_bit, hb5v, BitVec.getLsbD_and, hnbslv, not_bit, hb6v,
    BitVec.getLsbD_and, hnuv, not_bit]

/-- The next state's words, what the lane lays and whether a code point is laid (`LaneW`). -/
structure LexNext where
  t : W .u64
  w : W .u64
  g : W .u64
  k : W .u64
  a : W .u64
  h : W .u64
  len : W .u64
  p : W .u64
  cp : W .mask

def lexNextW (c : LexCls) (tg : LexTag) (cu : W .u64) (cuHi : W .mask) (w k h : W .u64) : SemM LexNext := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let three ← constW 3#64
  let four ← constW 4#64
  let five ← constW 5#64
  let vO ← muxW c.q one zero
  let v1 ← muxW c.bsl two one
  let vS ← muxW c.q zero v1
  let vB ← muxW c.u three one
  let hh ← andW tg.hn cuHi
  let v2 ← muxW hh four one
  let vH ← muxW tg.kl three v2
  let v3 ← muxW tg.tL five three
  let v4 ← muxW tg.tH vH v3
  let v5 ← muxW tg.tB vB v4
  let v6 ← muxW tg.tS vS v5
  let t' ← muxW tg.tO vO v6
  let sq ← orW c.st c.q
  let w1 ← muxW sq zero one
  let w2 ← muxW c.ws w w1
  let w' ← muxW tg.tO w2 zero
  let ow ← andW tg.tO c.ws
  let g' ← muxW ow one zero
  let hk ← andW tg.tH tg.kl
  let k1 ← addKW k 1#64
  let k' ← muxW hk k1 zero
  let a' ← muxW hk cu zero
  let h1 ← muxW hh cu zero
  let h2 ← muxW tg.kl h h1
  let h3 ← muxW tg.tHi h zero
  let h' ← muxW tg.tH h2 h3
  let n1 ← muxW c.ws zero one
  let n2 ← muxW c.bsl zero one
  let n3 ← muxW c.sl one zero
  let n4 ← muxW c.sh two n3
  let n5 ← muxW tg.tB n4 zero
  let n6 ← muxW tg.tS n2 n5
  let len ← muxW tg.tO n1 n6
  let nkl ← notW tg.kl
  let nhh ← notW hh
  let c1 ← andW tg.tH nkl
  let isCp ← andW c1 nhh
  let h10 ← shlW h 10
  let s0 ← addW h10 cu
  let ks ← constW 0x35FDC00#64
  let sup ← subW s0 ks
  let pw ← muxW tg.hn cu sup
  pure ⟨t', w', g', k', a', h', len, pw, isCp⟩

theorem bwp_lexNextW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {gd : W .mask} {n : Nat} {es : ESt} {c : LexCls} {tg : LexTag} {cu : W .u64} {cuHi : W .mask}
    {w k h : W .u64}
    (h1 : c.ws.id < n) (h2 : c.q.id < n) (h3 : c.bsl.id < n) (h4 : c.st.id < n) (h6 : c.u.id < n)
    (h7 : c.sl.id < n) (h8 : c.sh.id < n)
    (h11 : tg.tO.id < n) (h12 : tg.tS.id < n) (h13 : tg.tB.id < n) (h14 : tg.tH.id < n) (h15 : tg.tL.id < n)
    (h16 : tg.tHi.id < n) (h19 : tg.kl.id < n) (h20 : tg.hn.id < n)
    (hcu : cu.id < n) (hcuHi : cuHi.id < n) (hw : w.id < n) (hk : k.id < n) (hh : h.id < n) :
    SemBWP mem sponge CallOk V gd true n es (lexNextW c tg cu cuHi w k h) (fun o n' _ =>
      n < n' ∧ o.t.id < n' ∧ o.w.id < n' ∧ o.g.id < n' ∧ o.k.id < n' ∧ o.a.id < n' ∧ o.h.id < n' ∧
      o.len.id < n' ∧ o.p.id < n' ∧ o.cp.id < n' ∧
      V o.t.id = (if bitOf V tg.tO then (if bitOf V c.q then 1#64 else 0#64)
        else if bitOf V tg.tS then (if bitOf V c.q then 0#64 else if bitOf V c.bsl then 2#64 else 1#64)
        else if bitOf V tg.tB then (if bitOf V c.u then 3#64 else 1#64)
        else if bitOf V tg.tH then (if bitOf V tg.kl then 3#64 else if bitOf V tg.hn && bitOf V cuHi then 4#64 else 1#64)
        else if bitOf V tg.tL then 5#64 else 3#64) ∧
      V o.w.id = (if bitOf V tg.tO then (if bitOf V c.ws then V w.id else if bitOf V c.st || bitOf V c.q then 0#64
        else 1#64) else 0#64) ∧
      V o.g.id = (if bitOf V tg.tO && bitOf V c.ws then 1#64 else 0#64) ∧
      V o.k.id = (if bitOf V tg.tH && bitOf V tg.kl then V k.id + 1#64 else 0#64) ∧
      V o.a.id = (if bitOf V tg.tH && bitOf V tg.kl then V cu.id else 0#64) ∧
      V o.h.id = (if bitOf V tg.tH then (if bitOf V tg.kl then V h.id else if bitOf V tg.hn && bitOf V cuHi then V cu.id
        else 0#64) else if bitOf V tg.tHi then V h.id else 0#64) ∧
      V o.len.id = (if bitOf V tg.tO then (if bitOf V c.ws then 0#64 else 1#64)
        else if bitOf V tg.tS then (if bitOf V c.bsl then 0#64 else 1#64)
        else if bitOf V tg.tB then (if bitOf V c.sh then 2#64 else if bitOf V c.sl then 1#64 else 0#64) else 0#64) ∧
      bitOf V o.cp = (bitOf V tg.tH && !bitOf V tg.kl && !(bitOf V tg.hn && bitOf V cuHi)) ∧
      V o.p.id = (if bitOf V tg.hn then V cu.id else (V h.id <<< 10) + V cu.id - 0x35FDC00#64)) := by
  unfold lexNextW
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro zero n1 _ _ ⟨hn1, hzero, _, hzerov⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro one n2 _ _ ⟨hn2, hone, _, honev⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro two n3 _ _ ⟨hn3, htwo, _, htwov⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro three n4 _ _ ⟨hn4, hthree, _, hthreev⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro four n5 _ _ ⟨hn5, hfour, _, hfourv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro five n6 _ _ ⟨hn6, hfive, _, hfivev⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro vO n7 _ _ ⟨hn7, hvO, _, hvOv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro v1 n8 _ _ ⟨hn8, hv1, _, hv1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro vS n9 _ _ ⟨hn9, hvS, _, hvSv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro vB n10 _ _ ⟨hn10, hvB, _, hvBv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro hh' n11 _ _ ⟨hn11, hhh, _, hhhv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro v2 n12 _ _ ⟨hn12, hv2, _, hv2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro vH n13 _ _ ⟨hn13, hvH, _, hvHv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro v3 n14 _ _ ⟨hn14, hv3, _, hv3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro v4 n15 _ _ ⟨hn15, hv4, _, hv4v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro v5 n16 _ _ ⟨hn16, hv5, _, hv5v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro v6 n17 _ _ ⟨hn17, hv6, _, hv6v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro t' n18 _ _ ⟨hn18, ht', _, ht'v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro sq n19 _ _ ⟨hn19, hsq, _, hsqv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro w1 n20 _ _ ⟨hn20, hw1, _, hw1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro w2 n21 _ _ ⟨hn21, hw2, _, hw2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro w' n22 _ _ ⟨hn22, hw', _, hw'v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro ow n23 _ _ ⟨hn23, how, _, howv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro g' n24 _ _ ⟨hn24, hg', _, hg'v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro hk' n25 _ _ ⟨hn25, hhk, _, hhkv⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro k1 n26 _ _ ⟨hn26, hk1, _, hk1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro k' n27 _ _ ⟨hn27, hk', _, hk'v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro a' n28 _ _ ⟨hn28, ha', _, ha'v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro hx1 n29 _ _ ⟨hn29, hhx1, _, hhx1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro hx2 n30 _ _ ⟨hn30, hhx2, _, hhx2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro hx3 n31 _ _ ⟨hn31, hhx3, _, hhx3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro h' n32 _ _ ⟨hn32, hh', _, hh'v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro m1 n33 _ _ ⟨hn33, hm1, _, hm1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro m2 n34 _ _ ⟨hn34, hm2, _, hm2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro m3 n35 _ _ ⟨hn35, hm3, _, hm3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro m4 n36 _ _ ⟨hn36, hm4, _, hm4v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro m5 n37 _ _ ⟨hn37, hm5, _, hm5v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro m6 n38 _ _ ⟨hn38, hm6, _, hm6v⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro len n39 _ _ ⟨hn39, hlen, _, hlenv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nkl n40 _ _ ⟨hn40, hnkl, _, hnklv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nhh n41 _ _ ⟨hn41, hnhh, _, hnhhv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro c1 n42 _ _ ⟨hn42, hc1, _, hc1v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro isCp n43 _ _ ⟨hn43, hisCp, _, hisCpv⟩
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
  intro h10 n44 _ _ ⟨hn44, hh10, _, hh10v⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro s0 n45 _ _ ⟨hn45, hs0, _, hs0v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro ks n46 _ _ ⟨hn46, hks, _, hksv⟩
  refine (SemBWP.of_semWP (wp_subW (by omega) (by omega))).step ?_
  intro sup n47 _ _ ⟨hn47, hsup, _, hsupv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro pw n48 _ _ ⟨hn48, hpw, _, hpwv⟩
  refine SemBWP.pure (fun _ _ _ => ⟨by omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> dsimp only <;> simp only [bitOf]
  · rw [ht'v, hvOv, hv6v, hvSv, hv1v, hv5v, hvBv, hv4v, hvHv, hv2v, hhhv, hv3v, BitVec.getLsbD_and, hzerov,
      honev, htwov, hthreev, hfourv, hfivev]
  · rw [hw'v, hw2v, hw1v, hsqv, BitVec.getLsbD_or, hzerov, honev]
  · rw [hg'v, howv, BitVec.getLsbD_and, hzerov, honev]
  · rw [hk'v, hhkv, BitVec.getLsbD_and, hk1v, hzerov]
  · rw [ha'v, hhkv, BitVec.getLsbD_and, hzerov]
  · rw [hh'v, hhx2v, hhx1v, hhx3v, hhhv, BitVec.getLsbD_and, hzerov]
  · rw [hlenv, hm1v, hm6v, hm2v, hm5v, hm4v, hm3v, hzerov, honev, htwov]
  · rw [hisCpv, BitVec.getLsbD_and, hc1v, BitVec.getLsbD_and, hnklv, not_bit, hnhhv, not_bit, hhhv,
      BitVec.getLsbD_and]
  · rw [hpwv, hsupv, hs0v, hh10v, hksv]; rfl

def lexStepW (t w g k a h x : W .u64) : SemM (LexNext × W .mask) := do
  let c ← lexClsW x
  let tg ← lexTagW t w g k h
  let a16 ← shlW a 4
  let cu ← addW a16 c.d
  let cuHi ← rangeW cu 0xD800 0xDC00
  let cuLo ← rangeW cu 0xDC00 0xE000
  let bad ← lexBadW c tg cuLo
  let nx ← lexNextW c tg cu cuHi w k h
  pure (nx, bad)

theorem bwp_lexStepW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {gd : W .mask} {n : Nat} {es : ESt} {t w g k a h x : W .u64} (ht : t.id < n) (hw : w.id < n) (hg : g.id < n)
    (hk : k.id < n) (ha : a.id < n) (hh : h.id < n) (hx : x.id < n) :
    SemBWP mem sponge CallOk V gd true n es (lexStepW t w g k a h x) (fun o n' _ =>
      n < n' ∧ o.1.t.id < n' ∧ o.1.w.id < n' ∧ o.1.g.id < n' ∧ o.1.k.id < n' ∧ o.1.a.id < n' ∧ o.1.h.id < n' ∧
      o.1.len.id < n' ∧ o.1.p.id < n' ∧ o.1.cp.id < n' ∧ o.2.id < n' ∧
      V o.1.t.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V x.id).toNat).t ∧
      V o.1.w.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V x.id).toNat).w ∧
      V o.1.g.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V x.id).toNat).g ∧
      V o.1.k.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V x.id).toNat).k ∧
      V o.1.a.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V x.id).toNat).a ∧
      V o.1.h.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V x.id).toNat).h ∧
      V o.1.len.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V x.id).toNat).len ∧
      V o.1.p.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V x.id).toNat).p ∧
      bitOf V o.1.cp = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V x.id).toNat).cp ∧
      bitOf V o.2 = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V x.id).toNat).bad) := by
  unfold lexStepW
  refine (bwp_lexClsW hx).step ?_
  intro c n1 _ _ ⟨hn1, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, hws, hq, hbsl, hst, hctl, hu, hsl, hsh, hlf,
    hhd, hd⟩
  refine (bwp_lexTagW (by omega) (by omega) (by omega) (by omega) (by omega)).step ?_
  intro tg n2 _ _ ⟨hn2, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, htO, htS, htB, htH, htL, htHi, htU, hwf,
    hgf, hkl, hhn⟩
  refine (SemBWP.of_semWP (wp_shlW (by omega))).step ?_
  intro a16 n3 _ _ ⟨hn3, ha16, _, ha16v⟩
  refine (SemBWP.of_semWP (wp_addW (by omega) (by omega))).step ?_
  intro cu n4 _ _ ⟨hn4, hcu, _, hcuv⟩
  refine (bwp_rangeW 0xD800 0xDC00 (by decide) (by decide) (by omega)).step ?_
  intro cuHi n5 _ _ ⟨hn5, hcuHi, hcuHiv⟩
  refine (bwp_rangeW 0xDC00 0xE000 (by decide) (by decide) (by omega)).step ?_
  intro cuLo n6 _ _ ⟨hn6, hcuLo, hcuLov⟩
  refine (bwp_lexBadW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step ?_
  intro bad n7 _ _ ⟨hn7, hbad, hbadv⟩
  refine (bwp_lexNextW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)).step ?_
  intro nx n8 _ _ ⟨hn8, x1, x2, x3, x4, x5, x6, x7, x8, x9, hT, hW, hG, hK, hA, hH, hL, hCp, hP⟩
  have hcuE : V cu.id = cuW (V a.id) (V x.id).toNat := by
    rw [hcuv, ha16v, hd]; rfl
  refine SemBWP.pure (fun _ _ _ => ⟨by omega, x1, x2, x3, x4, x5, x6, x7, x8, x9, by dsimp only; omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> dsimp only
  · rw [hT]; simp only [bitOf, htO, htS, htB, htH, htL, hq, hbsl, hu, hkl, hhn, hcuHiv, hcuE]; rfl
  · rw [hW]; simp only [bitOf, htO, hws, hst, hq]; rfl
  · rw [hG]; simp only [bitOf, htO, hws]; rfl
  · rw [hK]; simp only [bitOf, htH, hkl]; rfl
  · rw [hA]; simp only [bitOf, htH, hkl, hcuE]; rfl
  · rw [hH]; simp only [bitOf, htH, hkl, hhn, hcuHiv, htHi, hcuE]; rfl
  · rw [hL]; simp only [bitOf, htO, hws, htS, hbsl, htB, hsh, hsl]; rfl
  · rw [hP]; simp only [bitOf, hhn, hcuE]; rfl
  · rw [hCp]; simp only [bitOf, htH, hkl, hhn, hcuHiv, hcuE]; rfl
  · rw [hbadv]
    simp only [bitOf, hlf, htO, hwf, hgf, hws, hq, hst, htS, hctl, htB, hu, hsl, hsh, htH, hhd, hkl, hhn, hcuLov,
      htL, hbsl, htU, hcuE]
    rfl

/-- The mask of "the bytes from `cp` are `x` (when `len` is `1`) or `\` and `x` (when `len` is `2`)". -/
def layW (cb cp x len : W .u64) : SemM (W .mask) := do
  let c0 ← byteAtW cb cp
  let cp1 ← addKW cp 1#64
  let c1 ← byteAtW cb cp1
  let e1 ← eqW c0 x
  let e2a ← eqKW c0 92
  let e2b ← eqW c1 x
  let e2 ← andW e2a e2b
  let isL1 ← eqKW len 1
  let isL2 ← eqKW len 2
  let nL1 ← notW isL1
  let ok1 ← orW nL1 e1
  let nL2 ← notW isL2
  let ok2 ← orW nL2 e2
  andW ok1 ok2

theorem bwp_layW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {gd : W .mask} {n : Nat} {es : ESt} {cb cp x len : W .u64} (hcb : cb.id < n) (hcp : cp.id < n)
    (hx : x.id < n) (hlen : len.id < n) (hcp60 : (V cp.id).toNat < 2 ^ 60) (hx256 : (V x.id).toNat < 256) :
    SemBWP mem sponge CallOk V gd true n es (layW cb cp x len) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ (bitOf V o = true →
        (V len.id = 1#64 → streamBytes mem (V cb.id) (V cp.id).toNat 1 = [(V x.id).toNat]) ∧
        (V len.id = 2#64 → streamBytes mem (V cb.id) (V cp.id).toNat 2 = [92, (V x.id).toNat]))) := by
  unfold layW
  refine (bwp_byteAtW hcb hcp).step ?_
  intro c0 n1 _ _ ⟨hn1, hc0, hc0v⟩
  refine (SemBWP.of_semWP (wp_addKW (by omega))).step ?_
  intro cp1 n2 _ _ ⟨hn2, hcp1, _, hcp1v⟩
  refine (bwp_byteAtW (by omega) hcp1).step ?_
  intro c1 n3 _ _ ⟨hn3, hc1, hc1v⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro e1 n4 _ _ ⟨hn4, he1, _, he1v⟩
  refine (bwp_eqKW 92 (by decide) (by omega)).step ?_
  intro e2a n5 _ _ ⟨hn5, he2a, he2av⟩
  refine (SemBWP.of_semWP (wp_eqW (by omega) (by omega))).step ?_
  intro e2b n6 _ _ ⟨hn6, he2b, _, he2bv⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro e2 n7 _ _ ⟨hn7, he2, _, he2v⟩
  refine (bwp_eqKW 1 (by decide) (by omega)).step ?_
  intro isL1 n8 _ _ ⟨hn8, hisL1, hisL1v⟩
  refine (bwp_eqKW 2 (by decide) (by omega)).step ?_
  intro isL2 n9 _ _ ⟨hn9, hisL2, hisL2v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nL1 n10 _ _ ⟨hn10, hnL1, _, hnL1v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro ok1 n11 _ _ ⟨hn11, hok1, _, hok1v⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nL2 n12 _ _ ⟨hn12, hnL2, _, hnL2v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro ok2 n13 _ _ ⟨hn13, hok2, _, hok2v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).weaken ?_
  intro o n' _ _ ⟨hn', ho, _, hov⟩
  refine ⟨by omega, ho, fun hbit => ?_⟩
  simp only [bitOf] at hbit
  rw [hov, BitVec.getLsbD_and, hok1v, hok2v, BitVec.getLsbD_or, BitVec.getLsbD_or, hnL1v, hnL2v, not_bit,
    not_bit, hisL1v, hisL2v, he1v, he2v, BitVec.getLsbD_and, he2av, he2bv, maskOf_getLsbD_zero,
    maskOf_getLsbD_zero] at hbit
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hbit
  obtain ⟨h1, h2⟩ := hbit
  have hx' : V x.id = BitVec.ofNat 64 (V x.id).toNat := (ofNat_toNat_eq _).symm
  have hb0 := streamByte_lt mem (V cb.id) (V cp.id).toNat
  have hb1 := streamByte_lt mem (V cb.id) ((V cp.id).toNat + 1)
  have hcp1N : (V cp1.id).toNat = (V cp.id).toNat + 1 := by rw [hcp1v]; exact toNat_addK _ 1 (by omega)
  have inj : ∀ a b : Nat, a < 256 → b < 256 → BitVec.ofNat 64 a = BitVec.ofNat 64 b → a = b := by
    intro a b ha hb hab
    have := congrArg BitVec.toNat hab
    rwa [toNat_ofNat_lt a (by omega), toNat_ofNat_lt b (by omega)] at this
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · have hl' : (V len.id).toNat = 1 := by rw [hl]; rfl
    rcases h1 with h1 | h1
    · exact absurd hl' h1
    · rw [hc0v, hx'] at h1
      rw [streamBytes_succ, inj _ _ hb0 hx256 h1]; rfl
  · have hl' : (V len.id).toNat = 2 := by rw [hl]; rfl
    rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact absurd hl' h2
    · rw [hc0v, toNat_ofNat_lt _ (by omega)] at h2a
      rw [hc1v, hcp1N, hx'] at h2b
      have := inj _ _ hb1 hx256 h2b
      rw [streamBytes_succ, streamBytes_succ, h2a, this]; rfl

/-- A region with nine carried inputs, read through its words. -/
theorem region9 (book : SemBook) (sponge : SpongeRel) (C : BookContracts book) (id : Nat) (name : String)
    (prog : SemM (W .u64))
    (h : ∀ (mem : Heap) (a0 a1 c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 64) (V : Nat → BitVec 64) (es : ESt),
      V 0 = a0 → V 1 = a1 → V 2 = c0 → V 3 = c1 → V 4 = c2 → V 5 = c3 → V 6 = c4 → V 7 = c5 → V 8 = c6 →
      V 9 = c7 → V 10 = c8 →
      SemBWP mem sponge (ContractCallOk C mem) V ⟨11⟩ true 12 es prog
        (fun retW _ _ => C id mem a0 a1 [c0, c1, c2, c3, c4, c5, c6, c7, c8] (V retW.id))) :
    RegionSatisfiesContract book sponge C (SemM.regionC id name 1 9 prog) := by
  refine regionSatisfiesContract_of_bwp book sponge C id name 1 9 prog ?_
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, rfl⟩ : ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8,
      cs = [c0, c1, c2, c3, c4, c5, c6, c7, c8] := by
    match cs, hcs with
    | [a, b, c, d, e, f, g, h, i], _ => exact ⟨a, b, c, d, e, f, g, h, i, rfl⟩
  exact h mem a0 a1 c0 c1 c2 c3 c4 c5 c6 c7 c8 V es₁ h0 h1 (hvc 0 (by decide)) (hvc 1 (by decide))
    (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide))
    (hvc 7 (by decide)) (hvc 8 (by decide))

/-! ## 2. `json_lex` -/

def lexProg (cpId id : Nat) : SemM (W .u64) := do
  let rp ← arg0W
  let cp ← arg1W
  let rb ← carryInW 0
  let cb ← carryInW 1
  let re ← carryInW 2
  let t ← carryInW 3
  let w ← carryInW 4
  let g ← carryInW 5
  let k ← carryInW 6
  let a ← carryInW 7
  let h ← carryInW 8
  let l ← constW limit
  requireLtW re l
  requireLeW rp re
  requireLtW cp l
  let a4 ← constW 4096#64
  requireLtW a a4
  let hr ← rangeW h 0xD800 0xDC00
  let hz ← eqKW h 0
  let t4 ← ltKW t 4
  let hz4 ← andW hz t4
  let hok ← orW hr hz4
  requireW hok
  let atEnd ← eqW rp re
  let nEnd ← notW atEnd
  let tO ← eqKW t 0
  let endOk ← orW nEnd tO
  requireW endOk
  let x ← byteAtW rb rp
  let s ← lexStepW t w g k a h x
  let nbad ← notW s.2
  let stepOk ← orW atEnd nbad
  requireW stepOk
  let lay ← layW cb cp x s.1.len
  let layOk ← orW atEnd lay
  requireW layOk
  let doCp ← andW nEnd s.1.cp
  let cpid ← constW (BitVec.ofNat 64 cpId)
  let qe ← withGuard doCp (callW cpid cp s.1.p [cb])
  let cpL ← addW cp s.1.len
  let cpN ← muxW s.1.cp qe cpL
  let rp1 ← addKW rp 1#64
  let sid ← constW (BitVec.ofNat 64 id)
  let r ← withGuard nEnd (callW sid rp1 cpN [rb, cb, re, s.1.t, s.1.w, s.1.g, s.1.k, s.1.a, s.1.h])
  muxW atEnd cp r

def lexSrc (cpId id : Nat) : SemSrc := SemM.regionC id "json_lex" 1 9 (lexProg cpId id)

/-- `json_lex` on `(rp, cp)`, carried `[rb, cb, re, t, w, g, k, a, h]`: the raw run `[rp, re)` of
the stream at `rb` is one the lexer reads from the state the words hold (`lexDec`) to the bytes of
the stream at `cb` from `cp` to the returned position. -/
def lexC : RegionContract
  | mem, rp, cp, [rb, cb, re, t, w, g, k, a, h], ret =>
    rp.toNat ≤ re.toNat ∧ cp.toNat ≤ ret.toNat ∧
      LexRun (lexDec t w g k a h) (streamBytes mem rb rp.toNat (re.toNat - rp.toNat))
        (streamBytes mem cb cp.toNat (ret.toNat - cp.toNat))
  | _, _, _, _, _ => True

theorem laneW_len (t w g k a h : BitVec 64) (x : Nat) :
    (laneW t w g k a h x).len = 0#64 ∨ (laneW t w g k a h x).len = 1#64 ∨ (laneW t w g k a h x).len = 2#64 := by
  simp only [laneW]
  repeat' split
  all_goals simp

theorem lex_satisfies (book : SemBook) (cpId id : Nat) (hcp : cpId < 2 ^ 64) (hid : id < 2 ^ 64)
    (C : BookContracts book) (hCc : C cpId = cpC) (hC : C id = lexC) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (lexSrc cpId id) := by
  refine region9 book sponge C id "json_lex" (lexProg cpId id) ?_
  intro mem a0 a1 rb cb re t w g k a h V es h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [lexProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind,
    sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n1 _ _ ⟨hn1, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by omega))).step ?_
  intro _ n2 _ _ ⟨hn2, _, hrelt⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by dsimp only; omega) (by dsimp only; omega))).step ?_
  intro _ n3 _ _ ⟨hn3, _, hrple⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by omega))).step ?_
  intro _ n4 _ _ ⟨hn4, _, hcplt⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro a4 n5 _ _ ⟨hn5, ha4, _, ha4v⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by omega))).step ?_
  intro _ n6 _ _ ⟨hn6, _, halt⟩
  refine (bwp_rangeW 0xD800 0xDC00 (by decide) (by decide) (by dsimp only; omega)).step ?_
  intro hr n7 _ _ ⟨hn7, hhr, hhrv⟩
  refine (bwp_eqKW 0 (by decide) (by dsimp only; omega)).step ?_
  intro hz n8 _ _ ⟨hn8, hhz, hhzv⟩
  refine (bwp_ltKW 4 (by decide) (by dsimp only; omega)).step ?_
  intro t4 n9 _ _ ⟨hn9, ht4, ht4v⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro hz4 n10 _ _ ⟨hn10, hhz4, _, hhz4v⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro hok n11 _ _ ⟨hn11, hhok, _, hhokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n12 _ _ ⟨hn12, _, hreqH⟩
  refine (SemBWP.of_semWP (wp_eqW (by dsimp only; omega) (by dsimp only; omega))).step ?_
  intro atEnd n13 _ _ ⟨hn13, hatEnd, _, hatEndv⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nEnd n14 _ _ ⟨hn14, hnEnd, _, hnEndv⟩
  refine (bwp_eqKW 0 (by decide) (by dsimp only; omega)).step ?_
  intro tO n15 _ _ ⟨hn15, htO, htOv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro endOk n16 _ _ ⟨hn16, hendOk, _, hendOkv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n17 _ _ ⟨hn17, _, hreqE⟩
  refine (bwp_byteAtW (by dsimp only; omega) (by dsimp only; omega)).step ?_
  intro x n18 _ _ ⟨hn18, hx, hxv⟩
  refine (bwp_lexStepW (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by omega)).step ?_
  intro st n19 _ _ ⟨hn19, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, hT, hW, hG, hK, hA, hH, hLen, hP, hCp, hBad⟩
  refine (SemBWP.of_semWP (wp_notW (by omega))).step ?_
  intro nbad n20 _ _ ⟨hn20, hnbad, _, hnbadv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro stepOk n21 _ _ ⟨hn21, hstepOk, _, hstepOkv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n22 _ _ ⟨hn22, _, hreqS⟩
  have hxN : (V x.id).toNat = streamByte mem rb a0.toNat := by
    rw [hxv, toNat_ofNat_lt _ (Nat.lt_trans (streamByte_lt _ _ _) (by decide))]; simp only [h0, h2]
  have hcp60 : a1.toNat < 2 ^ 60 := by
    have := hcplt rfl; simp only [h1, hlv, limit_toNat] at this; exact this
  refine (bwp_layW (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega)
    (by dsimp only; rw [h1]; exact hcp60) (by rw [hxN]; exact streamByte_lt _ _ _)).step ?_
  intro lay n23 _ _ ⟨hn23, hlay, hlayv⟩
  refine (SemBWP.of_semWP (wp_orW (by omega) (by omega))).step ?_
  intro layOk n24 _ _ ⟨hn24, hlayOk, _, hlayOkv⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).step ?_
  intro _ n25 _ _ ⟨hn25, _, hreqL⟩
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).step ?_
  intro doCp n26 _ _ ⟨hn26, hdoCp, _, hdoCpv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cpid n27 _ _ ⟨hn27, hcpid, _, hcpidv⟩
  refine bwp_guardCall (by omega) (by omega) (by dsimp only; omega) (by omega) (by
    intro w' hw'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl; dsimp only; omega) ?_
  intro qe n28 _ hn28 hqe hqeT _
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by omega))).step ?_
  intro cpL n29 _ _ ⟨hn29, hcpL, _, hcpLv⟩
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).step ?_
  intro cpN n30 _ _ ⟨hn30, hcpN, _, hcpNv⟩
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro rp1 n31 _ _ ⟨hn31, hrp1, _, hrp1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n32 _ _ ⟨hn32, hsid, _, hsidv⟩
  refine bwp_guardCall (by omega) (by omega) (by omega) (by omega) (by
    intro w' hw'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro r n33 _ hn33 hr hrT _
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by dsimp only; omega) (by omega))).weaken ?_
  intro ret n34 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at hrelt hrple halt hhrv hhzv ht4v hatEndv htOv hT hW hG hK hA hH hLen hP hCp hBad hlayv hcpLv hrp1v hretv hxN
  have hre60 : re.toNat < 2 ^ 60 := by have := hrelt trivial; simp only [hlv, limit_toNat] at this; exact this
  have hrp : a0.toNat ≤ re.toNat := hrple trivial
  have ha4096 : a.toNat < 4096 := by
    have := halt trivial; simp only [ha4v, show (4096#64 : BitVec 64).toNat = 4096 from rfl] at this; exact this
  have hhok : (0xD800 ≤ h.toNat ∧ h.toNat < 0xDC00) ∨ (h.toNat = 0 ∧ t.toNat < 4) := by
    have := hreqH rfl
    rw [hhokv, BitVec.getLsbD_or, hhz4v, BitVec.getLsbD_and, hhrv, hhzv, ht4v] at this
    simpa using this
  have hendb : (V atEnd.id).getLsbD 0 = decide (a0 = re) := by rw [hatEndv, maskOf_getLsbD_zero]
  refine ⟨hrp, ?_⟩
  by_cases hE : a0 = re
  · -- the end of the run
    have hT0 : t.toNat = 0 := by
      have := hreqE rfl
      rw [hendOkv, BitVec.getLsbD_or, hnEndv, not_bit, hendb, htOv] at this
      simpa [hE] using this
    have hret : V ret.id = a1 := by rw [hretv, iteT (by rw [hendb]; simpa using hE)]
    rw [hret, hE, Nat.sub_self, Nat.sub_self]
    refine ⟨Nat.le_refl _, ?_⟩
    simp only [lexDec, hT0, ↓reduceIte]
    exact lexRun_nil _ _
  · -- one byte
    have hnE : (V atEnd.id).getLsbD 0 = false := by rw [hendb]; simpa using hE
    have hnEb : (V nEnd.id).getLsbD 0 = true := by rw [hnEndv, not_bit, hnE]; rfl
    have hlt : a0.toNat < re.toNat := by
      have : a0.toNat ≠ re.toNat := fun e => hE (BitVec.eq_of_toNat_eq e)
      omega
    obtain ⟨xN, hxNd⟩ : ∃ xN, xN = streamByte mem rb a0.toNat := ⟨_, rfl⟩
    rw [← hxNd] at hxN
    rw [hxN] at hT hW hG hK hA hH hLen hP hCp hBad hlayv
    have hbad : (laneW t w g k a h xN).bad = false := by
      have := hreqS rfl
      rw [hstepOkv, BitVec.getLsbD_or, hnE, Bool.false_or, hnbadv, not_bit] at this
      simp only [bitOf] at hBad
      rw [hBad] at this
      simpa using this
    obtain ⟨hstep, hx10, hx13⟩ := lane_step t w g k a h xN ha4096 hhok hbad
    -- the next lane
    have hrec := hrT hnEb
    simp only [hsidv, toNat_ofNat_lt _ hid, hC, lexC, List.map_cons, List.map_nil, h2, h3, h4, hT, hW, hG, hK, hA,
      hH, hrp1v] at hrec
    obtain ⟨_, hcpNr, hrun⟩ := hrec
    have hrp1N : (a0 + 1#64).toNat = a0.toNat + 1 := toNat_addK a0 1 (by omega)
    rw [hrp1N] at hrun
    have hret : V ret.id = V r.id := by rw [hretv, iteF (by rw [hendb]; simpa using hE)]
    -- what the lane laid
    have hlaid : a1.toNat ≤ (V cpN.id).toNat ∧
        streamBytes mem cb a1.toNat ((V cpN.id).toNat - a1.toNat) = laneOut (laneW t w g k a h xN) xN := by
      by_cases hc : (laneW t w g k a h xN).cp = true
      · have hcpb : (V st.1.cp.id).getLsbD 0 = true := by simp only [bitOf] at hCp; rw [hCp, hc]
        have hq := hqeT (by rw [hdoCpv, BitVec.getLsbD_and, hnEb, hcpb]; rfl)
        simp only [hcpidv, toNat_ofNat_lt _ hcp, hCc, cpC, List.map_cons, List.map_nil, h1, h3, hP] at hq
        have hN : V cpN.id = V qe.id := by rw [hcpNv, iteT hcpb]
        rw [hN]
        refine ⟨hq.1, ?_⟩
        rw [hq.2]
        simp [laneOut, hc]
      · have hcpb : (V st.1.cp.id).getLsbD 0 = false := by
          simp only [bitOf] at hCp; rw [hCp]; simpa using hc
        have hN : V cpN.id = a1 + (laneW t w g k a h xN).len := by rw [hcpNv, iteF (by rw [hcpb]; decide),
          hcpLv, hLen]
        have hlay := hlayv (by
          have := hreqL rfl
          rw [hlayOkv, BitVec.getLsbD_or, hnE, Bool.false_or] at this
          exact this)
        rcases laneW_len t w g k a h xN with hl0 | hl1 | hl2
        · rw [hN, hl0, BitVec.add_zero, Nat.sub_self]
          simp [laneOut, hc, hl0, streamBytes]
        · rw [hN, hl1, toNat_addK a1 1 (by omega), Nat.add_sub_cancel_left]
          refine ⟨by omega, ?_⟩
          rw [(hlay.1 (by rw [hLen, hl1]))]
          simp [laneOut, hc, hl1]
        · rw [hN, hl2, toNat_addK a1 2 (by omega), Nat.add_sub_cancel_left]
          refine ⟨by omega, ?_⟩
          rw [(hlay.2 (by rw [hLen, hl2]))]
          simp [laneOut, hc, hl2]
    obtain ⟨hcpN1, hlaidE⟩ := hlaid
    rw [hret]
    refine ⟨by omega, ?_⟩
    have hraw : streamBytes mem rb a0.toNat (re.toNat - a0.toNat) =
        xN :: streamBytes mem rb (a0.toNat + 1) (re.toNat - (a0.toNat + 1)) := by
      rw [show re.toNat - a0.toNat = (re.toNat - (a0.toNat + 1)) + 1 by omega, streamBytes_succ, ← hxNd]
    have hC' : streamBytes mem cb a1.toNat ((V r.id).toNat - a1.toNat) =
        laneOut (laneW t w g k a h xN) xN ++ streamBytes mem cb (V cpN.id).toNat ((V r.id).toNat - (V cpN.id).toNat) := by
      rw [show (V r.id).toNat - a1.toNat = ((V cpN.id).toNat - a1.toNat) + ((V r.id).toNat - (V cpN.id).toNat) by
        omega, streamBytes_add, hlaidE, show a1.toNat + ((V cpN.id).toNat - a1.toNat) = (V cpN.id).toNat by omega]
    rw [hraw, hC']
    exact lexRun_cons _ _ xN _ _ _ hstep hx10 hx13 hrun

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.lex_satisfies PanZk.WitnessedCall.Resp.bwp_lexStepW
