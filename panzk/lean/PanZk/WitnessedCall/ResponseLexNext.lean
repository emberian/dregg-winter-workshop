import PanZk.WitnessedCall.ResponseLexStep

/-! # `PanZk.WitnessedCall.ResponseLexNext` — a lexer lane's next state

`lexNextW`: from a `json_lex` lane's byte classes and state flags (`ResponseLexStep`), the next
state's words, what the lane lays and the code point it hands `json_cp`, with the words it computes
on every heap (`bwp_lexNextW`, in the form `laneW` writes them). -/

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
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro vO n7 _ _ ⟨hn7, hvO, _, hvOv⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro v1 n8 _ _ ⟨hn8, hv1, _, hv1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro vS n9 _ _ ⟨hn9, hvS, _, hvSv⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro vB n10 _ _ ⟨hn10, hvB, _, hvBv⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro hh' n11 _ _ ⟨hn11, hhh, _, hhhv⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro v2 n12 _ _ ⟨hn12, hv2, _, hv2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro vH n13 _ _ ⟨hn13, hvH, _, hvHv⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro v3 n14 _ _ ⟨hn14, hv3, _, hv3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro v4 n15 _ _ ⟨hn15, hv4, _, hv4v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro v5 n16 _ _ ⟨hn16, hv5, _, hv5v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro v6 n17 _ _ ⟨hn17, hv6, _, hv6v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro t' n18 _ _ ⟨hn18, ht', _, ht'v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro sq n19 _ _ ⟨hn19, hsq, _, hsqv⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro w1 n20 _ _ ⟨hn20, hw1, _, hw1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro w2 n21 _ _ ⟨hn21, hw2, _, hw2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro w' n22 _ _ ⟨hn22, hw', _, hw'v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro ow n23 _ _ ⟨hn23, how, _, howv⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro g' n24 _ _ ⟨hn24, hg', _, hg'v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro hk' n25 _ _ ⟨hn25, hhk, _, hhkv⟩
  refine (SemBWP.of_semWP (wp_addKW (by lex_lt))).step ?_
  intro k1 n26 _ _ ⟨hn26, hk1, _, hk1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro k' n27 _ _ ⟨hn27, hk', _, hk'v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro a' n28 _ _ ⟨hn28, ha', _, ha'v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro hx1 n29 _ _ ⟨hn29, hhx1, _, hhx1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro hx2 n30 _ _ ⟨hn30, hhx2, _, hhx2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro hx3 n31 _ _ ⟨hn31, hhx3, _, hhx3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro h' n32 _ _ ⟨hn32, hh', _, hh'v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro m1 n33 _ _ ⟨hn33, hm1, _, hm1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro m2 n34 _ _ ⟨hn34, hm2, _, hm2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro m3 n35 _ _ ⟨hn35, hm3, _, hm3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro m4 n36 _ _ ⟨hn36, hm4, _, hm4v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro m5 n37 _ _ ⟨hn37, hm5, _, hm5v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro m6 n38 _ _ ⟨hn38, hm6, _, hm6v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro len n39 _ _ ⟨hn39, hlen, _, hlenv⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro nkl n40 _ _ ⟨hn40, hnkl, _, hnklv⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro nhh n41 _ _ ⟨hn41, hnhh, _, hnhhv⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro c1 n42 _ _ ⟨hn42, hc1, _, hc1v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro isCp n43 _ _ ⟨hn43, hisCp, _, hisCpv⟩
  refine (SemBWP.of_semWP (wp_shlW (by lex_lt))).step ?_
  intro h10 n44 _ _ ⟨hn44, hh10, _, hh10v⟩
  refine (SemBWP.of_semWP (wp_addW (by lex_lt) (by lex_lt))).step ?_
  intro s0 n45 _ _ ⟨hn45, hs0, _, hs0v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro ks n46 _ _ ⟨hn46, hks, _, hksv⟩
  refine (SemBWP.of_semWP (wp_subW (by lex_lt) (by lex_lt))).step ?_
  intro sup n47 _ _ ⟨hn47, hsup, _, hsupv⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro pw n48 _ _ ⟨hn48, hpw, _, hpwv⟩
  refine SemBWP.pure (fun _ _ _ => ⟨by lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt,
    by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt,
    by dsimp only; lex_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> dsimp only <;> simp only [bitOf]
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

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.bwp_lexNextW
