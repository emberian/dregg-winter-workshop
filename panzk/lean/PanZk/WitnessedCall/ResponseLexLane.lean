import PanZk.WitnessedCall.ResponseLexNext

/-! # `PanZk.WitnessedCall.ResponseLexLane` — the `json_lex` region

`json_lex` on `(rp, cp)`, carried `[rb, cb, re, t, w, g, k, a, h]` (`ResponseLex` has the design):
one lane reads the raw byte at `rp`, computes `laneW` of its state words and the byte
(`lexStepW`, `ResponseLexStep`, whose words `bwp_lexStepW` shows are `laneW`'s), refuses what `laneW` refuses, lays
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
open scoped LexBounds

set_option autoImplicit false

/-! ## 1. One lane's step -/

def lexStepW (t w g k a h nm x : W .u64) : SemM (LexNext × W .mask) := do
  let ln ← isZeroW nm
  let c ← lexClsW x
  let tg ← lexTagW t w g k h
  let a16 ← shlW a 4
  let cu ← addW a16 c.d
  let cuHi ← rangeW cu 0xD800 0xDC00
  let cuLo ← rangeW cu 0xDC00 0xE000
  let bad ← lexBadW c tg cuLo ln
  let nx ← lexNextW c tg cu cuHi w k h
  pure (nx, bad)

theorem bwp_lexStepW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {gd : W .mask} {n : Nat} {es : ESt} {t w g k a h nm x : W .u64} (ht : t.id < n) (hw : w.id < n)
    (hg : g.id < n) (hk : k.id < n) (ha : a.id < n) (hh : h.id < n) (hnm : nm.id < n) (hx : x.id < n) :
    SemBWP mem sponge CallOk V gd true n es (lexStepW t w g k a h nm x) (fun o n' _ =>
      n < n' ∧ o.1.t.id < n' ∧ o.1.w.id < n' ∧ o.1.g.id < n' ∧ o.1.k.id < n' ∧ o.1.a.id < n' ∧ o.1.h.id < n' ∧
      o.1.len.id < n' ∧ o.1.p.id < n' ∧ o.1.cp.id < n' ∧ o.2.id < n' ∧
      V o.1.t.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V nm.id) (V x.id).toNat).t ∧
      V o.1.w.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V nm.id) (V x.id).toNat).w ∧
      V o.1.g.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V nm.id) (V x.id).toNat).g ∧
      V o.1.k.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V nm.id) (V x.id).toNat).k ∧
      V o.1.a.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V nm.id) (V x.id).toNat).a ∧
      V o.1.h.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V nm.id) (V x.id).toNat).h ∧
      V o.1.len.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V nm.id) (V x.id).toNat).len ∧
      V o.1.p.id = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V nm.id) (V x.id).toNat).p ∧
      bitOf V o.1.cp = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V nm.id) (V x.id).toNat).cp ∧
      bitOf V o.2 = (laneW (V t.id) (V w.id) (V g.id) (V k.id) (V a.id) (V h.id) (V nm.id) (V x.id).toNat).bad) := by
  unfold lexStepW
  refine (SemBWP.of_semWP (wp_isZeroW hnm)).step ?_
  intro ln n0 _ _ ⟨hn0, hln, _, hlnv⟩
  refine (bwp_lexClsW (by lex_lt)).step ?_
  intro c n1 _ _ ⟨hn1, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, hws, hq, hbsl, hst, hctl, hu, hsl, hsh, hlf,
    hhd, hd⟩
  refine (bwp_lexTagW (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt)).step ?_
  intro tg n2 _ _ ⟨hn2, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, htO, htS, htB, htH, htL, htHi, htU, hwf,
    hgf, hkl, hhn⟩
  refine (SemBWP.of_semWP (wp_shlW (by lex_lt))).step ?_
  intro a16 n3 _ _ ⟨hn3, ha16, _, ha16v⟩
  refine (SemBWP.of_semWP (wp_addW (by lex_lt) (by lex_lt))).step ?_
  intro cu n4 _ _ ⟨hn4, hcu, _, hcuv⟩
  refine (bwp_rangeW 0xD800 0xDC00 (by decide) (by decide) (by lex_lt)).step ?_
  intro cuHi n5 _ _ ⟨hn5, hcuHi, hcuHiv⟩
  refine (bwp_rangeW 0xDC00 0xE000 (by decide) (by decide) (by lex_lt)).step ?_
  intro cuLo n6 _ _ ⟨hn6, hcuLo, hcuLov⟩
  refine (bwp_lexBadW (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt)
    (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt)
    (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt)).step ?_
  intro bad n7 _ _ ⟨hn7, hbad, hbadv⟩
  refine (bwp_lexNextW (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt)
    (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt)
    (by lex_lt) (by lex_lt) (by lex_lt)).step ?_
  intro nx n8 _ _ ⟨hn8, x1, x2, x3, x4, x5, x6, x7, x8, x9, hT, hW, hG, hK, hA, hH, hL, hCp, hP⟩
  have hcuE : V cu.id = cuW (V a.id) (V x.id).toNat := by
    rw [hcuv, ha16v, hd]; rfl
  refine SemBWP.pure (fun _ _ _ => ⟨by lex_lt, x1, x2, x3, x4, x5, x6, x7, x8, x9, by dsimp only; lex_lt,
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
    simp only [bitOf, hlf, hlnv, maskOf_getLsbD_zero, htO, hwf, hgf, hws, hq, hst, htS, hctl, htB, hu, hsl, hsh, htH, hhd, hkl, hhn, hcuLov,
      htL, hbsl, htU, hcuE]
    rfl


/-! ## 2. Laying a byte -/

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
  refine (SemBWP.of_semWP (wp_addKW (by lex_lt))).step ?_
  intro cp1 n2 _ _ ⟨hn2, hcp1, _, hcp1v⟩
  refine (bwp_byteAtW (by lex_lt) hcp1).step ?_
  intro c1 n3 _ _ ⟨hn3, hc1, hc1v⟩
  refine (SemBWP.of_semWP (wp_eqW (by lex_lt) (by lex_lt))).step ?_
  intro e1 n4 _ _ ⟨hn4, he1, _, he1v⟩
  refine (bwp_eqKW 92 (by decide) (by lex_lt)).step ?_
  intro e2a n5 _ _ ⟨hn5, he2a, he2av⟩
  refine (SemBWP.of_semWP (wp_eqW (by lex_lt) (by lex_lt))).step ?_
  intro e2b n6 _ _ ⟨hn6, he2b, _, he2bv⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro e2 n7 _ _ ⟨hn7, he2, _, he2v⟩
  refine (bwp_eqKW 1 (by decide) (by lex_lt)).step ?_
  intro isL1 n8 _ _ ⟨hn8, hisL1, hisL1v⟩
  refine (bwp_eqKW 2 (by decide) (by lex_lt)).step ?_
  intro isL2 n9 _ _ ⟨hn9, hisL2, hisL2v⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro nL1 n10 _ _ ⟨hn10, hnL1, _, hnL1v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro ok1 n11 _ _ ⟨hn11, hok1, _, hok1v⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro nL2 n12 _ _ ⟨hn12, hnL2, _, hnL2v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro ok2 n13 _ _ ⟨hn13, hok2, _, hok2v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).weaken ?_
  intro o n' _ _ ⟨hn', ho, _, hov⟩
  refine ⟨by lex_lt, ho, fun hbit => ?_⟩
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

/-- A region with ten carried inputs, read through its words. -/
theorem region10 (book : SemBook) (sponge : SpongeRel) (C : BookContracts book) (id : Nat) (name : String)
    (prog : SemM (W .u64))
    (h : ∀ (mem : Heap) (a0 a1 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : BitVec 64) (V : Nat → BitVec 64) (es : ESt),
      V 0 = a0 → V 1 = a1 → V 2 = c0 → V 3 = c1 → V 4 = c2 → V 5 = c3 → V 6 = c4 → V 7 = c5 → V 8 = c6 →
      V 9 = c7 → V 10 = c8 → V 11 = c9 →
      SemBWP mem sponge (ContractCallOk C mem) V ⟨12⟩ true 13 es prog
        (fun retW _ _ => C id mem a0 a1 [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] (V retW.id))) :
    RegionSatisfiesContract book sponge C (SemM.regionC id name 1 10 prog) := by
  refine regionSatisfiesContract_of_bwp book sponge C id name 1 10 prog ?_
  intro mem a0 a1 cs hcs V es₁ h0 h1 hvc
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, rfl⟩ : ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9,
      cs = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9] := by
    match cs, hcs with
    | [a, b, c, d, e, f, g, h, i, j], _ => exact ⟨a, b, c, d, e, f, g, h, i, j, rfl⟩
  exact h mem a0 a1 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 V es₁ h0 h1 (hvc 0 (by decide)) (hvc 1 (by decide))
    (hvc 2 (by decide)) (hvc 3 (by decide)) (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide))
    (hvc 7 (by decide)) (hvc 8 (by decide)) (hvc 9 (by decide))

/-! ## 3. `json_lex` -/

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
  let nm ← carryInW 9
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
  let s ← lexStepW t w g k a h nm x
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
  let r ← withGuard nEnd (callW sid rp1 cpN [rb, cb, re, s.1.t, s.1.w, s.1.g, s.1.k, s.1.a, s.1.h, nm])
  muxW atEnd cp r

def lexSrc (cpId id : Nat) : SemSrc := SemM.regionC id "json_lex" 1 10 (lexProg cpId id)

/-- `json_lex` on `(rp, cp)`, carried `[rb, cb, re, t, w, g, k, a, h, n]`: the raw run `[rp, re)`
of the stream at `rb` is one the lexer reads from the state the words hold (`lexDec`) to the bytes
of the stream at `cb` from `cp` to the returned position, in body mode when `n ≠ 0` (line feeds and
carriage returns are whitespace) and in line mode otherwise (there are none). -/
def lexC : RegionContract
  | mem, rp, cp, [rb, cb, re, t, w, g, k, a, h, n], ret =>
    rp.toNat ≤ re.toNat ∧ cp.toNat ≤ ret.toNat ∧
      LexRun (decide (n ≠ 0#64)) (lexDec t w g k a h) (streamBytes mem rb rp.toNat (re.toNat - rp.toNat))
        (streamBytes mem cb cp.toNat (ret.toNat - cp.toNat))
  | _, _, _, _, _ => True

theorem laneW_len (t w g k a h n : BitVec 64) (x : Nat) :
    (laneW t w g k a h n x).len = 0#64 ∨ (laneW t w g k a h n x).len = 1#64 ∨
      (laneW t w g k a h n x).len = 2#64 := by
  simp only [laneW]
  repeat' split
  all_goals simp

theorem lex_satisfies (book : SemBook) (cpId id : Nat) (hcp : cpId < 2 ^ 64) (hid : id < 2 ^ 64)
    (C : BookContracts book) (hCc : C cpId = cpC) (hC : C id = lexC) (sponge : SpongeRel) :
    RegionSatisfiesContract book sponge C (lexSrc cpId id) := by
  refine region10 book sponge C id "json_lex" (lexProg cpId id) ?_
  intro mem a0 a1 rb cb re t w g k a h nm V es h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp only [lexProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind,
    sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n1 _ _ ⟨hn1, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by lex_lt))).step ?_
  intro _ n2 _ _ ⟨hn2, _, hrelt⟩
  refine (SemBWP.of_semWP (wp_requireLeW (by dsimp only; omega) (by dsimp only; omega))).step ?_
  intro _ n3 _ _ ⟨hn3, _, hrple⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by lex_lt))).step ?_
  intro _ n4 _ _ ⟨hn4, _, hcplt⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro a4 n5 _ _ ⟨hn5, ha4, _, ha4v⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by lex_lt))).step ?_
  intro _ n6 _ _ ⟨hn6, _, halt⟩
  refine (bwp_rangeW 0xD800 0xDC00 (by decide) (by decide) (by dsimp only; omega)).step ?_
  intro hr n7 _ _ ⟨hn7, hhr, hhrv⟩
  refine (bwp_eqKW 0 (by decide) (by dsimp only; omega)).step ?_
  intro hz n8 _ _ ⟨hn8, hhz, hhzv⟩
  refine (bwp_ltKW 4 (by decide) (by dsimp only; omega)).step ?_
  intro t4 n9 _ _ ⟨hn9, ht4, ht4v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro hz4 n10 _ _ ⟨hn10, hhz4, _, hhz4v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro hok n11 _ _ ⟨hn11, hhok, _, hhokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by lex_lt))).step ?_
  intro _ n12 _ _ ⟨hn12, _, hreqH⟩
  refine (SemBWP.of_semWP (wp_eqW (by dsimp only; omega) (by dsimp only; omega))).step ?_
  intro atEnd n13 _ _ ⟨hn13, hatEnd, _, hatEndv⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro nEnd n14 _ _ ⟨hn14, hnEnd, _, hnEndv⟩
  refine (bwp_eqKW 0 (by decide) (by dsimp only; omega)).step ?_
  intro tO n15 _ _ ⟨hn15, htO, htOv⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro endOk n16 _ _ ⟨hn16, hendOk, _, hendOkv⟩
  refine (SemBWP.of_semWP (wp_requireW (by lex_lt))).step ?_
  intro _ n17 _ _ ⟨hn17, _, hreqE⟩
  refine (bwp_byteAtW (by dsimp only; omega) (by dsimp only; omega)).step ?_
  intro x n18 _ _ ⟨hn18, hx, hxv⟩
  refine (bwp_lexStepW (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by lex_lt)).step ?_
  intro st n19 _ _ ⟨hn19, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, hT, hW, hG, hK, hA, hH, hLen, hP, hCp, hBad⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).step ?_
  intro nbad n20 _ _ ⟨hn20, hnbad, _, hnbadv⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro stepOk n21 _ _ ⟨hn21, hstepOk, _, hstepOkv⟩
  refine (SemBWP.of_semWP (wp_requireW (by lex_lt))).step ?_
  intro _ n22 _ _ ⟨hn22, _, hreqS⟩
  have hxN : (V x.id).toNat = streamByte mem rb a0.toNat := by
    rw [hxv, toNat_ofNat_lt _ (Nat.lt_trans (streamByte_lt _ _ _) (by decide))]; simp only [h0, h2]
  have hcp60 : a1.toNat < 2 ^ 60 := by
    have := hcplt rfl; simp only [h1, hlv, limit_toNat] at this; exact this
  refine (bwp_layW (by dsimp only; omega) (by dsimp only; omega) (by lex_lt) (by lex_lt)
    (by dsimp only; rw [h1]; exact hcp60) (by rw [hxN]; exact streamByte_lt _ _ _)).step ?_
  intro lay n23 _ _ ⟨hn23, hlay, hlayv⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro layOk n24 _ _ ⟨hn24, hlayOk, _, hlayOkv⟩
  refine (SemBWP.of_semWP (wp_requireW (by lex_lt))).step ?_
  intro _ n25 _ _ ⟨hn25, _, hreqL⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro doCp n26 _ _ ⟨hn26, hdoCp, _, hdoCpv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro cpid n27 _ _ ⟨hn27, hcpid, _, hcpidv⟩
  refine bwp_guardCall (by lex_lt) (by lex_lt) (by dsimp only; omega) (by lex_lt) (by
    intro w' hw'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl; dsimp only; omega) ?_
  intro qe n28 _ hn28 hqe hqeT _
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by lex_lt))).step ?_
  intro cpL n29 _ _ ⟨hn29, hcpL, _, hcpLv⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro cpN n30 _ _ ⟨hn30, hcpN, _, hcpNv⟩
  refine (SemBWP.of_semWP (wp_addKW (by dsimp only; omega))).step ?_
  intro rp1 n31 _ _ ⟨hn31, hrp1, _, hrp1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro sid n32 _ _ ⟨hn32, hsid, _, hsidv⟩
  refine bwp_guardCall (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) (by
    intro w' hw'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | (dsimp only; omega)) ?_
  intro r n33 _ hn33 hr hrT _
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by dsimp only; omega) (by lex_lt))).weaken ?_
  intro ret n34 _ _ ⟨_, _, _, hretv⟩
  -- the contract
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11] at hrelt hrple halt hhrv hhzv ht4v hatEndv htOv hT hW hG hK hA hH hLen hP hCp hBad hlayv hcpLv hrp1v hretv hxN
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
    exact lexRun_nil _ _ _
  · -- one byte
    have hnE : (V atEnd.id).getLsbD 0 = false := by rw [hendb]; simpa using hE
    have hnEb : (V nEnd.id).getLsbD 0 = true := by rw [hnEndv, not_bit, hnE]; rfl
    have hlt : a0.toNat < re.toNat := by
      have : a0.toNat ≠ re.toNat := fun e => hE (BitVec.eq_of_toNat_eq e)
      omega
    obtain ⟨xN, hxNd⟩ : ∃ xN, xN = streamByte mem rb a0.toNat := ⟨_, rfl⟩
    rw [← hxNd] at hxN
    rw [hxN] at hT hW hG hK hA hH hLen hP hCp hBad hlayv
    have hbad : (laneW t w g k a h nm xN).bad = false := by
      have := hreqS rfl
      rw [hstepOkv, BitVec.getLsbD_or, hnE, Bool.false_or, hnbadv, not_bit] at this
      simp only [bitOf] at hBad
      rw [hBad] at this
      simpa using this
    obtain ⟨hstep, hx⟩ := lane_step t w g k a h nm xN ha4096 hhok hbad
    -- the next lane
    have hrec := hrT hnEb
    simp only [hsidv, toNat_ofNat_lt _ hid, hC, lexC, List.map_cons, List.map_nil, h2, h3, h4, hT, hW, hG, hK, hA,
      hH, hrp1v, h11] at hrec
    obtain ⟨_, hcpNr, hrun⟩ := hrec
    have hrp1N : (a0 + 1#64).toNat = a0.toNat + 1 := toNat_addK a0 1 (by omega)
    rw [hrp1N] at hrun
    have hret : V ret.id = V r.id := by rw [hretv, iteF (by rw [hendb]; simpa using hE)]
    -- what the lane laid
    have hlaid : a1.toNat ≤ (V cpN.id).toNat ∧
        streamBytes mem cb a1.toNat ((V cpN.id).toNat - a1.toNat) = laneOut (laneW t w g k a h nm xN) xN := by
      by_cases hc : (laneW t w g k a h nm xN).cp = true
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
        have hN : V cpN.id = a1 + (laneW t w g k a h nm xN).len := by rw [hcpNv, iteF (by rw [hcpb]; decide),
          hcpLv, hLen]
        have hlay := hlayv (by
          have := hreqL rfl
          rw [hlayOkv, BitVec.getLsbD_or, hnE, Bool.false_or] at this
          exact this)
        rcases laneW_len t w g k a h nm xN with hl0 | hl1 | hl2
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
        laneOut (laneW t w g k a h nm xN) xN ++ streamBytes mem cb (V cpN.id).toNat ((V r.id).toNat - (V cpN.id).toNat) := by
      rw [show (V r.id).toNat - a1.toNat = ((V cpN.id).toNat - a1.toNat) + ((V r.id).toNat - (V cpN.id).toNat) by
        omega, streamBytes_add, hlaidE, show a1.toNat + ((V cpN.id).toNat - a1.toNat) = (V cpN.id).toNat by omega]
    rw [hraw, hC']
    exact lexRun_cons _ _ _ xN _ _ _ hstep hx hrun

end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.lex_satisfies PanZk.WitnessedCall.Resp.bwp_lexStepW
