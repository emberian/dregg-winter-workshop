-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Facts
import PanZk.Zkvm.DirectoryWebAttestedChild.Contracts
import PanZk.Zkvm.DirectoryEditChild.Trees

/-! # The compiled web entry produces its heap facts. -/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryFrame (Wire)
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Node Canonical)
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm ts12Perm50 strBytes d50Bytes dgBytes leBytesN
  clampOpenDomain commitD50 SegW framedSegs ts12Hash50M_bwp clampOpenDomainM_bwp commitD50M_bwp absorbPermM_bwp)
open PanZk.Zkvm.SolanaSquared.PublicHttps (HasPublicHttps)
open PanZk.Zkvm.MlDsaBook (wd vs vs_length getD_vs cellsW bwp_cellsW bwp_sameL bwp_lowW below_nil Below.mono')
open PanZk.Zkvm.ProofFission.Book (Below)

set_option autoImplicit false
set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxRecDepth 8192

/- Each SemBWP step keeps the previous wire count as a lower bound.
Follow those inequalities directly for the several hundred individual
wire uses. Arithmetic on constants still goes to omega. -/
open Lean Meta Elab Tactic in
local elab "web_index" : tactic => withMainContext do
  let goal ← getMainGoal
  let t := (← instantiateMVars (← goal.getType)).consumeMData
  let strict := t.isAppOf ``LT.lt
  unless strict || t.isAppOf ``LE.le do throwError "not a wire index"
  let xs := t.getAppArgs
  let x := xs[xs.size - 2]!
  let mut stop := xs[xs.size - 1]!
  if x.hasExprMVar || stop.hasExprMVar then throwError "index not determined"
  let mut path : Array (Expr × Expr × Expr) := #[]
  let mut start : Option Expr := none
  let ctx := (← getLCtx).getFVarIds
  for id in ctx.reverse do
    if !strict && stop == x then
      start := some (mkApp (mkConst ``Nat.le_refl) x)
      break
    let d ← id.getDecl
    let tp := d.type.consumeMData
    let args := tp.getAppArgs
    if args.size < 2 || args[args.size - 1]! != stop then continue
    let left := args[args.size - 2]!
    if strict && tp.isAppOf ``LT.lt && (← withReducible (isDefEq left x)) then
      start := some d.toExpr
      break
    if tp.isAppOf ``LE.le then
      path := path.push (left, stop, d.toExpr)
      stop := left
  let some base := start | throwError "index needs arithmetic"
  let mut pf := base
  let tr := if strict then mkConst ``Nat.lt_of_lt_of_le else mkConst ``Nat.le_trans
  for (i,j,h) in path.reverse do
    pf := mkApp5 tr x i j pf h
  goal.assign pf
  replaceMainGoal []

local macro_rules
  | `(tactic| widx) => `(tactic| first | web_index |
      (dsimp only [W.toConsPtr, W.toHashPtr, W.fromConsPtr, W.fromHashPtr]; web_index))

private theorem web_append {xs ys : List (W .u64)} {n : Nat} (a : Below xs n) (b : Below ys n) :
    Below (xs ++ ys) n := fun w hw => (List.mem_append.mp hw).elim (a w) (b w)

/-! ## Rules for the entry's pieces -/

theorem PieceW.Lt.mono {p : PieceW} {n m : Nat} (h : p.Lt n) (l : n ≤ m) : p.Lt m :=
  ⟨Nat.lt_of_lt_of_le h.1 l, Nat.lt_of_lt_of_le h.2.1 l, Nat.lt_of_lt_of_le h.2.2.1 l,
    Nat.lt_of_lt_of_le h.2.2.2 l⟩

theorem pieces_lt_append {a b : List PieceW} {n : Nat} (ha : ∀ p ∈ a, p.Lt n) (hb : ∀ p ∈ b, p.Lt n) :
    ∀ p ∈ a ++ b, p.Lt n :=
  fun p hp => (List.mem_append.1 hp).elim (ha p) (hb p)

theorem kperm_len (l : List Word) : (keccakP12Perm l).length = 25 := by
  simp [keccakP12Perm]

theorem cells_lt {l : List (W .u64)} {zero : W .u64} {n : Nat} (b : Below l n) (hz : zero.id < n) (i : Nat) :
    (l.getD i zero).id < n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp only [Option.getD_none]; exact hz
  | some u => simp only [Option.getD_some]; exact b u (List.mem_of_getElem? h)

theorem cells_val {V : Nat → Word} {mem : Heap} {l : List (W .u64)} {zero pw : W .u64} {p : Word} {k m : Nat}
    (e : V pw.id = p) (len : l.length = 2 * m)
    (h : ∀ i, i < 2 * m → (vs V l).getD i 0#64 = if true then wd mem (V pw.id) (2 * k + i) else 0#64)
    (i : Nat) (hi : i < 2 * m) : V (l.getD i zero).id = wd mem p (2 * k + i) := by
  rw [← e, ← getD_vs (V := V) l zero (show i < l.length by rw [len]; exact hi)]
  exact h i hi

theorem dw_wires {a : DW} {n : Nat} (h : a.Lt n) : ∀ w ∈ a.wires, w.id < n := by
  intro w hw
  simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact h.a
  · exact h.b
  · exact h.c
  · exact h.d

theorem below_wires4 {a b c d : DW} {n : Nat} (ha : a.Lt n) (hb : b.Lt n) (hc : c.Lt n) (hd : d.Lt n) :
    Below (a.wires ++ (b.wires ++ (c.wires ++ d.wires))) n := by
  intro w hw
  rcases List.mem_append.1 hw with h | hw
  · exact dw_wires ha w h
  rcases List.mem_append.1 hw with h | hw
  · exact dw_wires hb w h
  rcases List.mem_append.1 hw with h | hw
  · exact dw_wires hc w h
  · exact dw_wires hd w hw

theorem sponge_carry_lt {zero yes out : W .u64} {n : Nat} (hz : zero.id < n) (hy : yes.id < n) (ho : out.id < n) :
    ∀ w ∈ List.replicate 25 zero ++ [zero, yes, out, zero], w.id < n := by
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · rw [List.eq_of_mem_replicate hw]; exact hz
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hz
    · exact hy
    · exact ho
    · exact hz

/-- A callee's contract from the call's record. -/
theorem call_at {book : SemBook} {K : BookContracts book} {mem : Heap} {C : RegionContract} {k : Nat}
    (hK : K k = C) {rg a0 a1 f r f' : Word} {cs : List Word} (hrg : rg = BitVec.ofNat 64 k)
    (hk : k < 18446744073709551616) (h : ContractCallOk K mem ⟨rg, a0, a1, f, r, f', 0#64, cs⟩) :
    C mem a0 a1 cs r := by
  have h' : K rg.toNat mem a0 a1 cs r := h rfl
  have e : rg.toNat = k := by
    rw [hrg, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hk
  rw [e, hK] at h'
  exact h'

theorem pick_val {nb o a b c d m1 m2 m3 one two three : Word}
    (ho : o = if m1.getLsbD 0 then a else if m2.getLsbD 0 then b else if m3.getLsbD 0 then c else d)
    (h1 : m1 = maskOf (decide (nb = one))) (h2 : m2 = maskOf (decide (nb = two)))
    (h3 : m3 = maskOf (decide (nb = three))) (e1 : one = 1#64) (e2 : two = 2#64) (e3 : three = 3#64) :
    o = if nb = 1#64 then a else if nb = 2#64 then b else if nb = 3#64 then c else d := by
  subst h1 h2 h3 e1 e2 e3
  rw [ho]
  simp only [maskOf_getLsbD_zero, decide_eq_true_eq]

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool}
  {n : Nat} {es : ESt}

theorem constsM_bwp : ∀ (cs : List Word) {n : Nat} {es : ESt},
    SemBWP mem sponge CallOk V g gVal n es (constsM cs) (fun o n' _ => n ≤ n' ∧ Below o n' ∧ vs V o = cs)
  | [], n, es => by
    unfold constsM
    exact .pure fun _ _ _ => ⟨Nat.le_refl _, below_nil, rfl⟩
  | c :: cs, n, es => by
    unfold constsM
    mstep w hw
    refine (constsM_bwp cs).step ?_
    intro r _ _ _ ⟨_, br, hr⟩
    refine .pure fun _ _ _ => ⟨by web_index, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · omega
      · exact br u hu
    · show V w.id :: vs V r = c :: cs
      rw [hw, hr]

theorem pickM_bwp {is1 is2 is3 : W .mask} {s1 s2 s3 s4 : List (W .u64)} {zero : W .u64} (i : Nat)
    (h1 : is1.id < n) (h2 : is2.id < n) (h3 : is3.id < n) (b1 : Below s1 n) (b2 : Below s2 n) (b3 : Below s3 n)
    (b4 : Below s4 n) (hz : zero.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (pickM is1 is2 is3 s1 s2 s3 s4 zero i) (fun o n' _ => n < n' ∧ o.id < n' ∧
      V o.id = if (V is1.id).getLsbD 0 then V (s1.getD i zero).id else if (V is2.id).getLsbD 0 then V (s2.getD i zero).id
        else if (V is3.id).getLsbD 0 then V (s3.getD i zero).id else V (s4.getD i zero).id) := by
  have c1 := cells_lt b1 hz i
  have c2 := cells_lt b2 hz i
  have c3 := cells_lt b3 hz i
  have c4 := cells_lt b4 hz i
  unfold pickM
  mstep a ha
  mstep b hb
  refine (SemBWP.of_semWP (wp_muxW (by widx) (by widx) (by widx))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, hmux⟩
  exact ⟨by web_index, ho, by rw [hmux, hb, ha]⟩

end

/-! ## The entry -/

set_option maxHeartbeats 710000 in
set_option maxRecDepth 8192 in
/-- **The entry establishes its facts.** -/
theorem webEntryM_bwp {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {H : Comp} {Q : Asked} {book : SemBook} {K : BookContracts book}
    (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge)
    (hK1 : K 1 = ranAt sponge 1#64) (hK2 : K 2 = ranAt sponge 2#64)
    (hK19 : K 19 = recordRun H sponge)
    (hK24 : K 24 = ranAt sponge 24#64) (hK27 : K 27 = ranAt sponge 27#64) (hK28 : K 28 = ranAt sponge 28#64)
    (hK29 : K ridBytes = webBytesC) (hK30 : K ridHex = webHexC) (h10 : 10 ≤ n) :
    SemBWP mem sponge (ContractCallOk K mem) V g true n es webEntryM (fun ret m _ => n ≤ m ∧ ret.id < m ∧
      ∃ v : WebVals, WebEntryFacts sponge H Q mem ((dwAt 2).v V) ((dwAt 6).v V) (V ret.id) v) := by
  have hdw6 : (dwAt 6).Lt n :=
    ⟨by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega⟩
  have hdw2 : (dwAt 2).Lt n :=
    ⟨by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega, by dsimp [dwAt]; omega⟩
  unfold webEntryM litW
  mstep zero h0
  mstep one h1
  mstep two h2
  mstep four h4
  have k1 : (V one.id).toNat = 1 := toNat_lit h1 (by decide)
  have k2 : (V two.id).toNat = 2 := toNat_lit h2 (by decide)
  refine (bwp_cellsW (by widx) 56 0 (Nat.le_refl _)).step ?_
  intro hdr nH _ _ ⟨_, bhdr, lhdr, hhdr⟩
  try dsimp only
  have xLt : ∀ i, (hdr.getD i zero).id < nH := cells_lt bhdr (by web_index)
  have ex : ∀ i, i < 112 → V (hdr.getD i zero).id = wd mem 0#64 i := fun i hi => by
    have a := cells_val (zero := zero) h0 lhdr hhdr i hi
    rwa [Nat.mul_zero, Nat.zero_add] at a
  have b48 := xLt 48
  have b49 := xLt 49
  have b50 := xLt 50
  have b51 := xLt 51
  have b68 := xLt 68
  have b69 := xLt 69
  have b70 := xLt 70
  have b71 := xLt 71
  have b72 := xLt 72
  have b73 := xLt 73
  have b74 := xLt 74
  have b75 := xLt 75
  have b80 := xLt 80
  have b81 := xLt 81
  have b84 := xLt 84
  have b85 := xLt 85
  have b86 := xLt 86
  have b88 := xLt 88
  have b89 := xLt 89
  have b90 := xLt 90
  have b91 := xLt 91
  have b96 := xLt 96
  have b97 := xLt 97
  have bLt : ∀ m, nH ≤ m → ∀ i, (⟨hdr.getD (4 * i) zero, hdr.getD (4 * i + 1) zero, hdr.getD (4 * i + 2) zero,
      hdr.getD (4 * i + 3) zero⟩ : DW).Lt m := fun m hm i =>
    ⟨Nat.lt_of_lt_of_le (xLt _) hm, Nat.lt_of_lt_of_le (xLt _) hm, Nat.lt_of_lt_of_le (xLt _) hm,
      Nat.lt_of_lt_of_le (xLt _) hm⟩
  have zLt : ∀ m, nH ≤ m → (⟨zero, zero, zero, zero⟩ : DW).Lt m := fun m hm =>
    ⟨by web_index, by web_index, by web_index, by web_index⟩
  have zv : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext h0 h0 h0 h0
  -- 1. The pinned configuration and the policy in it.
  refine (chainM_bwp hs _ (zLt _ (Nat.le_refl _)) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact bLt _ (Nat.le_refl _) _)).step ?_
  intro cfgW _ _ _ ⟨_, cfgLt, cfgEq⟩
  refine (sameD_bwp cfgLt (hdw6.mono (by web_index))).step ?_
  intro _ _ _ _ ⟨_, cfgSame⟩
  refine (sameD_bwp (hdw2.mono (by web_index)) (zLt _ (by web_index))).step ?_
  intro _ _ _ _ ⟨_, preSame⟩
  refine (chainM_bwp hs _ (zLt _ (by web_index)) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact bLt _ (by web_index) _)).step ?_
  intro authW _ _ _ ⟨_, authLt, authEq⟩
  refine (sameD_bwp authLt (bLt _ (by web_index) 0)).step ?_
  intro _ _ _ _ ⟨_, authSame⟩
  refine (chainM_bwp hs _ (zLt _ (by web_index)) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> exact bLt _ (by web_index) _)).step ?_
  intro webCW _ _ _ ⟨_, webCLt, webCEq⟩
  refine (chainM_bwp hs _ (zLt _ (by web_index)) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bLt _ (by web_index) _
    · exact bLt _ (by web_index) _
    · exact bLt _ (by web_index) _
    · exact bLt _ (by web_index) _
    · exact bLt _ (by web_index) _
    · exact webCLt)).step ?_
  intro dirW _ _ _ ⟨_, dirLt, dirEq⟩
  refine (sameD_bwp dirLt (bLt _ (by web_index) 5)).step ?_
  intro _ _ _ _ ⟨_, dirSame⟩
  mstep u1 tTwo
  -- 2. The quorum, on the pinned seats.
  mstep qOdd hqOdd
  refine (SemBWP.of_semWP (wp_trapWhenW (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, qEv⟩
  refine (SemBWP.of_semWP (wp_requireZeroFieldW (by widx) (by decide))).step ?_
  intro _ _ _ _ ⟨_, _, qSm⟩
  mstep rOdd hrOdd
  refine (SemBWP.of_semWP (wp_trapWhenW (by widx))).step ?_
  intro _ _ _ _ ⟨_, _, rEv⟩
  refine (SemBWP.of_semWP (wp_requireZeroFieldW (by widx) (by decide))).step ?_
  intro _ _ _ _ ⟨_, _, rSm⟩
  mstep kq hkq
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; widx)).step ?_
  intro rq _ _ _ ⟨_, _, hquorum, _⟩
  mstep stm hstm
  refine (bwp_cellsW (by widx) 8 154 (Nat.le_refl _)).step ?_
  intro pinsAt nP _ _ ⟨_, bpins, lpins, hpins⟩
  refine (bwp_sameL rfl pinsAt _ bpins (below_wires4 (bLt _ (by web_index) 13) (bLt _ (by web_index) 14)
    (bLt _ (by web_index) 15) (bLt _ (by web_index) 16))).step ?_
  intro _ _ _ _ ⟨_, pinsSame⟩
  -- 3. Lengths, the endpoint, the small fields.
  mstep c253 hc253
  mstep c127 hc127
  mstep u2 oL1
  mstep u3 oL2
  mstep u4 hL1
  mstep u5 hL2
  refine (bwp_cellsW (by widx) 2 cOrigin (Nat.le_refl _)).step ?_
  intro ow nO _ _ ⟨_, bow, low, how⟩
  have owLt : ∀ i, (ow.getD i zero).id < nO := cells_lt bow (by web_index)
  have ow0 := owLt 0
  have ow1 := owLt 1
  mstep c10 hc10
  mstep c12 hc12
  mstep gh0 hgh0
  mstep gh1 hgh1
  mstep bs0 hbs0
  mstep bs1 hbs1
  mstep ghLen hghLen
  mstep ghA hghA
  refine (bwp_lowW (by decide) (by widx)).step ?_
  intro ghLow _ _ _ ⟨_, _, hghLow⟩
  mstep ghB hghB
  mstep ghAB hghAB
  mstep isGh hisGh
  mstep bsLen hbsLen
  mstep bsA hbsA
  refine (bwp_lowW (by decide) (by widx)).step ?_
  intro bsLow _ _ _ ⟨_, _, hbsLow⟩
  mstep bsB hbsB
  mstep bsAB hbsAB
  mstep isBs hisBs
  mstep named hnamed
  mstep constP hconstP
  mstep originP horiginP
  mstep handleP hhandleP
  mstep oUsersW e_oUsers
  mstep oBskyW e_oBsky
  mstep oWellW e_oWell
  mstep p1OffB hp1OffB
  mstep p1Off hp1Off
  mstep lUsers e_lUsers
  mstep lBsky e_lBsky
  mstep lWell e_lWell
  mstep p1LenB hp1LenB
  mstep p1Len hp1Len
  mstep lJson e_lJson
  mstep p2Len hp2Len
  mstep hostSrc hhostSrc
  mstep oGhW e_oGh
  mstep oBsW e_oBs
  mstep hostOffB hhostOffB
  mstep hostOff hhostOff
  mstep lGh e_lGh
  mstep lBs e_lBs
  mstep hostLenB hhostLenB
  mstep hostLen hhostLen
  mstep r1 hr1
  mstep r2 hr2
  mstep r3 hr3
  mstep reqLen hreqLen
  mstep tplLen htplLen
  mstep srvLen hsrvLen
  mstep i1 hi1
  mstep idnLen hidnLen
  mstep u6 tm1
  mstep u7 tm2
  mstep rHi hrHi
  refine (bwp_lowW (by decide) (by widx)).step ?_
  intro rLo _ _ _ ⟨_, _, hrLo⟩
  mstep rHi16 hrHi16
  mstep rLo24 hrLo24
  mstep beW hbeW
  mstep u8 hsReq
  mstep u9 hsHost
  mstep idScope hidScope
  mstep u10 hsId
  mstep u11 hsBind
  mstep early hearly
  mstep c5 hc5
  mstep later hlater
  mstep late hlate
  mstep known hknown
  mstep u12 hsplit
  refine (bwp_cellsW (by widx) 3 0 (Nat.le_refl _)).step ?_
  intro pc nPc _ _ ⟨_, bpc, lpc, hpc⟩
  have pcLt : ∀ i, (pc.getD i zero).id < nPc := cells_lt bpc (by web_index)
  have pcb0 := pcLt 0
  have pcb1 := pcLt 1
  have pcb2 := pcLt 2
  have pcb3 := pcLt 3
  have pcb4 := pcLt 4
  have pcb5 := pcLt 5
  mstep u13 hpc0
  mstep c3 hc3
  mstep c11 hc11
  mstep c9 hc9
  mstep fLenB hfLenB
  mstep fLen hfLen
  mstep u14 hpc1
  mstep fBio hfBio
  mstep fDes0 hfDes0
  mstep fDes1 hfDes1
  mstep fCha0 hfCha0
  mstep fCha1 hfCha1
  mstep f0B hf0B
  mstep f0 hf0
  mstep f1B hf1B
  mstep f1 hf1
  refine (bwp_sameL rfl _ _
    (.cons (by widx) (.cons (by widx) (.cons (by widx) (.cons (by widx) .nil))))
    (.cons (by widx) (.cons (by widx) (.cons (by widx) (.cons (by widx) .nil))))).step ?_
  intro _ _ _ _ ⟨_, pcSame⟩
  refine (bwp_cellsW (by widx) nConstCells cConst (Nat.le_refl _)).step ?_
  intro cw nC _ _ ⟨_, bcw, lcw, hcw⟩
  refine (constsM_bwp constWords).step ?_
  intro kws _ _ _ ⟨_, bkws, hkws⟩
  refine (bwp_sameL rfl cw kws (Below.mono' bcw (by web_index)) bkws).step ?_
  intro _ _ _ _ ⟨_, cwSame⟩
  mstep hLast hhLast
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro _ _ _ _ ⟨_, _, hFirstP, _⟩
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro _ _ _ _ ⟨_, _, hLastP, _⟩
  -- 4. The preimages.
  mstep srvBuf hsrvBuf
  mstep satsBuf hsatsBuf
  mstep respBuf hrespBuf
  mstep idnBuf hidnBuf
  mstep tplOut htplOut
  mstep srvOut hsrvOut
  mstep satsOut hsatsOut
  mstep respOut hrespOut
  mstep c44 hc44
  mstep c45 hc45
  mstep c46 hc46
  mstep c8 hc8
  mstep c32 hc32
  mstep oTplW e_oTpl
  mstep lTpl e_lTpl
  mstep oGetW e_oGet
  mstep lGet e_lGet
  mstep oJsonW e_oJson
  mstep oHttpW e_oHttp
  mstep lHttp e_lHttp
  mstep oTailW e_oTail
  mstep lTail e_lTail
  mstep oZeroW e_oZero
  refine (padPiecesM_bwp oPadK (by widx) (by widx) (by widx) (by widx) (by widx) (by widx) (by widx)
    h0 h1 h2 h4).step ?_
  intro tplPad _ _ _ ⟨_, btplPad, tb1, tb4, tbLo, tbHi, etplPad⟩
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (pieces_lt_append (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by widx, by widx, by widx, by widx⟩) btplPad)).step ?_
  intro _ _ _ _ ⟨_, _, tplP, _⟩
  mstep oSrvW e_oSrv
  mstep lSrv e_lSrv
  refine (padPiecesM_bwp oPadK (by widx) (by widx) (by widx) (by widx) (by widx) (by widx) (by widx)
    h0 h1 h2 h4).step ?_
  intro srvPad _ _ _ ⟨_, bsrvPad, sb1, sb4, sbLo, sbHi, esrvPad⟩
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (pieces_lt_append (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;>
      exact ⟨by widx, by widx, by widx, by widx⟩) bsrvPad)).step ?_
  intro _ _ _ _ ⟨_, _, srvP, _⟩
  mstep respAdvAbs hrespAdvAbs
  mstep oSatsW e_oSats
  mstep lSats e_lSats
  mstep oPadKW e_oPadK
  mstep oPadKLast e_oPadKLast
  mstep c91 hc91
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro _ _ _ _ ⟨_, _, satsP, _⟩
  mstep oRespW e_oResp
  mstep lResp e_lResp
  mstep c39 hc39
  mstep c35 hc35
  mstep c50 hc50
  mstep c52 hc52
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro _ _ _ _ ⟨_, _, respP, _⟩
  mstep oIdnW e_oIdn
  mstep lIdn e_lIdn
  mstep oWebW e_oWeb
  mstep lWeb e_lWeb
  refine (padPiecesM_bwp oPadT (by widx) (by widx) (by widx) (by widx) (by widx) (by widx) (by widx)
    h0 h1 h2 h4).step ?_
  intro idnPad _ _ _ ⟨_, bidnPad, ib1, ib4, ibLo, ibHi, eidnPad⟩
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (pieces_lt_append (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by widx, by widx, by widx, by widx⟩) bidnPad)).step ?_
  intro _ _ _ _ ⟨_, _, idnP, _⟩
  mstep ks hks
  mstep yes hyes
  refine (bwp_callW (by widx) (by widx) (by widx) (sponge_carry_lt (by widx) (by widx) (by widx))).step ?_
  intro rs1 _ _ _ ⟨_, _, sp1, _⟩
  refine (bwp_callW (by widx) (by widx) (by widx) (sponge_carry_lt (by widx) (by widx) (by widx))).step ?_
  intro rs2 _ _ _ ⟨_, _, sp2, _⟩
  refine (bwp_callW (by widx) (by widx) (by widx) (sponge_carry_lt (by widx) (by widx) (by widx))).step ?_
  intro rs3 _ _ _ ⟨_, _, sp3, _⟩
  refine (bwp_callW (by widx) (by widx) (by widx) (sponge_carry_lt (by widx) (by widx) (by widx))).step ?_
  intro rs4 _ _ _ ⟨_, _, sp4, _⟩
  mstep tb htb
  mstep tb8 htb8
  mstep tb2 htb2
  mstep tb10 htb10
  mstep tb11 htb11
  mstep tplDig htplDig
  mstep sb hsb
  mstep sb8 hsb8
  mstep sb2 hsb2
  mstep sb10 hsb10
  mstep sb11 hsb11
  mstep srvDig hsrvDig
  mstep c103 hc103
  mstep oGroupW e_oGroup
  mstep oSuiteW e_oSuite
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro _ _ _ _ ⟨_, _, stmAP, _⟩
  mstep c211 hc211
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro _ _ _ _ ⟨_, _, stmBP, _⟩
  mstep c339 hc339
  mstep c48 hc48
  mstep c24 hc24
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro _ _ _ _ ⟨_, _, stmCP, _⟩
  mstep c376 hc376
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro _ _ _ _ ⟨_, _, stmDP, _⟩
  -- 5. The response.
  mstep kr hkr
  refine (bwp_callW (by widx) (by widx) (by widx) (fun w hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; widx)).step ?_
  intro rrec _ _ _ ⟨_, _, hrec, _⟩
  mstep maxCount hmaxCount
  mstep u15 cnt1
  mstep u16 cnt2
  refine (bwp_cellsW (by widx) 2 7 (Nat.le_refl _)).step ?_
  intro loc nL _ _ ⟨_, bloc, lloc, hloc⟩
  have locLt : ∀ i, (loc.getD i zero).id < nL := cells_lt bloc (by web_index)
  have lb0 := locLt 0
  have lb1 := locLt 1
  have lb2 := locLt 2
  have lb3 := locLt 3
  mstep recPtrAbs hrecPtrAbs
  mstep streamBase hstreamBase
  mstep advAbs hadvAbs
  mstep kt hkt
  refine (bwp_callW (by widx) (by widx) (by widx)
    (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.nil))))))).step ?_
  intro treeRes _ _ _ ⟨_, _, htree, _⟩
  mstep tPair htPair
  mstep tTail htTail
  mstep endRec hendRec
  mstep u17 hend0
  refine (readD_bwp (by widx)).step ?_
  intro mroot _ _ _ ⟨_, mrootLt, hmroot⟩
  refine (sameD_bwp mrootLt (bLt _ (by web_index) 25)).step ?_
  intro _ _ _ _ ⟨_, mrootSame⟩
  mstep kh hkh
  refine (bwp_callW (by widx) (by widx) (by widx)
    (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.nil))))))))).step ?_
  intro bodyStart _ _ _ ⟨_, _, hhead, _⟩
  mstep c66 hc66
  refine (hashD_bwp hs (zLt _ (by web_index)) ⟨by widx, by widx, by widx, by widx⟩).step ?_
  intro acc0 nA _ _ ⟨_, acc0Lt, hacc0⟩
  mstep kj hkj
  refine (bwp_callW (by widx) (by widx) (by widx)
    (web_append (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.cons (by widx) (Below.nil)))))))))))))))))) (web_append (dw_wires (acc0Lt.mono (by web_index))) (Below.cons (by widx) Below.nil)))).step ?_
  intro rj _ _ _ ⟨_, _, hjson, _⟩
  -- 6. The challenge and the value.
  refine (bwp_cellsW (by widx) 8 cStmt (Nat.le_refl _)).step ?_
  intro e nE _ _ ⟨_, be, le, he⟩
  try dsimp only
  have eLt : ∀ m, nE ≤ m → ∀ i, (e.getD i zero).id < m := fun m hm i =>
    Nat.lt_of_lt_of_le (cells_lt be (by web_index) i) hm
  have stmtLt : ∀ m, nE ≤ m → (⟨⟨e.getD 0 zero, e.getD 1 zero, e.getD 2 zero, e.getD 3 zero⟩, e.getD 4 zero,
      e.getD 5 zero, e.getD 6 zero⟩ : Node).Lt m := fun m hm =>
    ⟨⟨eLt m hm _, eLt m hm _, eLt m hm _, eLt m hm _⟩, eLt m hm _, eLt m hm _, eLt m hm _⟩
  have tagLt : ∀ m, nE ≤ m → (⟨⟨e.getD 7 zero, e.getD 8 zero, e.getD 9 zero, e.getD 10 zero⟩, e.getD 11 zero,
      e.getD 12 zero, e.getD 13 zero⟩ : Node).Lt m := fun m hm =>
    ⟨⟨eLt m hm _, eLt m hm _, eLt m hm _, eLt m hm _⟩, eLt m hm _, eLt m hm _, eLt m hm _⟩
  refine (ts12Hash50M_bwp hp (fun l _ => kperm_len l) _ (fun s hs' => by
    simp only [framedSegs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl
    · trivial
    · trivial
    · exact stmtLt _ (Nat.le_refl _)) (by widx) h0 (by
    first
    | (simp [framedSegs, SegW.bytesOf, strBytes, DirectoryEditChild.leBytesN_length]; decide)
    | simp [framedSegs, SegW.bytesOf, strBytes, DirectoryEditChild.leBytesN_length])).step ?_
  intro chal _ _ _ ⟨_, chalLt, echal, _⟩
  refine (sameD_bwp chalLt.lo (bLt _ (by web_index) 26)).step ?_
  intro _ _ _ _ ⟨_, chalSame⟩
  refine (bwp_cellsW (by widx) 5 0 (Nat.le_refl _)).step ?_
  intro vw nV _ _ ⟨_, bvw, lvw, hvw⟩
  try dsimp only
  have vwLt : ∀ i, (vw.getD i zero).id < nV := cells_lt bvw (by web_index)
  have vb8 := vwLt 8
  have vb9 := vwLt 9
  mstep c65536 hc65536
  mstep u18 hv8
  mstep u19 hv9
  mstep oQuoteW e_oQuote
  mstep c65 hc65
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro _ _ _ _ ⟨_, _, quoteAP, _⟩
  refine (piecesM_bwp hK29 _ (by widx) (by widx) (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst q
    exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro _ _ _ _ ⟨_, _, quoteBP, _⟩
  mstep kx hkx
  refine (bwp_callW (by widx) (by widx) (by widx)
    (Below.cons (by widx) (Below.cons (by widx) (Below.nil)))).step ?_
  intro rhex _ _ _ ⟨_, _, hhex, _⟩
  refine (chainM_bwp hs _ (acc0Lt.mono (by web_index)) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨Nat.lt_of_lt_of_le (vwLt _) (by web_index), by web_index, by web_index, by web_index⟩)).step ?_
  intro wordsDg _ _ _ ⟨_, wordsLt, hwords⟩
  refine (sameD_bwp wordsLt (bLt _ (by web_index) 19)).step ?_
  intro _ _ _ _ ⟨_, wordsSame⟩
  -- 7. The name key.
  refine (bwp_cellsW (by widx) 34 0 (Nat.le_refl _)).step ?_
  intro iw nW _ _ ⟨_, biw, liw, hiw⟩
  have st0Lt : ∀ m, nW ≤ m → ∀ w ∈ List.replicate 25 zero, w.id < m := fun m hm w hw => by
    rw [List.eq_of_mem_replicate hw]; web_index
  refine (absorbPermM_bwp hp (fun l _ => kperm_len l) (iw.take 17) (List.replicate 25 zero) (by simp [liw])
    (by simp) (fun w hw => biw w (List.mem_of_mem_take hw)) (st0Lt _ (Nat.le_refl _))).step ?_
  intro s1 _ _ _ ⟨_, ls1, bs1, es1⟩
  refine (absorbPermM_bwp hp (fun l _ => kperm_len l) ((iw.drop 17).take 17) s1 (by simp [liw]) ls1
    (fun w hw => Nat.lt_of_lt_of_le (biw w (List.mem_of_mem_drop (List.mem_of_mem_take hw))) (by web_index))
    bs1).step ?_
  intro s2 _ _ _ ⟨_, ls2, bs2, es2⟩
  refine (absorbPermM_bwp hp (fun l _ => kperm_len l) ((iw.drop 34).take 17) s2 (by simp [liw]) ls2
    (fun w hw => Nat.lt_of_lt_of_le (biw w (List.mem_of_mem_drop (List.mem_of_mem_take hw))) (by web_index))
    bs2).step ?_
  intro s3 _ _ _ ⟨_, ls3, bs3, es3⟩
  refine (absorbPermM_bwp hp (fun l _ => kperm_len l) ((iw.drop 51).take 17) s3 (by simp [liw]) ls3
    (fun w hw => Nat.lt_of_lt_of_le (biw w (List.mem_of_mem_drop (List.mem_of_mem_take hw))) (by web_index))
    bs3).step ?_
  intro s4 _ _ _ ⟨_, ls4, bs4, es4⟩
  mstep c3b hc3b
  mstep is1 his1
  mstep is2 his2
  mstep is3 his3
  refine (pickM_bwp 0 (by widx) (by widx) (by widx) (Below.mono' bs1 (by web_index)) (Below.mono' bs2 (by web_index))
    (Below.mono' bs3 (by web_index)) (Below.mono' bs4 (by web_index)) (by widx)).step ?_
  intro id0 _ _ _ ⟨_, _, hid0⟩
  refine (pickM_bwp 1 (by widx) (by widx) (by widx) (Below.mono' bs1 (by web_index)) (Below.mono' bs2 (by web_index))
    (Below.mono' bs3 (by web_index)) (Below.mono' bs4 (by web_index)) (by widx)).step ?_
  intro id1 _ _ _ ⟨_, _, hid1⟩
  refine (pickM_bwp 2 (by widx) (by widx) (by widx) (Below.mono' bs1 (by web_index)) (Below.mono' bs2 (by web_index))
    (Below.mono' bs3 (by web_index)) (Below.mono' bs4 (by web_index)) (by widx)).step ?_
  intro id2 _ _ _ ⟨_, _, hid2⟩
  refine (pickM_bwp 3 (by widx) (by widx) (by widx) (Below.mono' bs1 (by web_index)) (Below.mono' bs2 (by web_index))
    (Below.mono' bs3 (by web_index)) (Below.mono' bs4 (by web_index)) (by widx)).step ?_
  intro id3 _ _ _ ⟨_, _, hid3⟩
  refine (ts12Hash50M_bwp hp (fun l _ => kperm_len l) _ (fun s hs' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl
    · trivial
    · exact ⟨by widx, by widx, by widx, by widx⟩
    · exact tagLt _ (by web_index)) (by widx) h0 (by
    first
    | (simp [SegW.bytesOf, strBytes]; decide)
    | simp [SegW.bytesOf, strBytes])).step ?_
  intro rawKey _ _ _ ⟨_, rawLt, eraw, craw⟩
  refine (clampOpenDomainM_bwp rawLt craw).step ?_
  intro nameKey _ _ _ ⟨_, nkLt, enk, _⟩
  -- 8. The settled root.
  refine (commitD50M_bwp hs nkLt (by widx) h0).step ?_
  intro nameC _ _ _ ⟨_, nameCLt, enameC, qName⟩
  refine (commitD50M_bwp hs (stmtLt _ (by web_index)) (by widx) h0).step ?_
  intro stmtC _ _ _ ⟨_, stmtCLt, estmtC, qStmt⟩
  refine (chainM_bwp hs _ (zLt _ (by web_index)) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact nameCLt.mono (by web_index)
    · exact stmtCLt
    · exact ⟨by widx, by widx, by widx, by widx⟩)).step ?_
  intro settled _ _ _ ⟨_, settledLt, hsettled⟩
  refine (allocD_bwp settledLt).step ?_
  intro rootPtr _ _ _ ⟨_, rootLt, hrootMem⟩
  refine (bwp_consAllocW (by simpa [W.fromHashPtr] using rootLt) (by widx)).step ?_
  intro retCell _ _ _ ⟨_, retLt, hretMem, _⟩
  refine .pure fun _ _ _ => ⟨by web_index, by simpa [W.fromConsPtr] using retLt, ?_⟩
  -- The values.
  have wcV : webCW.v V = chain H [(⟨hdr.getD (4 * 12) zero, hdr.getD (4 * 12 + 1) zero, hdr.getD (4 * 12 + 2) zero,
        hdr.getD (4 * 12 + 3) zero⟩ : DW).v V,
      (⟨hdr.getD (4 * 13) zero, hdr.getD (4 * 13 + 1) zero, hdr.getD (4 * 13 + 2) zero,
        hdr.getD (4 * 13 + 3) zero⟩ : DW).v V,
      (⟨hdr.getD (4 * 14) zero, hdr.getD (4 * 14 + 1) zero, hdr.getD (4 * 14 + 2) zero,
        hdr.getD (4 * 14 + 3) zero⟩ : DW).v V,
      (⟨hdr.getD (4 * 15) zero, hdr.getD (4 * 15 + 1) zero, hdr.getD (4 * 15 + 2) zero,
        hdr.getD (4 * 15 + 3) zero⟩ : DW).v V,
      (⟨hdr.getD (4 * 16) zero, hdr.getD (4 * 16 + 1) zero, hdr.getD (4 * 16 + 2) zero,
        hdr.getD (4 * 16 + 3) zero⟩ : DW).v V,
      (⟨hdr.getD (4 * 4) zero, hdr.getD (4 * 4 + 1) zero, hdr.getD (4 * 4 + 2) zero,
        hdr.getD (4 * 4 + 3) zero⟩ : DW).v V] := by
    have a := (webCEq rfl).1
    rw [zv] at a
    exact a
  have cfgA := cfgEq rfl
  have authA := authEq rfl
  have webA := webCEq rfl
  have dirA := dirEq rfl
  rw [zv] at cfgA authA webA dirA
  simp only [List.map_cons, List.map_nil] at dirA
  rw [wcV] at dirA
  have qA := call_at hK1 hkq (by decide) (hquorum rfl)
  have sp1A := call_at hK2 hks (by decide) (sp1 rfl)
  have sp2A := call_at hK2 hks (by decide) (sp2 rfl)
  have sp3A := call_at hK2 hks (by decide) (sp3 rfl)
  have sp4A := call_at hK2 hks (by decide) (sp4 rfl)
  have recA := call_at hK19 hkr (by decide) (hrec rfl)
  have treeA := call_at hK24 hkt (by decide) (htree rfl)
  have headA := call_at hK27 hkh (by decide) (hhead rfl)
  have jsonA := call_at hK28 hkj (by decide) (hjson rfl)
  have hexA := call_at hK30 hkx (by decide) (hhex rfl)
  simp only [List.map_cons, List.map_nil, List.map_append,
    List.map_replicate, PieceW.val, DW.wires, h0, h1, h2, h4, hconstP, horiginP, hhandleP, hsrvBuf, hsatsBuf, hrespBuf,
    hidnBuf, htplOut, hsrvOut, hsatsOut, hrespOut, hc44, hc45, hc46, hc8, hc32, hc91, hc39, hc35, hc50, hc52, hc103,
    hc211, hc339, hc48, hc24, hc376, hc65, hc10, hc66, hyes, hstm, hrespAdvAbs, hrecPtrAbs, hstreamBase, hadvAbs,
    e_oTpl, e_lTpl, e_oGet, e_lGet, e_oJson, e_oHttp, e_lHttp, e_oTail, e_lTail, e_oZero, e_oSrv, e_lSrv, e_oSats,
    e_lSats, e_oPadK, e_oPadKLast, e_oResp, e_lResp, e_oIdn, e_lIdn, e_oWeb, e_lWeb, e_oGroup, e_oSuite, e_oQuote]
    at hFirstP hLastP tplP srvP satsP respP idnP stmAP stmBP stmCP stmDP quoteAP quoteBP sp1A sp2A sp3A sp4A treeA headA jsonA hexA
  rw [h0] at recA
  have acc0A := hacc0 rfl
  rw [zv, show (⟨c66, zero, zero, zero⟩ : DW).v V = ⟨66#64, 0#64, 0#64, 0#64⟩ from Dg.ext hc66 h0 h0 h0] at acc0A
  have wordsA := hwords rfl
  simp only [List.map_cons, List.map_nil, DW.v, h0] at wordsA
  have es1' := es1
  simp only [List.map_take, List.map_replicate, h0] at es1'
  have es2' := es2
  simp only [List.map_take, List.map_drop] at es2'
  have es3' := es3
  simp only [List.map_take, List.map_drop] at es3'
  have es4' := es4
  simp only [List.map_take, List.map_drop] at es4'
  have pk : ∀ (i : Nat) (idw : W .u64), i < 25 →
      (V idw.id = if (V is1.id).getLsbD 0 then V (s1.getD i zero).id else if (V is2.id).getLsbD 0 then
        V (s2.getD i zero).id else if (V is3.id).getLsbD 0 then V (s3.getD i zero).id else V (s4.getD i zero).id) →
      V idw.id = pickW (V (hdr.getD 86 zero).id) (vs V s1) (vs V s2) (vs V s3) (vs V s4) i := by
    intro i idw hi a
    rw [← getD_vs (V := V) s1 zero (show i < s1.length by rw [ls1]; exact hi),
      ← getD_vs (V := V) s2 zero (show i < s2.length by rw [ls2]; exact hi),
      ← getD_vs (V := V) s3 zero (show i < s3.length by rw [ls3]; exact hi),
      ← getD_vs (V := V) s4 zero (show i < s4.length by rw [ls4]; exact hi)] at a
    exact pick_val a his1 his2 his3 h1 h2 hc3b
  have z3 : (mem (mem (mem (V treeRes.id)).2).1).1 = 0#64 :=
    (congrArg (fun p => (mem (mem p).1).1) htPair.2).symm.trans
      ((congrArg (fun p => (mem p).1) htTail.1).symm.trans (hendRec.1.symm.trans (hend0.trans h0)))
  have mrootV : recAt mem (mem (V treeRes.id)).1 = (⟨hdr.getD (4 * 25) zero, hdr.getD (4 * 25 + 1) zero,
      hdr.getD (4 * 25 + 2) zero, hdr.getD (4 * 25 + 3) zero⟩ : DW).v V :=
    (congrArg (recAt mem) htPair.1).symm.trans ((hmroot rfl).symm.trans (mrootSame rfl))
  have hcons : mem (V retCell.id) = (V rootPtr.fromHashPtr.id, V zero.id) := hretMem rfl
  have hrecAt : recAt mem (V rootPtr.id) = settled.v V := hrootMem rfl
  have setA := hsettled rfl
  rw [zv] at setA
  simp only [List.map_cons, List.map_nil] at setA
  rw [enameC, estmtC] at setA
  have hRet : recAt mem (mem (V retCell.id)).1 = chainFrom H Dg.zero [commitD50 H (nameKey.val V),
      commitD50 H ((⟨⟨e.getD 0 zero, e.getD 1 zero, e.getD 2 zero, e.getD 3 zero⟩, e.getD 4 zero,
        e.getD 5 zero, e.getD 6 zero⟩ : Node).val V), (⟨id0, id1, id2, id3⟩ : DW).v V] := by
    rw [hcons]
    dsimp only [W.fromHashPtr]
    rw [hrecAt]
    exact setA.1
  have clen : constWords.length = 2 * nConstCells := by decide +kernel
  have fIsGh : V isGh.id = maskOf (decide (V (hdr.getD 73 zero).id = 10#64)) &&&
      (maskOf (decide (V (ow.getD 0 zero).id = strWord "github.c")) &&&
        maskOf (decide (V ghLow.id = strWord "om"))) := by
    rw [hisGh, hghLen, hghAB, hghA, hghB, hc10, hgh0, hgh1]
  have fIsBs : V isBs.id = maskOf (decide (V (hdr.getD 73 zero).id = 12#64)) &&&
      (maskOf (decide (V (ow.getD 0 zero).id = strWord "bsky.net")) &&&
        maskOf (decide (V bsLow.id = strWord "work"))) := by
    rw [hisBs, hbsLen, hbsAB, hbsA, hbsB, hc12, hbs0, hbs1]
  have fP1Off : V p1Off.id = if (V isGh.id).getLsbD 0 then w64 oUsers
      else if (V isBs.id).getLsbD 0 then w64 oBsky else w64 oWell := by
    rw [hp1Off, hp1OffB, e_oUsers, e_oBsky, e_oWell] <;> rfl
  have fP1Len : V p1Len.id = if (V isGh.id).getLsbD 0 then w64 kUsers.length
      else if (V isBs.id).getLsbD 0 then w64 kBsky.length else w64 kWell.length := by
    rw [hp1Len, hp1LenB, e_lUsers, e_lBsky, e_lWell] <;> rfl
  have fP2Len : V p2Len.id = if (V isGh.id ||| V isBs.id).getLsbD 0 then 0#64 else w64 kJson.length := by
    rw [hp2Len, hnamed, h0, e_lJson] <;> rfl
  have fHostSrc : V hostSrc.id = if (V isGh.id ||| V isBs.id).getLsbD 0 then w64 cConst else w64 cOrigin := by
    rw [hhostSrc, hnamed, hconstP, horiginP] <;> rfl
  have fHostOff : V hostOff.id = if (V isGh.id).getLsbD 0 then w64 oGhHost
      else if (V isBs.id).getLsbD 0 then w64 oBsHost else 0#64 := by
    rw [hhostOff, hhostOffB, e_oGh, e_oBs, h0] <;> rfl
  have fHostLen : V hostLen.id = if (V isGh.id).getLsbD 0 then w64 kGhHost.length
      else if (V isBs.id).getLsbD 0 then w64 kBsHost.length else V (hdr.getD 73 zero).id := by
    rw [hhostLen, hhostLenB, e_lGh, e_lBs] <;> rfl
  have fReqLen : V reqLen.id = V p1Len.id + V (hdr.getD 74 zero).id + V p2Len.id + V hostLen.id +
      w64 (kGet.length + kHttp.length + kTail.length) := by
    rw [hreqLen, hr3, hr2, hr1] <;> rfl
  have fIdnLen : V idnLen.id = V (hdr.getD 73 zero).id + V (hdr.getD 74 zero).id +
      w64 (kIdn.length + 8 + kWeb.length) := by
    rw [hidnLen, hi1] <;> rfl
  have fSReq : V (hdr.getD 89 zero).id = ((V reqLen.id >>> 8) <<< 16) ^^^ (V rLo.id <<< 24) := by
    rw [hsReq, hbeW, hrHi16, hrLo24, hrHi] <;> rfl
  have fSId : V (hdr.getD 91 zero).id = V (hdr.getD 73 zero).id + 4#64 := by
    rw [hsId, hidScope]
  have fPc1 : V (pc.getD 1 zero).id = if (V isGh.id).getLsbD 0 then 3#64
      else if (V isBs.id).getLsbD 0 then 11#64 else 9#64 := by
    rw [hpc1, hfLen, hfLenB, hc3, hc11, hc9]
  have fPc2 : V (pc.getD 2 zero).id = if (V isGh.id).getLsbD 0 then strWord "bio"
      else if (V isBs.id).getLsbD 0 then strWord "descript" else strWord "challeng" := by
    have a : V (pc.getD 2 zero).id = V f0.id := pcSame 0 (show 0 < 4 by decide) (show 0 < 4 by decide)
    rw [a, hf0, hf0B, hfBio, hfDes0, hfCha0]
  have fPc3 : V (pc.getD 3 zero).id = if (V isGh.id).getLsbD 0 then 0#64
      else if (V isBs.id).getLsbD 0 then strWord "ion" else strWord "e" := by
    have a : V (pc.getD 3 zero).id = V f1.id := pcSame 1 (show 1 < 4 by decide) (show 1 < 4 by decide)
    rw [a, hf1, hf1B, hfDes1, hfCha1, h0]
  have fTplDig : V tplDig.id = (V (hdr.getD 80 zero).id + 112#64) +
      ((((V (hdr.getD 84 zero).id - 1#64) <<< 3) + ((V (hdr.getD 84 zero).id - 1#64) <<< 1)) +
        (V (hdr.getD 84 zero).id - 1#64)) := by
    rw [htplDig, htb11, htb10, htb8, htb2, htb, htplOut, h1] <;> rfl
  have fSrvDig : V srvDig.id = (V (hdr.getD 80 zero).id + 156#64) +
      ((((V (hdr.getD 85 zero).id - 1#64) <<< 3) + ((V (hdr.getD 85 zero).id - 1#64) <<< 1)) +
        (V (hdr.getD 85 zero).id - 1#64)) := by
    rw [hsrvDig, hsb11, hsb10, hsb8, hsb2, hsb, hsrvOut, h1] <;> rfl
  have fSet : recAt mem (mem (V retCell.fromConsPtr.id)).1 = chainFrom H Dg.zero [commitD50 H (nameKey.val V),
      commitD50 H ((⟨⟨e.getD 0 zero, e.getD 1 zero, e.getD 2 zero, e.getD 3 zero⟩, e.getD 4 zero,
        e.getD 5 zero, e.getD 6 zero⟩ : Node).val V), (⟨id0, id1, id2, id3⟩ : DW).v V] := by
    simpa [W.fromConsPtr] using hRet
  have iwLen : (vs V iw).length = 68 := by rw [vs_length, liw]
  have iwV : ∀ i, i < 68 → (vs V iw).getD i 0#64 = wd mem (V (hdr.getD 80 zero).id + 78#64) i := fun i hi => by
    have a := hiw i hi
    rw [hidnBuf, Nat.mul_zero, Nat.zero_add] at a
    exact a
  refine ⟨{
    x := fun i => V (hdr.getD i zero).id
    ow := fun i => V (ow.getD i zero).id
    pc := fun i => V (pc.getD i zero).id
    loc := fun i => V (loc.getD i zero).id
    e := fun i => V (e.getD i zero).id
    vw := fun i => V (vw.getD i zero).id
    iw := vs V iw
    ghLow := V ghLow.id
    bsLow := V bsLow.id
    isGh := V isGh.id
    isBs := V isBs.id
    p1Off := V p1Off.id
    p1Len := V p1Len.id
    p2Len := V p2Len.id
    hostSrc := V hostSrc.id
    hostOff := V hostOff.id
    hostLen := V hostLen.id
    reqLen := V reqLen.id
    tplLen := V tplLen.id
    srvLen := V srvLen.id
    idnLen := V idnLen.id
    rLo := V rLo.id
    tplPad := tplPad.map (PieceW.val V)
    srvPad := srvPad.map (PieceW.val V)
    idnPad := idnPad.map (PieceW.val V)
    tplDig := V tplDig.id
    srvDig := V srvDig.id
    acc0 := acc0.v V
    s1 := vs V s1
    s2 := vs V s2
    s3 := vs V s3
    s4 := vs V s4
    ident := ⟨V id0.id, V id1.id, V id2.id, V id3.id⟩
    nameKey := nameKey.val V }, {
    hdr := ex
    preZero := (preSame rfl).trans zv
    cfgVal := (cfgSame rfl).symm.trans cfgA.1
    cfgChain := cfgA.2
    authVal := (authSame rfl).symm.trans authA.1
    authChain := authA.2
    webChain := webA.2
    dirVal := (dirSame rfl).symm.trans dirA.1
    dirChain := dirA.2
    tTwo := by rw [k2] at tTwo; exact tTwo
    qEven := by
      have a := qEv rfl
      rw [hqOdd, maskOf_getLsbD_zero] at a
      exact a
    qSmall := qSm rfl
    rEven := by
      have a := rEv rfl
      rw [hrOdd, maskOf_getLsbD_zero] at a
      exact a
    rSmall := rSm rfl
    quorum := ⟨_, qA⟩
    pins := fun i hi => (hpins i hi).symm.trans (pinsSame i (by rw [lpins]; exact hi) hi)
    lens := ⟨by rw [k1] at oL1; exact oL1, by rw [toNat_lit hc253 (by decide)] at oL2; exact oL2,
      by rw [k1] at hL1; exact hL1, by rw [toNat_lit hc127 (by decide)] at hL2; exact hL2⟩
    owAt := fun i hi => cells_val (zero := zero) h0 low how i hi
    ghLow := hghLow
    bsLow := hbsLow
    isGh := fIsGh
    isBs := fIsBs
    p1Off := fP1Off
    p1Len := fP1Len
    p2Len := fP2Len
    hostSrc := fHostSrc
    hostOff := fHostOff
    hostLen := fHostLen
    reqLen := fReqLen
    tplLen := htplLen
    srvLen := hsrvLen
    idnLen := fIdnLen
    time := ⟨tm1, tm2⟩
    rLo := hrLo
    sReq := fSReq
    sHost := hsHost
    sId := fSId
    sBind := hsBind
    sSplit := by
      rw [hknown] at hsplit
      rcases or_bit hsplit with r | r
      · rw [hearly] at r
        have q := mask_bit r
        rw [k2] at q
        exact .inl q
      · rw [hlate] at r
        have q := mask_bit r
        rw [k1, hlater, hc5] at q
        exact .inr q
    pcAt := fun i hi => by
      have a := cells_val (zero := zero) (pw := hdr.getD 75 zero) rfl lpc hpc i hi
      rwa [Nat.mul_zero, Nat.zero_add] at a
    pc0 := hpc0.trans h1
    pc1 := fPc1
    pc2 := fPc2
    pc3 := fPc3
    pc4 := (pcSame 2 (show 2 < 4 by decide) (show 2 < 4 by decide) : V (pc.getD 4 zero).id = V zero.id).trans h0
    pc5 := (pcSame 3 (show 3 < 4 by decide) (show 3 < 4 by decide) : V (pc.getD 5 zero).id = V zero.id).trans h0
    consts := fun i hi => by
      have a := hcw i hi
      have b := cwSame i (by rw [lcw]; exact hi) (by rw [← vs_length (V := V) kws, hkws, clen]; exact hi)
      rw [hkws] at b
      rw [h0] at a
      exact a.symm.trans b
    hFirst := hFirstP
    hLast := by rw [hhLast, h1] at hLastP; exact hLastP
    tplBlocks := ⟨tb1, tb4, tbLo, tbHi⟩
    tplPad := by
      have a := etplPad
      rw [hconstP] at a
      exact a
    tplPieces := tplP
    srvBlocks := ⟨sb1, sb4, sbLo, sbHi⟩
    srvPad := by
      have a := esrvPad
      rw [hconstP] at a
      exact a
    srvPieces := srvP
    satsPieces := satsP
    respPieces := respP
    idnBlocks := ⟨ib1, ib4, ibLo, ibHi⟩
    idnPad := by
      have a := eidnPad
      rw [hconstP] at a
      exact a
    idnPieces := idnP
    tplSponge := ⟨_, sp1A⟩
    srvSponge := ⟨_, sp2A⟩
    satsSponge := ⟨_, sp3A⟩
    respSponge := ⟨_, sp4A⟩
    tplDig := fTplDig
    srvDig := fSrvDig
    stmA := stmAP
    stmB := stmBP
    stmC := stmCP
    stmD := stmDP
    record := ⟨_, recA⟩
    count := ⟨by rw [k1] at cnt1; exact cnt1, by rw [toNat_lit hmaxCount (by decide)] at cnt2; exact cnt2⟩
    locAt := fun i hi => cells_val (zero := zero) hrespAdvAbs lloc hloc i hi
    tree := ⟨_, treeA, z3, mrootV⟩
    acc0 := acc0A
    read := ⟨_, _, headA, jsonA⟩
    eAt := fun i hi => cells_val (zero := zero) h0 le he i hi
    chal := ⟨chal.val V, echal, chalSame rfl⟩
    vwAt := fun i hi => by
      have a := cells_val (zero := zero) (pw := hdr.getD 81 zero) rfl lvw hvw i hi
      rwa [Nat.mul_zero, Nat.zero_add] at a
    vw8 := by rw [toNat_lit hc65536 (by decide)] at hv8; exact hv8
    vw9 := hv9.trans h0
    quoteA := quoteAP
    quoteB := quoteBP
    hex := ⟨_, hexA⟩
    words := ⟨(wordsSame rfl).symm.trans wordsA.1, wordsA.2⟩
    iwAt := ⟨iwLen, iwV⟩
    s1 := es1'
    s2 := es2'
    s3 := es3'
    s4 := es4'
    ident := Dg.ext (pk 0 id0 (by decide) hid0) (pk 1 id1 (by decide) hid1) (pk 2 id2 (by decide) hid2)
      (pk 3 id3 (by decide) hid3)
    nameKey := enk.trans (congrArg clampOpenDomain eraw)
    settled := fSet
    settledAsked := setA.2
    nameAsked := qName
    stmtAsked := qStmt }⟩

/-- The entry's region theorem, for the table whose entry contract is `webEntryC`. -/
theorem webEntry_region {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge) :
    RegionSatisfiesContract directoryWebChildBook sponge (webContracts sponge H (webEntryC sponge H Q)) webEntrySrc := by
  change RegionSatisfiesContract directoryWebChildBook sponge (webContracts sponge H (webEntryC sponge H Q))
    (SemM.regionC ridEntry "directory_web_child" 1 8 webEntryM)
  exact @regionSatisfiesContract_of_bwp .u64 directoryWebChildBook sponge (webContracts sponge H (webEntryC sponge H Q))
    ridEntry "directory_web_child" 1 8 webEntryM fun mem' a0 a1 cs hcs V es₁ _ _ hvc => by
    have hcfg : (dwAt 6).v V = dgAt cs 4 :=
      Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
    have hpre : (dwAt 2).v V = dgAt cs 0 :=
      Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
    refine (webEntryM_bwp (K := webContracts sponge H (webEntryC sponge H Q)) hs hp rfl rfl rfl rfl rfl rfl
      rfl rfl (by decide : 10 ≤ 11)).weaken ?_
    intro ret _ _ _ ⟨_, _, v, hv⟩
    show ∃ v : WebVals, WebEntryFacts sponge H Q mem' (dgAt cs 0) (dgAt cs 4) (V ret.id) v
    rw [← hcfg, ← hpre]
    exact ⟨v, hv⟩

/-- **An accepted run of the child establishes the entry's facts**, using the two closed facts about the book. -/
theorem directoryWebChild_facts {H : Comp} {Q : Asked} {sponge : SpongeRel}
    (hs : IsComp H Q sponge) (hp : Book.IsPerm keccakP12Perm sponge)
    (hUniq : checkUniqueRegionIds directoryWebChildBook = true)
    (hHas : HasPublicHttps directoryWebChildBook cWebWords)
    (mem : Heap)
    (r : SRec) (hder : BookSem directoryWebChildBook mem sponge r)
    (hreg : r.region = 0#64) (hst : r.status = 0#64) :
    ∃ v : WebVals, WebEntryFacts sponge H Q mem (dgAt r.carry 0) (dgAt r.carry 4) r.ret v :=
  directoryWebChild_run (webEntryC sponge H Q) hs hUniq hHas (webEntry_region hs hp) mem r hder hreg hst

#assert_std_axioms webEntryM_bwp webEntry_region directoryWebChild_facts

end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
