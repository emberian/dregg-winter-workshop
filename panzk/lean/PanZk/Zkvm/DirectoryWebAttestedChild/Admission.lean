-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.DirectoryWebAttestedChild.Contracts
import PanZk.Zkvm.DirectoryWebAttestedChild.Policy
import PanZk.WitnessedCall.QuorumSound

/-! # Policy and signature checks of the compiled receiver

This projection covers the account opening, the quorum call with the
actual base and the time comparison. It needs no interpretation of the
HTTP and JSON regions. It is deliberately independent of the larger
entry proof so a change to a reader does not invalidate the proof of
the signature checks.
-/

namespace PanZk.Zkvm.SolanaSquared.DirectoryWebChild

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryEditChild (keccakP12Perm mlDsaIsPerm_of_bookIsPerm)
open PanZk.Zkvm.SolanaSquared.PublicHttps (HasPublicHttps)
open PanZk.Zkvm.MlDsaBook (wd vs getD_vs bwp_cellsW bwp_sameL)
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.FpPcsLink (shifted)
open PanZk.WitnessedCall.Quorum (quorumContracts quorumBook_regions)
open PanZk.Zkvm.SolanaSquared.DirectoryWebAttested (Signed87 signedMessage)
set_option autoImplicit false
set_option maxRecDepth 8192

private theorem cells_lt {l : List (W .u64)} {zero : W .u64} {n : Nat} (b : Below l n) (hz : zero.id < n) (i : Nat) :
    (l.getD i zero).id < n := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp only [Option.getD_none]; exact hz
  | some u => simp only [Option.getD_some]; exact b u (List.mem_of_getElem? h)

private theorem cells_val {V : Nat → Word} {mem : Heap} {l : List (W .u64)} {zero pw : W .u64} {p : Word} {k m : Nat}
    (e : V pw.id = p) (len : l.length = 2 * m)
    (h : ∀ i, i < 2 * m → (vs V l).getD i 0#64 = if true then wd mem (V pw.id) (2 * k + i) else 0#64)
    (i : Nat) (hi : i < 2 * m) : V (l.getD i zero).id = wd mem p (2 * k + i) := by
  rw [← e, ← getD_vs (V := V) l zero (show i < l.length by rw [len]; exact hi)]
  exact h i hi

private theorem dw_wires {a : DW} {n : Nat} (h : a.Lt n) : ∀ w ∈ a.wires, w.id < n := by
  intro w hw
  simp only [DW.wires, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact h.a
  · exact h.b
  · exact h.c
  · exact h.d

private theorem below_wires4 {a b c d : DW} {n : Nat} (ha : a.Lt n) (hb : b.Lt n) (hc : c.Lt n) (hd : d.Lt n) :
    Below (a.wires ++ (b.wires ++ (c.wires ++ d.wires))) n := by
  intro w hw
  rcases List.mem_append.1 hw with h | hw
  · exact dw_wires ha w h
  rcases List.mem_append.1 hw with h | hw
  · exact dw_wires hb w h
  rcases List.mem_append.1 hw with h | hw
  · exact dw_wires hc w h
  · exact dw_wires hd w hw

/-- A callee's contract from the call's record. -/
private theorem call_at {book : SemBook} {K : BookContracts book} {mem : Heap} {C : RegionContract} {k : Nat}
    (hK : K k = C) {rg a0 a1 f r f' : Word} {cs : List Word} (hrg : rg = BitVec.ofNat 64 k)
    (hk : k < 18446744073709551616) (h : ContractCallOk K mem ⟨rg, a0, a1, f, r, f', 0#64, cs⟩) :
    C mem a0 a1 cs r := by
  have h' : K rg.toNat mem a0 a1 cs r := h rfl
  have e : rg.toNat = k := by
    rw [hrg, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hk
  rw [e, hK] at h'
  exact h'

local macro "passWebOp" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

def headerBlock (x : Nat → Word) (i : Nat) : Dg :=
  ⟨x (4*i), x (4*i+1), x (4*i+2), x (4*i+3)⟩

structure Admission (sponge : SpongeRel) (H : Comp) (Q : Asked) (mem : Heap) (pre cfg : Dg)
    (x : Nat → Word) : Prop where
  hdr : ∀ i, i < 112 → x i = wd mem 0#64 i
  preZero : pre = Dg.zero
  -- 1
  cfgVal : cfg = chain H [headerBlock x 0, headerBlock x 1, headerBlock x 2, headerBlock x 3]
  cfgChain : ChainIn H Q Dg.zero [headerBlock x 0, headerBlock x 1, headerBlock x 2, headerBlock x 3]
  authVal : headerBlock x 0 = chain H [headerBlock x 5, headerBlock x 6]
  authChain : ChainIn H Q Dg.zero [headerBlock x 5, headerBlock x 6]
  webChain : ChainIn H Q Dg.zero [headerBlock x 12, headerBlock x 13, headerBlock x 14, headerBlock x 15, headerBlock x 16, headerBlock x 4]
  dirVal : headerBlock x 5 = chain H [headerBlock x 7, headerBlock x 8, headerBlock x 9, headerBlock x 10, headerBlock x 11,
    chain H [headerBlock x 12, headerBlock x 13, headerBlock x 14, headerBlock x 15, headerBlock x 16, headerBlock x 4]]
  dirChain : ChainIn H Q Dg.zero [headerBlock x 7, headerBlock x 8, headerBlock x 9, headerBlock x 10, headerBlock x 11,
    chain H [headerBlock x 12, headerBlock x 13, headerBlock x 14, headerBlock x 15, headerBlock x 16, headerBlock x 4]]
  tTwo : 2 ≤ (x 48).toNat
  -- 2
  qEven : (x 68).getLsbD 0 = false
  qSmall : extractField64 32 32 (x 68) = 0#64
  rEven : (x 69).getLsbD 0 = false
  rSmall : extractField64 32 32 (x 69) = 0#64
  quorum : ∃ r, ranAt sponge 1#64 mem (x 49) (x 48) [x 68] r
  pins : ∀ i, i < 16 → wd mem (x 68) (2 * 154 + i) =
    ((headerBlock x 13).words ++ ((headerBlock x 14).words ++ ((headerBlock x 15).words ++ (headerBlock x 16).words))).getD i 0#64
  time : (x 50).toNat ≤ (x 88).toNat ∧ (x 88).toNat ≤ (x 51).toNat

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 8192 in
/-- **The entry establishes its facts.** -/
theorem admission_bwp {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}
    {H : Comp} {Q : Asked} {book : SemBook} {K : BookContracts book}
    (hs : IsComp H Q sponge) (hK1 : K 1 = ranAt sponge 1#64) (h10 : 10 ≤ n) :
    SemBWP mem sponge (ContractCallOk K mem) V g true n es webEntryM (fun _ _ _ =>
      ∃ x, Admission sponge H Q mem ((dwAt 2).v V) ((dwAt 6).v V) x) := by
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
  have xLt : ∀ i, (hdr.getD i zero).id < nH := cells_lt bhdr (by omega)
  have ex : ∀ i, i < 112 → V (hdr.getD i zero).id = wd mem 0#64 i := fun i hi => by
    have a := cells_val (zero := zero) h0 lhdr hhdr i hi
    rwa [Nat.mul_zero, Nat.zero_add] at a
  have b48 := xLt 48
  have b49 := xLt 49
  have b50 := xLt 50
  have b51 := xLt 51
  have b68 := xLt 68
  have b69 := xLt 69
  have b88 := xLt 88
  have bLt : ∀ m, nH ≤ m → ∀ i, (⟨hdr.getD (4 * i) zero, hdr.getD (4 * i + 1) zero, hdr.getD (4 * i + 2) zero,
      hdr.getD (4 * i + 3) zero⟩ : DW).Lt m := fun m hm i =>
    ⟨Nat.lt_of_lt_of_le (xLt _) hm, Nat.lt_of_lt_of_le (xLt _) hm, Nat.lt_of_lt_of_le (xLt _) hm,
      Nat.lt_of_lt_of_le (xLt _) hm⟩
  have hz : zero.id < nH := by omega
  have zLt : ∀ m, nH ≤ m → (⟨zero, zero, zero, zero⟩ : DW).Lt m := fun m hm =>
    let z := Nat.lt_of_lt_of_le hz hm
    ⟨z, z, z, z⟩
  have zv : (⟨zero, zero, zero, zero⟩ : DW).v V = Dg.zero := Dg.ext h0 h0 h0 h0
  -- 1. The pinned configuration and the policy in it.
  refine (chainM_bwp hs _ (zLt _ (Nat.le_refl _)) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> exact bLt _ (Nat.le_refl _) _)).step ?_
  intro cfgW _ _ _ ⟨_, cfgLt, cfgEq⟩
  refine (sameD_bwp cfgLt (hdw6.mono (by omega))).step ?_
  intro _ _ _ _ ⟨_, cfgSame⟩
  refine (sameD_bwp (hdw2.mono (by omega)) (zLt _ (by omega))).step ?_
  intro _ _ _ _ ⟨_, preSame⟩
  refine (chainM_bwp hs _ (zLt _ (by omega)) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> exact bLt _ (by omega) _)).step ?_
  intro authW _ _ _ ⟨_, authLt, authEq⟩
  refine (sameD_bwp authLt (bLt _ (by omega) 0)).step ?_
  intro _ _ _ _ ⟨_, authSame⟩
  refine (chainM_bwp hs _ (zLt _ (by omega)) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> exact bLt _ (by omega) _)).step ?_
  intro webCW _ _ _ ⟨_, webCLt, webCEq⟩
  refine (chainM_bwp hs _ (zLt _ (by omega)) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bLt _ (by omega) _
    · exact bLt _ (by omega) _
    · exact bLt _ (by omega) _
    · exact bLt _ (by omega) _
    · exact bLt _ (by omega) _
    · exact webCLt)).step ?_
  intro dirW _ _ _ ⟨_, dirLt, dirEq⟩
  refine (sameD_bwp dirLt (bLt _ (by omega) 5)).step ?_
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
  refine (bwp_sameL rfl pinsAt _ bpins (below_wires4 (bLt _ (by omega) 13) (bLt _ (by omega) 14)
    (bLt _ (by omega) 15) (bLt _ (by omega) 16))).step ?_
  intro _ _ _ _ ⟨_, pinsSame⟩
  iterate 58 passWebOp -- compute the endpoint and layout lengths
  mstep u6 tm1
  mstep u7 tm2
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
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
  refine ⟨fun i => V (hdr.getD i zero).id, {
    hdr := ex
    time := ⟨tm1, tm2⟩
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
    pins := fun i hi => (hpins i hi).symm.trans (pinsSame i (by rw [lpins]; exact hi) hi) }⟩


def admissionC (sp : SpongeRel) (H : Comp) (Q : Asked) : RegionContract := fun m _ _ cs _ =>
  ∃ x, Admission sp H Q m (dgAt cs 0) (dgAt cs 4) x

theorem admission_region {H : Comp} {Q : Asked} {sp : SpongeRel} (hs : IsComp H Q sp) :
    RegionSatisfiesContract directoryWebChildBook sp (webContracts sp H (admissionC sp H Q)) webEntrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ _ _ hvc
  have cfg : (dwAt 6).v V = dgAt cs 4 :=
    Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have pre : (dwAt 2).v V = dgAt cs 0 :=
    Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  refine (admission_bwp (K := webContracts sp H (admissionC sp H Q)) hs rfl
    (by decide : 10 ≤ 11)).weaken ?_
  intro ret _ _ _ h
  show ∃ x, Admission sp H Q mem (dgAt cs 0) (dgAt cs 4) x
  rwa [← cfg, ← pre]

/-- The successful compiled program made a quorum call over its own
configured seats. The checked signatures cover the exact 387-byte
statement with its required context. -/
theorem directoryWebChild_majority {H : Comp} {Q : Asked} {sp : SpongeRel}
    (hs : IsComp H Q sp) (hp : Book.IsPerm keccakP12Perm sp)
    (uniq : checkUniqueRegionIds directoryWebChildBook = true)
    (hb : HasPublicHttps directoryWebChildBook cWebWords)
    {m : Heap} {r : SRec} (hd : BookSem directoryWebChildBook m sp r)
    (hr : r.region = 0#64) (ok : r.status = 0#64) :
    ∃ x, Admission sp H Q m (dgAt r.carry 0) (dgAt r.carry 4) x ∧
      let arena := shifted m (x 68)
      let pol := arenaPolicy arena (x 49) (x 48) (x 50) (x 51)
      let stmt := arenaStatement arena
      pol.Ok ∧ stmt.length = 387 ∧ Signed87 pol stmt ∧
        signedMessage stmt = MlDsaBook.arrBytes arena 128#64 408 := by
  obtain ⟨x, a⟩ := directoryWebChild_run (admissionC sp H Q) hs uniq hb (admission_region hs) m r hd hr ok
  obtain ⟨ret, fi, fo, run⟩ := a.quorum
  let pr : PublicHttps.QuorumProofs sp (quorumContracts H Q 0) :=
    ⟨quorumContracts H Q, rfl, rfl, quorumBook_regions (mlDsaIsPerm_of_bookIsPerm hp) hs⟩
  have hq : quorumContracts H Q 0 (shifted m (x 68)) (x 49) (x 48) [] ret :=
    PublicHttps.quorumAt_sound hb pr
      (r := ⟨1#64, x 49, x 48, fi, ret, fo, 0#64, [x 68]⟩) run rfl rfl a.qEven
  obtain ⟨good, len, signed, message, _⟩ := policy_of_quorum a.tTwo (Nat.le_trans a.time.1 a.time.2) hq
  exact ⟨x, a, good, len, signed, message⟩

#assert_std_axioms admission_bwp admission_region directoryWebChild_majority
end PanZk.Zkvm.SolanaSquared.DirectoryWebChild
