-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredClosingSound
import PanZk.Zkvm.FrozenProgram

/-!
# Single-leg frozen-vault verifier book for `boundKey` programs

`boundLegBook` verifies a single child SemVM proof of ANY program shape `name ∈ l` under a
frozen account's `Closing.boundKey(chain H l, terms, asset)`, checks `Closing.Gains` (with
non-positive gains `(-paySol, -payTok)` and strictly positive drain `0 < paySol + payTok`)
and `Closing.Where (tx, account, inst, nonce, slot)`, and emits the 32-word `BoundLegStatement`
public interface (`StateAbi := ⟨12, 12⟩`):

* `pre` (4 words): `before` (current program commitment)
* `args` (12 words): `inst` (4), `account` (4), `vk` (4)
* `post` (4 words): `after` (next program commitment)
* `outs` (12 words): `[boundLegTag, nonce, tx.a, tx.b, tx.c, tx.d, slot, paySol, asset, payTok, 0, 0]`

Because `outs[0] = boundLegTag = 0x3130474c42515353#64` (`"SSQBLG01"`), any `VerifiedReceipt`
of `boundLegBook` is provably rejected by `SolanaLift.Vault.Clean.settle` checks 312–313
(`FrozenProgram.boundLegTag_disjoint_from_settle`) while being accepted by
`SolanaLift.Shown.EscapeItem.ProgramOut.leg_` (opcode 36).

`boundLegBook_run` proves that every accepting run of `boundLegBook` produces a `BoundLegRun`
satisfying `boundKey`, `Checked`, `Gains`, `Where`, positive drain bounds, and exact output
word layout; `boundLegWitness_yields_programStep` bridges directly into `FrozenProgram.ProgramStep`.
-/

namespace PanZk.Zkvm.FrozenProgram.BoundLegBook

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.TransparentMachine (machineBook ids IsMachine has_of)
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW Comp Asked ChainIn IsComp Native chain chainFrom readD allocD sameD hashD chainM dwAt keyDepth lim w64 recAt dgAt
  readD_bwp allocD_bwp sameD_bwp hashD_bwp chainM_bwp)
open PanZk.Zkvm.SolanaSquared.Fold
open PanZk.Zkvm.SolanaSquared.Closing
open PanZk.Zkvm.FrozenProgram

set_option autoImplicit false

/-! ## Region IDs and entry program -/

def blEntryId : Nat := 9
def blChainId : Nat := PanZk.Zkvm.SolanaSquared.Closing.chainId

/-- Allocate post-commitment hash record and the 12-word `BoundLegStatement` output tail. -/
def boundLegOutputsM (zero tagW nonce slot paySol asset payTok : W .u64) (after tx : DW) : SemM (W .u64) := do
  let postPtr ← allocD after
  let o11 ← consAllocW zero zero
  let o10 ← consAllocW zero o11.fromConsPtr
  let o9 ← consAllocW payTok o10.fromConsPtr
  let o8 ← consAllocW asset o9.fromConsPtr
  let o7 ← consAllocW paySol o8.fromConsPtr
  let o6 ← consAllocW slot o7.fromConsPtr
  let o5 ← consAllocW tx.d o6.fromConsPtr
  let o4 ← consAllocW tx.c o5.fromConsPtr
  let o3 ← consAllocW tx.b o4.fromConsPtr
  let o2 ← consAllocW tx.a o3.fromConsPtr
  let o1 ← consAllocW nonce o2.fromConsPtr
  let o0 ← consAllocW tagW o1.fromConsPtr
  let ret ← consAllocW postPtr.fromHashPtr o0.fromConsPtr
  pure ret.fromConsPtr

/-- Entry region (`id = 9`, `ncarry = 16`):
Carried wires: `before = dwAt 2`, `inst = dwAt 6`, `account = dwAt 10`, `vk = dwAt 14`.
Heap layout starting at cell `0`:
* `0..1`: `after : DW`
* `2..3`: `tx : DW`
* `4..5`: `names : DW` (`chain H l`)
* `6..7`: `terms : DW`
* `8`: `(nonce, slot)`
* `9`: `(paySol, asset)`
* `10`: `(payTok, _)`
* `11..12`: `takenM` descriptor `(base, idx)` and `(first, count)` -/
def boundLegEntryProg : SemM (W .u64) := do
  let before : DW := dwAt 2
  let inst : DW := dwAt 6
  let account : DW := dwAt 10
  let vk : DW := dwAt 14
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let after ← readD zero
  let p2 ← constW 2#64
  let tx ← readD p2
  let p4 ← constW 4#64
  let names ← readD p4
  let p6 ← constW 6#64
  let terms ← readD p6
  let p8 ← constW 8#64
  let ns ← consReadW p8.toConsPtr
  let p9 ← constW 9#64
  let pa ← consReadW p9.toConsPtr
  let p10 ← constW 10#64
  let pt ← consReadW p10.toConsPtr
  let nonce := ns.1
  let slot := ns.2
  let paySol := pa.1
  let asset := pa.2
  let payTok := pt.1
  -- 1. Recompute `boundKey(names, terms, asset)` and check it matches carried `vk`.
  let head ← constW 23#64
  let tail ← constW 19#64
  let vk' ← chainM ⟨head, asset, zero, zero⟩ ([names, terms] ++ List.replicate keyDepth ⟨tail, zero, zero, zero⟩)
  sameD vk' vk
  -- 2. Enforce strictly positive drain, `< lim` bounds, and `asset = 0 → payTok = 0`.
  let limW ← constW (BitVec.ofNat 64 lim)
  requireLtW paySol limW
  requireLtW payTok limW
  let sum ← paySol +w payTok
  let pos ← neZeroW sum
  requireW pos
  let isNat ← eqW asset zero
  let tokNz ← neZeroW payTok
  let badTok ← isNat &&w tokNz
  let tokOk ← ~w badTok
  requireW tokOk
  -- 3. Verify child SemVM proof of one shape `name ∈ l` under `names = chain H l`.
  let p11 ← constW 11#64
  let o ← takenM p11 names z
  -- 4. Check `Gains` on child out-record `o`: `before`, `after`, `terms`, `(-paySol, -payTok)`.
  let pre ← fourM (fun i => wordM o (nameWords + i)) preAt
  sameD pre before
  let post ← fourM (fun i => wordM o (nameWords + i)) settledAt
  sameD post after
  let args ← fourM (fun i => wordM o (nameWords + i)) instAt
  sameD args terms
  let g0 ← wordM o (nameWords + (outsAt + 1))
  let d0 ← zero -w paySol
  requireEqW g0 d0
  let g1 ← wordM o (nameWords + (outsAt + 2))
  let d1 ← zero -w payTok
  let g1Eq ← eqW g1 d1
  let g1Ok ← isNat ||w g1Eq
  requireW g1Ok
  -- 5. Check `Where` on child out-record `o`: `(tx, nonce, slot, account, inst)`.
  let wTx ← fourM (fun i => wordM o (nameWords + i)) (outsAt + 3)
  sameD wTx tx
  let wNonce ← wordM o (nameWords + (outsAt + 7))
  requireEqW wNonce nonce
  let wSlot ← wordM o (nameWords + (outsAt + 8))
  requireEqW wSlot slot
  let wKey ← fourM (fun i => wordM o (nameWords + i)) (outsAt + 9)
  sameD wKey account
  let wInst ← fourM (fun i => wordM o (nameWords + i)) (outsAt + 13)
  sameD wInst inst
  -- 6. Return `(allocD after).fromHashPtr` and the 12-word `BoundLegStatement` output tail.
  let tagW ← constW boundLegTag
  boundLegOutputsM zero tagW nonce slot paySol asset payTok after tx

def blEntrySrc : SemSrc := SemM.regionC blEntryId "ssq_bound_leg" 1 16 boundLegEntryProg
def blChainSrc : SemSrc := SemM.regionC blChainId "ssq_bound_chain" 1 8 (chainProg blChainId)

/-- Single-child frozen-vault verifier book for `boundKey` program legs. -/
def boundLegBook : SemBook where
  name := "bound_leg_escape_v1"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := machineBook.srcs ++ [blEntrySrc, blChainSrc]

/-- Public ABI: `12` argument words (`inst`, `account`, `vk`) and `12` output words
(`[boundLegTag, nonce, tx.a, tx.b, tx.c, tx.d, slot, paySol, asset, payTok, 0, 0]`). -/
def boundLegAbi : StateAbi := ⟨12, 12⟩

/-- Serialized state book bytes emitted for Rust proving and `wired_decider` / `BoundLegStatement`. -/
def boundLegStateBook : ByteArray := encodeStateBook boundLegBook boundLegAbi

/-! ## Soundness specification and proof -/

/-- Witness properties proved by an accepting run of `boundLegBook`. -/
structure BoundLegWitness (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : SemBookWP.Heap)
    (before inst account vk : Dg) (ret : Word)
    (after tx : Dg) (l : List Dg) (terms : Dg)
    (nonce slot paySol asset payTok base : Word) (name : Dg) (d1' : Word) : Prop where
  vkEq : vk = boundKey H (chain H l) terms asset
  lChain : ChainIn H Q Dg.zero l
  vkChain : ChainIn H Q (boundHead asset) (provenBlocks (chain H l) terms)
  solLt : paySol.toNat < lim
  tokLt : payTok.toNat < lim
  progress : 0 < paySol.toNat + payTok.toNat
  noTokIfNative : asset = 0#64 → payTok = 0#64
  memShape : name ∈ l
  checked : Checked CallOk mem base name
  gains : Gains (outOf mem base) before after terms (0#64 - paySol) d1'
  tokGain : asset ≠ 0#64 → d1' = 0#64 - payTok
  where_ : Where (outOf mem base) tx account inst nonce slot
  postRoot : recAt mem (mem ret).1 = after
  outs : (List.range 12).map (spineWord mem (mem ret).2) =
    [boundLegTag, nonce, tx.a, tx.b, tx.c, tx.d, slot, paySol, asset, payTok, 0#64, 0#64]

/-- Existential statement established by an accepting run of `boundLegBook`. -/
def BoundLegRun (H : Comp) (Q : Asked) (CallOk : SRec → Prop) (mem : SemBookWP.Heap)
    (before inst account vk : Dg) (ret : Word) : Prop :=
  ∃ after tx l terms nonce slot paySol asset payTok base name d1',
    BoundLegWitness H Q CallOk mem before inst account vk ret
      after tx l terms nonce slot paySol asset payTok base name d1'

section Sound

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

private theorem pay_sum_pos {a b : Word} (ha : a.toNat < lim) (hb : b.toNat < lim)
    (hne : a + b ≠ 0#64) : 0 < a.toNat + b.toNat := by
  have hsum : (a + b).toNat = a.toNat + b.toNat := toNat_add_small ha hb
  by_cases h0 : a.toNat + b.toNat = 0
  · exfalso
    apply hne
    apply BitVec.eq_of_toNat_eq
    rw [hsum, h0]; rfl
  · omega

theorem boundLegOutputsM_bwp {CallOk : SRec → Prop} {mem : SemBookWP.Heap} {V : Nat → Word}
    {g : W .mask} {n : Nat} {es : ESt}
    {zero tagW nonce slot paySol asset payTok : W .u64} {after tx : DW}
    (h0v : V zero.id = 0#64) (htv : V tagW.id = boundLegTag)
    (h0 : zero.id < n) (ht : tagW.id < n) (hno : nonce.id < n) (hsl : slot.id < n)
    (hps : paySol.id < n) (ha : asset.id < n) (hpt : payTok.id < n)
    (hAf : after.Lt n) (hTx : tx.Lt n) :
    SemBWP mem sponge CallOk V g true n es (boundLegOutputsM zero tagW nonce slot paySol asset payTok after tx)
      (fun ret _ _ =>
        recAt mem (mem (V ret.id)).1 = after.v V ∧
        (List.range 12).map (spineWord mem (mem (V ret.id)).2) =
          [boundLegTag, V nonce.id, (tx.v V).a, (tx.v V).b, (tx.v V).c, (tx.v V).d,
            V slot.id, V paySol.id, V asset.id, V payTok.id, 0#64, 0#64]) := by
  unfold boundLegOutputsM
  dsimp only [W.fromConsPtr, W.fromHashPtr]
  obtain ⟨_, _, _, _⟩ := hAf
  obtain ⟨_, _, _, _⟩ := hTx
  bfrag allocD_bwp (by dlt) with postPtr hpostPtr
  bstep o11 ho11; bstep o10 ho10; bstep o9 ho9; bstep o8 ho8
  bstep o7 ho7; bstep o6 ho6; bstep o5 ho5; bstep o4 ho4
  bstep o3 ho3; bstep o2 ho2; bstep o1 ho1; bstep o0 ho0
  bstep ret hret
  refine .pure fun _ _ _ => ⟨by rw [hret, hpostPtr], ?_⟩
  rw [hret]
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, spineWord, spinePtr,
    ho0, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, ho10, ho11, htv, h0v, DW.v]

set_option maxHeartbeats 1200000 in
theorem boundLegEntry_bwp (hs : IsComp H Q sponge) {book : SemBook} {mem : SemBookWP.Heap}
    {V : Nat → Word} {es : ESt} :
    SemBWP mem sponge (Known H Q book sponge mem) V ⟨2 + 16⟩ true (3 + 16) es boundLegEntryProg
      (fun r _ _ => BoundLegRun H Q (BookSem book mem sponge) mem
        ((dwAt 2).v V) ((dwAt 6).v V) ((dwAt 10).v V) ((dwAt 14).v V) (V r.id)) := by
  unfold boundLegEntryProg
  dsimp only [W.fromConsPtr, W.fromHashPtr, W.toConsPtr]
  bstep zero h0
  have zv : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := by
    simp only [DW.v, h0]; rfl
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro after _ _ _ ⟨_, lafter, hafter⟩
  have hafter := hafter rfl
  bstep p2 hp2
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro tx _ _ _ ⟨_, ltx, htx⟩
  have htx := htx rfl
  bstep p4 hp4
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro names _ _ _ ⟨_, lnames, hnames⟩
  have hnames := hnames rfl
  bstep p6 hp6
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro terms _ _ _ ⟨_, lterms, hterms⟩
  have hterms := hterms rfl
  bstep p8 hp8
  bstep ns hns
  bstep p9 hp9
  bstep pa hpa
  bstep p10 hp10
  bstep pt hpt
  bstep head hhead
  bstep tail htail
  obtain ⟨_, _, _, _⟩ := lafter
  obtain ⟨_, _, _, _⟩ := ltx
  obtain ⟨_, _, _, _⟩ := lnames
  obtain ⟨_, _, _, _⟩ := lterms
  refine SemBWP.step (chainM_bwp hs _ (by dlt) (List.forall_mem_append.2 ⟨by dall, fun y hy => by
    rw [List.eq_of_mem_replicate hy]; exact ⟨by wlt, by wlt, by wlt, by wlt⟩⟩)) ?_
  intro vk' _ _ _ ⟨_, lvk', hvk'⟩
  have hvk' := hvk' rfl
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, evk⟩
  have evk := evk rfl
  bstep limW hlimW
  bstep uSol hsolLt
  bstep uTok htokLt
  bstep sum hsum
  bstep pos hpos
  bstep uPos hposReq
  bstep isNat hisNat
  bstep tokNz htokNz
  bstep badTok hbadTok
  bstep tokOk htokOk
  bstep uTokOk htokReq
  bstep p11 hp11
  refine SemBWP.step (takenM_bwp (by wlt) (by dlt) (by dlt) zv) ?_
  intro o _ _ _ ⟨_, ho, l, base, name, hnamesEq, hlChain, hmem, hchk, hS⟩
  refine SemBWP.step (fourM_bwp (by omega) nameWords preAt) ?_
  intro pre _ _ _ ⟨_, _, hpre⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, epre⟩
  have epre := epre rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords settledAt) ?_
  intro post _ _ _ ⟨_, _, hpost⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, epost⟩
  have epost := epost rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords instAt) ?_
  intro args _ _ _ ⟨_, _, hargs⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, eargs⟩
  have eargs := eargs rfl
  bfrag wordM_bwp (by omega) _ with g0 hg0
  bstep d0 hd0
  bstep uG0 eg0
  bfrag wordM_bwp (by omega) _ with g1 hg1
  bstep d1 hd1
  bstep g1Eq hg1Eq
  bstep g1Ok hg1Ok
  bstep uG1 eg1Req
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 3)) ?_
  intro wTx _ _ _ ⟨_, _, hwTx⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, ewTx⟩
  have ewTx := ewTx rfl
  bfrag wordM_bwp (by omega) _ with wNonce hwNonce
  bstep uWn ewNonce
  bfrag wordM_bwp (by omega) _ with wSlot hwSlot
  bstep uWs ewSlot
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 9)) ?_
  intro wKey _ _ _ ⟨_, _, hwKey⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, ewKey⟩
  have ewKey := ewKey rfl
  refine SemBWP.step (fourM_bwp (by omega) nameWords (outsAt + 13)) ?_
  intro wInst _ _ _ ⟨_, _, hwInst⟩
  refine SemBWP.step (sameD_bwp (by dlt) (by dlt)) ?_
  intro _ _ _ _ ⟨_, ewInst⟩
  have ewInst := ewInst rfl
  bstep tagW htagW
  refine (boundLegOutputsM_bwp h0 htagW (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by wlt) (by dlt) (by dlt)).weaken ?_
  intro ret _ _ _ ⟨hpostOut, houtsOut⟩
  have hlimVal : (V limW.id).toNat = lim := by rw [hlimW]; decide
  have hSolLt : (V pa.1.id).toNat < lim := by rw [← hlimVal]; exact hsolLt
  have hTokLt : (V pt.1.id).toNat < lim := by rw [← hlimVal]; exact htokLt
  have hProg : 0 < (V pa.1.id).toNat + (V pt.1.id).toNat := by
    have hnz : V sum.id ≠ 0#64 := by
      have hp0 : (V pos.id).getLsbD 0 = true := hposReq
      rw [hpos, maskOf_getLsbD_zero] at hp0
      exact of_decide_eq_true hp0
    rw [hsum] at hnz
    exact pay_sum_pos hSolLt hTokLt hnz
  have hNoTok : V pa.2.id = 0#64 → V pt.1.id = 0#64 := by
    intro hA0
    by_cases hTokEq : V pt.1.id = 0#64
    · exact hTokEq
    · exfalso
      have hBad : (V badTok.id).getLsbD 0 = true := by
        rw [hbadTok, BitVec.getLsbD_and, hisNat, htokNz, h0, maskOf_getLsbD_zero, maskOf_getLsbD_zero]
        simp [hA0, hTokEq]
      have hOk : (V tokOk.id).getLsbD 0 = true := htokReq
      rw [htokOk, BitVec.getLsbD_not, hBad] at hOk
      contradiction
  have hTokGain : V pa.2.id ≠ 0#64 → outOf mem base (nameWords + (outsAt + 2)) = 0#64 - V pt.1.id := by
    intro hANe
    have hOk : (V g1Ok.id).getLsbD 0 = true := eg1Req
    rw [hg1Ok, BitVec.getLsbD_or, hisNat, hg1Eq, h0, maskOf_getLsbD_zero, maskOf_getLsbD_zero] at hOk
    rcases Bool.or_eq_true_iff.1 hOk with hNat | hEq
    · exact absurd (of_decide_eq_true hNat) hANe
    · have he := of_decide_eq_true hEq
      rw [← hS, ← hg1, he, hd1, h0]
  have hHeadV : DW.v V ⟨head, pa.2, zero, zero⟩ = boundHead (V pa.2.id) := by
    simp only [DW.v, boundHead, hhead, h0]
  have hTailV : DW.v V ⟨tail, zero, zero, zero⟩ = provenTail := by
    simp only [DW.v, provenTail, htail, h0]
  rw [List.map_append, List.map_replicate, hHeadV, hTailV] at hvk'
  simp only [List.map_cons, List.map_nil] at hvk'
  rw [← hnamesEq] at hvk'
  refine ⟨after.v V, tx.v V, l, terms.v V, V ns.1.id, V ns.2.id, V pa.1.id, V pa.2.id,
    V pt.1.id, base, name, outOf mem base (nameWords + (outsAt + 2)), ?_⟩
  refine {
    vkEq := evk.symm.trans hvk'.1
    lChain := hlChain
    vkChain := hvk'.2
    solLt := hSolLt
    tokLt := hTokLt
    progress := hProg
    noTokIfNative := hNoTok
    memShape := List.mem_of_getElem? hmem
    checked := hchk
    gains := {
      before := by rw [← hS]; exact hpre.symm.trans epre
      after := by rw [← hS]; exact hpost.symm.trans epost
      terms := by rw [← hS]; exact hargs.symm.trans eargs
      lamports := by rw [← hS, ← hg0, eg0, hd0, h0]
      amount := rfl
    }
    tokGain := hTokGain
    where_ := {
      tx := by rw [← hS]; exact hwTx.symm.trans ewTx
      nonce := by rw [← hS, ← hwNonce, ewNonce]
      slot := by rw [← hS, ← hwSlot, ewSlot]
      key := by rw [← hS]; exact hwKey.symm.trans ewKey
      inst := by rw [← hS]; exact hwInst.symm.trans ewInst
    }
    postRoot := hpostOut
    outs := houtsOut
  }

/-! ## Whole-book soundness -/

theorem blEntrySrc_id : blEntrySrc.regionId = blEntryId := regionC_id ..
theorem blChainSrc_id : blChainSrc.regionId = blChainId := regionC_id ..

theorem boundLegBook_ids : boundLegBook.srcs.map (·.regionId) = List.range 11 := by
  show (machineBook.srcs ++ _).map (·.regionId) = _
  rw [List.map_append, ids]
  simp only [List.map_cons, List.map_nil, blEntrySrc_id, blChainSrc_id]
  decide

/-- The verifier embedded in `boundLegBook` is the canonical `TransparentMachine` verifier. -/
theorem boundLegBook_is : IsMachine boundLegBook := by
  have key := has_of boundLegBook 11 (by decide) boundLegBook_ids
  exact ⟨key 0 _ rfl, key 1 _ rfl, key 2 _ rfl, key 3 _ rfl, key 4 _ rfl, key 5 _ rfl, key 6 _ rfl, key 7 _ rfl, key 8 _ rfl⟩

theorem boundLegBook_small : ∀ src ∈ boundLegBook.srcs, src.regionId < 2 ^ 64 := fun s hm => by
  have := List.mem_map_of_mem (f := (·.regionId)) hm
  rw [boundLegBook_ids, List.mem_range] at this
  exact Nat.lt_trans this (by decide)

theorem boundLegBook_cases {src : SemSrc} (h : src ∈ boundLegBook.srcs) :
    src.regionId < blEntryId ∨ src = blEntrySrc ∨ src = blChainSrc := by
  rcases List.mem_append.1 (show src ∈ machineBook.srcs ++ _ from h) with m | m
  · have := List.mem_map_of_mem (f := (·.regionId)) m
    rw [ids] at this
    refine .inl ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    unfold blEntryId; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    exact .inr m

/-- Every derived record in `boundLegBook` satisfies `Closing.Known` (its chain region meets `Chained`). -/
theorem boundLegBook_known (hs : IsComp H Q sponge) (mem : SemBookWP.Heap) (r : SRec)
    (hder : BookSem boundLegBook mem sponge r) :
    Known H Q boundLegBook sponge mem r := by
  have hlt10 : blEntryId < PanZk.Zkvm.SolanaSquared.Closing.chainId := by decide
  have hchSmall : blChainId < 2 ^ 64 := by decide
  refine ⟨hder, records_meet _ boundLegBook_small _ mem (fun src hsrc a0 a1 fuelIn cs rs hcs hst hlog => ?_) r hder⟩
  rcases boundLegBook_cases hsrc with low | rfl | rfl
  · rw [contracts_low (Nat.lt_trans low hlt10)]; trivial
  · rw [blEntrySrc_id, contracts_low hlt10]; trivial
  · have c := chain_region (chain := blChainId) hs boundLegBook hchSmall mem a0 a1 fuelIn cs rs hcs hst fun qr m =>
      ⟨(hlog qr m).1, fun c e st => by
        have h := ((hlog qr m).2 c e).2 st
        unfold foldContracts
        split
        · rename_i q
          rw [q, show blChainId = PanZk.Zkvm.SolanaSquared.Closing.chainId from rfl, contracts_chain] at h
          exact h
        · trivial⟩
    have own : foldContracts H Q boundLegBook blChainId blChainId = Chained H Q := by
      unfold foldContracts; rw [ite_eq_left rfl]
    rw [regionC_id, own] at c
    rw [blChainSrc_id, show blChainId = PanZk.Zkvm.SolanaSquared.Closing.chainId from rfl, contracts_chain]
    exact c

/-- **Whole-book soundness**: any derived status-0 run of `boundLegBook`'s entry region establishes
`BoundLegRun` over its carried `(before, inst, account, vk)` and return pointer `r.ret`. -/
theorem boundLegBook_run (hs : IsComp H Q sponge) (mem : SemBookWP.Heap) (r : SRec)
    (hder : BookSem boundLegBook mem sponge r)
    (hreg : r.region = BitVec.ofNat 64 blEntryId) (hst : r.status = 0#64) :
    BoundLegRun H Q (BookSem boundLegBook mem sponge) mem
      (dgAt r.carry 0) (dgAt r.carry 4) (dgAt r.carry 8) (dgAt r.carry 12) r.ret := by
  cases hder with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hid, hclen, rs, hret, _, hstatus, hfilt, hlogOk⟩ := hruns
    have hz : src.regionId = blEntryId := by
      have e := congrArg BitVec.toNat (hid.trans hreg)
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (boundLegBook_small src hsrc), Nat.mod_eq_of_lt (by decide)] at e
    have hmlen : machineBook.srcs.length = blEntryId := by
      have := congrArg List.length ids; simp only [List.length_map] at this; exact this
    have hget : boundLegBook.srcs[blEntryId]? = some blEntrySrc := by
      show (machineBook.srcs ++ [blEntrySrc, blChainSrc])[blEntryId]? = some blEntrySrc
      rw [List.getElem?_append_right (by omega), hmlen, Nat.sub_self]; rfl
    have hsrc' : src = blEntrySrc := has_of boundLegBook 11 (by decide) boundLegBook_ids blEntryId blEntrySrc hget src hsrc (by rw [hz])
    subst hsrc'
    have hlog : ∀ qr ∈ (evalSrc blEntrySrc r.arg0 r.arg1 r.fuelIn r.carry rs).log,
        EnvLogOk mem sponge (Known H Q boundLegBook sponge mem) qr :=
      fun qr hqr => ⟨hlogOk qr hqr, fun c hc =>
        boundLegBook_known hs mem c (hcalls c (by rw [← hfilt]; exact List.mem_filterMap.mpr ⟨qr, hqr, hc⟩))⟩
    have key := meets_of_bwp (P := fun _ _ cs ret => BoundLegRun H Q (BookSem boundLegBook mem sponge) mem
        (dgAt cs 0) (dgAt cs 4) (dgAt cs 8) (dgAt cs 12) ret)
      blEntryId "ssq_bound_leg" 1 16 boundLegEntryProg (fun _ _ cs _ V _ _ _ hv => by
        have at_ : ∀ j (_ : j + 3 < 16), DW.v V (dwAt (2 + j)) = dgAt cs j := fun j hj =>
          Dg.ext (hv j (by omega)) (hv (j + 1) (by omega)) (hv (j + 2) (by omega)) (hv (j + 3) (by omega))
        rw [← at_ 0 (by decide), ← at_ 4 (by decide), ← at_ 8 (by decide), ← at_ 12 (by decide)]
        exact boundLegEntry_bwp hs)
      r.arg0 r.arg1 r.fuelIn r.carry rs hclen (hstatus.trans hst) hlog
    rw [← hret]
    exact key

/-- **Bridge into `FrozenProgram.ProgramStep`**: any `BoundLegWitness` whose child proof verification
satisfies `Says` and whose `tx` is authorized by `BoundTx` yields a `FrozenProgram.ProgramStep`
directly (and its emitted word 20 is `boundLegTag`, provably rejected by `Clean.settle`). -/
theorem boundLegWitness_yields_programStep {M : Type} {N : Native M}
    {Says : Dg → (Nat → Word) → Prop} {signed : Dg → Prop}
    {CallOk : SRec → Prop} {mem : SemBookWP.Heap}
    {before inst account vk root mint after tx terms name : Dg}
    {l : List Dg} {dec ret nonce slot paySol asset payTok base d1' : Word}
    (sound : ∀ b n, Checked CallOk mem b n → Says n (outOf mem b))
    (w : BoundLegWitness H Q CallOk mem before inst account vk ret
      after tx l terms nonce slot paySol asset payTok base name d1')
    {to : Dg}
    (btx : BoundTx H Q N inst signed root account mint dec to paySol.toNat payTok.toNat tx) :
    ProgramStep H Q N Says signed inst root account terms mint dec l asset
      ⟨before, after, tx, to, nonce, slot, paySol.toNat, payTok.toNat⟩ := by
  refine ⟨w.progress, w.solLt, w.tokLt, ?_, btx, name, w.memShape, outOf mem base, d1',
    sound base name w.checked, ?_, ?_, w.where_⟩
  · intro ha
    rw [w.noTokIfNative ha]; rfl
  · simpa [w64, BitVec.ofNat_toNat] using w.gains
  · intro ha
    simpa [w64, BitVec.ofNat_toNat] using w.tokGain ha

/-- Negative regression: word 0 of `boundLegBook`'s emitted output list (statement word 20) can
never pass `SolanaLift.Vault.Clean.settle` checks 312–313. -/
#tooth tooth_bound_leg_book_output_rejected_by_settle :
    ∀ {H : Comp} {Q : Asked} {CallOk : SRec → Prop} {mem : SemBookWP.Heap}
      {before inst account vk : Dg} {ret : Word},
      BoundLegRun H Q CallOk mem before inst account vk ret →
      spineWord mem (mem ret).2 0 >>> 32 ≠ 0#64 ∧
      (spineWord mem (mem ret).2 0 &&& 0xffffffff#64).toNat > 2048 := by
  intro H Q CallOk mem before inst account vk ret run
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, w⟩ := run
  have h0 : spineWord mem (mem ret).2 0 = boundLegTag := by
    have h := congrArg List.head? w.outs
    simpa [List.range, List.range.loop] using h
  rw [h0]
  exact boundLegTag_disjoint_from_settle

end Sound

#assert_std_axioms boundLegEntryProg boundLegBook boundLegAbi boundLegStateBook
  boundLegEntry_bwp boundLegBook_ids boundLegBook_is boundLegBook_known boundLegBook_run
  boundLegWitness_yields_programStep tooth_bound_leg_book_output_rejected_by_settle

end PanZk.Zkvm.FrozenProgram.BoundLegBook
