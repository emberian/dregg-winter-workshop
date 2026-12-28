-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.AgentFulfilBookFacts
import PanZk.Zkvm.AgentFulfilBookBound
import PanZk.Zkvm.MlDsaBook.ShakeBridge

/-! # The request fields in the formatted quorum message

The message includes a 21-byte context prefix. The server ID, template
and seat-key commitment each cross word boundaries. -/

namespace PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.MlDsaBook
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Sovereign.Book

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option Elab.async false

open PanZk.Zkvm.ProofFission.Book (valN Below)
open PanZk.Zkvm.FpPcsLink (shifted)
variable {sp : SpongeRel}

private theorem wordByte_valN (ws : List Word) (i : Nat) (hi : i < 8 * ws.length) :
    wordByte (ws.getD (i / 8) 0#64) (i % 8) = UInt8.ofNat (valN ws / 2 ^ (8 * i)) := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    by_cases h8 : i < 8
    · have hq : i / 8 = 0 := Nat.div_eq_of_lt h8
      have hm : i % 8 = i := Nat.mod_eq_of_lt h8
      rw [hq, hm, List.getD_cons_zero]
      unfold wordByte valN
      rw [Nat.shiftRight_eq_div_pow]
      have hdiv : (w.toNat + 2 ^ 64 * valN ws) / 2 ^ (8 * i) =
          w.toNat / 2 ^ (8 * i) + 2 ^ (64 - 8 * i) * valN ws := by
        have hpow : 2 ^ 64 = 2 ^ (8 * i) * 2 ^ (64 - 8 * i) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
      rw [hdiv]
      have hmod256 : (w.toNat / 2 ^ (8 * i) + 2 ^ (64 - 8 * i) * valN ws) % 256 =
          (w.toNat / 2 ^ (8 * i)) % 256 := by
        have h256 : 2 ^ (64 - 8 * i) = 256 * 2 ^ (56 - 8 * i) := by
          rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_add]; congr 1; omega
        rw [h256, Nat.mul_assoc, Nat.add_mul_mod_self_left]
      apply UInt8.toNat_inj.mp; simp [hmod256]
    · have hq : i / 8 = (i - 8) / 8 + 1 := by omega
      have hm : i % 8 = (i - 8) % 8 := by omega
      rw [hq, hm, List.getD_cons_succ, ih (i - 8) (by simp at hi; omega)]
      rw [show valN (w :: ws) = w.toNat + 2 ^ 64 * valN ws from rfl]
      have hpow : 2 ^ (8 * i) = 2 ^ 64 * 2 ^ (8 * (i - 8)) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64),
        Nat.div_eq_of_lt w.isLt, Nat.zero_add]

/-- A field starting inside a word, as in all three pinned digests. -/
theorem stmtField_bwp {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
    {V : Nat → Word} {g : W .mask} {gVal : Bool}
    {m : List U} (offset : Nat) {n : Nat} {es : ESt}
    (hm : Below m n) (hmlen : m.length = 52) (hoff : 21 + offset + 32 ≤ 408)
    (inside : (21 + offset) % 8 ≠ 0) :
    SemBWP mem sponge CallOk V g gVal n es (stmtField m offset) (fun out n' _ =>
      n ≤ n' ∧ Below out n' ∧ out.length = 4 ∧
      ∀ i, i < 32 →
        wordByte ((vs V out).getD (i / 8) 0#64) (i % 8) =
          wordByte ((vs V m).getD ((21 + offset + i) / 8) 0#64) ((21 + offset + i) % 8)) := by
  unfold stmtField
  dsimp only
  let first := (21 + offset) / 8
  let rem := (21 + offset) % 8
  let bits := 8 * rem
  have hfirstLe : first + 5 ≤ 52 := by omega
  have hwLen : ((m.drop first).take 5).length = 5 := by simp [hmlen]; omega
  have hwBelow : Below ((m.drop first).take 5) n := fun u hu =>
    hm u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  have hwGet : ∀ j, j < 5 → (vs V ((m.drop first).take 5)).getD j 0#64 = (vs V m).getD (first + j) 0#64 := fun j hj => by
    simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]
  have hbitsNe : (8 * ((21 + offset) % 8) == 0) = false := by
    have ne : 8 * ((21 + offset) % 8) ≠ 0 := by omega
    simpa using ne
  rw [ite_eq_right (by rw [hbitsNe]; decide)]
  refine (bwp_shiftL (k := bits) (by omega) ((m.drop first).take 5) hwBelow).step ?_
  intro x _ _ _ ⟨hle, bx, hxLen, hval⟩
  refine .pure fun _ _ _ => ⟨hle, fun u hu => bx u (List.mem_of_mem_take hu),
    by simp [hxLen, hwLen], fun i hi => ?_⟩
  have hq4 : i / 8 < 4 := by omega
  have htk : (vs V (x.take 4)).getD (i / 8) 0#64 = (vs V x).getD (i / 8) 0#64 := by
    simp [vs, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hq4]
  rw [htk, wordByte_valN (vs V x) i (by simp [vs, hxLen, hwLen]; omega), hval,
    Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hidx : bits + 8 * i = 8 * (rem + i) := by omega
  rw [hidx, ← wordByte_valN (vs V ((m.drop first).take 5)) (rem + i) (by simp [vs]; omega),
    hwGet ((rem + i) / 8) (by omega)]
  have hqEq : first + (rem + i) / 8 = (21 + offset + i) / 8 := by omega
  have hmEq : (rem + i) % 8 = (21 + offset + i) % 8 := by omega
  rw [hqEq, hmEq]

private theorem arrBytes_slice_eq {mem : Heap} {qBase : Word} {w : List Word} (offset : Nat)
    (hoff : 21 + offset + 32 ≤ 408)
    (hmatch : ∀ i, i < 32 →
      wordByte (w.getD (i / 8) 0#64) (i % 8) =
        wordByte (wd mem (qBase + 128#64) ((21 + offset + i) / 8)) ((21 + offset + i) % 8)) :
    ((arrBytes mem (qBase + 128#64) 408).drop (21 + offset)).take 32 =
      (List.range 32).map fun i => wordByte (w.getD (i / 8) 0#64) (i % 8) := by
  apply List.ext_getElem (by simp [arrBytes]; omega)
  intro i hi1 hi2
  have hi32 : i < 32 := by simpa using hi2
  simp only [List.getElem_take, List.getElem_drop, arrBytes, List.getElem_map, List.getElem_range]
  exact (hmatch i hi32).symm


def blockBytes (d : Dg) : List UInt8 :=
  (List.range 32).map fun i => wordByte (d.words.getD (i / 8) 0#64) (i % 8)

def fieldsC : RegionContract := fun mem _ _ _ _ =>
  let msg := arrBytes (shifted mem (cellD mem cFulfil).a) 128#64 408
  (msg.drop 115).take 32 = blockBytes (cellD mem (cCall 2)) ∧
  (msg.drop 147).take 32 = blockBytes (cellD mem (cCall 3)) ∧
  (msg.drop 275).take 32 = blockBytes (cellD mem (cCall 1))

private theorem belowDW {x : DW} {n : Nat} (h : x.Lt n) : Below x.wires n :=
  .cons h.a (.cons h.b (.cons h.c (.cons h.d .nil)))

/-- Retain the monotone wire bound through an operation whose result
does not occur in the return value. The caller still needs a successful run. -/
local macro "passOp" : tactic => `(tactic| (
  refine SemBWP.step (P := fun _ _ _ => True) ⟨fun _ _ _ _ _ _ => True.intro⟩ ?_
  intro _ _ _ _ _))

/-- Keep the four bounds together when opening all the blocks of the agent. -/
local macro "openBlock" o:ident b:ident h:ident : tactic => `(tactic| (
  refine (cellM_bwp _).step ?_
  intro $o _ _ _ ⟨_, $b, $h⟩
  replace $h := $h rfl))

theorem fields_region (K : BookContracts book) (h : K ridEntry = fieldsC) :
    RegionSatisfiesContract book sp K entrySrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  rw [h]
  clear hvc hcs
  unfold entryProg
  simp only [show cellM = Sovereign.Book.cellM from rfl, lit]
  iterate 45 passOp -- openings
  iterate 14 passOp -- deletion
  iterate 29 passOp -- payout and transaction
  passOp -- request tag
  openBlock pins bp hp
  openBlock server bs hs
  openBlock template bt ht
  iterate 14 passOp -- request and path
  openBlock ful bful eful
  iterate 8 passOp -- quorum
  refine (bwp_cellsW bful.a 26 128 (by omega)).step ?_
  intro m _ _ _ ⟨_, bm, hmLen, hmVal⟩
  iterate 8 passOp -- context and group
  refine (stmtField_bwp 94 (Below.mono' bm (by omega)) hmLen (by decide) (by decide)).step ?_
  intro sf94 _ _ _ ⟨_, b94, l94, h94⟩
  refine (bwp_sameL rfl _ _ (belowDW (DW.Lt.mono bs (by omega))) b94).step ?_
  intro _ _ _ _ ⟨_, eq94⟩
  refine (stmtField_bwp 126 (Below.mono' bm (by omega)) hmLen (by decide) (by decide)).step ?_
  intro sf126 _ _ _ ⟨_, b126, l126, h126⟩
  refine (bwp_sameL rfl _ _ (belowDW (DW.Lt.mono bt (by omega))) b126).step ?_
  intro _ _ _ _ ⟨_, eq126⟩
  refine (stmtField_bwp 254 (Below.mono' bm (by omega)) hmLen (by decide) (by decide)).step ?_
  intro sf254 _ _ _ ⟨_, b254, l254, h254⟩
  refine (bwp_sameL rfl _ _ (belowDW (DW.Lt.mono bp (by omega))) b254).step ?_
  intro _ _ _ _ ⟨_, eq254⟩
  refine ⟨fun _ _ _ _ _ _ => ?_⟩
  have hmWd : ∀ j, j < 52 → (vs V m).getD j 0#64 = wd mem ((cellD mem cFulfil).a + 128#64) j := fun j hj => by
    have hg := hmVal j hj
    rw [ite_eq_left rfl, show V ful.a.id = (cellD mem cFulfil).a from congrArg Dg.a eful] at hg
    rw [show (128#64 : Word) = w64 128 from rfl, wd_shift]
    exact hg
  have hFieldEq : ∀ (d : DW) (sf : List U) (off : Nat), 21 + off + 32 ≤ 408 → sf.length = 4 →
      (∀ i, i < 32 → wordByte ((vs V sf).getD (i / 8) 0#64) (i % 8) =
        wordByte ((vs V m).getD ((21 + off + i) / 8) 0#64) ((21 + off + i) % 8)) →
      (∀ j, j < d.wires.length → j < sf.length → (vs V d.wires).getD j 0#64 = (vs V sf).getD j 0#64) →
      ((arrBytes mem ((cellD mem cFulfil).a + 128#64) 408).drop (21 + off)).take 32 = blockBytes (d.v V) := by
    intro d sf off hoff hlen hsf hsm
    rw [arrBytes_slice_eq (w := vs V d.wires) off hoff fun i hi => by
      rw [hsm (i / 8) (by simp [DW.wires]; omega) (by omega), hsf i hi, hmWd _ (by omega)]]
    unfold blockBytes
    apply List.map_congr_left fun i hi => ?_
    have hi32 : i < 32 := List.mem_range.1 hi
    have hq : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    rcases hq with hq | hq | hq | hq <;> simp [hq, vs, DW.wires, DW.v, Dg.words]
  unfold fieldsC
  have moved : arrBytes (shifted mem (cellD mem cFulfil).a) 128#64 408 =
      arrBytes mem ((cellD mem cFulfil).a + 128#64) 408 := by
    simp only [arrBytes, wd, shifted, BitVec.add_assoc]
  rw [moved, ← hs, ← ht, ← hp]
  exact ⟨hFieldEq server sf94 94 (by decide) l94 h94 eq94,
    hFieldEq template sf126 126 (by decide) l126 h126 eq126,
    hFieldEq pins sf254 254 (by decide) l254 h254 eq254⟩

theorem fields_of_run {mem : Heap} {r : SRec}
    (run : BookSem book mem sp r) (hr : r.region = 0#64) (ok : r.status = 0#64) :
    fieldsC mem r.arg0 r.arg1 r.carry r.ret := by
  let K : BookContracts book := fun i =>
    if i = 0 then fieldsC else fun _ _ _ _ _ => True
  have all : ∀ src ∈ book.srcs, RegionSatisfiesContract book sp K src := by
    intro src hm
    by_cases h : src.regionId = 0
    · have he : entrySrc ∈ book.srcs :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))
      have eq := uniqueRegionIds_eq_of_bv agentFulfil_unique src hm entrySrc he
        (by rw [h, entrySrc, PublicHttps.regionC_id]; rfl)
      rw [eq]
      exact fields_region K rfl
    · intro m a b fuel cs rs hc status env
      simp only [K, ite_eq_right h]
  have result := prove_sembook_all_records book (uniqueRegionIds_lt agentFulfil_unique)
    sp K all mem r run ok
  rw [hr] at result
  exact result

#assert_std_axioms stmtField_bwp fields_region fields_of_run
end PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook
