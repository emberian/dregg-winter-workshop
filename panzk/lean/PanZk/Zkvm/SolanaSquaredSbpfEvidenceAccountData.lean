-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountColumn
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceCommon

/-! Region 28. A successful chain of blocks gives the successive sponge states
and a final pair in the heap. Each count is taken on the original cells. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (Below)
open PanZk.Zkvm.MlDsaBook (vs)

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

def movedSpec (seven : Bool) (spill : Word) : List Word → List Word × Word
  | [] => ([], spill)
  | x :: xs =>
    let up := if seven then x <<< 56 else x <<< 16
    let over := if seven then x >>> 8 else x >>> 48
    let tail := movedSpec seven over xs
    ((up ^^^ spill) :: tail.1, tail.2)

theorem bwp_moved {seven : W .mask} : ∀ (xs : Words) {spill : Wire} {n : Nat} {es : ESt},
    seven.id < n → spill.id < n → Below xs n →
    SemBWP mem sponge CallOk V g gVal n es (moved seven spill xs)
      (fun r n' _ => n ≤ n' ∧ Below r.1 n' ∧ r.2.id < n' ∧ r.1.length = xs.length ∧
        (vs V r.1, V r.2.id) = movedSpec ((V seven.id).getLsbD 0) (V spill.id) (vs V xs))
  | [], _, _, _, _, h, _ => .pure fun _ _ _ => ⟨Nat.le_refl _, .nil, h, rfl, rfl⟩
  | x :: xs, spill, n, es, h7, hs, b => by
    have hx := b.head
    unfold moved
    bstep a ea
    bstep b' eb
    bstep up eu
    bstep d ed
    bstep e ee
    bstep over eo
    refine (bwp_moved xs (by omega) (by omega) (b.tail.mono (by omega))).step ?_
    intro ⟨l,s⟩ _ _ _ ⟨_, bl, bs, len, eq⟩
    dsimp only at bl bs len eq ⊢
    bone (wp_xorW (by wlt) (by wlt)) with w ew
    refine .pure fun _ _ _ => ⟨by omega, .cons (by omega) (bl.mono (by omega)),
      by dsimp only; omega, congrArg Nat.succ len, ?_⟩
    change (V w.id :: vs V l, V s.id) = movedSpec _ _ (V x.id :: vs V xs)
    have lval := congrArg Prod.fst eq
    have rval := congrArg Prod.snd eq
    dsimp only at lval rval
    rw [ew, eu, ea, eb, movedSpec, lval, rval, eo, ed, ee]
    rfl

def dataFinish (mem : Heap) (st : List Word) (count ret : Word) : Prop :=
  recAt mem (mem ret).1 = headDgOf st ∧ (mem ret).2 = count

def dataTop (ws : List Word) (i : Nat) (last : Bool) : List Word :=
  ws.set i (ws.getD i 0#64 ^^^ (if last then 0x8000000000000000#64 else 0#64))

def dataBit (bits : Word) (i : Nat) : Bool := (bits >>> i).getLsbD 0

def dataOld (old span : Word) := if span.toNat ≤ old.toNat then old - span else 0#64

def blockFix (token : Bool) (q : Nat) (w : Word) :=
  if q == 2 then (if token then 0#64 else w) else w

/-- The state transition, including the two guard checks on the old bytes.
The first 25 carry words are the input state, followed by spill, alignment,
count, previous length and flags. -/
structure DataStep (mem : Heap) (c left : Word) (cs : List Word)
    (st : List Word) (spill count : Word) (last : Bool) : Prop where
  safe : ∀ q ∈ List.range 17, columnSafe mem ((cs.getD 29 0#64).getLsbD 0)
    c left (cs.getD 28 0#64) (cs.getD 26 0#64) q
  countEq : count = cs.getD 27 0#64 + w64 (changedIn mem c left (List.range 17))
  lastEq : last = decide (left.toNat < (if dataBit (cs.getD 29 0#64) 1 then 137 else 142))
  state :
    let bits := cs.getD 29 0#64
    let one := cs.getD 26 0#64
    let words := (List.range 17).map (columnWord mem (bits.getLsbD 0) c left one
      (padOfSpec one) (blockFix (dataBit bits 2)))
    let shifted := movedSpec (dataBit bits 1) (cs.getD 25 0#64) words
    st = p12List (xorListSpec (dataTop shifted.1 16 last) (cs.take 25)) ∧ spill = shifted.2
  length : st.length = 25

inductive DataBlockOk (mem : Heap) : RegionPost where
  | finish {c left cs st spill count ret} (step : DataStep mem c left cs st spill count true)
      (out : dataFinish mem st count ret) : DataBlockOk mem c left cs ret
  | more {c left cs st spill count ret} (step : DataStep mem c left cs st spill count false)
      (next : DataBlockOk mem (c + 17#64) (left - 136#64)
        (st ++ [spill, cs.getD 26 0#64, count, dataOld (cs.getD 28 0#64) 136#64,
          cs.getD 29 0#64 &&& 3#64]) ret) : DataBlockOk mem c left cs ret

/-- Both branches emit wires. Only the selected branch must justify the result. -/
theorem accountIf {cond : W .mask} {yes no : SemM Wire} {P : Word → Prop}
    (hc : cond.id < n)
    (t : ∀ (g' : W .mask) (m : Nat) (s : ESt), n < m →
      SemBWP mem sponge CallOk V g' ((V cond.id).getLsbD 0) m s yes
        (fun w j _ => m ≤ j ∧ w.id < j ∧ ((V cond.id).getLsbD 0 = true → P (V w.id))))
    (f : ∀ (g' : W .mask) (m : Nat) (s : ESt), n < m →
      SemBWP mem sponge CallOk V g' (!((V cond.id).getLsbD 0)) m s no
        (fun w j _ => m ≤ j ∧ w.id < j ∧ ((V cond.id).getLsbD 0 = false → P (V w.id)))) :
    SemBWP mem sponge CallOk V g true n es (ifW cond yes no) (fun w _ _ => P (V w.id)) := by
  refine (bwp_ifW hc
    (Q1 := fun w j _ => n < j ∧ w.id < j ∧ ((V cond.id).getLsbD 0 = true → P (V w.id)))
    (Q2 := fun w j _ => n < j ∧ w.id < j ∧ ((V cond.id).getLsbD 0 = false → P (V w.id)))
    (fun g' m s h _ => by
      rw [Bool.true_and]
      exact (t g' m s h).weaken fun _ _ _ _ h' => ⟨Nat.lt_of_lt_of_le h h'.1, h'.2⟩)
    (fun _ _ _ ht g' m s h _ => by
      rw [Bool.true_and]
      exact (f g' m s (Nat.lt_trans ht.1 h)).weaken fun _ _ _ _ h' =>
        ⟨Nat.lt_of_lt_of_le (Nat.lt_trans ht.1 h) h'.1, h'.2⟩)
    (fun _ _ _ h => ⟨h.1, h.2.1⟩) (fun _ _ _ h => ⟨h.1, h.2.1⟩)).weaken ?_
  intro w _ _ _ ⟨_,_,_,_,_,_,_,_,_,_,ht,hf,eq⟩
  rw [eq]
  split
  · exact ht.2.2 (by assumption)
  · exact hf.2.2 (by simp_all only [Bool.not_eq_true])

theorem bwp_dataFinish {st : Words} {count : Wire} (bs : Below st n)
    (ls : st.length = 25) (bc : count.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (do
      return (← consAllocW (← allocD (headD st)).fromHashPtr count).fromConsPtr)
      (fun w m _ => n ≤ m ∧ w.id < m ∧ (gVal = true → dataFinish mem (vs V st) (V count.id) (V w.id))) := by
  bfrag allocD_bwp (headD_lt' bs (by omega)) with d hd
  bstep r hr
  refine .pure fun _ _ _ => ⟨by omega, by wlt, fun ht => ?_⟩
  have h := hr ht
  dsimp only [W.fromHashPtr] at h
  unfold dataFinish
  dsimp only [W.fromConsPtr]
  rw [h]
  exact ⟨(hd ht).trans (headD_v' (by omega)), rfl⟩


end PanZk.Zkvm.SolanaSquared.SbpfEvidence
