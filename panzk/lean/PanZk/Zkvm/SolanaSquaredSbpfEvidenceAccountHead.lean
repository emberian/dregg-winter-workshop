-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceAccountData
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputBytes

/-! The first block of an account data digest. Ordinary and guest headers
leave different space for data. A closed account uses zero owner and length. -/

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

def differentCells (mem : Heap) (c : Word) (n : Nat) : Nat :=
  ((List.range n).filter (cellDiff mem c)).length

def dataField (mem : Heap) (c bits : Word) (i : Nat) : Word :=
  let pair := mem (c + w64 i)
  (if bits.getLsbD 0 then pair.2 else pair.1) &&& maskOf (!(dataBit bits 4))

def plainPrefix (owner : List Word) (len : Word) :=
  (packSpec [(8,[25#64]), literalWords "solana-squared.account/v1", (8,[32#64]),
    (32,owner), (8,[1#64]), (1,[0#64]), (8,[len])]).2

def guestPrefix (mark : Word) (owner : List Word) (len : Word) :=
  (packSpec [(8,[23#64]), literalWords "solana-squared.guest/v1", (8,[8#64]), (8,[mark]),
    (8,[32#64]), (32,owner), (8,[len])]).2

def dataPrefix (mem : Heap) (c bits mark : Word) :=
  let owner := [5,6,7,8].map (dataField mem c bits)
  let len := dataField mem c bits 10
  if dataBit bits 1 then guestPrefix mark owner len else plainPrefix owner len

def headFix (mint : Bool) (q : Nat) (w : Word) :=
  if q == 4 then (if mint then w &&& 0xffffffff#64 else w)
  else if q == 5 then (if mint then w &&& 0xffffffff00000000#64 else w)
  else w

def headFlags (bits : Word) :=
  (bits &&& 3#64) ^^^ (maskOf (dataBit bits 2) &&& 4#64)

structure HeadStep (mem : Heap) (c bits mark : Word)
    (st : List Word) (spill count : Word) (last : Bool) : Prop where
  safe : ∀ q ∈ List.range 6, columnSafe mem (bits.getLsbD 0) (c + 11#64)
    (dataField mem c bits 10 + 8#64) ((mem (c + 10#64)).1 + 8#64)
    (byteShlSpec 1#64 (dataField mem c bits 10)) q
  countEq : count = w64 (changedIn mem (c + 11#64) (dataField mem c bits 10 + 8#64) (List.range 6))
  lastEq : last = decide ((dataField mem c bits 10 + 8#64).toNat <
    (if dataBit bits 1 then 49 else 54))
  state :
    let len := dataField mem c bits 10
    let one := byteShlSpec 1#64 len
    let pre := dataPrefix mem c bits mark
    let words := (List.range 6).map (columnWord mem (bits.getLsbD 0) (c + 11#64) (len + 8#64)
      one (padOfSpec one) (headFix (dataBit bits 3)))
    let shifted := movedSpec (dataBit bits 1) (pre.getD 11 0#64) words
    st = p12List (pre.take 11 ++ dataTop shifted.1 5 last ++ List.replicate 8 0#64) ∧
      spill = shifted.2
  length : st.length = 25

inductive DataHeadOk (mem : Heap) : RegionPost where
  | finish {c bits cs st spill count ret}
      (step : HeadStep mem c bits (cs.getD 0 0#64) st spill count true)
      (out : dataFinish mem st count ret) : DataHeadOk mem c bits cs ret
  | more {c bits cs st spill count ret}
      (step : HeadStep mem c bits (cs.getD 0 0#64) st spill count false)
      (next : DataBlockOk mem (c + 17#64) ((dataField mem c bits 10 + 8#64) - 48#64)
        (st ++ [spill, byteShlSpec 1#64 (dataField mem c bits 10), count,
          dataOld ((mem (c + 10#64)).1 + 8#64) 48#64, headFlags bits]) ret) :
      DataHeadOk mem c bits cs ret

theorem accountMap {f : Nat → SemM Wire} (is : List Nat) (spec : Nat → Word)
    (hf : ∀ i ∈ is, ∀ {m : Nat} {s : ESt}, n ≤ m →
      SemBWP mem sponge CallOk V g gVal m s (f i)
        (fun w j _ => m ≤ j ∧ w.id < j ∧ V w.id = spec i)) :
    SemBWP mem sponge CallOk V g gVal n es (is.mapM f)
      (fun o j _ => n ≤ j ∧ Below o j ∧ vs V o = is.map spec) := by
  induction is generalizing n es with
  | nil => rw [List.mapM_nil]; exact .pure fun _ _ _ => ⟨Nat.le_refl _, .nil, rfl⟩
  | cons i is ih =>
    rw [List.mapM_cons]
    bfrag hf i List.mem_cons_self (Nat.le_refl _) with w ew
    refine (ih (fun k hk _ _ h => hf k (List.mem_cons_of_mem _ hk) (by omega))).step ?_
    intro xs _ _ _ ⟨_, b, eq⟩
    refine .pure fun _ _ _ => ⟨by omega, .cons (by omega) b, ?_⟩
    change V w.id :: vs V xs = spec i :: is.map spec
    rw [ew, eq]

theorem vsSet (xs : Words) (k : Nat) (x : Wire) :
    vs V (xs.set k x) = (vs V xs).set k (V x.id) := by simp [vs,List.map_set]

theorem vsSize {xs : Words} {ys : List Word} (e : vs V xs = ys) :
    xs.length = ys.length := by rw [← e]; simp [vs]

theorem vsPerm (hp : MlDsaBook.IsPerm sponge) {xs : Words} (l : xs.length = 25)
    (b : Below xs n) :
    SemBWP mem sponge CallOk V g gVal n es (permW xs)
      (fun o m _ => n ≤ m ∧ Below o m ∧ o.length = 25 ∧ vs V o = p12List (vs V xs)) := by
  refine (permW_bwp (bookIsPerm_of_mlDsa hp) l b).weaken ?_
  intro _ _ _ _ ⟨le,⟨lo,bo⟩,e⟩
  exact ⟨le,bo,lo,e⟩

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
