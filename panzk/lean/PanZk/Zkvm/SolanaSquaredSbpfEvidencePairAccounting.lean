-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidencePairJoin
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceInputBalances

/-! Fold the three independent counters of the paid pair in message-key
order. The first invocation's scratch writes count even when they disappear
on reserialization. The outer comparison uses only the third counter. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel}
  {i n p program ca cb cn ret : Word} {cs : List Word}

def total (mem : Heap) (t : Word) (xs : List Nat) :=
  (xs.map fun j => differentCells mem (cells mem t (w64 j)) (accountWords mem (cells mem t (w64 j)))).sum

def balance (mem : Heap) (t : Word) (after : Bool) (xs : List Nat) :=
  (xs.map fun j =>
    let pair := mem (cells mem t (w64 j) + 9#64)
    (if after then pair.2 else pair.1).toNat).sum

private structure Summary (mem : Heap) (cs : List Word) (ret : Word) (xs : List Nat) : Prop where
  rows : ∀ j ∈ xs, Row mem (cs.getD 0 0#64) (cs.getD 1 0#64) (cs.getD 2 0#64)
    (cs.getD 3 0#64) (w64 j)
  loss : cs.getD 4 0#64 + w64 (balance mem (cs.getD 0 0#64) false xs) =
    w64 (balance mem (cs.getD 0 0#64) true xs)
  first : cs.getD 5 0#64 + w64 (total mem (cs.getD 0 0#64) xs) = 0#64
  second : cs.getD 6 0#64 + w64 (total mem (cs.getD 1 0#64) xs) = 0#64
  net : cs.getD 7 0#64 + w64 (total mem (cs.getD 2 0#64) xs) = ret

private theorem prepend {ta tb tn loss : Word} {xs : List Nat} (row : Row mem ta tb tn program i)
    (s : Summary mem (advance mem ta tb tn program i loss ca cb cn) ret xs) :
    Summary mem [ta,tb,tn,program,loss,ca,cb,cn] ret (i.toNat :: xs) := by
  obtain ⟨all,eq,one,two,both⟩ := s
  constructor
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · rw [w64_of]; exact row
    · exact all _ h
  · change loss + w64 (balance mem ta false _) = w64 (balance mem ta true _)
    let x := mem (cells mem ta i + 9#64)
    change loss + x.1 - x.2 + w64 (balance mem ta false xs) = w64 (balance mem ta true xs) at eq
    simp only [balance,List.map_cons,List.sum_cons,MlDsaBook.w64_add,w64_of,Bool.false_eq_true,↓reduceIte]
    change loss + (x.1 + w64 (balance mem ta false xs)) = x.2 + w64 (balance mem ta true xs)
    rw [← BitVec.add_assoc,BitVec.add_comm x.2,← eq,BitVec.add_assoc (_ - _),
      BitVec.add_comm _ x.2,← BitVec.add_assoc,BitVec.sub_add_cancel]
  · change ca + w64 (total mem ta _) = _
    simp only [total,List.map_cons,List.sum_cons,MlDsaBook.w64_add,w64_of,← BitVec.add_assoc]
    exact one
  · change cb + w64 (total mem tb _) = _
    simp only [total,List.map_cons,List.sum_cons,MlDsaBook.w64_add,w64_of,← BitVec.add_assoc]
    exact two
  · change cn + w64 (total mem tn _) = _
    simp only [total,List.map_cons,List.sum_cons,MlDsaBook.w64_add,w64_of,← BitVec.add_assoc]
    exact both

private theorem Walk.summary (w : Walk mem i n cs ret) (lt : i.toNat < n.toNat) :
    Summary mem cs ret (List.range' i.toNat (n.toNat-i.toNat)) := by
  induction w with
  | @last i n ta tb tn program loss ca cb cn ret row ge stop =>
    rw [BitVec.toNat_add,BitVec.toNat_ofNat] at ge
    have := n.isLt
    rw [show n.toNat-i.toNat = 1 by omega,List.range'_succ]
    apply prepend row
    obtain ⟨z,a,b,c⟩ := stop
    exact ⟨by simp,by rw [z]; rfl,by rw [a]; rfl,by rw [b]; rfl,by rw [← c]; exact BitVec.add_zero _⟩
  | @more i n ta tb tn program loss ca cb cn ret row more _ ih =>
    have := n.isLt
    have suc : (i + 1#64).toNat = i.toNat+1 := by rw [BitVec.toNat_add,BitVec.toNat_ofNat]; omega
    have rest := ih more
    rw [suc] at rest
    rw [show n.toNat-i.toNat = (n.toNat-(i.toNat+1))+1 by omega,List.range'_succ]
    exact prepend row rest

def leftPtr (mem : Heap) (p : Word) := (mem p).1
def rightPtr (mem : Heap) (p : Word) := (mem (p+1#64)).2
def keysOf (mem : Heap) (p : Word) := keyCount mem (inputMsg mem p)

/-- The region-47 checks at the exact arguments used by runPair. The two counts come from the two region-46
returns. The caller compares the result with the count of region 31. -/
def JoinChecks (mem : Heap) (sponge : SpongeRel) (p program ca cb cn : Word) : Prop :=
  Checked mem sponge 0#64 (keysOf mem p)
     [inputKeys mem (leftPtr mem p),inputKeys mem (rightPtr mem p),inputKeys mem p,program,
      0#64,0#64-ca,0#64-cb,0#64] cn

def AtKey (mem : Heap) (p program i : Word) :=
  Row mem (inputKeys mem (leftPtr mem p)) (inputKeys mem (rightPtr mem p)) (inputKeys mem p) program i

private theorem differences_total (mem : Heap) (p : Word) :
    (differences mem p).length = total mem (inputKeys mem p) (List.range (keysOf mem p).toNat) := by
  unfold differences total keysOf
  rw [List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [differentAt,List.length_map]
  rfl

structure Accounting (mem : Heap) (p program ca cb cn : Word) : Prop where
  rows : ∀ i : Word, i.toNat < (keysOf mem p).toNat → AtKey mem p program i
  first : ca = w64 (differences mem (leftPtr mem p)).length
  second : cb = w64 (differences mem (rightPtr mem p)).length
  net : cn = w64 (differences mem p).length
  loss : w64 (balance mem (inputKeys mem (leftPtr mem p)) false (List.range (keysOf mem p).toNat)) =
    w64 (balance mem (inputKeys mem (leftPtr mem p)) true (List.range (keysOf mem p).toNat))

private theorem clearCount {x y : Word} (h : 0#64 - x + y = 0#64) : x = y := by
  have eq := congrArg (fun z => z + x) h
  rw [BitVec.add_assoc,BitVec.add_comm y x,← BitVec.add_assoc,BitVec.sub_add_cancel,
    BitVec.zero_add,BitVec.zero_add] at eq
  exact eq.symm

theorem JoinChecks.accounting (run : JoinChecks mem sponge p program ca cb cn)
    (pos : 0 < (keysOf mem p).toNat)
    (left : inputMsg mem (leftPtr mem p) = inputMsg mem p)
    (right : inputMsg mem (rightPtr mem p) = inputMsg mem p) :
    Accounting mem p program ca cb cn := by
  have s := Walk.summary (Checked.walk run) pos
  change Summary _ _ _ (List.range' 0 ((keysOf mem p).toNat - 0)) at s
  rw [Nat.sub_zero,← List.range_eq_range'] at s
  constructor
  · intro i hi
    have r := s.rows i.toNat (List.mem_range.mpr hi)
    rw [w64_of] at r
    exact r
  · rw [differences_total,show keysOf mem (leftPtr mem p) = keysOf mem p from congrArg (keyCount mem) left]
    exact clearCount s.first
  · rw [differences_total,show keysOf mem (rightPtr mem p) = keysOf mem p from congrArg (keyCount mem) right]
    exact clearCount s.second
  · rw [differences_total]
    exact (BitVec.zero_add _).symm.trans s.net |>.symm
  · exact (BitVec.zero_add _).symm.trans s.loss


theorem Accounting.exact (a : Accounting mem p program ca cb cn)
    (left : inputMsg mem (leftPtr mem p) = inputMsg mem p)
    (right : inputMsg mem (rightPtr mem p) = inputMsg mem p) :
    ca.toNat = (differences mem (leftPtr mem p)).length ∧
    cb.toNat = (differences mem (rightPtr mem p)).length ∧
    cn.toNat = (differences mem p).length := by
  rw [a.first,a.second,a.net]
  refine ⟨w64_toNat (differences_bound ?_),w64_toNat (differences_bound ?_),w64_toNat (differences_bound ?_)⟩
  · intro i hi
    rw [left] at hi
    have h := (a.rows i hi).joined
    dsimp only [cellsAtKey,keyRecord]
    have e := h.sizes.1
    unfold cells record at e
    rw [e]
    exact ⟨h.small, Nat.le_add_right _ _⟩
  · intro i hi
    rw [right] at hi
    have h := (a.rows i hi).joined
    have e := h.sizes.2.1
    unfold cells record at e
    dsimp only [cellsAtKey,keyRecord]
    rw [e]
    exact ⟨h.small,Nat.le_add_right _ _⟩
  · intro i hi
    have h := (a.rows i hi).joined
    have e := h.sizes.2.2
    unfold cells record at e
    dsimp only [cellsAtKey,keyRecord]
    rw [e]
    exact ⟨h.small,Nat.le_add_right _ _⟩

#assert_std_axioms JoinChecks.accounting Accounting.exact

/-! A three-key, zero-data walk. The program credits the payer seven
lamports and then four from its own live account. Both invocation tables
and the net table have two changed cells. No data call is allowed here. -/
namespace Payments

private def prog := 0xc0c0c0c0c0c0c0c0#64

private def funds (group key : Nat) : Word × Word :=
  match key,group with
  | 0,0 => (4995000#64,4995007#64)
  | 0,1 => (4995007#64,4995011#64)
  | 0,_ => (4995000#64,4995011#64)
  | 1,0 => (5000000#64,4999993#64)
  | 1,1 => (4999993#64,4999989#64)
  | 1,_ => (5000000#64,4999989#64)
  | _,_ => (1#64,1#64)

private def heap : Heap := fun p =>
  let i := p.toNat
  if i = 0 then (8#64,0#64) else if i = 1 then (0#64,12#64)
  else if i = 2 ∨ i = 10 ∨ i = 14 then (17#64,0#64)
  else if i = 3 then (64#64,0#64) else if i = 11 then (32#64,0#64)
  else if i = 15 then (48#64,0#64)
  else if i = 17 then (0#64,0x03010001#64)
  else if i = 20 ∨ i = 21 then (prog,prog)
  else if i < 128 then
    if i ≥ 32 ∧ i % 4 = 0 then (w64 (128 + (i-32)*4),0#64) else (0#64,0#64)
  else
    let j := (i-128)%16
    let key := ((i-128)%64)/16
    let group := (i-128)/64
    let w := if j = 0 then (if key = 0 then 0x101ff#64 else if key = 1 then 0x100ff#64 else 0x10000ff#64)
      else if j < 5 then (if key = 2 then prog else w64 (key+1))
      else if j < 9 then (if key = 0 then 0#64 else if key = 1 then prog else 0x0202020202020202#64)
      else 0#64
    if j = 9 then funds group key else (w,w)

private theorem stable (i j : Nat) (hi : i < 3) (hj : j ∈ fixed) :
    Stable heap (w64 (128+i*16)) (w64 (192+i*16)) (w64 (256+i*16)) j := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases this with rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold Stable linkedCell MatchCell <;> decide +kernel

private theorem head (i : Nat) (hi : i < 3) :
    HeaderChecks heap (w64 (128+i*16)) (w64 (192+i*16)) (w64 (256+i*16)) 20#64 := by
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  refine ⟨fun j => stable i j hi,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    rcases this with rfl | rfl | rfl <;>
    first | decide +kernel | (unfold Flags; decide +kernel) | (unfold linkedCell MatchCell; decide +kernel)

private theorem empty (sponge : SpongeRel) {a b c program ca cb cn : Word}
    (zero : byteLen heap a = 0#64) :
    ReadData heap sponge a b c program ca cb cn (startCounts heap a b ca cb cn) := by
  unfold ReadData
  simp only [zero,↓reduceIte]

set_option maxRecDepth 4096 in
theorem twoCredits (sponge : SpongeRel) : JoinChecks heap sponge 0#64 20#64 2#64 2#64 2#64 := by
  refine Checked.step rfl rfl (head 0 (by decide)) (empty sponge rfl) ?_ (fun _ => ?_)
  · intro _ h; exact absurd h (by decide +kernel)
  refine Checked.step rfl rfl (head 1 (by decide)) (empty sponge rfl) ?_ (fun _ => ?_)
  · intro _ h; exact absurd h (by decide +kernel)
  refine Checked.step rfl rfl (head 2 (by decide)) (empty sponge rfl) ?_ ?_
  · exact fun _ => ⟨rfl,rfl,rfl,rfl⟩
  · intro h; exact absurd h (by decide +kernel)

set_option maxRecDepth 4096 in
theorem missingWrite (sponge : SpongeRel) :
    ¬ JoinChecks heap sponge 0#64 20#64 2#64 1#64 2#64 := by
  intro wrong
  have two := (twoCredits sponge).accounting (by decide) rfl rfl
  have one := wrong.accounting (by decide) rfl rfl
  exact absurd (one.second.trans two.second.symm) (by decide)

#assert_std_axioms twoCredits missingWrite

end Payments

end PanZk.Zkvm.SolanaSquared.SbpfEvidence.PairBook
