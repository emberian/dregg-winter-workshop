-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.PikkuFoldConstRun

/-! Table contracts with word indices. Each generated group is checked against the actual statements of function 13. -/

namespace Dreggference.Evm.PikkuFoldSeam.Reference.Stream
open Dreggference.Evm.PikkuFoldSeam.Reference.C80
open Jaune Dreggference.Evm EvmDsl Straight
open Dreggference.Evm.Tactics (EvmHoare hoare_seq hoare_weaken hoare_skip)
open Dreggference.Evm.ViewCall (rd upd rd_upd_same HaltOk)
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 550000


abbrev powBase : Nat := 1134
abbrev twBase : Nat := 1166
abbrev scaleBase : Nat := 1230
abbrev quarterBase : Nat := 1574
abbrev cosBase : Nat := 1704

def headOp : EvmStmt → EvmStmt
  | .seq a _ => a
  | s => s
def whileBody : EvmStmt → EvmStmt
  | .whileNz _ b => b
  | _ => .skip
def ops (s : EvmStmt) : Nat → List EvmStmt
  | 0 => []
  | n+1 => ops s n ++ [headOp (skipN n s)]

def initAt (i : Nat) := skipN i pkfFnInitTables.body
def initOp (i : Nat) := headOp (initAt i)
def firstPowers := seqList (ops pkfFnInitTables.body 4)
def twiddles := seqList (ops (initAt 4) 2)
def scaleStart := seqList (ops (initAt 6) 3)
def scaleBody := whileBody (initOp 9)
def rotateBody := whileBody (initAt 20)

def zone (p : Nat → Prop) [DecidablePred p] : Zone :=
  fun j => decide (28 ≤ j ∧ j < 48 ∨ p j)
def powZone := zone (fun j => powBase ≤ j ∧ j < twBase)
def twZone := zone (fun j => twBase ≤ j ∧ j < scaleBase)
def justRegs := zone fun _ => False
def scaleZone (m : Nat) := zone fun j =>
  scaleBase+8*m ≤ j ∧ j < scaleBase+8*(m+1) ∨
  scaleBase+128+8*m ≤ j ∧ j < scaleBase+128+8*(m+1)
def quarterZone (b : Nat) := zone fun j =>
  quarterBase+1+16*b ≤ j ∧ j < quarterBase+1+16*(b+1)
def rotateZone (b : Nat) := zone fun j =>
  cosBase ≤ j ∧ j < cosBase+512 ∧ (j-cosBase)%128/4 = b

def rows (n : Nat) (a value : Nat → Nat) : Facts :=
  (List.range n).map (fun i => (a i,value i))
def row (a n : Nat) (v : Nat → Nat) := rows n (a+·) v
def power (dual : Bool) (j : Nat) :=
  if dual then pkfInv16 * root true j % pkfQ49 else root false j
def twiddle (dual : Bool) (s j : Nat) := root dual (2*(8/2^s)*j)
def scaleFactor (inv : Bool) (m k : Nat) :=
  let sm := (pkfInvOdd16Packed >>> (4*m)) % 16
  let odd := 2*m+1
  root inv (2*((odd*sm-1)/16%2)*k + odd*(sm*k/8))
def powOut := row powBase 16 (power false) ++ row (powBase+16) 16 (power true)
def twOut (d : Nat) (dual : Bool) :=
  (List.range 4).flatMap fun s => row (twBase+d+8*s) (2^s) (twiddle dual s)
def scales (m : Nat) : Facts := [(30,m),(31,root false (2*m+1)),(32,root true (2*m+1))]
def scaleOut (m : Nat) := scales (m+1) ++
  (row (scaleBase+8*m) 8 (scaleFactor false m) ++
   row (scaleBase+128+8*m) 8 (scaleFactor true m))

def quarterOut (b : Nat) := row (quarterBase+1+16*b) 16 fun i => get quarter (1+16*b+i)
def rotateIn (b : Nat) : Facts := (30,b*128) ::
  (row (quarterBase+4*b) 4 (fun i => get quarter (4*b+i)) ++
    rows 4 (fun i => quarterBase+(128-(4*b+i))) (fun i => get quarter (128-(4*b+i))))
def rotateOut (b : Nat) : Facts := (30,(b+1)*128) ::
  rows 16 (fun i => cosBase+128*(i/4)+4*b+i%4) (fun i => cosineRow (128*(i/4)+4*b+i%4))
def scaleCheck (m : Nat) := checks (scaleZone m) scaleBody (scales m) (scaleOut m)
def quarterCheck (b : Nat) := checks (quarterZone b) (initOp (11+b)) [] (quarterOut b)
def rotateCheck (b : Nat) := checks (rotateZone b) rotateBody (rotateIn b) (rotateOut b)

theorem has_row {n : Nat} {a f : Nat → Nat} {F : Mem} :
    Has (rows n a f) F ↔ ∀ i, i < n → reg F (a i) = f i := by
  simp [Has,rows]
theorem has_app {l r : Facts} {F : Mem} : Has (l++r) F ↔ Has l F ∧ Has r F := by
  simp [Has,List.mem_append,or_imp,forall_and]
theorem has_cons {l : Facts} {i x : Nat} {F : Mem} :
    Has ((i,x)::l) F ↔ reg F i = x ∧ Has l F := by
  simp [Has]
theorem no_input (F : Mem) : Has [] F := by simp [Has]

end Dreggference.Evm.PikkuFoldSeam.Reference.Stream

#assert_std_axioms
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.has_row
  Dreggference.Evm.PikkuFoldSeam.Reference.Stream.has_app
