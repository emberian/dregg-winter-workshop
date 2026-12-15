import PanZk.Zkvm.SemVmQueryPhase
import Dsig.Tactics.StdAxioms

/-! A 256-column pad allows every five-limb bank weight to use
two low and two high table entries. This module is independent of
the recursive registration. See docs/notes/guest-bank-tiles.md. -/
namespace PanZk.Zkvm.FpBankTiles
open Dsig.BinField PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmQueryPhase
set_option autoImplicit false

abbrev F := BinExt320
def y := BinExt320.ofWords 0 1 0 0 0

/-- A row contains a reserved block followed by p available blocks.
The first word of the next row starts at column 256 again. -/
def row (p t : Nat) := t / (256 * p)
def col (p t : Nat) := 256 + t % (256 * p)

theorem physical (p t : Nat) :
    row p t = (t / 256) / p ∧
    col p t / 256 = 1 + t / 256 % p ∧
    col p t % 256 = t % 256 := by
  unfold row col
  rw [Nat.div_div_eq_div_mul, Nat.add_comm 256, Nat.add_div_right _ (by decide : 0 < 256),
    Nat.mod_mul_right_div_self, Nat.add_mod_right, Nat.mod_mul_right_mod, Nat.add_comm 1]
  exact ⟨rfl,rfl,rfl⟩

theorem bounds (p t rows : Nat) (hp : 0 < p) (ht : t < rows * (256 * p)) :
    row p t < rows ∧ 256 ≤ col p t ∧ col p t < 256 * (p+1) := by
  have h : 0 < 256 * p := by omega
  exact ⟨(Nat.div_lt_iff_lt_mul h).mpr ht, Nat.le_add_right ..,
    by unfold col; have := Nat.mod_lt t h; omega⟩

/-- A slot uses only two consecutive blocks, without a sentinel after
the last block. This applies even to a partial final block. -/
theorem lookup_bounds (i n : Nat) (hi : i < n) :
    5*i / 256 ≤ (5*i+4) / 256 ∧ (5*i+4) / 256 < (5*n+255) / 256 := by
  omega

/-- E depends on the eight low column bits. V depends on the row
and the high column bits. Both functions can be arbitrary. -/
structure Weights where
  E : Nat → F
  V : Nat → Nat → F

def Weights.high (w : Weights) (p j : Nat) := w.V (j / p) (1 + j % p)

def sumN (a : Nat → F) : Nat → F
  | 0 => 0
  | n+1 => sumN a n + a n

def Weights.direct (w : Weights) (p t : Nat) : F :=
  sumN (fun l => (y^l * w.E (col p (t+l) % 256)) *
    w.V (row p (t+l)) (col p (t+l) / 256)) 5

def Weights.left (w : Weights) (d l : Nat) : F :=
  if d+l < 256 then y^l * w.E ((d+l) % 256) else 0

def Weights.right (w : Weights) (d l : Nat) : F :=
  if d+l < 256 then 0 else y^l * w.E ((d+l) % 256)

def Weights.tiled (w : Weights) (p t : Nat) : F :=
  sumN (w.left (t%256)) 5 * w.high p (t/256) +
  sumN (w.right (t%256)) 5 * w.high p ((t+4)/256)

private theorem limb (w : Weights) (p t l : Nat) (hl : l < 5) :
    (y^l * w.E (col p (t+l) % 256)) * w.V (row p (t+l)) (col p (t+l) / 256) =
    w.left (t%256) l * w.high p (t/256) +
    w.right (t%256) l * w.high p ((t+4)/256) := by
  obtain ⟨hr, hc, hd⟩ := physical p (t+l)
  rw [hr,hc,hd,show (t+l)%256 = (t%256+l)%256 by omega]
  unfold Weights.left Weights.right Weights.high
  split
  · rw [show (t+l)/256 = t/256 by omega]
    grind
  · rw [show (t+l)/256 = (t+4)/256 by omega]
    grind

private theorem separate (a b c : Nat → F) (u v : F) (n : Nat)
    (h : ∀ l, l < n → a l = b l * u + c l * v) :
    sumN a n = sumN b n * u + sumN c n * v := by
  induction n with
  | zero => simp only [sumN]; grind
  | succ n ih =>
    rw [sumN, sumN, sumN, ih (fun l hl => h l (by omega)), h n (by omega)]
    grind

/-- Equality for each slot before folding, with no assumptions about
challenge values. In particular the last slot can cross a row. -/
theorem slot_eq (w : Weights) (p i : Nat) :
    w.direct p (5*i) = w.tiled p (5*i) := by
  exact separate _ _ _ _ _ 5 (limb w p (5*i))

#assert_std_axioms physical
#assert_std_axioms bounds
#assert_std_axioms lookup_bounds
#assert_std_axioms slot_eq

end PanZk.Zkvm.FpBankTiles

namespace PanZk.Zkvm.FpBankTiles
open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmQueryPhase
set_option autoImplicit false

/-! Standalone SemVM differential. At q32 the candidate 32,768-slot ceiling
uses at most 640 blocks, all in row zero. Supply 26 field elements r, then
the expected weighted sum (all three cells each), the four-word initial
digest, 256 left, 256 right and 640 high entries (three cells each),
then the packed coefficient stream (five words per slot). -/

theorem q32_row_zero (i l : Nat) (hi : i < 32768) (hl : l < 5) :
    row 4095 (5*i+l) = 0 ∧ (5*i+l)/256 < 640 ∧
    col 4095 (5*i+l) = 256 + 5*i+l := by
  unfold row col
  omega

#assert_std_axioms q32_row_zero

private def c (k : Nat) := SP.const (BitVec.ofNat 64 k)
private def addr (base i : Nat) := do idx3 (← c base) i
private def tab (k : Nat) := 83 + 3*k

private def entry : SemSrc := SP.region 0 "tiles_entry" 1 do
  let one ← c 1
  let z ← c 0
  let count ← SP.arg1
  SP.trapIf (← SP.or (← SP.isZero count) (← SP.ltu (← c 32768) count))
  let _ ← SP.callC one one z (← c 256) []
  let _ ← SP.callC one (← c 2) z (← c 640) []
  let digest ← readCells one (← c 81) 2
  SP.callC one (← c 3) z count (digest ++ List.replicate 5 z)

private def low : SemSrc := SP.region 1 "tiles_low" 1 do
  let one ← c 1
  let d ← SP.arg0
  let count ← SP.arg1
  let rs ← (List.range 8).mapM fun j => streamExt one (6*(6+j))
  let mut all := []
  let mut right := []
  for l in List.range 5 do
    let x ← addC d l
    let mut a ← SP.extConst (y^l)
    for j in List.range 8 do
      a ← SP.extMul a (← SP.extLin 1 [(rs.getD j 0,0), (← bitE x j,0)])
    all := (a,0) :: all
    if l > 0 then
      let b ← SP.extMul a (← bitE x 8)
      right := (b,0) :: right
  let b ← SP.extLin 0 right
  SP.trapIf (← valBad one (← addr (tab 0) d) (← SP.extLin 0 ((b,0)::all)))
  SP.trapIf (← valBad one (← addr (tab 256) d) b)
  let d1 ← addC d 1
  SP.callNext (← SP.ltu d1 count) one d1 count

private def high : SemSrc := SP.region 2 "tiles_high" 1 do
  let one ← c 1
  let j ← SP.arg0
  let count ← SP.arg1
  let j1 ← addC j 1
  let mut v ← SP.extConst 1
  for k in List.range 6 do
    v ← SP.extMul v (← SP.extLin 1 [(← streamExt one (6*k),0)])
  for k in List.range 12 do
    v ← SP.extMul v (← SP.extLin 1 [(← streamExt one (6*(14+k)),0), (← bitE j1 k,0)])
  SP.trapIf (← valBad one (← addr (tab 512) j) v)
  SP.callNext (← SP.ltu j1 count) (← c 2) j1 count

/-- The four-read expression for a word offset t, relative to the
three consecutive tables. All bases are in Arena cells. -/
def slotWeight (one t leftBase rightBase highBase : Nat) : SP Nat := do
  let d ← SP.and t (← c 255)
  let a ← readVal one (← idx3 leftBase d)
  let b ← readVal one (← idx3 rightBase d)
  let h ← readVal one (← idx3 highBase (← SP.shr t 8))
  let k ← readVal one (← idx3 highBase (← SP.shr (← addC t 4) 8))
  SP.extAdd (← SP.extMul a h) (← SP.extMul b k)

private def slot : SemSrc := SP.regionC 3 "tiles_slot" 1 9 do
  let one ← c 1
  let z ← c 0
  let i ← SP.arg0
  let count ← SP.arg1
  let digest ← (List.range 4).mapM fun j => SP.carryIn j
  let acc ← SP.extFromWords (← (List.range 5).mapM fun j => SP.carryIn (4+j))
  let t ← mul5SP i
  let words ← arenaWordsDyn one (← addC t (2*tab 1152)) 5
  let coeff ← SP.extFromWords words
  let weight ← slotWeight one t (← c (tab 0)) (← c (tab 256)) (← c (tab 512))
  let next ← SP.extAdd acc (← SP.extMul coeff weight)
  let hashed := (← spongeState (digest ++ words) stmtDomain).take 4
  let i1 ← addC i 1
  let more ← SP.ltu i1 count
  let last ← SP.isZero more
  SP.trapIf (← SP.and last (← valBad last (← c 78) next))
  let out ← SP.callNext more (← c 3) i1 count (hashed ++ (← SP.extToWords next))
  SP.mux more out (← SP.hashAlloc last (hashed.getD 0 z) (hashed.getD 1 z)
    (hashed.getD 2 z) (hashed.getD 3 z))

def book : SemBook :=
  ⟨"bank_tiles_q32", .turboShake12, .arenaHashPtr, [entry,low,high,slot]⟩

def emit (dest : String) : IO Unit := do
  for r in book.regions do
    let m := r.src.ops.countP fun op => match op with | .extMul .. => true | _ => false
    IO.println s!"{r.src.name} body={r.ret0Word+1} cells={r.arenaPorts.length} slots={r.nslot} muls={m}"
  IO.FS.writeBinFile dest (encodeSemBook book)
end PanZk.Zkvm.FpBankTiles

def main (args : List String) : IO Unit :=
  args.forM PanZk.Zkvm.FpBankTiles.emit
