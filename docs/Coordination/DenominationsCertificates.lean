import Coordination.DenominationsDuality
import Coordination.DenominationsTickets

/-! # Certified optima

A lower and an upper certificate together determine the optimum. Both are read from one
natural number, whose digits in a given base are the entries in order. Nothing is assumed
about the reader: what it returns is what the two checks examine. -/
namespace Coordination.Denominations.Minimax
open OrderedField

variable {F : Type u} [OrderedField F]

/-- The claim that `num/den` is the optimum in mean for `r` recipients, budget `B` and
compression `d`. -/
structure Cell where
  r : Nat
  B : Nat
  d : Nat
  num : Nat
  den : Nat

def Cell.Holds (F : Type u) [OrderedField F] (c : Cell) : Prop :=
  MeanOptimum F c.B c.r c.d ((c.num : F) / c.den)

/-- Weak duality on one side and an explicit rule on the other. -/
theorem certified_optimum {c : Cell} {certs : List (List Act)} {t : Tickets}
    (hden : 0 < c.den) (low : lowerCheck c.r c.B c.d c.num c.den certs = true)
    (up : upperCheck c.r c.B c.d c.num c.den t = true) : c.Holds F :=
  ⟨fun _ _ _ pos hB hd h => lower_sound low hden pos hB hd h, upper_sound up hden⟩

/-- The first `n` digits of `code` in base `b`, least first. -/
def digits (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, code => force (code % b) fun a => a :: digits b n (code / b)

abbrev Reader (α : Type) := List Nat → α × List Nat

def number : Reader Nat
  | [] => (0,[])
  | a::l => (a,l)

def many {α : Type} (read : Reader α) : Nat → Reader (List α)
  | 0, l => ([],l)
  | n+1, l => match read l with
    | (a,l) => match many read n l with
      | (as,l) => (a::as,l)

/-- A list preceded by its length. -/
def block {α : Type} (read : Reader α) : Reader (List α)
  | [] => ([],[])
  | n::l => many read n l

def readAct (r : Nat) : Reader Act := fun l =>
  match many number r l with
  | (s,l) => match many number r l with
    | (w,l) => match number l with
      | (h,l) => match number l with
        | (c,l) => (⟨s,w,h,c⟩,l)

def readTickets (r B : Nat) : Reader Tickets := fun l =>
  match block number l with
  | (e,l) => match number l with
    | (N,l) => match number l with
      | (δ,l) => match many number (B+1) l with
        | (low,l) => match many (block fun l => match number l with
            | (n,l) => match many number e.length l with
              | (os,l) => ((n,os),l)) (demands r B).length l with
          | (rows,l) => (⟨e,N,δ,low,rows⟩,l)

/-- The base, the number of digits and the number that holds them. -/
structure Code where
  base : Nat
  size : Nat
  code : Nat

def Cell.check (c : Cell) (q : Code) : Bool :=
  Nat.blt 0 c.den &&
  match many (block (readAct c.r)) (excesses (c.B-c.d) c.d).length (digits q.base q.size q.code) with
  | (certs,l) => lowerCheck c.r c.B c.d c.num c.den certs &&
      match readTickets c.r c.B l with
      | (t,_) => upperCheck c.r c.B c.d c.num c.den t

theorem Cell.sound {c : Cell} {q : Code} (h : c.check q = true) : c.Holds F := by
  simp only [Cell.check, Bool.and_eq_true, Nat.blt_eq] at h
  exact certified_optimum h.1 h.2.1 h.2.2

/-- The claimed optima for `d = 1, 2, …` as numerators and denominators. -/
structure Row where
  r : Nat
  B : Nat
  values : List (Nat × Nat)

def Row.cell (w : Row) (d : Nat) (v : Nat × Nat) : Cell := ⟨w.r, w.B, d, v.1, v.2⟩

def Row.checkFrom (w : Row) : Nat → List (Nat × Nat) → List Code → Bool
  | _, [], [] => true
  | d, v::vs, q::qs => (w.cell d v).check q && w.checkFrom (d+1) vs qs
  | _, _, _ => false

def Row.check (w : Row) (codes : List Code) : Bool := w.checkFrom 1 w.values codes

private theorem Row.checkFrom_sound {w : Row} {d : Nat} {vs : List (Nat × Nat)} {qs : List Code}
    (h : w.checkFrom d vs qs = true) (k : Nat) (v : Nat × Nat) (hk : vs[k]? = some v) :
    (w.cell (d+k) v).Holds F := by
  induction vs generalizing d qs k with
  | nil => simp at hk
  | cons u vs ih =>
    cases qs with
    | nil => simp [Row.checkFrom] at h
    | cons q qs =>
      rw [Row.checkFrom, Bool.and_eq_true] at h
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        exact Cell.sound h.1
      | succ k =>
        have := ih h.2 k (by simpa using hk)
        rwa [show d+1+k = d+(k+1) by omega] at this

/-- Entry `k` of a checked row is the optimum at compression `k+1`. -/
theorem Row.sound {w : Row} {codes : List Code} (h : w.check codes = true) (k : Nat)
    (v : Nat × Nat) (hk : w.values[k]? = some v) :
    MeanOptimum F w.B w.r (k+1) ((v.1 : F) / v.2) := by
  have := Row.checkFrom_sound (F := F) h k v hk
  rwa [Nat.add_comm 1 k] at this

end Coordination.Denominations.Minimax
