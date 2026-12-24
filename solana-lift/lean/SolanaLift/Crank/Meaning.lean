-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Phi

/-!
# What a finished check says

`Good` is a statement about a key's words, a book's and a proof's, and names no program: the words that the transcript draws are those it draws over the proof (`Drawn`), the key's program, run on the proof's
words and the drawn ones, comes to its end with every value that it checks zero (`Ran`), and the openings are of trees whose roots the transcript has and fold to the final polynomial's values (`Opened`).

The steps are `dsig_solana_wire::semvm::machine`'s, each as one map of registers whose values are elements of `GF(2^192)`. How a call is cut, what it costs and which registers the heap has are not in here. A word
of a proof is a polynomial in `X` over `GF(2)`, a word of a key or a register the tower's (`phi`).
-/

namespace SolanaLift.Crank.Meaning
open Dsig.BinField Dsig.Piop SolanaLift.Asm

set_option autoImplicit false

/-! ## Words and values -/

abbrev Val := K192
instance : Add Val := ⟨CommRingOps.add⟩
instance : Mul Val := ⟨CommRingOps.mul⟩
instance : OfNat Val 0 := ⟨CommRingOps.zero⟩
instance : OfNat Val 1 := ⟨CommRingOps.one⟩

abbrev Words := Nat → UInt64
/-- The value of three words of a proof, or drawn. -/
def polyAt (w : Words) (i : Nat) : Val := K192.ofWords (w i).toNat (w (i + 1)).toNat (w (i + 2)).toNat
/-- The value of three words in the tower's basis. -/
def towerAt (w : Words) (i : Nat) : Val := val3 (w i) (w (i + 1)) (w (i + 2))
/-- An element of the base field, by its word in the tower's basis, and the proof's word `x`. -/
def base (x : UInt64) : Val := val3 x 0 0
def basePoly (x : UInt64) : Val := K192.ofWords x.toNat 0 0

def sum (n : Nat) (f : Nat → Val) : Val := (List.range n).foldl (fun s i => s + f i) 0
def prod (n : Nat) (f : Nat → Val) : Val := (List.range n).foldl (fun s i => s * f i) 1
def pow (x : Val) : Nat → Val
  | 0 => 1
  | n + 1 => pow x n * x
/-- `x` squared `n` times. -/
def sq (x : Val) : Nat → Val
  | 0 => x
  | n + 1 => sq x n * sq x n

/-- `eq` of a coordinate and a bit, and of coordinates and the bits of an index, the lowest first. -/
def eqBit (x : Val) (b : Bool) : Val := if b then x else x + 1
def eqAt (n : Nat) (x : Nat → Val) (i : Nat) : Val := prod n fun t => eqBit (x t) (i.testBit t)
/-- `eq` of two points of `n` coordinates. -/
def eqPt (n : Nat) (x y : Nat → Val) : Val := prod n fun t => 1 + x t + y t

/-! ## A key -/

structure Key where
  w : Words
  /-- The rows of circuits that it names. -/
  book : Words

namespace Key
variable (K : Key)

def at_ (i : Nat) : Nat := (K.w i).toNat
def units (from_ i : Nat) (w : Words) : Nat := ((w (from_ + i / 4)).toNat >>> (16 * (i % 4))) % 65536
/-- Unit `i` of the program, constant `i`, scalar `i`. -/
def unit (i : Nat) : Nat := units (K.at_ 12) i K.w
def const (i : Nat) : Val := towerAt K.w (K.at_ 8 + 3 * i)
def scalar (i : Nat) : Val := base (K.w (K.at_ 10 + i))
/-- Entry `i` of the book: its units, and how many. -/
def entry (i j : Nat) : Nat := units (3 + (K.book 1).toNat) ((K.book (2 + i)).toNat + j) K.book
def entryLen (i : Nat) : Nat := (K.book (3 + i)).toNat - (K.book (2 + i)).toNat
end Key

/-! ## The transcript -/

/-- A digest, as four words. -/
abbrev Hash := List UInt8 → Nat → UInt64
def wordBytes (x : UInt64) : List UInt8 := (List.range 8).map fun i => (x >>> UInt64.ofNat (8 * i)).toUInt8
def bytesOf (w : Words) (from_ n : Nat) : List UInt8 := (List.range n).flatMap fun i => wordBytes (w (from_ + i))

/-- A turn: words of the proof absorbed, words drawn, how often, and whether laid words follow the proof's. -/
structure Turn where
  absorb : Nat
  draw : Nat
  times : Nat
  laid : Option UInt64

/-- The key's turns from word `i` of `n` on; the word after one with laid words is the first of those. -/
def turns (K : Key) (n : Nat) : Nat → Nat → List Turn
  | 0, _ => []
  | f + 1, i => if n ≤ i then [] else
    let t := K.at_ (K.at_ 6 + i)
    let l := t.testBit 63
    ⟨t % 65536, t / 65536 % 65536, t % 2 ^ 63 / 2 ^ 32, if l then some (K.w (K.at_ 6 + i + 1)) else none⟩ :: turns K n f (if l then i + 2 else i + 1)

/-- Where the transcript is. -/
structure Spot where
  chain : Nat → UInt64 := fun _ => 0
  consumed : Nat := 0
  taken : Nat := 0
  drawn : Nat := 0

/-- What a block hashes, the first byte apart: whether it closes a turn without a draw, how many words were drawn of the last, the chain, and the words absorbed. -/
def blockBytes (s : Spot) (draw : Nat) (absorbed : List UInt8) : List UInt8 :=
  [if draw = 0 then 1 else 0, s.consumed.toUInt8, 0x44, 0x52, 0x47, 0x46, 0x31] ++ bytesOf s.chain 0 8 ++ absorbed

/-- One block that draws `took` words, which are the drawn ones `d` from where the transcript is. -/
def Block (H : Hash) (d : Words) (draw took : Nat) (absorbed : List UInt8) (words : Nat) (s t : Spot) : Prop :=
  let out (i : Nat) : UInt64 := if i < 4 then H (4 :: blockBytes s draw absorbed) i else H (5 :: blockBytes s draw absorbed) (i - 4)
  (∀ i, i < took → d (s.drawn + i) = out i) ∧ t = ⟨out, took, s.taken + words, s.drawn + took⟩

/-- The blocks of a turn after its first, which absorb nothing. -/
inductive More (H : Hash) (d : Words) (draw : Nat) : Nat → Spot → Spot → Prop where
  | done (s) : More H d draw 0 s s
  | next {n s t u} : Block H d draw (min (n + 1) 8) [] 0 s t → More H d draw (n + 1 - min (n + 1) 8) t u → More H d draw (n + 1) s u

/-- The transcript over the proof `a`, whose laid words are `laid`, draws `d`. -/
inductive Turns (H : Hash) (a d : Words) (laid : List UInt64) : List Turn → Spot → Spot → Prop where
  | nil (s) : Turns H a d laid [] s s
  | none {l r s} (t : Turn) : t.times = 0 → Turns H a d laid l s r → Turns H a d laid (t :: l) s r
  | one {l r s m e} (t : Turn) (n : Nat) : t.times = n + 1 →
      Block H d t.draw (min t.draw 8) (bytesOf a s.taken t.absorb ++ match t.laid with | some w => (w :: laid).flatMap wordBytes | none => []) t.absorb s m →
      More H d t.draw (t.draw - min t.draw 8) m e → Turns H a d laid ({ t with times := n } :: l) e r → Turns H a d laid (t :: l) s r

/-- Whether word `i` of a header is the proof's own: the statement's that vary, and the root's. -/
def free (K : Key) (i : Nat) : Prop := (K.at_ 3 + 4 ≤ i ∧ i < K.at_ 3 + K.at_ 42 ∧ i ≠ K.at_ 3 + 10) ∨ (K.at_ 4 ≤ i ∧ i < K.at_ 4 + 4)

/-- **The words `d` are those that the transcript draws** over the proof `a`: its header is the key's but where it is the proof's own, and every word that is absorbed is taken. -/
def Drawn (H : Hash) (K : Key) (a d : Words) (laid : List UInt64) : Prop :=
  (∀ i, i < K.at_ 2 → ¬ free K i → a i = K.w (K.at_ 5 + i)) ∧ ∃ e, Turns H a d laid (turns K (K.at_ 7) (K.at_ 7) 0) {} e ∧ e.taken = K.at_ 1

/-! ## The program -/

abbrev Regs := Nat → Val
def Regs.set (r : Regs) (i : Nat) (v : Val) : Regs := fun j => if j = i then v else r j
/-- `n` values, one after another, from `dst` on; each may be computed from those before. -/
def Regs.lay (r : Regs) (dst n : Nat) (f : Regs → Nat → Val) : Regs := (List.range n).foldl (fun r i => r.set (dst + i) (f r i)) r

def none_ : Nat := 0xBFFF

section
variable (K : Key) (a d : Words)

/-- The value that the unit `u` names. -/
def operand (r : Regs) (u : Nat) : Val := if 0xC000 ≤ u then K.const (u - 0xC000) else r u
/-- The value goes to the register `dst`; or it is zero. -/
def put (r : Regs) (dst : Nat) (v : Val) : Option Regs := if dst = none_ then if v = 0 then some r else none else some (r.set dst v)

/-- The runs `x count` from unit `p` on, `n` of them, one after another. -/
def runs (r : Regs) (p : Nat) : Nat → List Val
  | 0 => []
  | n + 1 => ((List.range (K.unit (p + 1))).map fun i => if 0xC000 ≤ K.unit p then operand K r (K.unit p) else r (K.unit p + i)) ++ runs r (p + 2) n

/-- The products of a `SUM` from unit `p` on: a sum of operands times another, or the first's square. After them, the unit. -/
def products (r : Regs) (p : Nat) : Nat → Val × Nat
  | 0 => (0, p)
  | n + 1 =>
    let (l, m) := (K.unit p % 256, K.unit p / 256)
    let x := sum l fun i => operand K r (K.unit (p + 1 + i))
    let y := if m = 0 then x else sum m fun i => operand K r (K.unit (p + 1 + l + i))
    let (s, q) := products r (p + 1 + l + m) n
    (x * y + s, q)

/-- The polynomial of a round at `x`, in Newton's form at the nodes `0, 1, ..` of the base field: `c 0 + x (c 1 + (x + 1) (c 2 + ..))`. -/
def newton (c : Nat → Val) (x : Val) (d : Nat) : Val := (List.range d).reverse.foldl (fun v j => c j + (x + basePoly (.ofNat j)) * v) (c d)

/-- A round of a sum-check of degree `d` whose claim is `s`, its `d` values at `at_` of the proof, at `x`. -/
def round (deg w at_ : Nat) (s x : Val) : Val :=
  let y (j : Nat) : Val := if j = 1 then s else polyAt a (at_ + 3 * (j - 1)) + polyAt a at_
  newton (fun j => if j = 0 then polyAt a at_ else if j = 1 then s else sum j fun i => y (i + 1) * K.scalar (w + (j * (j - 1) / 2 + i - 1))) x deg

/-- The weight of a side: one, the second operand's or the third's. -/
def weight (r : Regs) (side u v : Nat) : Val := if side = 0 then 1 else if side = 1 then operand K r u else operand K r v

/-- The records of a region's constants from unit `i` of the entry on, whose side has `s` by now. -/
def constants (r : Regs) (e rows bits g g' : Nat) : Nat → Nat → Val → Val
  | 0, _, _ => 0
  | f + 1, i, s => if K.entryLen e ≤ i then 0 else
    let u (j : Nat) := K.entry e (i + j)
    let c := u 1 + 65536 * (u 2 + 65536 * (u 3 + 65536 * u 4))
    let s := s + (sum 64 fun b => if c.testBit b then r (bits + b) else 0) * sum (u 5) fun j => r (rows + u (6 + j))
    if (u 0).testBit 11 then s * weight K r (u 0 / 256 % 4) g g' + constants r e rows bits g g' f (i + 6 + u 5) 0 else constants r e rows bits g g' f (i + 6 + u 5) s

/-- The records of a region's terms from unit `i` on, whose shift has `t` by now and whose side has `s`. -/
def terms (r : Regs) (e rows words shifts g g' : Nat) : Nat → Nat → Val → Val → Val
  | 0, _, _, _ => 0
  | f + 1, i, t, s => if K.entryLen e ≤ i then 0 else
    let u (j : Nat) := K.entry e (i + j)
    let (x, y) := if (u 0).testBit 10 then (rows, words) else (words, rows)
    let s := s + (sum (u 2) fun j => r (y + u (3 + j))) * r (x + u 1)
    let (t, s) := if (u 0).testBit 11 then (t + s * weight K r (u 0 / 256 % 4) g g', 0) else (t, s)
    if (u 0).testBit 12 then t * r (shifts + u 0 % 256) + terms r e rows words shifts g g' f (i + 3 + u 2) 0 s else terms r e rows words shifts g g' f (i + 3 + u 2) t s

/-- `eq` at the coordinates `x`, `vars` of them, of the highest `n` bits of a place that `depth` coordinates choose. -/
def highest (vars : Nat) (x : Nat → Val) (depth place n : Nat) : Val := prod n fun j => eqBit (x (vars - 1 - j)) (place.testBit (depth - 1 - j))

/-- The coefficient of cover `i` of an axis of `vars` coordinates `z`, the covers `(free, last) index` from unit `p` on: `eq` of its place, and of a last one what the others leave. -/
def cover (p vars : Nat) (z : Nat → Val) (i : Nat) : Val :=
  let one (i : Nat) : Val := highest vars z (vars - min (K.unit (p + 2 * i)) vars) (K.unit (p + 2 * i + 1)) (vars - min (K.unit (p + 2 * i)) vars)
  if K.unit (p + 2 * i) / 256 = 1 then 1 + sum i fun j => if K.unit (p + 2 * j) / 256 = 1 then 0 else one j else one i

/-- The values that `RUNS` makes, in their order: `list` is where its list is. -/
def made (r : Regs) (list x beta ports : Nat) : List Val :=
  let u (i : Nat) := K.unit (list + i)
  let (vars, most, squares, more, places, steps) := (u 0, u 1, u 2, u 3, u 4, u 5)
  let b := operand K r beta
  let l := (List.range squares).map (sq b)
  let l := (List.range more).foldl (fun l t => l ++ [l.getD (u (7 + 2 * t)) 0 * l.getD (u (8 + 2 * t)) 0]) l
  let l := l ++ (List.range most).map fun f => prod (f + 1) fun t => 1 + r (x + t) * (1 + sq b t)
  let l := l ++ (List.range places).map fun i =>
    let (free, top, w) := (u (7 + 2 * more + 2 * i) % 256, u (7 + 2 * more + 2 * i) / 256, u (8 + 2 * more + 2 * i))
    if top ≤ vars then eqAt (top - free) (fun t => r (x + free + t)) w else 0
  (List.range steps).foldl (fun l i =>
    let v (j : Nat) : Nat := u (7 + 2 * more + 2 * places + 3 * i + j)
    let of (n : Nat) : Val := if n = none_ then 0 else l.getD n 0
    l ++ [if (v 2).testBit 15 then of (v 0) + operand K r (ports + v 2 % 32768) * (of (v 0) + of (v 1)) else of (v 0) + of (v 1) * of (v 2)]) l

/-- `sum_(k < 192) c_k alpha^k`, the bits of `c_k`, a polynomial in `X`, those at `k` of the 64 values from word `at_` of the proof on. -/
def ring (alpha : Val) (at_ : Nat) : Val :=
  sum 192 fun k => basePoly ((List.range 64).foldl (fun s u => if (a (at_ + 3 * u + k / 64)).toNat.testBit (k % 64) then s ||| (1 <<< UInt64.ofNat u) else s) 0) * pow alpha k

/-- `sum_(i < 192) c_i prod_t (1 + r_t + z_t^(2^i))`: the ring switch's weight at `r` of `eq(z, .)`, with the coefficients of the key's tables. -/
def frob (alpha : Val) (n : Nat) (z r : Nat → Val) : Val :=
  let xs (i : Nat) : Val := base (K.w (K.at_ 16 + i))
  let s (i : Nat) : Val := (prod 64 fun j => if j = i then 1 else alpha + xs j) * xs (64 + i)
  let t (b : Nat) : Val := sum 3 fun v => pow alpha (64 * v) * sum 3 fun e => if (K.at_ (K.at_ 17 + 3 * b + v)).testBit e then pow K192.Z e else 0
  sum 192 fun i => s (i % 64) * t (i % 3) * prod n fun j => 1 + r j + sq (z j) i

/-- Where a program is: the unit that is next, the registers, where the body that runs was called and what its places are counted from, and the values that it laid. -/
structure At where
  pc : Nat
  r : Regs
  back : Nat := 0
  absorbed : Nat := 0
  drawn : Nat := 0
  laid : List UInt64 := []

/-- One operation, but the end. `none` when a value that must be zero is not, or a word not the one it must be; or when there is none of that number. -/
def step (s : At) : Option At :=
  let u (i : Nat) := K.unit (s.pc + i)
  let n := u 0 / 256
  let r := s.r
  let v (i : Nat) : Val := operand K r (u i)
  let go (len : Nat) (r : Regs) : Option At := some { s with pc := s.pc + len, r }
  let to (len dst : Nat) (x : Val) : Option At := (put r dst x).bind (go len)
  let check (len : Nat) (c : Prop) [Decidable c] : Option At := if c then go len r else none
  match u 0 % 256 with
  | 1 => go 3 (r.lay (u 1) n fun _ i => polyAt a (s.absorbed + u 2 + 3 * i))
  | 36 => go 3 (r.lay (u 1) n fun _ i => polyAt a (s.absorbed + u 2 + 3 * i))
  | 2 => go 3 (r.lay (u 1) n fun _ i => polyAt d (s.drawn + u 2 + 3 * i))
  | 3 =>
    let (p, q) := products K r (s.pc + 3 + n) (u 1 % 256)
    let m := u 1 / 256
    to (q + 2 * m - s.pc) (u 2) ((sum n fun i => v (3 + i)) + p + sum m fun i => K.scalar (K.unit (q + 2 * i)) * operand K r (K.unit (q + 2 * i + 1)))
  | 4 => to (3 + 2 * n) (u 1) (sum n fun i => if (a (u 2)).toNat.testBit (u (3 + 2 * i) % 64) then v (4 + 2 * i) else 0)
  | 5 => check 6 ((a (u 1)).toNat = u 2 + 65536 * (u 3 + 65536 * (u 4 + 65536 * u 5)))
  | 6 => check 3 (a (u 1) = a (u 2))
  | 7 => to 4 (u 1) (ring a (v 2) (u 3))
  | 8 => to (3 + 2 * n) (u 1) (frob K (v 2) n (fun i => v (3 + i)) fun i => v (3 + n + i))
  | 9 => check 3 ((d (u 1)).toNat % 2 ^ u 2 = 0)
  | 10 => to 4 (u 1) (v 2 * v 3)
  | 11 => to 4 (u 1) (v 2 + v 3)
  | 12 => to 5 (u 1) (v 2 + v 3 * v 4)
  | 13 => go 4 (r.lay (u 1) (u 2) fun _ i => eqAt n (fun t => r (u 3 + t)) i)
  | 14 => go 4 (r.lay (u 1) (u 2) fun r i => r (u 3 + i) + r (u 3 + u 2 + i))
  | 15 =>
    let x (i : Nat) : Val := polyAt d (s.drawn + u 5 + 3 * i)
    go 7 ((r.lay (u 1) (u 2) fun _ i => x i).set (u 1 + u 2) ((List.range (u 2)).foldl (fun c i => round K a n (u 6) (s.absorbed + u 4 + 3 * n * i) c (x i)) (v 3)))
  | 16 =>
    let x (i : Nat) : Val := polyAt d (s.drawn + u 5 + 3 * i)
    let c (i : Nat) : Val := polyAt a (s.absorbed + u 4 + 3 * i)
    go 6 ((r.lay (u 1) (u 2) fun _ i => x i).set (u 1 + u 2) ((List.range (u 2)).foldl (fun y i => c (2 * i) + x i * (y + c (2 * i + 1) + x i * c (2 * i + 1))) (v 3)))
  | 17 => go 7 ((r.set (u 1) (constants K r (u 2) (u 3) (u 4) (u 5) (u 6) (K.entryLen (u 2) + 1) 0 0)))
  | 18 => go 8 ((r.set (u 1) (terms K r (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (K.entryLen (u 2) + 1) 0 0 0)))
  | 19 => go (3 + u 2) (r.lay (u 1) (u 2) fun r i => operand K r (u (3 + i)))
  | 20 => if s.back = 0 then
      let l := runs K r (s.pc + 5) n
      some { s with pc := u 2, r := r.lay 0 l.length fun _ i => l.getD i 0, back := s.pc + 5 + 2 * n, absorbed := u 3, drawn := u 4 } else none
  | 21 => if s.back = 0 then none else some { s with pc := s.back, back := 0, absorbed := 0, drawn := 0 }
  | 22 => go 4 (r.lay (u 1) (u 2) fun _ i => r (u 3 + i))
  | 23 => to (2 + 2 * n) (u 1) (prod n fun i => prod (1 + u (2 + 2 * i) / 8192) fun j =>
      1 + r (u (2 + 2 * i) % 8192 + j) + operand K r (if u (3 + 2 * i) < 0xC000 then u (3 + 2 * i) + j else u (3 + 2 * i)))
  | 24 => to (3 + u 1 + 2 * n) (u 2) ((sum (u 1) fun i => v (3 + i)) + sum n fun i => v (3 + u 1 + 2 * i) * v (4 + u 1 + 2 * i))
  | 25 => to 4 (u 1) (sum n fun i => if (a (u 2)).toNat.testBit i then r (u 3 + i) else 0)
  | 26 => to (4 + n) (u 1) ((if u 3 = none_ then 0 else v 3) + sum n fun i => r (u 2 + i) * v (4 + i))
  | 27 => let l := runs K r (s.pc + 2) n; go (2 + 2 * n) (r.lay (u 1) l.length fun _ i => l.getD i 0)
  | 28 => go 6 (r.lay (u 1) (u 2) fun r i => r (u 4 + K.unit (u 3 + i) % 2 ^ n) * r (u 5 + K.unit (u 3 + i) / 2 ^ n))
  | 29 =>
    let block (i : Nat) : Nat × Nat := (K.unit (u 3 + 2 * i) % 32, K.unit (u 3 + 2 * i) / 32 * 65536 + K.unit (u 3 + 2 * i + 1))
    let e (i j : Nat) : Val := highest n (fun t => r (u 4 + t)) (block i).1 (block i).2 j
    go 5 ((List.range (u 2)).foldl (fun q i => (q.lay (u 1 + u 2 + 1) (block i).1 fun _ j => e i (j + 1)).set (u 1 + i) (e i (block i).1)) r)
  | 30 =>
    let l (i : Nat) := K.unit (u 2 + i)
    let (x, m, y, k) := (l 0, l 1, l 2, l 3)
    let z (t : Nat) : Val := r (u 3 + t)
    let p (t : Nat) : Val := r (u 4 + t)
    let first (i : Nat) : Val := cover K (u 2 + 4) x (fun t => z (6 + t)) i
    let second (j : Nat) : Val := cover K (u 2 + 4 + 2 * m) y (fun t => z (6 + x + t)) j
    let free (i : Nat) : Nat := min (l (4 + 2 * i) % 256) x
    let low (j : Nat) : Nat := min (l (4 + 2 * m + 2 * j) % 256) y
    let total := eqPt 6 z p * sum m fun i => first i * eqPt (free i) (fun t => z (6 + t)) (fun t => p (6 + t)) *
      sum k fun j => second j * r (u 5 + l (4 + 2 * (m + k) + k * i + j)) * eqPt (low j) (fun t => z (6 + x + t)) fun t => p (6 + free i + t)
    go 6 (((((r.lay (u 1 + 1) m fun _ i => first i).lay (u 1 + 1 + m) k fun _ j => second j).lay (u 1 + 1 + m + k) (x + 1) fun _ t => eqPt t (fun t => z (6 + t)) fun t => p (6 + t))).set (u 1) total)
  | 31 => go 5 (r.set (u 1) (sum (u 2) fun i => r (u 3 + i) * pow (v 4) i))
  | 32 => go 5 (r.lay (u 1) (u 2) fun r' i => r' (u 3 + i) * v 4)
  | 33 => go 5 (r.set (u 1) (sum (u 2) fun i => r (u 3 + i) * r (u 4 + i)))
  | 34 => let l := made K r (u 2) (u 3) (u 4) (u 5); go 6 (r.lay (u 1) (K.unit (u 2 + 6)) fun _ i => l.getD (K.unit (u 2 + 7 + 2 * K.unit (u 2 + 3) + 2 * K.unit (u 2 + 4) + 3 * K.unit (u 2 + 5) + i)) 0)
  | _ => none

/-- `laid` are the words of the values `x` as a proof has them. -/
def Lays (laid : List UInt64) (x : List Val) : Prop := laid.length = 3 * x.length ∧ ∀ i, i < x.length → polyAt (fun j => laid.getD j 0) (3 * i) = x.getD i 0

/-- **The program goes from one place to another.** An operation that keeps values it worked on in registers after its own, as `CONSTANTS`, `ROWS`, `SELECTORS`, `TILING` and `RUNS` do, may leave
anything there: a key's program reads of those only what `step` says. -/
inductive Steps : At → At → Prop where
  | refl (s) : Steps s s
  | step {s t u} : K.unit s.pc % 256 ≠ 0 → K.unit s.pc % 256 ≠ 35 → step K a d s = some t → Steps t u → Steps s u
  /-- `LAID`: the values go to the transcript, whose one turn that has laid words absorbs them. In registers they are a proof's words. -/
  | laid {s u} (l : List UInt64) (q : Regs) : K.unit s.pc % 256 = 35 → s.laid = [] → Lays l ((List.range (K.unit (s.pc + 2))).map fun i => operand K s.r (K.unit (s.pc + 3 + i))) →
      (∀ i, (i < K.unit (s.pc + 1) ∨ K.unit (s.pc + 1) + K.unit (s.pc + 2) ≤ i) → q i = s.r i) → Steps { s with pc := s.pc + 3 + K.unit (s.pc + 2), r := q, laid := l } u → Steps s u

/-- **The key's program comes to its end** on the words `a` of a proof and the words `d` that are drawn, and lays `laid`; whatever the registers held. -/
def Ran (laid : List UInt64) : Prop := ∃ (r : Regs) (e : At), Steps K a d ⟨K.at_ 47, r, 0, 0, 0, []⟩ e ∧ K.unit e.pc % 256 = 0 ∧ e.laid = laid
end

/-! ## The openings -/

section
variable (H : Hash) (K : Key) (a d : Words)

def domain : Nat := K.at_ 18
def stages : Nat := K.at_ 19
def vars (s : Nat) : Nat := K.at_ (26 + s)
/-- The variables folded before stage `s`. -/
def foldsTo (s : Nat) : Nat := ((List.range s).map (vars K)).sum
/-- The words of step `t`: the offset, then what each bit of a place adds, from the second on; the first adds one. -/
def stepWord (t i : Nat) : UInt64 := K.w (K.at_ 24 + t * domain K - t * (t - 1) / 2 + i)
/-- The coordinate of point `j` of the code after `t` folds. -/
def point (t j : Nat) : Val := base (stepWord K t 0) + sum (domain K - t) fun i => if j.testBit i then if i = 0 then 1 else base (stepWord K t i) else 0

/-- The queries: the drawn words' low bits, in order and each once. -/
def queries : List Nat := (((List.range (K.at_ 20)).map fun i => (d (K.at_ 22 + i)).toNat % 2 ^ (domain K - vars K 0)).mergeSort (· ≤ ·)).eraseDups
/-- The places that stage `s` reads. -/
def placesOf : Nat → List Nat
  | 0 => queries K d
  | s + 1 => ((placesOf s).map (· / 2 ^ vars K (s + 1))).eraseDups

/-- Fold `t`, with its two challenges, of two neighbours: `lo + (x + alpha + beta y) (lo + hi)`, `x` the point's coordinate and `y` that after another fold. -/
def foldAt (t j : Nat) (lo hi : Val) : Val :=
  let at_ := K.at_ (K.at_ 25 + t)
  lo + (point K t (2 * j) + polyAt d at_ + polyAt d (at_ + 3) * point K (t + 1) j) * (lo + hi)
/-- The folds of stage `s` over a fiber `f` at the place `p`, from the `t`-th on, `n` more. -/
def foldFiber (p first : Nat) : Nat → Nat → (Nat → Val) → Val
  | 0, _, f => f 0
  | n + 1, t, f => foldFiber p first n (t + 1) fun u => foldAt K d (first + t) (p * 2 ^ n + u) (f (2 * u)) (f (2 * u + 1))

def be64 (x : Nat) : List UInt8 := (List.range 8).map fun i => (x / 256 ^ (7 - i)).toUInt8
/-- What a node or a leaf hashes before its words: which it is, the tree, the level and the place. -/
def nodeHead (kind : UInt8) (tree level place : Nat) : List UInt8 := [kind, 0, 0, 0, 0, 0, 0, 0, tree.toUInt8, 0, 0, 0, 0, 0, 0, 0, level.toUInt8] ++ be64 place ++ [0]

/-- `root` is the root of a tree of height `n - level` over nodes of this level, one of which, at `place`, is `node`; the siblings on its way up are given by some words. -/
inductive Under (tree n : Nat) (root : Nat → UInt64) : Nat → Nat → (Nat → UInt64) → Prop where
  | top {x : Nat → UInt64} : (∀ i, i < 4 → x i = root i) → Under tree n root n 0 x
  | up {level place : Nat} {x other : Nat → UInt64} : level < n →
      Under tree n root (level + 1) (place / 2) (H (nodeHead 0x1B tree (level + 1) (place / 2) ++
        if place % 2 = 0 then bytesOf x 0 4 ++ bytesOf other 0 4 else bytesOf other 0 4 ++ bytesOf x 0 4)) → Under tree n root level place x

/-- The fibers of a stage: by place, their words. The first stage's are of the base field, one word a value, and a later one's of three. -/
def width (s : Nat) : Nat := if s = 0 then 1 else 3
def fiberVal (s : Nat) (f : Words) (i : Nat) : Val := if s = 0 then basePoly (f i) else polyAt f (3 * i)

/-- **The openings**: at each place that a stage reads there is a fiber whose hash is under the root that the transcript has, whose values are the folds of the stage before where there are any, and the last
folds are the final polynomial's values. -/
def Opened : Prop :=
  ∃ fiber : Nat → Nat → Words,
    let fold (s p : Nat) : Val := foldFiber K d p (foldsTo K s) (vars K s) 0 (fiberVal s (fiber s p))
    (∀ s, s < stages K → ∀ p ∈ placesOf K d s,
      Under H s (domain K - foldsTo K (s + 1)) (fun i => a (K.at_ (34 + s) + i)) 0 p (H (nodeHead 0x1A s 0 p ++ bytesOf (fiber s p) 0 (width s * 2 ^ vars K s)))) ∧
    (∀ s, s + 1 < stages K → ∀ p ∈ placesOf K d s, fiberVal (s + 1) (fiber (s + 1) (p / 2 ^ vars K (s + 1))) (p % 2 ^ vars K (s + 1)) = fold s p) ∧
    ∀ p ∈ placesOf K d (stages K - 1), fold (stages K - 1) p =
      let n := K.at_ 21
      let c (i : Nat) : Val := polyAt a (K.at_ 23 + 3 * i)
      -- The final polynomial: its first `2^n` coefficients by the coordinates of the point after each fold, and one more by the last.
      (sum (2 ^ n) fun i => c i * prod n fun t => if i.testBit t then point K (foldsTo K (stages K) + t) (p / 2 ^ t) else 1) * (if n = 0 then 0 else 1) + c (2 ^ n) * point K (foldsTo K (stages K) + n) (p / 2 ^ n)
end

/-- **What a check that is done says of its key and its proof**, whose words are `a`. -/
def Good (H : Hash) (K : Key) (a : Words) : Prop := ∃ (d : Words) (laid : List UInt64), Drawn H K a d laid ∧ Ran K a d laid ∧ Opened H K a d

end SolanaLift.Crank.Meaning
