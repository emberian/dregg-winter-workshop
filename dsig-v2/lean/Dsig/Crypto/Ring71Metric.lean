/-!
# `Dsig.Crypto.Ring71Metric` — exact certificates for the Ring71 power-basis ceilings

The rational inequalities behind `docs/notes/ring71-metric.md`: the smallest uniform integer
multiplier on the Euclidean norm of power-basis lifts under multiplication by a challenge of
`crates/dsig-lattice-pcs/src/ring71.rs` is 85 for Standard128 (30 signs, 11 doubled) and 78
for Everyday80 (28 signs, 9 doubled).

For each challenge shape `(t₁, t₂)` with squared Fourier peak cap `M`, half energy
`H = 71 (t₁ + 4 t₂) / 2` and squared bound `B`, `certifies` evaluates exactly:

* the upper bound: `(S(t₁+t₂) + S(t₂))² ≤ M` with `S(m) = sin(mπ/142)/sin(π/142)` bracketed by
  `π ∈ [333/106, 355/113]` and alternating Taylor partial sums of sine on `[0, 1]`, then
  `M ≤ H ≤ 2M`, `M < B` and `2M/(B−M) + 2(H−M)/(B−H+M) ≤ 1`, the weighted Cauchy–Schwarz
  condition of the note;
* the lower bound: for the alternating challenge with the middle `t₂` positions doubled, the
  reduction matrix `T` (rows of the cyclic product minus coordinate 70) and the vector
  `x = TᵀT r` for the row `r` producing `h₇₀`, the exact ratio `‖Tx‖²/‖x‖²` lies in
  `((⌈√B⌉ − 1)², B]`.

The analytic steps (monotone sine, the regular 142-gon bound, convexity of `a/(B−a)`) are the
note's argument; these checks are the arithmetic it rests on, evaluated by `#guard`.
-/

namespace Dsig.Crypto.Ring71Metric

def N : Nat := 71

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- Alternating Taylor partial sum of sine with `terms` terms. -/
def sine (x : Rat) (terms : Nat) : Rat :=
  (List.range terms).foldl
    (fun acc i => acc + (-1 : Rat) ^ i * x ^ (2 * i + 1) / (factorial (2 * i + 1) : Rat)) 0

/-- Squared Fourier peak bound `(S(t₁+t₂) + S(t₂))²`, upper Taylor sums over a lower `sin(π/142)`. -/
def peakSq (t1 t2 : Nat) : Rat :=
  let lo : Rat := (333 : Rat) / 106 / (2 * N)
  let hi : Rat := (355 : Rat) / 113 / (2 * N)
  let peak := (sine ((t1 + t2 : Nat) * hi) 5 + sine ((t2 : Nat) * hi) 5) / sine lo 2
  peak * peak

/-- The challenge with alternating signs and the middle `t₂` of its `t₁ + t₂` positions doubled. -/
def challenge (t1 t2 : Nat) : List Int :=
  (List.range N).map fun i =>
    if i < t1 + t2 then
      (if i % 2 = 0 then 1 else -1) * (if t1 / 2 ≤ i ∧ i < t1 / 2 + t2 then 2 else 1)
    else 0

def dot (a b : List Int) : Int := (List.zipWith (· * ·) a b).foldl (· + ·) 0

def transpose (m : List (List Int)) : List (List Int) :=
  (List.range (m.headD []).length).map fun j => m.map fun row => row.getD j 0

def apply (m : List (List Int)) (x : List Int) : List Int := m.map (dot · x)

/-- `‖Tx‖² / ‖x‖²` for the reduction matrix `T` of `challenge t1 t2` and `x = TᵀT r`. -/
def attained (t1 t2 : Nat) : Rat :=
  let c := challenge t1 t2
  let d := N - 1
  let at_ (k : Nat) : Int := c.getD (k % N) 0
  let m := (List.range d).map fun i => (List.range d).map fun j => at_ (i + N - j) - at_ (d - j)
  let r := (List.range d).map fun j => at_ (d - j)
  let x := apply (transpose m) (apply m r)
  let y := apply m x
  ((dot y y : Int) : Rat) / ((dot x x : Int) : Rat)

def isqrt (n : Nat) : Nat := Id.run do
  let mut r := 0
  for k in [0:n.log2 / 2 + 2] do
    let bit := 2 ^ (n.log2 / 2 + 1 - k)
    if (r + bit) * (r + bit) ≤ n then r := r + bit
  return r

def ceiling (bound : Nat) : Nat := isqrt (bound - 1) + 1

def certifies (t1 t2 cap bound : Nat) : Bool :=
  let half := N * (t1 + 4 * t2) / 2
  let rem := half - cap
  let c := challenge t1 t2
  let ratio := attained t1 t2
  decide (peakSq t1 t2 ≤ cap) && decide (cap ≤ half) && decide (rem ≤ cap) && decide (cap < bound)
    && decide (2 * (cap : Rat) / (bound - cap : Nat) + 2 * (rem : Rat) / (bound - rem : Nat) ≤ 1)
    && c.getD 70 1 == 0
    && (c.filter (·.natAbs == 1)).length == t1 && (c.filter (·.natAbs == 2)).length == t2
    && decide ((((ceiling bound - 1) ^ 2 : Nat) : Rat) < ratio) && decide (ratio ≤ bound)

-- Standard128: 30 signs, 11 doubled. Squared bound 7183, integer ceiling 85.
#guard certifies 30 11 2163 7183
#guard ceiling 7183 = 85
#guard (attained 30 11).floor = 7058

-- Everyday80: 28 signs, 9 doubled. Squared bound 6079, integer ceiling 78.
#guard certifies 28 9 1764 6079
#guard ceiling 6079 = 78
#guard (attained 28 9).floor = 5942

-- The simple bound `‖c‖₁² + 71 ‖c‖²` of the note's first section.
#guard (30 + 2 * 11) ^ 2 + 71 * (30 + 4 * 11) = 7958
#guard (28 + 2 * 9) ^ 2 + 71 * (28 + 4 * 9) = 6660

end Dsig.Crypto.Ring71Metric
