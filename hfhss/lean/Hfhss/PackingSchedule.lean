/-!
# `Hfhss.PackingSchedule` — switch schedules for full-ring packing

The schedules of `docs/notes/packing-bsgs.md` for the two-sign chain of
`crates/dark-pouw/src/stream_reinspire.rs` (`Engine::chain_with_team`). A schedule combines
leaves `x₀, …, x_{m−1}` into `Σ T^k x_k` using only `plus` and `shift x h = T^h x`, where each
`shift` is one key switch with rotation key `h`.

* `serial`: Horner, `x₀ + T(x₁ + T(x₂ + …))`.
* `blocked`: Horner inside blocks of `width`, then Horner over the blocks with stride `width`.
* `direct`: each block as `Σ T^b x_b` directly, then the blocks directly with stride `width`.
* `binary`: pairwise reduction with doubling stride; an odd tail keeps its position until the
  next larger stride.

Two interpretations are evaluated by `#guard`:

* tagged terms (`Tagged`): each leaf is its index with shift zero, `shift` adds to every shift
  and `plus` concatenates. A schedule is correct on `m` leaves exactly when the result is a
  permutation of `(k, k)` for `k < m`; checked for every length 1 to 65 at widths 4 and 32.
* cost (`Cost`): `shift` adds one to the depth and records its key, `plus` takes the larger
  depth. At degree 4096 (`m = 2048`, width 32) this gives the note's work, depth and key
  counts: serial (2047, 2047, 1), blocked (2047, 94, 2), direct (2047, 2, 94),
  binary (2047, 11, 11).

The module also checks the digit facts of the note at the production modulus.
-/

namespace Hfhss.PackingSchedule

structure Alg (α : Type) where
  shift : α → Nat → α
  plus : α → α → α

inductive Mode | serial | blocked | direct | binary
  deriving DecidableEq, Repr

/-- Horner with `stride`, or the direct sum `x₀ + Σ_{i>0} shift xᵢ (i·stride)`. -/
def fold {α : Type} (A : Alg α) (stride : Nat) (direct : Bool) : List α → Option α
  | [] => none
  | x :: xs =>
    if direct then
      some ((xs.zipIdx 1).foldl (fun acc (y, i) => A.plus acc (A.shift y (i * stride))) x)
    else
      match (x :: xs).reverse with
      | [] => none
      | last :: rest => some (rest.foldl (fun acc y => A.plus y (A.shift acc stride)) last)

def chunks {α : Type} (width : Nat) (xs : List α) : List (List α) :=
  if width = 0 then [xs] else
  (List.range ((xs.length + width - 1) / width)).map fun i => (xs.drop (i * width)).take width

def pairUp {α : Type} (A : Alg α) (stride : Nat) : List α → List α
  | x :: y :: rest => A.plus x (A.shift y stride) :: pairUp A stride rest
  | rest => rest

def binary {α : Type} (A : Alg α) : Nat → Nat → List α → Option α
  | 0, _, _ => none
  | fuel + 1, stride, xs =>
    match xs with
    | [] => none
    | [x] => some x
    | _ => binary A fuel (2 * stride) (pairUp A stride xs)

def schedule {α : Type} (A : Alg α) (mode : Mode) (width : Nat) (xs : List α) : Option α :=
  match mode with
  | .binary => binary A (xs.length + 1) 1 xs
  | .serial => fold A 1 false xs
  | .blocked | .direct =>
    let direct := mode == .direct
    ((chunks width xs).mapM (fold A 1 direct)).bind (fold A width direct)

/-- Leaf index and accumulated rotation. -/
def Tagged : Alg (List (Nat × Nat)) where
  shift ts h := ts.map fun (i, s) => (i, s + h)
  plus := (· ++ ·)

def sumsEveryLeafOnce (mode : Mode) (width m : Nat) : Bool :=
  match schedule Tagged mode width ((List.range m).map fun k => [(k, 0)]) with
  | none => false
  | some ts => ts.length == m && (List.range m).all fun k => ts.count (k, k) == 1

/-- Depth and the keys used, one entry per switch. -/
def Cost : Alg (Nat × List Nat) where
  shift c h := (c.1 + 1, h :: c.2)
  plus a b := (max a.1 b.1, a.2 ++ b.2)

/-- `(work, depth, distinct keys)`. -/
def counts (mode : Mode) (m width : Nat) : Option (Nat × Nat × Nat) :=
  (schedule Cost mode width (List.replicate m (0, []))).map fun (d, ks) =>
    (ks.length, d, ks.eraseDups.length)

#guard [Mode.serial, .blocked, .direct, .binary].all fun mode =>
  [4, 32].all fun width => (List.range 65).all fun m => sumsEveryLeafOnce mode width (m + 1)

#guard counts .serial 2048 32 = some (2047, 2047, 1)
#guard counts .blocked 2048 32 = some (2047, 94, 2)
#guard counts .direct 2048 32 = some (2047, 2, 94)
#guard counts .binary 2048 32 = some (2047, 11, 11)

/-! ## Digits at the production modulus -/

def q : Int := 288230373735792641

def center (c : Int) : Int := (c + q / 2) % q - q / 2

/-- Centered base-`z` digits like `decompose`, keeping the final carry whole. -/
def digits (c z : Int) (ell : Nat) : List Int := Id.run do
  let mut v := center c
  let mut ds : List Int := []
  for _ in [0:ell - 1] do
    let d := (v + z / 2) % z - z / 2
    ds := ds ++ [d]
    v := (v - d) / z
  return ds ++ [v]

def recombine (ds : List Int) (z : Int) : Int :=
  (ds.zipIdx).foldl (fun acc (d, i) => acc + d * z ^ i) 0

-- Three centered base-2¹⁹ digits cannot cover q; the final carry reaches ±2¹⁹ at ±(q−1)/2.
#guard (2 : Int) ^ 57 < q
#guard digits (q / 2) (2 ^ 19) 3 = [0, -2304, 2 ^ 19]
#guard digits (-(q / 2)) (2 ^ 19) 3 = [0, 2304, -(2 ^ 19)]
#guard [q / 2, -(q / 2)].all fun c => recombine (digits c (2 ^ 19) 3) (2 ^ 19) == center c

-- The current eight base-256 digits stay in [−128, 127] at both endpoints.
#guard [q / 2, q / 2 - q].all fun c =>
  (digits c 256 8).all (fun d => -128 ≤ d && d ≤ 127) && recombine (digits c 256 8) 256 == center c

-- One reused baby error of 1 with F₀ = 1 after four giant terms at degree 32 is the centered
-- 4 · 32⁻¹ mod q, which is −(q−1)/8.
#guard (32 * (-(q - 1) / 8) - 4) % q = 0 ∧ center (-(q - 1) / 8) = -(q - 1) / 8

end Hfhss.PackingSchedule
