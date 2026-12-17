import Std

/-! Conditional algebra for consensus/src/delta.rs. A term is the whole serialized
live image, including the account key (`Image`), or anything a lattice hash is taken of: the
algebra is stated for terms of any type `T` with decidable equality (`DeltaOn T`, `LatticeOn T`).
Absence contributes no term. -/
namespace SignedDifference

abbrev Image := List UInt8
abbrev Coord := Fin 1024
abbrev LatticeOn (T : Type) := T → Coord → Fin 65536
abbrev Lattice := LatticeOn Image

structure DeltaOn (T : Type) where
  post : List T
  pre : List T

abbrev Delta := DeltaOn Image

variable {T : Type} [DecidableEq T]

/-- Weakened consequences of one row per key and no unchanged rows.
The budget counts live images separately on each side. -/
structure Canonical (d : DeltaOn T) (budget : Nat) : Prop where
  postUnique : d.post.Nodup
  preUnique : d.pre.Nodup
  noCancellation : ∀ x ∈ d.post, x ∉ d.pre
  postBound : d.post.length ≤ budget
  preBound : d.pre.length ≤ budget

def sum (xs : List T) (f : T → Int) := (xs.map f).sum

def value (L : LatticeOn T) (i : Coord) (x : T) : Int := (L x i).val

def net (d : DeltaOn T) (L : LatticeOn T) (i : Coord) : Int :=
  sum d.post (value L i) - sum d.pre (value L i)

def advance (parent : Coord → Int) (d : DeltaOn T) (L : LatticeOn T) (i : Coord) :=
  (parent i + net d L i) % 65536

def bit (xs : List T) (x : T) : Int := if x ∈ xs then 1 else 0

def signed (d : DeltaOn T) (x : T) : Int := bit d.post x - bit d.pre x

def distinct : List T → List T
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

@[simp] theorem distinct_mem (x : T) (xs : List T) :
    x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons y ys ih =>
    rw [distinct]
    split
    · rename_i h
      simp only [ih, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (fun eq => eq.symm ▸ h) id⟩
    · simp only [List.mem_cons, ih]

theorem distinct_spec (xs : List T) :
    (distinct xs).Nodup ∧ (distinct xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [distinct]
  | cons y ys ih =>
    rw [distinct]
    split
    · exact ⟨ih.1, Nat.le.step ih.2⟩
    · rename_i h
      exact ⟨List.nodup_cons.mpr ⟨by simpa using h, ih.1⟩, Nat.succ_le_succ ih.2⟩

omit [DecidableEq T] in
theorem sum_sub (xs : List T) (f g : T → Int) :
    sum xs (fun x => f x - g x) = sum xs f - sum xs g := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    simp only [sum, List.map_cons, List.sum_cons] at *
    omega

omit [DecidableEq T] in
theorem sum_add (xs : List T) (f g : T → Int) :
    sum xs (fun x => f x + g x) = sum xs f + sum xs g := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    simp only [sum, List.map_cons, List.sum_cons] at *
    omega

omit [DecidableEq T] in
theorem sum_zero (xs : List T) : sum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => simp [sum]
  | cons a l ih => simpa [sum] using ih

theorem single (xs : List T) (x : T) (v : Int) (h : xs.Nodup) :
    sum xs (fun y => if y = x then v else 0) = if x ∈ xs then v else 0 := by
  induction xs with
  | nil => simp [sum]
  | cons y ys ih =>
    obtain ⟨hn, hu⟩ := List.nodup_cons.mp h
    have e := ih hu
    simp only [sum, List.map_cons, List.sum_cons] at *
    by_cases eq : y = x
    · subst y
      simp [e, hn]
    · simp [e, eq, Ne.symm eq]

theorem masked (xs ys : List T) (f : T → Int) (hx : xs.Nodup)
    (hy : ys.Nodup) (covered : ∀ x ∈ ys, x ∈ xs) :
    sum xs (fun x => bit ys x * f x) = sum ys f := by
  induction ys with
  | nil => simpa [bit, sum] using sum_zero xs
  | cons y ys ih =>
    obtain ⟨hn, hu⟩ := List.nodup_cons.mp hy
    have tail := ih hu (fun x h => covered x (List.mem_cons_of_mem _ h))
    have head := single xs y (f y) hx
    have hyx : y ∈ xs := covered y (by simp)
    simp only [hyx, ↓reduceIte] at head
    have terms : (fun x => bit (y::ys) x * f x) =
        (fun x => (if x = y then f y else 0) + bit ys x * f x) := by
      funext x
      by_cases e : x = y
      · subst x
        simp [bit, hn]
      · simp [bit, e]
    rw [terms,sum_add,head,tail]
    simp [sum]

theorem expand (d : DeltaOn T) (L : LatticeOn T) (i : Coord) (xs : List T)
    {n : Nat} (hd : Canonical d n) (hu : xs.Nodup)
    (hp : ∀ x ∈ d.post, x ∈ xs) (hn : ∀ x ∈ d.pre, x ∈ xs) :
    sum xs (fun x => signed d x * value L i x) = net d L i := by
  simp only [signed, Int.sub_mul, sum_sub, net]
  rw [masked xs d.post _ hu hd.postUnique hp, masked xs d.pre _ hu hd.preUnique hn]

/-- A nontrivial bounded relation in the Agave lattice, supported on
distinct encodings, with a positive coefficient on the disputed image. -/
def Relation (L : LatticeOn T) (limit : Nat) (target : T) : Prop :=
  ∃ (xs : List T) (c : T → Int), xs.Nodup ∧ xs.length ≤ limit ∧
    target ∈ xs ∧ 0 < c target ∧
    (∀ x, -2 ≤ c x ∧ c x ≤ 2) ∧
    ∀ i, sum xs (fun x => c x * value L i x) % 65536 = 0

/-- W is a submitted net change table, D the actual net changes. If W
introduces a false live image at the same endpoints, exhibit a relation. -/
def Extracted (L : LatticeOn T) (limit : Nat) (W D : DeltaOn T) (target : T) : Prop :=
  let xs := distinct (W.post ++ W.pre ++ D.post ++ D.pre)
  let c := fun x => signed W x - signed D x
  xs.Nodup ∧ xs.length ≤ limit ∧ target ∈ xs ∧ 0 < c target ∧
    (∀ x, -2 ≤ c x ∧ c x ≤ 2) ∧
    ∀ i, sum xs (fun x => c x * value L i x) % 65536 = 0

theorem extraction {W D : DeltaOn T} {m n : Nat} (hw : Canonical W m)
    (hd : Canonical D n) (parent : Coord → Int) (L : LatticeOn T)
    (same : advance parent W L = advance parent D L) (target : T)
    (shown : target ∈ W.post) (falseClaim : target ∉ D.post) :
    Extracted L (2*m + 2*n) W D target := by

  let xs := distinct (W.post ++ W.pre ++ D.post ++ D.pre)
  have hu : xs.Nodup := (distinct_spec _).1
  refine ⟨hu, ?_, ?_, ?_, ?_, ?_⟩
  · have bound := (distinct_spec (W.post ++ W.pre ++ D.post ++ D.pre)).2
    simp only [List.length_append] at bound
    have := hw.postBound
    have := hw.preBound
    have := hd.postBound
    have := hd.preBound
    omega
  · simp [shown]
  · simp only [signed, bit, shown, falseClaim, hw.noCancellation target shown, ↓reduceIte]
    split <;> omega
  · intro x
    simp only [signed, bit]
    split <;> split <;> split <;> split <;> omega
  · intro i
    simp only [Int.sub_mul, sum_sub]
    rw [expand W L i xs hw hu (by intro x hx; simp [xs, hx]) (by intro x hx; simp [xs, hx]),
        expand D L i xs hd hu (by intro x hx; simp [xs, hx]) (by intro x hx; simp [xs, hx])]
    have eq := congrFun same i
    unfold advance at eq
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at eq
    rwa [show net W L i - net D L i = parent i + net W L i - (parent i + net D L i) by omega]

theorem false_positive {W D : DeltaOn T} {m n : Nat} (hw : Canonical W m)
    (hd : Canonical D n) (parent : Coord → Int) (L : LatticeOn T)
    (same : advance parent W L = advance parent D L) (target : T)
    (shown : target ∈ W.post) (falseClaim : target ∉ D.post) :
    Relation L (2*m + 2*n) target := by
  exact ⟨distinct (W.post ++ W.pre ++ D.post ++ D.pre),
    fun x => signed W x - signed D x, extraction hw hd parent L same target shown falseClaim⟩

/-- Coordinate-level fold for a list of signed terms. Here coefficients
are arbitrary integers so the same fold can audit the extracted relation. -/
def roll (terms : List Int) (start : Int) : Int :=
  terms.foldl (fun v t => (v + t) % 65536) (start % 65536)

theorem roll_eq (terms : List Int) (start : Int) :
    roll terms start = (start + terms.sum) % 65536 := by
  induction terms generalizing start with
  | nil => simp [roll]
  | cons a xs ih =>
    have first : roll (a::xs) start = roll xs (start + a) := by
      simp only [roll, List.foldl_cons]
      congr 1
      omega
    rw [first, ih, List.sum_cons, Int.add_assoc]

/-- A coefficient of two can discard one bit per coordinate. -/
theorem twice_zero_iff (s : Int) :
    2 * s % 65536 = 0 ↔ s % 32768 = 0 := by omega

/-- A shared endpoint with an erroneous positive need not force a
unit coefficient in the extracted relation. Swap two distinct encodings
whose images agree mod 32768. This is a toy linear map, not BLAKE3. -/
example :
    let L : Lattice := fun x _ => if x = [0] then 32768 else 0
    let W : Delta := ⟨[[0]], [[1]]⟩
    let D : Delta := ⟨[[1]], [[0]]⟩
    Canonical W 1 ∧ Canonical D 1 ∧
    (∀ p, advance p W L = advance p D L) ∧
    [0] ∈ W.post ∧ [0] ∉ D.post ∧
    (∀ x, (signed W x - signed D x) % 2 = 0) := by
  dsimp
  refine ⟨?_, ?_, ?_, by simp, by decide, ?_⟩
  · constructor <;> simp
  · constructor <;> simp
  · intro p
    funext i
    simp [advance, net, sum, value]
    omega
  · intro x
    simp [signed, bit]
    split <;> split <;> omega

end SignedDifference
