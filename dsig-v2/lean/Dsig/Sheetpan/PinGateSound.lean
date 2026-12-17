import Dsig.Sheetpan.PinGate
import Dsig.Sheetpan.RegionSem

/-!
# `Dsig.Sheetpan.PinGateSound`: what the pin rows compute

`total_eq`: on every table satisfying the two regions and the lift link of
`PinGate.piece p`, the total slot holds

    static + alpha ^ (finals + 4) * beta * Σ_{i < count} eq(tau, i) * pin i

where `eq(tau, i)` is the multilinear Lagrange weight of index `i`. The
subject is the definition `dsig-sheetpan` compiles and registers.
-/

namespace Dsig.Sheetpan.PinGateSound

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.PinGate

set_option autoImplicit false

variable {F : Type} [CommRing F]

/-- `Σ_{i < n} f i`. -/
def sumTo (f : Nat → F) : Nat → F
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- The Lagrange weight of index `i` on its low `bits` bits:
    `Π_{k < bits} (if bit k of i then τ k else 1 + τ k)`. -/
def eqw (τ : Nat → F) : Nat → Nat → F
  | 0, _ => 1
  | k + 1, i => eqw τ k i * (if i.testBit k then τ k else 1 + τ k)

/-- The multilinear extension of `pin 0, …, pin (count - 1)`, padded with
    zeros, at the point `τ`. -/
def mle (τ : Nat → F) (bits count : Nat) (pin : Nat → F) : F :=
  sumTo (fun i => eqw τ bits i * pin i) count

theorem sumTo_congr {f g : Nat → F} : ∀ n, (∀ j, j < n → f j = g j) → sumTo f n = sumTo g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumTo, sumTo, sumTo_congr n (fun j hj => h j (by omega)), h n (by omega)]

theorem sumTo_add (f : Nat → F) (m : Nat) :
    ∀ n, sumTo f (m + n) = sumTo f m + sumTo (fun j => f (m + j)) n
  | 0 => by simp [sumTo]; grind
  | n + 1 => by
    rw [← Nat.add_assoc, sumTo, sumTo, sumTo_add f m n]; grind

theorem sumTo_mul (c : F) (f : Nat → F) :
    ∀ n, sumTo (fun j => c * f j) n = c * sumTo f n
  | 0 => by simp [sumTo]; grind
  | n + 1 => by rw [sumTo, sumTo, sumTo_mul c f n]; grind

theorem sumTo_zero {f : Nat → F} : ∀ n, (∀ j, j < n → f j = 0) → sumTo f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    rw [sumTo, sumTo_zero n (fun j hj => h j (by omega)), h n (by omega)]; grind

theorem eqw_high (τ : Nat → F) (k j : Nat) :
    ∀ m, m ≤ k → eqw τ m (2 ^ k + j) = eqw τ m j
  | 0, _ => rfl
  | m + 1, h => by
    rw [eqw, eqw, eqw_high τ k j m (by omega), Nat.testBit_two_pow_add_gt (by omega)]

/-- The partial sum over the block of `2 ^ k` indices starting at `i * 2 ^ k`. -/
def level (τ : Nat → F) (P : Nat → F) (k i : Nat) : F :=
  sumTo (fun j => eqw τ k j * P (i * 2 ^ k + j)) (2 ^ k)

theorem level_succ (τ : Nat → F) (P : Nat → F) (k i : Nat) :
    level τ P (k + 1) i = (1 + τ k) * level τ P k (2 * i) + τ k * level τ P k (2 * i + 1) := by
  unfold level
  rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by omega, sumTo_add, ← sumTo_mul, ← sumTo_mul]
  congr 1
  · apply sumTo_congr
    intro j hj
    rw [eqw, Nat.testBit_lt_two_pow hj, show i * (2 ^ k + 2 ^ k) + j = 2 * i * 2 ^ k + j by
      rw [Nat.mul_add, Nat.mul_assoc, Nat.two_mul]]
    simp; grind
  · apply sumTo_congr
    intro j hj
    rw [eqw, eqw_high τ k j k (Nat.le_refl k), Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow hj,
      show i * (2 ^ k + 2 ^ k) + (2 ^ k + j) = (2 * i + 1) * 2 ^ k + j by
        rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.two_mul, Nat.one_mul]; omega]
    simp; grind

theorem level_zero (τ : Nat → F) (P : Nat → F) (k i : Nat)
    (h : ∀ j, P (i * 2 ^ k + j) = 0) : level τ P k i = 0 :=
  sumTo_zero _ fun j _ => by rw [h j]; grind

theorem sumTo_cut (g p : Nat → F) (c : Nat) :
    ∀ n, c ≤ n → sumTo (fun j => g j * (if j < c then p j else 0)) n = sumTo (fun j => g j * p j) c
  | 0, h => by rw [show c = 0 by omega]; rfl
  | n + 1, h => by
    by_cases hc : c = n + 1
    · subst hc
      exact sumTo_congr _ fun j hj => by simp [hj]
    · rw [sumTo, sumTo_cut g p c n (by omega)]
      simp [show ¬ n < c by omega]; grind

/-! ## Reading the rows -/

theorem ifT {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifF {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

variable (d : Decode F) (w : Seg)

/-- The element in single-slot lane `L` of the `pin` segment. -/
def X (L : Nat) : F := cell d 0 w L 0

/-- Public word `i` of the child statement, as placed in the `pin` segment. -/
def pin (i : Nat) : F := d.gf (w (packWord i))

variable {d w}

omit [CommRing F] in
theorem cell_congr {sv sv' a b a' b' : Nat} (h : a * 2 ^ sv + b = a' * 2 ^ sv' + b') :
    cell d sv w a b = cell d sv' w a' b' := by
  simp only [cell, h]

theorem eval_cell (hd : d.Lawful) (sv l s : Nat) (r : LaneRef) :
    Term.eval d sv w l { slot := s, lane := r } = cell d sv w (r.resolve l) s := by
  simp only [Term.eval, hd.frob]; grind

theorem eval_frob (hd : d.Lawful) (sv l s k : Nat) (r : LaneRef) :
    Term.eval d sv w l { slot := s, frob := k, lane := r } = cell d sv w (r.resolve l) s ^ 2 ^ k := by
  simp only [Term.eval, hd.frob]

theorem eval_gf (hd : d.Lawful) (sv l s j : Nat) :
    Term.eval d sv w l { slot := s, gf := some j } = d.gf (w ((l * 2 ^ sv + s) * 8 + j)) := by
  simp only [Term.eval, hd.frob, LaneRef.resolve]; grind

theorem lin0 (hd : d.Lawful) (sv l : Nat) : Lin.eval d sv w l {} = 0 := by
  simp [Lin.eval, Limbs.eval, hd.zero]

theorem lin1 (hd : d.Lawful) (sv l : Nat) (t : Term) :
    Lin.eval d sv w l { terms := [t] } = t.eval d sv w l := by
  simp [Lin.eval, Limbs.eval, hd.zero]; grind

theorem lin2 (hd : d.Lawful) (sv l : Nat) (t u : Term) :
    Lin.eval d sv w l { terms := [t, u] } = t.eval d sv w l + u.eval d sv w l := by
  simp [Lin.eval, Limbs.eval, hd.zero]; grind

/-- In characteristic 2 a row `a * b + (c + x) = 0` defines `x`. -/
theorem solve (hd : d.Lawful) {a b c x : F} (h : a * b + (c + x) = 0) : x = a * b + c := by
  have := hd.char2 x; grind

theorem resolve_child (first live i : Nat) :
    (LaneRef.child (delta first live)).resolve (first + live + i) = first + 2 * i := by
  simp only [LaneRef.resolve, delta]; omega

theorem resolve_child_succ (first live i : Nat) :
    (LaneRef.child (delta first live + 1)).resolve (first + live + i) = first + 2 * i + 1 := by
  simp only [LaneRef.resolve, delta]; omega

/-! ## The eight-way leaves -/

/-- The padded pins: zero from `count` on. -/
def padded (d : Decode F) (w : Seg) (count : Nat) (i : Nat) : F :=
  if i < count then pin d w i else 0

theorem pad_zero (hd : d.Lawful) (count : Nat) (h : (leaves count).Holds d w) (i : Nat)
    (lo : count ≤ i) (hi : i < 8 * packs count) : pin d w i = 0 := by
  have holds : Row.Holds d 3 w
      { start := packs count - 1, count := 1, c := { terms := [gfT ((count + (i - count)) % 8)] } } :=
    h.1 _ (List.mem_append_left _ (List.mem_map.2 ⟨i - count, List.mem_range.2 (by omega), rfl⟩))
  have row := holds (packs count - 1) (Nat.le_refl _) (Nat.lt_succ_self _)
  rw [lin0 hd, lin1 hd, gfT, eval_gf hd] at row
  have e : ((packs count - 1) * 2 ^ 3 + 0) * 8 + (count + (i - count)) % 8 = packWord i := by
    simp only [packWord, packs] at *; omega
  rw [e] at row
  unfold pin; grind

theorem leafRow_eq (hd : d.Lawful) (n k : Nat) (lo hi : Term) (dst m : Nat) (hm : m < n)
    (h : (leafRow n k lo hi dst).Holds d 3 w) :
    cell d 3 w m dst = lo.eval d 3 w m +
      X d w (tau + k) * (lo.eval d 3 w m + hi.eval d 3 w m) := by
  have row := h m (Nat.zero_le _) (by simpa [leafRow] using hm)
  simp only [leafRow, Lin.fixed] at row
  rw [lin1 hd, lin2 hd, lin2 hd, eval_cell hd, eval_cell hd] at row
  simp only [LaneRef.resolve] at row
  rw [cell_congr (sv' := 0) (a' := tau + k) (b' := 0) (by simp [tau, slots, vars])] at row
  have := solve hd row
  unfold X; grind

theorem leaf_value (hd : d.Lawful) (count : Nat) (h : (leaves count).Holds d w)
    (m : Nat) (hm : m < packs count) :
    cell d 3 w m 7 = level (fun k => X d w (tau + k)) (padded d w count) 3 m := by
  have rows : ∀ row ∈ leafRows (packs count), row.Holds d 3 w := fun row hr =>
    h.1 row (List.mem_append_right _ hr)
  have r0 : ∀ j, j < 4 → _ := fun j hj => leafRow_eq hd (packs count) 0 (gfT (2 * j))
    (gfT (2 * j + 1)) (1 + j) m hm (rows _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))
  have r1 : ∀ j, j < 2 → _ := fun j hj => leafRow_eq hd (packs count) 1 { slot := 1 + 2 * j }
    { slot := 2 + 2 * j } (5 + j) m hm (rows _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))))
  have r2 := leafRow_eq hd (packs count) 2 { slot := 5 } { slot := 6 } 7 m hm
    (rows _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))
  have p : ∀ j, j < 8 → padded d w count (m * 2 ^ 3 + j) = d.gf (w ((m * 2 ^ 3 + 0) * 8 + j)) := by
    intro j hj
    have e : (m * 2 ^ 3 + 0) * 8 + j = packWord (m * 2 ^ 3 + j) := by simp only [packWord]; omega
    rw [e]
    unfold padded
    split
    · rfl
    · exact (pad_zero hd count h _ (by omega) (by omega)).symm
  have a0 := r0 0 (by omega)
  have a1 := r0 1 (by omega)
  have a2 := r0 2 (by omega)
  have a3 := r0 3 (by omega)
  have b0 := r1 0 (by omega)
  have b1 := r1 1 (by omega)
  simp only [gfT, eval_gf hd, eval_cell hd, LaneRef.resolve] at a0 a1 a2 a3 b0 b1 r2
  simp only [level, sumTo, eqw, p 0 (by omega), p 1 (by omega), p 2 (by omega), p 3 (by omega),
    p 4 (by omega), p 5 (by omega), p 6 (by omega), p 7 (by omega)]
  have c2 := hd.char2
  simp [Nat.testBit] at *
  grind

/-! ## The binary folds, the scale and the total -/

omit [CommRing F] in
theorem lift (count m : Nat) (hm : m < packs count) (h : (liftLink count).Holds (fun _ => w)) :
    X d w (8 * packs count + m) = cell d 3 w m 7 := by
  have key : ∀ t, t < 5 →
      w ((8 * packs count + m) * 2 ^ 0 * 8 + t) = w ((m * 2 ^ 3 + 7) * 8 + t) := by
    intro t ht
    have e : w (56 + m * 2 ^ 6 + t) = w (64 * packs count + m * 2 ^ 3 + t) :=
      h m hm (t, t) (List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩)
    rw [show (8 * packs count + m) * 2 ^ 0 * 8 + t = 64 * packs count + m * 2 ^ 3 + t by omega,
      show (m * 2 ^ 3 + 7) * 8 + t = 56 + m * 2 ^ 6 + t by omega]
    exact e.symm
  have k0 := key 0 (by omega)
  simp only [Nat.add_zero] at k0
  simp only [X, cell, Nat.add_zero]
  rw [k0, key 1 (by omega), key 2 (by omega), key 3 (by omega), key 4 (by omega)]

theorem mem_pair (k first live : Nat) (two : 2 ≤ live) :
    ({ start := first + live, count := live / 2, a := Lin.fixed (tau + k),
       b := { terms := [childT (delta first live), childT (delta first live + 1)] },
       c := { terms := [{ slot := 0 }, childT (delta first live)] }, dst := some 0 } : Row) ∈
      foldLevel k first live := by
  simp [foldLevel, two]

theorem mem_odd (k first live : Nat) (odd : live % 2 = 1) :
    ({ start := first + live + live / 2, count := 1, a := Lin.fixed (tau + k),
       b := { terms := [childT (delta first live)] },
       c := { terms := [{ slot := 0 }, childT (delta first live)] }, dst := some 0 } : Row) ∈
      foldLevel k first live := by
  simp [foldLevel, odd]

/-- One level: each new lane holds the fold of a pair, with a zero partner
    for an unpaired last value. -/
theorem fold_step (hd : d.Lawful) (k first live : Nat)
    (h : ∀ row ∈ foldLevel k first live, row.Holds d 0 w) (i : Nat) (hi : i < (live + 1) / 2) :
    X d w (first + live + i) = X d w (first + 2 * i) + X d w (tau + k) *
      (X d w (first + 2 * i) + if 2 * i + 1 < live then X d w (first + 2 * i + 1) else 0) := by
  have c2 := hd.char2 (X d w (first + live + i))
  by_cases hlt : i < live / 2
  · have row := h _ (mem_pair k first live (by omega)) (first + live + i) (Nat.le_add_right _ _)
      (Nat.add_lt_add_left hlt _)
    simp only [Lin.fixed, childT] at row
    rw [lin1 hd, lin2 hd, lin2 hd] at row
    simp only [eval_cell hd] at row
    simp only [resolve_child, resolve_child_succ] at row
    simp only [LaneRef.resolve] at row
    rw [ifT (by omega)]
    unfold X at *; grind
  · have odd : live % 2 = 1 := by omega
    have il : i = live / 2 := by omega
    subst il
    have row := h _ (mem_odd k first live odd) (first + live + live / 2) (Nat.le_refl _)
      (Nat.lt_succ_self _)
    simp only [Lin.fixed, childT] at row
    rw [lin1 hd, lin1 hd, lin2 hd] at row
    simp only [eval_cell hd] at row
    simp only [resolve_child] at row
    simp only [LaneRef.resolve] at row
    rw [ifF (by omega)]
    unfold X at *; grind

theorem fold_all (hd : d.Lawful) (P : Nat → F) :
    ∀ fuel k first live, 0 < live →
      (∀ row ∈ foldRows fuel k first live, row.Holds d 0 w) →
      (∀ i, i < live → X d w (first + i) = level (fun k => X d w (tau + k)) P k i) →
      (∀ i, live ≤ i → level (fun k => X d w (tau + k)) P k i = 0) →
      X d w (foldEnd fuel first live) = level (fun k => X d w (tau + k)) P (k + fuel) 0
  | 0, k, first, live, pos, _, hv, _ => by simpa [foldEnd] using hv 0 pos
  | fuel + 1, k, first, live, pos, rows, hv, hz => by
    have step := fold_step hd k first live fun row hr =>
      rows row (List.mem_append_left _ hr)
    have next := fold_all hd P fuel (k + 1) (first + live) ((live + 1) / 2) (by omega)
      (fun row hr => rows row (List.mem_append_right _ hr))
      (fun i hi => by
        rw [step i hi, level_succ, hv (2 * i) (by omega)]
        by_cases h1 : 2 * i + 1 < live
        · have e := hv (2 * i + 1) h1
          rw [← Nat.add_assoc] at e
          rw [ifT h1, e]; grind
        · rw [ifF h1, hz (2 * i + 1) (by omega)]; grind)
      (fun i hi => by
        rw [level_succ, hz (2 * i) (by omega), hz (2 * i + 1) (by omega)]; grind)
    rw [foldEnd, next, Nat.add_assoc, Nat.add_comm 1 fuel]

/-- The scale lane holds `beta * alpha ^ e` once all eight bits of `e` are used. -/
theorem scale_all (hd : d.Lawful) (e : Nat) :
    ∀ fuel bit scale next,
      (∀ row ∈ scaleRows e fuel bit scale next, row.Holds d 0 w) →
      X d w scale = X d w beta * X d w alpha ^ (e % 2 ^ bit) →
      X d w (scaleEnd e fuel bit scale next) = X d w beta * X d w alpha ^ (e % 2 ^ (bit + fuel))
  | 0, bit, scale, next, _, hs => by simpa [scaleEnd] using hs
  | fuel + 1, bit, scale, next, rows, hs => by
    have split : e % 2 ^ (bit + 1) = e % 2 ^ bit + 2 ^ bit * (e / 2 ^ bit % 2) := Nat.mod_pow_succ
    have tb := Nat.testBit_eq_decide_div_mod_eq (x := e) (i := bit)
    rw [show bit + (fuel + 1) = bit + 1 + fuel by omega]
    by_cases hb : e.testBit bit
    · simp only [scaleRows, scaleEnd, hb, ite_true] at rows ⊢
      have row := rows _ (List.mem_cons_self) next (Nat.le_refl _) (Nat.lt_succ_self _)
      simp only [Lin.fixed] at row
      rw [lin1 hd, lin1 hd, lin1 hd, eval_cell hd, eval_cell hd, eval_frob hd] at row
      simp only [LaneRef.resolve] at row
      have c2 := hd.char2 (X d w next)
      refine scale_all hd e fuel (bit + 1) next (next + 1)
        (fun r hr => rows r (List.mem_cons_of_mem _ hr)) ?_
      have one : e / 2 ^ bit % 2 = 1 := by simpa [hb] using tb.symm
      rw [split, one, Nat.mul_one, Semiring.pow_add]
      unfold X at *; grind
    · simp only [scaleRows, scaleEnd, hb] at rows ⊢
      refine scale_all hd e fuel (bit + 1) scale next rows ?_
      have zero : e / 2 ^ bit % 2 = 0 := by
        have : ¬ (e / 2 ^ bit % 2 = 1) := by simpa [hb] using tb.symm
        omega
      rw [split, zero, Nat.mul_zero, Nat.add_zero]
      exact hs

/-- **The pin rows compute the scaled multilinear extension of the child's
    public words.** On any table whose `pin` segment `w` satisfies the two
    regions and the lift link of `PinGate.piece p`, the total lane holds
    `static + alpha ^ (finals + 4) * beta * Σ_{i < count} eq(tau, i) * pin i`.
    The hypotheses on `p` are the ones `pin_gate::finish` checks before it
    registers the piece. -/
theorem total_eq (hd : d.Lawful) (p : Params) (hbits : 3 ≤ p.tauR.length) (hcount : 0 < p.count)
    (hle : p.count ≤ 2 ^ p.tauR.length) (hfin : p.finals + 4 < 2 ^ 8)
    (hleaves : (leaves p.count).Holds d w) (hupper : (upper p).Holds d w)
    (hlift : (liftLink p.count).Holds (fun _ => w)) :
    X d w total = X d w static + X d w alpha ^ (p.finals + 4) * X d w beta *
      mle (fun k => X d w (tau + k)) p.tauR.length p.count (pin d w) := by
  let n := packs p.count
  let first := foldEnd (p.tauR.length - 3) (8 * n) n
  have rows : ∀ row ∈ foldRows (p.tauR.length - 3) 3 (8 * n) n ++
      scaleRows (p.finals + 4) 8 0 beta (first + 1) ++
      [totalRow first (scaleEnd (p.finals + 4) 8 0 beta (first + 1))], row.Holds d 0 w := hupper.1
  have npos : 0 < n := by show 0 < (p.count + 7) / 8; omega
  have folded := fold_all hd (padded d w p.count) (p.tauR.length - 3) 3 (8 * n) n npos
    (fun row hr => rows row (List.mem_append_left _ (List.mem_append_left _ hr)))
    (fun i hi => by rw [lift p.count i hi hlift, leaf_value hd p.count hleaves i hi])
    (fun i hi => level_zero _ _ _ _ fun j => by
      unfold padded
      rw [ifF]
      show ¬ i * 2 ^ 3 + j < p.count
      have : p.count ≤ 8 * n := by show p.count ≤ 8 * ((p.count + 7) / 8); omega
      omega)
  have scaled := scale_all hd (p.finals + 4) 8 0 beta (first + 1)
    (fun row hr => rows row (List.mem_append_left _ (List.mem_append_right _ hr)))
    (by simp; grind)
  have row := rows _ (List.mem_append_right _ (List.mem_singleton.2 rfl)) total (Nat.le_refl _)
    (Nat.lt_succ_self _)
  simp only [totalRow, Lin.fixed] at row
  rw [lin1 hd, lin1 hd, lin2 hd] at row
  simp only [eval_cell hd, LaneRef.resolve] at row
  have value : X d w first = mle (fun k => X d w (tau + k)) p.tauR.length p.count (pin d w) := by
    rw [folded, show 3 + (p.tauR.length - 3) = p.tauR.length by omega]
    unfold level mle padded
    simp only [Nat.zero_mul, Nat.zero_add]
    exact sumTo_cut _ _ _ _ hle
  have c2 := hd.char2 (X d w total)
  rw [Nat.zero_add, Nat.mod_eq_of_lt hfin] at scaled
  unfold X at *
  grind

/-! ## The template denotes these rows -/

section template

open Gen

def foldLive : Nat → Nat → Nat
  | 0, l => l
  | f + 1, l => foldLive f ((l + 1) / 2)

def scaleNext (e : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, next => next
  | fuel + 1, bit, scale, next =>
    if e.testBit bit then scaleNext e fuel (bit + 1) next (next + 1)
    else scaleNext e fuel (bit + 1) scale next

theorem fold_iter (F : List Nat → List Row) (N : List Nat → List Nat) (A : List Nat → List Row)
    (hF : ∀ j a b, F [j, a, b] = foldLevel (j + 3) a b)
    (hN : ∀ j a b, N [j, a, b] = [a + b, (b + 1) / 2]) :
    ∀ fuel j a b, iterRun F N A fuel j [a, b] =
      foldRows fuel (j + 3) a b ++ A [foldEnd fuel a b, foldLive fuel b]
  | 0, _, _, _ => by simp [iterRun, foldRows, foldEnd, foldLive]
  | fuel + 1, j, a, b => by
    rw [iterRun, hF, hN, fold_iter F N A hF hN fuel (j + 1) (a + b) ((b + 1) / 2)]
    simp [foldRows, foldEnd, foldLive, Nat.add_right_comm j 1 3]

theorem scale_iter (e : Nat) (G : List Nat → List Row) (M : List Nat → List Nat)
    (B : List Nat → List Row)
    (hG : ∀ j sc nx, G [j, sc, nx] = if e.testBit j then
      [{ start := nx, count := 1, a := Lin.fixed sc, b := Lin.fixed alpha 0 j,
         c := { terms := [{ slot := 0 }] }, dst := some 0 }] else [])
    (hM : ∀ j sc nx, M [j, sc, nx] = if e.testBit j then [nx, nx + 1] else [sc, nx]) :
    ∀ fuel bit sc nx, iterRun G M B fuel bit [sc, nx] =
      scaleRows e fuel bit sc nx ++ B [scaleEnd e fuel bit sc nx, scaleNext e fuel bit sc nx]
  | 0, _, _, _ => by simp [iterRun, scaleRows, scaleEnd, scaleNext]
  | fuel + 1, bit, sc, nx => by
    rw [iterRun, hG, hM]
    by_cases hb : e.testBit bit
    · simp only [hb, ite_true]
      rw [scale_iter e G M B hG hM fuel (bit + 1) nx (nx + 1)]
      simp [scaleRows, scaleEnd, scaleNext, hb]
    · simp only [hb, Bool.false_eq_true, ite_false, List.nil_append]
      rw [scale_iter e G M B hG hM fuel (bit + 1) sc nx]
      simp [scaleRows, scaleEnd, scaleNext, hb]

theorem words_get (p : Params) :
    p.words.getD 0 0 = p.count ∧ p.words.getD 1 0 = p.finals ∧ p.words.getD 2 0 = p.correctionWord ∧
      p.words.getD 5 0 = p.tauR.length := by
  simp [Params.words]

theorem leaves_inst (p : Params) : leavesR.inst p.words [] = leaves p.count := by
  simp [leavesR, TRegion.inst, leaves, Many.eval, Ex.eval, packsT, cnt, P, v, Params.words,
    padRows, leafRows, padRowT, leafRowT, leafRow, gfTT, gfT, TRow.inst, TLin.inst, TTerm.inst,
    TLane.inst, fixedT, Lin.fixed, packs]

theorem lift_inst (p : Params) : liftL.inst p.words [] = liftLink p.count := by
  simp [liftL, TLink.inst, liftLink, Many.eval, Ex.eval, packsT, cnt, P, v, Params.words,
    pairInst, packs]

theorem fold_body (ps : List Nat) (j a b : Nat) :
    foldLevelT.eval TRow.inst ps ([j, a, b] ++ []) = foldLevel (j + 3) a b := by
  have e0 : ((a : Int) - ((2 * (a + b) : Nat) : Int)) = delta a b := by simp [delta]
  have e1 : (((a + 1 : Nat) : Int) - ((2 * (a + b) : Nat) : Int)) = delta a b + 1 := by
    simp [delta]; omega
  simp only [foldLevelT, foldLevel, Many.eval, TRow.inst, TLin.inst, TTerm.inst, TLane.inst, off,
    fixedT, Lin.fixed, childT, List.map, Option.map, List.cons_append, List.nil_append]
  simp only [v, Ex.eval, List.getD_cons_zero, List.getD_cons_succ, e0, e1, Nat.add_assoc]
  have two : (2 ≤ b) = (1 < b) := propext Nat.lt_iff_add_one_le.symm
  have odd : (b % 2 = 1) = ¬ (b % 2 = 0) := propext (by omega)
  by_cases h2 : 1 < b <;> by_cases h3 : b % 2 = 0 <;> simp [h2, h3, two, odd, Ex.eval]

theorem scale_body (ps : List Nat) (env : List Nat) (j sc nx : Nat) :
    scaleRowT.eval TRow.inst ps ([j, sc, nx] ++ env) =
      if (ps.getD 1 0 + 4).testBit j then
        [{ start := nx, count := 1, a := Lin.fixed sc, b := Lin.fixed alpha 0 j,
           c := { terms := [{ slot := 0 }] }, dst := some 0 }] else [] := by
  simp [scaleRowT, Many.eval, TRow.inst, TLin.inst, TTerm.inst, TLane.inst, fixedT, Lin.fixed,
    v, P, Ex.eval]
  split <;> split <;> simp_all

theorem upper_inst (p : Params) : upperR.inst p.words [] = upper p := by
  have g1 : p.words.getD 1 0 = p.finals := by simp [Params.words]
  simp only [upperR, TRegion.inst, upper, Many.eval, List.map]
  rw [fold_iter _ _ _ (fold_body p.words) (fun j a b => by simp [v, Ex.eval])]
  simp only [List.cons_append, List.nil_append]
  rw [scale_iter (p.finals + 4) _ _ _ (fun j sc nx => by
      rw [← g1]; exact scale_body p.words _ j sc nx)
    (fun j sc nx => by
      by_cases hb : (p.finals + 4).testBit j <;> simp [v, P, Ex.eval, Params.words, hb])]
  simp [totalRowT, Many.eval, TRow.inst, TLin.inst, TTerm.inst, TLane.inst, fixedT, Lin.fixed,
    totalRow, v, P, Ex.eval, Params.words, packsT, cnt, bitsT, packs]

end template

/-- The same statement from the whole piece, with `pin` its segment 1. -/
theorem piece_total (hd : d.Lawful) (p : Params) (seg : Nat → Seg)
    (hbits : 3 ≤ p.tauR.length) (hcount : 0 < p.count) (hle : p.count ≤ 2 ^ p.tauR.length)
    (hfin : p.finals + 4 < 2 ^ 8) (h : (PinGate.piece p).Holds d seg) :
    X d (seg 1) total = X d (seg 1) static + X d (seg 1) alpha ^ (p.finals + 4) * X d (seg 1) beta *
      mle (fun k => X d (seg 1) (tau + k)) p.tauR.length p.count (pin d (seg 1)) := by
  have items : (PinGate.piece p).items = (pinLinksT.eval Gen.TItem.inst p.words [] ++
      challengeT.eval Gen.TItem.inst p.words []) ++
      [.region (leaves p.count), .link (liftLink p.count), .region (upper p)] ++
      totalLinkT.eval Gen.TItem.inst p.words [] := by
    simp [PinGate.piece, Gen.Tmpl.piece, template, Gen.Many.eval, leavesT, liftT, upperT,
      Gen.TItem.inst, leaves_inst, lift_inst, upper_inst]
  have hl : (leaves p.count).Holds d (seg 1) := h.1 _ (by
    simp only [Piece.regions, items]; simp)
  have hu : (upper p).Holds d (seg 1) := h.1 _ (by
    simp only [Piece.regions, items]; simp)
  have hk : (liftLink p.count).Holds seg := h.2 _ (by
    simp only [Piece.links, items]; simp)
  exact total_eq hd p hbits hcount hle hfin hl hu (fun i hi q hq => hk i hi q hq)

end Dsig.Sheetpan.PinGateSound
