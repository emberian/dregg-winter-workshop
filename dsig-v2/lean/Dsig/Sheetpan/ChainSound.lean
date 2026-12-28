import Dsig.Sheetpan.Chain
import Dsig.Sheetpan.GatesSound
import Dsig.Spine.Radix4FftGkr
import Dsig.Spine.Sumcheck

/-!
# `Dsig.Sheetpan.ChainSound`: what the round chains compute

`deg4_chain`: wherever the rows of `Chain.deg4` at parameter words `ps` hold
over a region with eight slots to a lane, the claim in slot 0 of lane
`start + count` is the claim in slot 0 of lane `start` reduced through the
`count` rounds whose messages and challenges the lanes hold, by the round
of `Radix4FftGkrSpec::verify` (`Radix4FftGkr.chain`). The rows hold
wherever they are registered: as their own region (`deg4_rows`) or appended
to another region with eight slots to a lane (`Piece::extend`).

`deg2_chain`: the same for `Chain.deg2`, whose rounds are
`structured::verify_quad_inner`'s (`Sumcheck.quadRounds`), the challenge of
lane `l` in its slot 3.

`deg3_chain`: the same for `Chain.deg3`, whose rounds are
`dsig_field::sumcheck::reduce_round` at degree three (`Sumcheck.rounds`,
with `poly::interpolate_at` and its batch inversion), the challenge of lane
`l` in its slot 4. It holds for any nodes `0, 1, x, x + 1` with `x` the
reading of `Chain.nodeX` and any `inv` that inverts `(x^2 + x)^4`.
-/

namespace Dsig.Sheetpan.ChainSound

open Lean.Grind Dsig.Sheetpan Dsig.Sheetpan.Gen Dsig.Sheetpan.Gates Dsig.Sheetpan.Chain

set_option autoImplicit false

variable {F : Type} [CommRing F] (d : Decode F) (w : Seg)

/-- Slot `slot` of lane `lane`, eight slots to a lane. -/
def C (lane slot : Nat) : F := cell d 3 w lane slot

/-- The messages `[c0, c2, c3, c4]` of `n` lanes from `start`. -/
def msgs (start n : Nat) : List (F × F × F × F) :=
  (List.range n).map fun k => (C d w (start + k) 1, C d w (start + k) 2, C d w (start + k) 3, C d w (start + k) 4)

/-- The challenges of `n` lanes from `start`. -/
def rhos (start n : Nat) : List F := (List.range n).map fun k => C d w (start + k) 5

variable {d w}

omit [CommRing F] in
/-- Slot `i` of `main` (`GatesSound.X`, 512 slots to a lane) is slot `i % 8`
    of lane `i / 8` when lanes have eight slots. -/
theorem X_eq_C (lane slot : Nat) : GatesSound.X d w (lane * 8 + slot) = C d w lane slot := by
  simp only [GatesSound.X, C, cell]
  have e : ((lane * 8 + slot) / 512 * 2 ^ 9 + (lane * 8 + slot) % 512) = lane * 2 ^ 3 + slot := by omega
  rw [e]

/-- The rows of `deg4` hold wherever the rows its region lists at `ps` hold:
    as its own region, or appended to a region with eight slots to a lane
    (`Piece::extend`). With no rounds the region lists none, and the rows
    hold on no lane. -/
theorem deg4_rows (ps : List Nat)
    (h : ∀ r ∈ (deg4Region.inst ps []).rows, r.Holds d 3 w) : ∀ r ∈ deg4Rows, (r.inst ps []).Holds d 3 w := by
  intro r hm
  by_cases h0 : ps.getD 2 0 = 0
  · intro l h1 h2
    simp only [List.getD_eq_getElem?_getD] at h0
    simp only [deg4Rows, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [row, TRow.inst, Ex.eval, P, h0] at h1 h2 <;> omega
  · simp only [deg4Region, TRegion.inst, Many.eval, Ex.eval, P] at h
    simp only [h0, ↓reduceIte, GatesSound.ofList_eval] at h
    exact h _ (List.mem_map.2 ⟨r, hm, rfl⟩)

theorem solve (hd : d.Lawful) {a b c : F} (h : a + (b + c) = 0) : c = a + b := by
  have := hd.char2 (a + b); grind

theorem eq_of_add (hd : d.Lawful) {m n : F} (h : m + n = 0) : n = m := by
  have := hd.char2 m; grind

theorem term_s (hd : d.Lawful) (ps : List Nat) (l i : Nat) :
    Term.eval d 3 w l ((s i).inst ps []) = C d w l i := by
  simp [s, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, C, Ex.eval]; grind

theorem term_t3 (hd : d.Lawful) (ps : List Nat) (k : Nat) :
    Term.eval d 3 w (ps.getD 1 0 + k) (t3.inst ps []) = C d w (ps.getD 3 0 + k) 7 := by
  simp [t3, TTerm.inst, TLane.inst, off, Term.eval, LaneRef.resolve, hd.frob, C, Ex.eval, P]; grind

theorem term_next (hd : d.Lawful) (ps : List Nat) (l : Nat) :
    Term.eval d 3 w l (next.inst ps []) = C d w (l + 1) 0 := by
  simp [next, TTerm.inst, TLane.inst, off, Term.eval, LaneRef.resolve, hd.frob, C, Ex.eval]; grind

theorem lin_L (hd : d.Lawful) (ps : List Nat) (l : Nat) (ts : List TTerm) :
    ((L ts).inst ps []).eval d 3 w l = ts.foldr (fun t acc => Term.eval d 3 w l (t.inst ps []) + acc) 0 := by
  simp only [L, TLin.inst, ite_true, Lin.eval_canon d hd]
  simp only [Lin.eval, List.foldr_map]
  have : Limbs.eval d ({} : Limbs) = 0 := hd.zero
  rw [this]

/-- One round: the next lane's claim is `Radix4FftGkr.roundNext` of this lane's. -/
theorem deg4_step (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ deg4Rows, (r.inst ps []).Holds d 3 w)
    (k : Nat) (hk : k < ps.getD 2 0) :
    C d w (ps.getD 1 0 + k + 1) 0 = Spine.Radix4FftGkr.roundNext (C d w (ps.getD 1 0 + k) 0)
      (C d w (ps.getD 1 0 + k) 1, C d w (ps.getD 1 0 + k) 2, C d w (ps.getD 1 0 + k) 3, C d w (ps.getD 1 0 + k) 4)
      (C d w (ps.getD 1 0 + k) 5) := by
  have on : ∀ a b c, row a b c ∈ deg4Rows →
      ((L a).inst ps []).eval d 3 w (ps.getD 1 0 + k) * ((L b).inst ps []).eval d 3 w (ps.getD 1 0 + k) +
        ((L c).inst ps []).eval d 3 w (ps.getD 1 0 + k) = 0 := fun a b c hm =>
    h _ hm (ps.getD 1 0 + k) (by simp [row, TRow.inst, Ex.eval, P])
      (by simp only [List.getD_eq_getElem?_getD] at hk; simp [row, TRow.inst, Ex.eval, P]; omega)
  have e1 := on [s 4] [s 5] [s 3, s 6] (by simp [deg4Rows])
  have e2 := on [s 6] [s 5] [s 2, s 7] (by simp [deg4Rows])
  have e3 := on [s 7] [s 5] [s 0, s 2, s 3, s 4, t3] (by simp [deg4Rows])
  have e4 := on [t3] [s 5] [s 1, next] (by simp [deg4Rows])
  simp only [lin_L hd, List.foldr_cons, List.foldr_nil, term_s hd, term_t3 hd, term_next hd] at e1 e2 e3 e4
  generalize C d w (ps.getD 1 0 + k) 0 = cl at e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 1 = c0 at e4 ⊢
  generalize C d w (ps.getD 1 0 + k) 2 = c2 at e2 e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 3 = c3 at e1 e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 4 = c4 at e1 e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 5 = r at e1 e2 e3 e4 ⊢
  generalize C d w (ps.getD 1 0 + k) 6 = x1 at e1 e2
  generalize C d w (ps.getD 1 0 + k) 7 = x2 at e2 e3
  generalize C d w (ps.getD 3 0 + k) 7 = x3 at e3 e4
  generalize C d w (ps.getD 1 0 + k + 1) 0 = nx at e4 ⊢
  have h1 : x1 = c4 * r + c3 := solve hd (by grind)
  have h2 : x2 = x1 * r + c2 := solve hd (by grind)
  have h3 : x3 = x2 * r + (cl + c2 + c3 + c4) := solve hd (by grind)
  have h4 : nx = x3 * r + c0 := solve hd (by grind)
  simp only [Spine.Radix4FftGkr.roundNext]
  subst h4 h3 h2 h1
  grind

/-- **The degree-four chain.** Wherever the rows of `Chain.deg4` at `ps` hold
    over eight slots to a lane, the claim at lane `start + count` is the
    claim at lane `start` reduced through the lanes' rounds. `hd` is
    discharged per reading (`CyclePieces.reading_lawful`). -/
theorem deg4_chain (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ deg4Rows, (r.inst ps []).Holds d 3 w) :
    C d w (ps.getD 1 0 + ps.getD 2 0) 0 =
      Spine.Radix4FftGkr.chain (C d w (ps.getD 1 0) 0) (msgs d w (ps.getD 1 0) (ps.getD 2 0))
        (rhos d w (ps.getD 1 0) (ps.getD 2 0)) := by
  suffices ∀ n j, j + n = ps.getD 2 0 → C d w (ps.getD 1 0 + j + n) 0 =
      Spine.Radix4FftGkr.chain (C d w (ps.getD 1 0 + j) 0) (msgs d w (ps.getD 1 0 + j) n)
        (rhos d w (ps.getD 1 0 + j) n) by
    simpa using this (ps.getD 2 0) 0 (by omega)
  intro n
  induction n with
  | zero => intro j _; simp [msgs, rhos, Spine.Radix4FftGkr.chain]
  | succ n ih =>
    intro j hj
    have step := deg4_step hd ps h j (by omega)
    have := ih (j + 1) (by omega)
    simp only [msgs, rhos, List.range_succ_eq_map, List.map_cons, List.map_map, Spine.Radix4FftGkr.chain,
      Nat.add_zero, Function.comp_def]
    rw [← step]
    have e : ps.getD 1 0 + j + (n + 1) = ps.getD 1 0 + (j + 1) + n := by omega
    rw [e, this]
    simp only [msgs, rhos, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

/-! ## Degree two -/

variable (d w) in
/-- The messages `[c0, c2]` of `n` lanes from `start`. -/
def quadMsgs (start n : Nat) : List (F × F) :=
  (List.range n).map fun k => (C d w (start + k) 1, C d w (start + k) 2)

variable (d w) in
/-- The challenge of lane `l` of a degree-two chain. -/
def quadCh (l : Nat) : F := C d w l 3

theorem deg2_rows (ps : List Nat)
    (h : ∀ r ∈ (deg2Region.inst ps []).rows, r.Holds d 3 w) : ∀ r ∈ deg2Rows, (r.inst ps []).Holds d 3 w := by
  intro r hm
  by_cases h0 : ps.getD 2 0 = 0
  · intro l h1 h2
    simp only [List.getD_eq_getElem?_getD] at h0
    simp only [deg2Rows, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl <;> simp [row, TRow.inst, Ex.eval, P, h0] at h1 h2 <;> omega
  · simp only [deg2Region, TRegion.inst, Many.eval, Ex.eval, P] at h
    simp only [h0, ↓reduceIte, GatesSound.ofList_eval] at h
    exact h _ (List.mem_map.2 ⟨r, hm, rfl⟩)

/-- One degree-two round: the next lane's claim is `quad_next_claim`. -/
theorem deg2_step (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ deg2Rows, (r.inst ps []).Holds d 3 w)
    (k : Nat) (hk : k < ps.getD 2 0) :
    C d w (ps.getD 1 0 + k + 1) 0 = Dsig.Crypto.HiddenAlgebra.quadNext (C d w (ps.getD 1 0 + k) 0)
      (C d w (ps.getD 1 0 + k) 1) (C d w (ps.getD 1 0 + k) 2) (C d w (ps.getD 1 0 + k) 3) := by
  have on : ∀ a b c, row a b c ∈ deg2Rows →
      ((L a).inst ps []).eval d 3 w (ps.getD 1 0 + k) * ((L b).inst ps []).eval d 3 w (ps.getD 1 0 + k) +
        ((L c).inst ps []).eval d 3 w (ps.getD 1 0 + k) = 0 := fun a b c hm =>
    h _ hm (ps.getD 1 0 + k) (by simp [row, TRow.inst, Ex.eval, P])
      (by simp only [List.getD_eq_getElem?_getD] at hk; simp [row, TRow.inst, Ex.eval, P]; omega)
  have e1 := on [s 3] [s 2] [s 4] (by simp [deg2Rows])
  have e2 := on [s 3] [s 0, s 2, s 4] [s 1, next] (by simp [deg2Rows])
  simp only [lin_L hd, List.foldr_cons, List.foldr_nil, term_s hd, term_next hd] at e1 e2
  generalize C d w (ps.getD 1 0 + k) 0 = cl at e2 ⊢
  generalize C d w (ps.getD 1 0 + k) 1 = c0 at e2 ⊢
  generalize C d w (ps.getD 1 0 + k) 2 = c2 at e1 e2 ⊢
  generalize C d w (ps.getD 1 0 + k) 3 = r at e1 e2 ⊢
  generalize C d w (ps.getD 1 0 + k) 4 = t at e1 e2
  generalize C d w (ps.getD 1 0 + k + 1) 0 = nx at e2 ⊢
  have h1 : t = 0 + r * c2 := by have := solve hd (a := r * c2) (b := 0) (c := t) (by grind); grind
  have h2 : nx = r * (cl + (c2 + (t + 0))) + c0 := solve hd (by grind)
  simp only [Dsig.Crypto.HiddenAlgebra.quadNext]
  subst h2 h1
  grind

/-- A chain registered with `Chain.zero` starts at zero. -/
theorem zero_claim (hd : d.Lawful) (ps : List Nat) (h : (zeroRow.inst ps []).Holds d 3 w) : C d w (ps.getD 1 0) 0 = 0 := by
  have e := h (ps.getD 1 0) (Nat.le_refl _) (Nat.lt_succ_self _)
  have z : Limbs.eval d {} = 0 := hd.zero
  simp only [zeroRow, TRow.inst, TLin.inst, Lin.eval, List.map_nil, List.foldr_nil, List.map_cons, List.foldr_cons, z, TTerm.inst,
    s, Ex.eval, Term.eval, TLane.inst, LaneRef.resolve, Option.map_none, hd.frob, Bool.false_eq_true, ite_false] at e
  unfold C
  grind

/-- **The degree-two chain.** Wherever the rows of `Chain.deg2` at `ps`
    hold over eight slots to a lane, the claim at lane `start + count` is
    the claim at lane `start` reduced through the lanes' `[c0, c2]` rounds,
    each at the challenge in its slot 3, as `verify_quad_inner` reduces it
    (`Sumcheck.quadRounds`). `hd` is discharged per reading. -/
theorem deg2_chain (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ deg2Rows, (r.inst ps []).Holds d 3 w) :
    C d w (ps.getD 1 0 + ps.getD 2 0) 0 =
      Dsig.Spine.Sumcheck.quadRounds (quadCh d w) (ps.getD 1 0) (C d w (ps.getD 1 0) 0)
        (quadMsgs d w (ps.getD 1 0) (ps.getD 2 0)) := by
  suffices ∀ n j, j + n = ps.getD 2 0 → C d w (ps.getD 1 0 + j + n) 0 =
      Dsig.Spine.Sumcheck.quadRounds (quadCh d w) (ps.getD 1 0 + j) (C d w (ps.getD 1 0 + j) 0)
        (quadMsgs d w (ps.getD 1 0 + j) n) by
    simpa using this (ps.getD 2 0) 0 (by omega)
  intro n
  induction n with
  | zero => intro j _; simp [quadMsgs, Dsig.Spine.Sumcheck.quadRounds]
  | succ n ih =>
    intro j hj
    have step := deg2_step hd ps h j (by omega)
    have := ih (j + 1) (by omega)
    simp only [quadMsgs, List.range_succ_eq_map, List.map_cons, List.map_map, Dsig.Spine.Sumcheck.quadRounds,
      Nat.add_zero, Function.comp_def]
    rw [show quadCh d w (ps.getD 1 0 + j) = C d w (ps.getD 1 0 + j) 3 from rfl, ← step]
    have e : ps.getD 1 0 + j + (n + 1) = ps.getD 1 0 + (j + 1) + n := by omega
    rw [e, this]
    simp only [quadMsgs, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

/-! ## Degree three -/

variable (d w) in
/-- The messages `[p0, p2, p3]` of `n` lanes from `start`. -/
def cubicMsgs (start n : Nat) : List (List F) :=
  (List.range n).map fun k => [C d w (start + k) 1, C d w (start + k) 2, C d w (start + k) 3]

variable (d w) in
/-- The challenge of lane `l` of a degree-three chain. -/
def cubicCh (l : Nat) : F := C d w l 4

theorem deg3_rows (ps : List Nat)
    (h : ∀ r ∈ (deg3Region.inst ps []).rows, r.Holds d 3 w) : ∀ r ∈ deg3Rows, (r.inst ps []).Holds d 3 w := by
  intro r hm
  by_cases h0 : ps.getD 2 0 = 0
  · intro l h1 h2
    simp only [List.getD_eq_getElem?_getD] at h0
    simp only [deg3Rows, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp [row, TRow.inst, Ex.eval, P, h0] at h1 h2 <;> omega
  · simp only [deg3Region, TRegion.inst, Many.eval, Ex.eval, P] at h
    simp only [h0, ↓reduceIte, GatesSound.ofList_eval] at h
    exact h _ (List.mem_map.2 ⟨r, hm, rfl⟩)

theorem term_rSq (hd : d.Lawful) (ps : List Nat) (l : Nat) :
    Term.eval d 3 w l (rSq.inst ps []) = C d w l 4 * C d w l 4 := by
  simp [rSq, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, C, Ex.eval]; grind

theorem lin_Lc (hd : d.Lawful) (ps : List Nat) (l : Nat) (ts : List TTerm) (c : Limbs) :
    ((Lc ts c).inst ps []).eval d 3 w l =
      ts.foldr (fun t acc => Term.eval d 3 w l (t.inst ps []) + acc) (Limbs.eval d c) := by
  simp only [Lc, TLin.inst, ite_true, Lin.eval_canon d hd]
  simp only [Lin.eval, List.foldr_map]

/-- One degree-three round, as the rows state it: with `x` and `K` the
    readings of `Chain.nodeX` and `Chain.nodeK`,
    `(next + p0 + claim r) K = (r + r^2) (p0 + p2 + claim r + (p2 + p3) (r + x))`. -/
theorem deg3_step (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ deg3Rows, (r.inst ps []).Holds d 3 w)
    (k : Nat) (hk : k < ps.getD 2 0) :
    (C d w (ps.getD 1 0 + k + 1) 0 + C d w (ps.getD 1 0 + k) 1 +
        C d w (ps.getD 1 0 + k) 0 * C d w (ps.getD 1 0 + k) 4) * Limbs.eval d nodeK =
      (C d w (ps.getD 1 0 + k) 4 + C d w (ps.getD 1 0 + k) 4 * C d w (ps.getD 1 0 + k) 4) *
        (C d w (ps.getD 1 0 + k) 1 + C d w (ps.getD 1 0 + k) 2 +
          C d w (ps.getD 1 0 + k) 0 * C d w (ps.getD 1 0 + k) 4 +
          (C d w (ps.getD 1 0 + k) 2 + C d w (ps.getD 1 0 + k) 3) *
            (C d w (ps.getD 1 0 + k) 4 + Limbs.eval d nodeX)) := by
  have on : ∀ r ∈ deg3Rows,
      (r.a.inst ps []).eval d 3 w (ps.getD 1 0 + k) * (r.b.inst ps []).eval d 3 w (ps.getD 1 0 + k) +
        (r.c.inst ps []).eval d 3 w (ps.getD 1 0 + k) = 0 := fun r hm => by
    have hr := h r hm (ps.getD 1 0 + k)
    simp only [deg3Rows, List.mem_cons, List.mem_nil_iff, or_false] at hm
    simp only [List.getD_eq_getElem?_getD] at hk
    rcases hm with rfl | rfl | rfl | rfl <;>
      exact hr (by simp [row, TRow.inst, Ex.eval, P]) (by simp [row, TRow.inst, Ex.eval, P]; omega)
  have e1 := on (row [s 0] [s 4] [s 5]) (by simp [deg3Rows])
  have e2 := on { start := P 1, count := P 2, a := L [s 2, s 3], b := Lc [s 4] nodeX, c := L [s 6] }
    (by simp [deg3Rows])
  have e3 := on (row [s 4, rSq] [s 1, s 2, s 5, s 6] [s 7]) (by simp [deg3Rows])
  have e4 := on { start := P 1, count := P 2, a := L [s 1, s 5, next], b := Lc [] nodeK, c := L [s 7] }
    (by simp [deg3Rows])
  simp only [row, lin_L hd, lin_Lc hd, List.foldr_cons, List.foldr_nil, term_s hd, term_rSq hd,
    term_next hd] at e1 e2 e3 e4
  generalize C d w (ps.getD 1 0 + k) 0 = cl at e1 ⊢
  generalize C d w (ps.getD 1 0 + k) 1 = p0 at e3 e4 ⊢
  generalize C d w (ps.getD 1 0 + k) 2 = p2 at e2 e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 3 = p3 at e2 ⊢
  generalize C d w (ps.getD 1 0 + k) 4 = r at e1 e2 e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 5 = a at e1 e3 e4
  generalize C d w (ps.getD 1 0 + k) 6 = b at e2 e3
  generalize C d w (ps.getD 1 0 + k) 7 = c at e3 e4
  generalize C d w (ps.getD 1 0 + k + 1) 0 = nx at e4 ⊢
  generalize Limbs.eval d nodeX = x at e2 ⊢
  generalize Limbs.eval d nodeK = K at e4 ⊢
  have h1 : a = cl * r := by have := eq_of_add hd e1; clear e1 e2 e3 e4; grind
  have h2 : b = (p2 + p3) * (r + x) := by have := eq_of_add hd e2; clear e1 e2 e3 e4 h1; grind
  have h3 : c = (r + r * r) * (p0 + p2 + a + b) := by have := eq_of_add hd e3; clear e1 e2 e3 e4 h1 h2; grind
  have h4 : c = (nx + p0 + a) * K := by have := eq_of_add hd e4; clear e1 e2 e3 e4 h1 h2 h3; grind
  clear e1 e2 e3 e4
  rw [← h1, ← h2, ← h4, h3]

omit d w in
/-- `reduce_round` at degree three over the nodes `0, 1, x, x + 1` in
    characteristic two: the value the rows of `Chain.deg3` pin. -/
theorem reduce3 (c2 : ∀ a : F, a + a = 0) (node : Nat → F) (inv : F → F) (x K : F)
    (h0 : node 0 = 0) (h1 : node 1 = 1) (h2 : node 2 = x) (h3 : node 3 = x + 1) (hK : K = x * x + x)
    (hinv : inv (K * K * K * K) * (K * K * K * K) = 1) (cl p0 p2 p3 r nx : F)
    (hs : (nx + p0 + cl * r) * K = (r + r * r) * (p0 + p2 + cl * r + (p2 + p3) * (r + x))) :
    Spine.Sumcheck.reduceRound node inv cl [p0, p2, p3] 3 r = some nx := by
  simp [Spine.Sumcheck.reduceRound, Spine.Sumcheck.decodeRoundEvals, Spine.Sumcheck.interpolateAt,
    Spine.Sumcheck.prodExcept, show List.range 4 = [0, 1, 2, 3] from rfl, List.filter, h0, h1, h2, h3]
  have two : (2 : F) = 0 := by have := c2 1; grind
  obtain ⟨u, hu⟩ : ∃ u, u = inv (K * K * K * K) := ⟨_, rfl⟩
  have key : ∀ D : F, D = K * K * K * K → inv D = u := by intro D h; rw [h, hu]
  rw [key]
  · rw [← hu] at hinv
    have hn : nx * K = (p0 + cl * r) * K + (r + r * r) * (p0 + p2 + cl * r + (p2 + p3) * (r + x)) := by
      have := c2 ((p0 + cl * r) * K); grind
    have e1 : nx = u * (K * K * K) * (nx * K) := by grind
    rw [e1, hn]
    clear e1 hn hs hinv key hu h0 h1 h2 h3
    subst hK
    grind
  · subst hK; clear hs hinv key hu
    grind

/-- **The degree-three chain.** Wherever the rows of `Chain.deg3` at `ps`
    hold over eight slots to a lane, `dsig_field::sumcheck`'s degree-three
    rounds (`Sumcheck.rounds`: `reduce_round` with `interpolate_at`) accept
    the lanes' `[p0, p2, p3]` messages from the claim at lane `start`, each
    at the challenge in its slot 4, and reduce it to the claim at lane
    `start + count`. `hd` is discharged per reading; `h0`-`h3` say the nodes
    are `0, 1, x, x + 1` for `x` the reading of `Chain.nodeX`
    (`Field::domain_node` of `BinExt`), `hK` that `Chain.nodeK` reads as
    `x^2 + x`, and `hinv` that `inv` inverts its fourth power (`Field::inverse`
    on a nonzero element); `CyclePieces.cubic_chain` discharges all four
    over `BinExt320`. -/
theorem deg3_chain (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ deg3Rows, (r.inst ps []).Holds d 3 w)
    (node : Nat → F) (inv : F → F) (h0 : node 0 = 0) (h1 : node 1 = 1) (h2 : node 2 = Limbs.eval d nodeX)
    (h3 : node 3 = Limbs.eval d nodeX + 1)
    (hK : Limbs.eval d nodeK = Limbs.eval d nodeX * Limbs.eval d nodeX + Limbs.eval d nodeX)
    (hinv : inv (Limbs.eval d nodeK * Limbs.eval d nodeK * Limbs.eval d nodeK * Limbs.eval d nodeK) *
      (Limbs.eval d nodeK * Limbs.eval d nodeK * Limbs.eval d nodeK * Limbs.eval d nodeK) = 1) :
    Spine.Sumcheck.rounds node inv 3 (cubicCh d w) (ps.getD 1 0) (C d w (ps.getD 1 0) 0)
        (cubicMsgs d w (ps.getD 1 0) (ps.getD 2 0)) =
      some (C d w (ps.getD 1 0 + ps.getD 2 0) 0) := by
  suffices ∀ n j, j + n = ps.getD 2 0 →
      Spine.Sumcheck.rounds node inv 3 (cubicCh d w) (ps.getD 1 0 + j) (C d w (ps.getD 1 0 + j) 0)
          (cubicMsgs d w (ps.getD 1 0 + j) n) =
        some (C d w (ps.getD 1 0 + j + n) 0) by
    simpa using this (ps.getD 2 0) 0 (by omega)
  intro n
  induction n with
  | zero => intro j _; simp [cubicMsgs, Spine.Sumcheck.rounds]
  | succ n ih =>
    intro j hj
    have step := deg3_step hd ps h j (by omega)
    have red := reduce3 hd.char2 node inv _ _ h0 h1 h2 h3 hK hinv _ _ _ _ _ _ step
    have := ih (j + 1) (by omega)
    simp only [cubicMsgs, List.range_succ_eq_map, List.map_cons, List.map_map, Spine.Sumcheck.rounds,
      Nat.add_zero, Function.comp_def]
    rw [show cubicCh d w (ps.getD 1 0 + j) = C d w (ps.getD 1 0 + j) 4 from rfl, red]
    have e : ps.getD 1 0 + j + (n + 1) = ps.getD 1 0 + (j + 1) + n := by omega
    rw [e, ← this]
    simp only [cubicMsgs, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1, Option.bind_eq_bind,
      Option.bind_some]

/-! ## Rows from a chain region -/

/-- The rows of a chain region (`.when (P 2) (ofList rs)`, every row over
    `count` lanes) hold wherever the region's rows hold. -/
theorem rows_of_region (rs : List TRow) (hs : ∀ r ∈ rs, r.count = P 2) (lv : Ex)
    (ps : List Nat)
    (h : ∀ r ∈ (({ seg := 0, laneVars := lv, slotVars := 3, rows := .when (P 2) (ofList rs) } : TRegion).inst
      ps []).rows, r.Holds d 3 w) :
    ∀ r ∈ rs, (r.inst ps []).Holds d 3 w := by
  intro r hm
  by_cases h0 : ps.getD 2 0 = 0
  · intro l h1 h2
    have e2 := hs r hm
    simp only [List.getD_eq_getElem?_getD] at h0
    simp [TRow.inst, e2, Ex.eval, P, h0] at h1 h2; omega
  · simp only [TRegion.inst, Many.eval, Ex.eval, P] at h
    simp only [h0, ↓reduceIte, GatesSound.ofList_eval] at h
    exact h _ (List.mem_map.2 ⟨r, hm, rfl⟩)

/-- Each row of a chain at lane `start + k`, `k < count`. -/
theorem on_lane (rs : List TRow) (hs : ∀ r ∈ rs, r.start = P 1 ∧ r.count = P 2) (ps : List Nat)
    (h : ∀ r ∈ rs, (r.inst ps []).Holds d 3 w) (k : Nat) (hk : k < ps.getD 2 0) :
    ∀ r ∈ rs, (r.a.inst ps []).eval d 3 w (ps.getD 1 0 + k) * (r.b.inst ps []).eval d 3 w (ps.getD 1 0 + k) +
      (r.c.inst ps []).eval d 3 w (ps.getD 1 0 + k) = 0 := fun r hm => by
  obtain ⟨e1, e2⟩ := hs r hm
  simp only [List.getD_eq_getElem?_getD] at hk
  exact h r hm (ps.getD 1 0 + k) (by simp [TRow.inst, e1, Ex.eval, P])
    (by simp [TRow.inst, e1, e2, Ex.eval, P]; omega)

theorem term_sq (hd : d.Lawful) (ps : List Nat) (l i : Nat) :
    Term.eval d 3 w l ((sq i).inst ps []) = C d w l i * C d w l i := by
  simp [sq, TTerm.inst, TLane.inst, Term.eval, LaneRef.resolve, hd.frob, C, Ex.eval]; grind

/-! ## Degree two, Lagrange `[p0, p2]` -/

variable (d w) in
/-- The messages `[p0, p2]` of `n` lanes from `start`. -/
def lagMsgs (start n : Nat) : List (List F) :=
  (List.range n).map fun k => [C d w (start + k) 1, C d w (start + k) 2]

variable (d w) in
/-- The challenge of lane `l` of a degree-two Lagrange chain. -/
def lagCh (l : Nat) : F := C d w l 3

/-- One degree-two Lagrange round, as the rows state it: with `x` and `K`
    the readings of `Chain.nodeX` and `Chain.nodeK`, `c2 K = p0 + p2 + claim x`
    and `next = p0 + claim r + (r + r^2) c2`. -/
theorem deg2l_step (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ deg2lRows, (r.inst ps []).Holds d 3 w)
    (k : Nat) (hk : k < ps.getD 2 0) :
    C d w (ps.getD 1 0 + k) 4 * Limbs.eval d nodeK =
        C d w (ps.getD 1 0 + k) 1 + C d w (ps.getD 1 0 + k) 2 + C d w (ps.getD 1 0 + k) 0 * Limbs.eval d nodeX ∧
      C d w (ps.getD 1 0 + k + 1) 0 = C d w (ps.getD 1 0 + k) 1 +
        C d w (ps.getD 1 0 + k) 0 * C d w (ps.getD 1 0 + k) 3 +
        (C d w (ps.getD 1 0 + k) 3 + C d w (ps.getD 1 0 + k) 3 * C d w (ps.getD 1 0 + k) 3) *
          C d w (ps.getD 1 0 + k) 4 := by
  have on := on_lane deg2lRows (by simp [deg2lRows, row]) ps h k hk
  have e1 := on { start := P 1, count := P 2, a := L [s 0], b := Lc [] nodeX, c := L [s 5] } (by simp [deg2lRows])
  have e2 := on { start := P 1, count := P 2, a := L [s 4], b := Lc [] nodeK, c := L [s 1, s 2, s 5] }
    (by simp [deg2lRows])
  have e3 := on (row [s 3, sq 3] [s 4] [s 6]) (by simp [deg2lRows])
  have e4 := on (row [s 0] [s 3] [s 1, s 6, next]) (by simp [deg2lRows])
  simp only [row, lin_L hd, lin_Lc hd, List.foldr_cons, List.foldr_nil, term_s hd, term_sq hd,
    term_next hd] at e1 e2 e3 e4
  generalize C d w (ps.getD 1 0 + k) 0 = cl at e1 e4 ⊢
  generalize C d w (ps.getD 1 0 + k) 1 = p0 at e2 e4 ⊢
  generalize C d w (ps.getD 1 0 + k) 2 = p2 at e2 ⊢
  generalize C d w (ps.getD 1 0 + k) 3 = r at e3 e4 ⊢
  generalize C d w (ps.getD 1 0 + k) 4 = c2 at e2 e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 5 = cx at e1 e2
  generalize C d w (ps.getD 1 0 + k) 6 = q at e3 e4
  generalize C d w (ps.getD 1 0 + k + 1) 0 = nx at e4 ⊢
  generalize Limbs.eval d nodeX = x at e1 ⊢
  generalize Limbs.eval d nodeK = K at e2 ⊢
  have h1 : cx = cl * x := by have := eq_of_add hd e1; clear e2 e3 e4; grind
  have h3 : q = (r + r * r) * c2 := by have := eq_of_add hd e3; clear e1 e2 e4 h1; grind
  constructor
  · have := eq_of_add hd e2; clear e1 e3 e4 h3; subst h1; grind
  · have := solve hd (a := cl * r) (b := p0 + q) (c := nx) (by clear e1 e2 e3; grind)
    rw [this, h3]; clear e1 e2 e3 e4 this h1 h3; grind

omit d w in
/-- `reduce_round` at degree two over the nodes `0, 1, x` in characteristic
    two: the value the rows of `Chain.deg2l` pin. -/
theorem reduce2 (c2 : ∀ a : F, a + a = 0) (node : Nat → F) (inv : F → F) (x K : F)
    (h0 : node 0 = 0) (h1 : node 1 = 1) (h2 : node 2 = x) (hK : K = x * x + x)
    (hinv : inv (K * K) * (K * K) = 1) (cl p0 p2 r q nx : F)
    (hq : q * K = p0 + p2 + cl * x) (hs : nx = p0 + cl * r + (r + r * r) * q) :
    Spine.Sumcheck.reduceRound node inv cl [p0, p2] 2 r = some nx := by
  simp [Spine.Sumcheck.reduceRound, Spine.Sumcheck.decodeRoundEvals, Spine.Sumcheck.interpolateAt,
    Spine.Sumcheck.prodExcept, show List.range 3 = [0, 1, 2] from rfl, List.filter, h0, h1, h2]
  have two : (2 : F) = 0 := by have := c2 1; grind
  obtain ⟨u, hu⟩ : ∃ u, u = inv (K * K) := ⟨_, rfl⟩
  have key : ∀ D : F, D = K * K → inv D = u := by intro D h; rw [h, hu]
  rw [key]
  · rw [← hu] at hinv
    have e1 : nx = u * (K * K) * (p0 + cl * r) + u * K * (r + r * r) * (q * K) := by
      rw [hs]; clear hq hs key hu h0 h1 h2; grind
    rw [e1, hq]
    clear e1 hq hs hinv key hu h0 h1 h2
    subst hK
    grind
  · subst hK; clear hq hs hinv key hu
    grind

/-- **The degree-two Lagrange chain.** Wherever the rows of `Chain.deg2l` at
    `ps` hold over eight slots to a lane, `dsig_field::sumcheck`'s
    degree-two rounds (`Sumcheck.rounds`: `reduce_round` with
    `interpolate_at`) accept the lanes' `[p0, p2]` messages from the claim at
    lane `start`, each at the challenge in its slot 3, and reduce it to the
    claim at lane `start + count`. `hd` is discharged per reading; `h0`-`h2`
    say the nodes are `0, 1, x` for `x` the reading of `Chain.nodeX`, `hK`
    that `Chain.nodeK` reads as `x^2 + x`, and `hinv` that `inv` inverts its
    square (the product of the three interpolation denominators);
    `CyclePieces` discharges them over `BinExt320` as for `cubic_chain`. -/
theorem deg2l_chain (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ deg2lRows, (r.inst ps []).Holds d 3 w)
    (node : Nat → F) (inv : F → F) (h0 : node 0 = 0) (h1 : node 1 = 1) (h2 : node 2 = Limbs.eval d nodeX)
    (hK : Limbs.eval d nodeK = Limbs.eval d nodeX * Limbs.eval d nodeX + Limbs.eval d nodeX)
    (hinv : inv (Limbs.eval d nodeK * Limbs.eval d nodeK) * (Limbs.eval d nodeK * Limbs.eval d nodeK) = 1) :
    Spine.Sumcheck.rounds node inv 2 (lagCh d w) (ps.getD 1 0) (C d w (ps.getD 1 0) 0)
        (lagMsgs d w (ps.getD 1 0) (ps.getD 2 0)) =
      some (C d w (ps.getD 1 0 + ps.getD 2 0) 0) := by
  suffices ∀ n j, j + n = ps.getD 2 0 →
      Spine.Sumcheck.rounds node inv 2 (lagCh d w) (ps.getD 1 0 + j) (C d w (ps.getD 1 0 + j) 0)
          (lagMsgs d w (ps.getD 1 0 + j) n) =
        some (C d w (ps.getD 1 0 + j + n) 0) by
    simpa using this (ps.getD 2 0) 0 (by omega)
  intro n
  induction n with
  | zero => intro j _; simp [lagMsgs, Spine.Sumcheck.rounds]
  | succ n ih =>
    intro j hj
    obtain ⟨sq, step⟩ := deg2l_step hd ps h j (by omega)
    have red := reduce2 hd.char2 node inv _ _ h0 h1 h2 hK hinv _ _ _ _ _ _ sq step
    have := ih (j + 1) (by omega)
    simp only [lagMsgs, List.range_succ_eq_map, List.map_cons, List.map_map, Spine.Sumcheck.rounds,
      Nat.add_zero, Function.comp_def]
    rw [show lagCh d w (ps.getD 1 0 + j) = C d w (ps.getD 1 0 + j) 3 from rfl, red]
    have e : ps.getD 1 0 + j + (n + 1) = ps.getD 1 0 + (j + 1) + n := by omega
    rw [e, ← this]
    simp only [lagMsgs, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1, Option.bind_eq_bind,
      Option.bind_some]

/-! ## Gruen rounds `[c1, c2]` -/

omit d w in
variable (F) in
/-- The constant coefficient of a Gruen round's quotient `q(X) = q0 + c1 X + c2 X^2`:
    the one with `eq(tau, 0) q(0) + eq(tau, 1) q(1) = claim` (`gruen_sum`). -/
def gruenQ0 (claim tau c1 c2 : F) : F := claim - tau * (c1 + c2)

omit d w in
/-- The next claim of a Gruen round: `q(r)`. -/
def gruenNext (claim tau c1 c2 r : F) : F := gruenQ0 F claim tau c1 c2 + c1 * r + c2 * (r * r)

omit d w in
/-- `q0` is the one constant that makes `eq(tau, 0) q(0) + eq(tau, 1) q(1)` the claim. -/
theorem gruen_sum (claim tau c1 c2 q0 : F) :
    Spine.Sumcheck.eqEval [tau] [0] * q0 + Spine.Sumcheck.eqEval [tau] [1] * (q0 + c1 + c2) = claim ↔
      q0 = gruenQ0 F claim tau c1 c2 := by
  simp only [Spine.Sumcheck.eqEval, gruenQ0]
  constructor <;> intro h <;> grind

omit d w in
/-- The Gruen rounds `msgs` from `claim`, round `i` at `tau (pos + i)` and challenge `ch (pos + i)`. -/
def gruenRounds (tau ch : Nat → F) : Nat → F → List (F × F) → F
  | _, claim, [] => claim
  | pos, claim, (c1, c2) :: rest => gruenRounds tau ch (pos + 1) (gruenNext claim (tau pos) c1 c2 (ch pos)) rest

variable (d w) in
/-- The messages `[c1, c2]` of `n` lanes from `start`. -/
def gruenMsgs (start n : Nat) : List (F × F) :=
  (List.range n).map fun k => (C d w (start + k) 1, C d w (start + k) 2)

/-- One Gruen round: the next lane's claim is `gruenNext`. -/
theorem gruen_step (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ gruenRows, (r.inst ps []).Holds d 3 w)
    (k : Nat) (hk : k < ps.getD 2 0) :
    C d w (ps.getD 1 0 + k + 1) 0 = gruenNext (C d w (ps.getD 1 0 + k) 0) (C d w (ps.getD 1 0 + k) 3)
      (C d w (ps.getD 1 0 + k) 1) (C d w (ps.getD 1 0 + k) 2) (C d w (ps.getD 1 0 + k) 4) := by
  have on := on_lane gruenRows (by simp [gruenRows, row]) ps h k hk
  have e1 := on (row [s 3] [s 1, s 2] [s 5]) (by simp [gruenRows])
  have e2 := on (row [s 4] [s 2] [s 6]) (by simp [gruenRows])
  have e3 := on (row [s 4] [s 1, s 6] [s 0, s 5, next]) (by simp [gruenRows])
  simp only [row, lin_L hd, List.foldr_cons, List.foldr_nil, term_s hd, term_next hd] at e1 e2 e3
  generalize C d w (ps.getD 1 0 + k) 0 = cl at e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 1 = c1 at e1 e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 2 = c2 at e1 e2 ⊢
  generalize C d w (ps.getD 1 0 + k) 3 = tau at e1 ⊢
  generalize C d w (ps.getD 1 0 + k) 4 = r at e2 e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 5 = t0 at e1 e3
  generalize C d w (ps.getD 1 0 + k) 6 = t1 at e2 e3
  generalize C d w (ps.getD 1 0 + k + 1) 0 = nx at e3 ⊢
  have h1 : t0 = tau * (c1 + c2) := by have := eq_of_add hd e1; clear e2 e3; grind
  have h2 : t1 = r * c2 := by have := eq_of_add hd e2; clear e1 e3 h1; grind
  have h3 : nx = r * (c1 + t1) + (cl + t0) := solve hd (by clear e1 e2 h1 h2; grind)
  have c2' := hd.char2 (tau * (c1 + c2))
  rw [h3, h1, h2]; clear e1 e2 e3 h1 h2 h3
  simp only [gruenNext, gruenQ0]; grind

/-- **The Gruen chain.** Wherever the rows of `Chain.gruen` at `ps` hold
    over eight slots to a lane, the claim at lane `start + count` is the
    claim at lane `start` reduced through the lanes' `[c1, c2]` rounds, each
    at the equality coordinate in its slot 3 and the challenge in its
    slot 4: round by round, the next claim is `q(r)` for the quadratic
    `q = q0 + c1 X + c2 X^2` whose `eq(tau, ·)`-weighted sum over `{0, 1}` is
    the claim (`gruen_sum`). `hd` is discharged per reading. -/
theorem gruen_chain (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ gruenRows, (r.inst ps []).Holds d 3 w) :
    C d w (ps.getD 1 0 + ps.getD 2 0) 0 =
      gruenRounds (fun l => C d w l 3) (fun l => C d w l 4) (ps.getD 1 0) (C d w (ps.getD 1 0) 0)
        (gruenMsgs d w (ps.getD 1 0) (ps.getD 2 0)) := by
  suffices ∀ n j, j + n = ps.getD 2 0 → C d w (ps.getD 1 0 + j + n) 0 =
      gruenRounds (fun l => C d w l 3) (fun l => C d w l 4) (ps.getD 1 0 + j) (C d w (ps.getD 1 0 + j) 0)
        (gruenMsgs d w (ps.getD 1 0 + j) n) by
    simpa using this (ps.getD 2 0) 0 (by omega)
  intro n
  induction n with
  | zero => intro j _; simp [gruenMsgs, gruenRounds]
  | succ n ih =>
    intro j hj
    have step := gruen_step hd ps h j (by omega)
    have := ih (j + 1) (by omega)
    simp only [gruenMsgs, List.range_succ_eq_map, List.map_cons, List.map_map, gruenRounds,
      Nat.add_zero, Function.comp_def]
    rw [← step]
    have e : ps.getD 1 0 + j + (n + 1) = ps.getD 1 0 + (j + 1) + n := by omega
    rw [e, this]
    simp only [gruenMsgs, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

/-! ## Degree three, monomial `[c0, c2, c3]` -/

omit d w in
variable (F) in
/-- The linear coefficient of a monomial round `p = c0 + c1 X + c2 X^2 + c3 X^3`:
    the one with `p(0) + p(1) = claim` (`mono_sum`). -/
def monoC1 (claim c0 c2 c3 : F) : F := claim - c0 - c0 - c2 - c3

omit d w in
/-- The next claim of a monomial round: `p(r)`. -/
def monoNext (claim c0 c2 c3 r : F) : F :=
  c0 + monoC1 F claim c0 c2 c3 * r + c2 * (r * r) + c3 * (r * r * r)

omit d w in
/-- `c1` is the one coefficient that makes `p(0) + p(1)` the claim. -/
theorem mono_sum (claim c0 c1 c2 c3 : F) :
    c0 + (c0 + c1 + c2 + c3) = claim ↔ c1 = monoC1 F claim c0 c2 c3 := by
  simp only [monoC1]; constructor <;> intro h <;> grind

omit d w in
/-- The monomial rounds `msgs` from `claim`, round `i` at challenge `ch (pos + i)`. -/
def monoRounds (ch : Nat → F) : Nat → F → List (F × F × F) → F
  | _, claim, [] => claim
  | pos, claim, (c0, c2, c3) :: rest => monoRounds ch (pos + 1) (monoNext claim c0 c2 c3 (ch pos)) rest

variable (d w) in
/-- The messages `[c0, c2, c3]` of `n` lanes from `start`. -/
def monoMsgs (start n : Nat) : List (F × F × F) :=
  (List.range n).map fun k => (C d w (start + k) 1, C d w (start + k) 2, C d w (start + k) 3)

/-- One monomial round: the next lane's claim is `monoNext`. -/
theorem deg3m_step (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ deg3mRows, (r.inst ps []).Holds d 3 w)
    (k : Nat) (hk : k < ps.getD 2 0) :
    C d w (ps.getD 1 0 + k + 1) 0 = monoNext (C d w (ps.getD 1 0 + k) 0) (C d w (ps.getD 1 0 + k) 1)
      (C d w (ps.getD 1 0 + k) 2) (C d w (ps.getD 1 0 + k) 3) (C d w (ps.getD 1 0 + k) 4) := by
  have on := on_lane deg3mRows (by simp [deg3mRows, row]) ps h k hk
  have e1 := on (row [s 4] [s 3] [s 5]) (by simp [deg3mRows])
  have e2 := on (row [s 4] [s 2, s 5] [s 6]) (by simp [deg3mRows])
  have e3 := on (row [s 4] [s 0, s 2, s 3, s 6] [s 1, next]) (by simp [deg3mRows])
  simp only [row, lin_L hd, List.foldr_cons, List.foldr_nil, term_s hd, term_next hd] at e1 e2 e3
  generalize C d w (ps.getD 1 0 + k) 0 = cl at e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 1 = c0 at e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 2 = c2 at e2 e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 3 = c3 at e1 e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 4 = r at e1 e2 e3 ⊢
  generalize C d w (ps.getD 1 0 + k) 5 = t at e1 e2
  generalize C d w (ps.getD 1 0 + k) 6 = u at e2 e3
  generalize C d w (ps.getD 1 0 + k + 1) 0 = nx at e3 ⊢
  have h1 : t = r * c3 := by have := eq_of_add hd e1; clear e2 e3; grind
  have h2 : u = r * (c2 + t) := by have := eq_of_add hd e2; clear e1 e3 h1; grind
  have h3 : nx = r * (cl + (c2 + (c3 + (u + 0)))) + c0 := solve hd (by clear e1 e2 h1 h2; grind)
  have z1 := hd.char2 c0
  have z2 := hd.char2 (c2 * r)
  have z3 := hd.char2 (c3 * r)
  rw [h3, h2, h1]; clear e1 e2 e3 h1 h2 h3
  simp only [monoNext, monoC1]; grind

/-- **The monomial chain.** Wherever the rows of `Chain.deg3m` at `ps` hold
    over eight slots to a lane, the claim at lane `start + count` is the
    claim at lane `start` reduced through the lanes' `[c0, c2, c3]` rounds,
    each at the challenge in its slot 4: round by round, the next claim is
    `p(r)` for the cubic `p = c0 + c1 X + c2 X^2 + c3 X^3` with
    `p(0) + p(1)` the claim (`mono_sum`). `hd` is discharged per reading. -/
theorem deg3m_chain (hd : d.Lawful) (ps : List Nat) (h : ∀ r ∈ deg3mRows, (r.inst ps []).Holds d 3 w) :
    C d w (ps.getD 1 0 + ps.getD 2 0) 0 =
      monoRounds (fun l => C d w l 4) (ps.getD 1 0) (C d w (ps.getD 1 0) 0)
        (monoMsgs d w (ps.getD 1 0) (ps.getD 2 0)) := by
  suffices ∀ n j, j + n = ps.getD 2 0 → C d w (ps.getD 1 0 + j + n) 0 =
      monoRounds (fun l => C d w l 4) (ps.getD 1 0 + j) (C d w (ps.getD 1 0 + j) 0)
        (monoMsgs d w (ps.getD 1 0 + j) n) by
    simpa using this (ps.getD 2 0) 0 (by omega)
  intro n
  induction n with
  | zero => intro j _; simp [monoMsgs, monoRounds]
  | succ n ih =>
    intro j hj
    have step := deg3m_step hd ps h j (by omega)
    have := ih (j + 1) (by omega)
    simp only [monoMsgs, List.range_succ_eq_map, List.map_cons, List.map_map, monoRounds,
      Nat.add_zero, Function.comp_def]
    rw [← step]
    have e : ps.getD 1 0 + j + (n + 1) = ps.getD 1 0 + (j + 1) + n := by omega
    rw [e, this]
    simp only [monoMsgs, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

omit d w in
/-- The rounds read only the challenges at their own positions. -/
theorem rounds_congr (node : Nat → F) (inv : F → F) (deg : Nat) (ch ch' : Nat → F) :
    ∀ (msgs : List (List F)) (pos pos' : Nat) (claim : F),
      (∀ i, i < msgs.length → ch (pos + i) = ch' (pos' + i)) →
      Spine.Sumcheck.rounds node inv deg ch pos claim msgs = Spine.Sumcheck.rounds node inv deg ch' pos' claim msgs
  | [], _, _, _, _ => rfl
  | m :: rest, pos, pos', claim, h => by
    simp only [Spine.Sumcheck.rounds]
    rw [show ch pos = ch' pos' from by simpa using h 0 (by simp)]
    cases Spine.Sumcheck.reduceRound node inv claim m deg (ch' pos') with
    | none => rfl
    | some nx =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact rounds_congr node inv deg ch ch' rest (pos + 1) (pos' + 1) nx fun i hi => by
        simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) (by simp; omega)

end Dsig.Sheetpan.ChainSound
