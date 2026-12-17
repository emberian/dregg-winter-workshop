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

end Dsig.Sheetpan.ChainSound
