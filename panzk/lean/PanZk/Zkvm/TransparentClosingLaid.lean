-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentClosingBatch

/-! # A check that takes the claim batch's values from its own runs

The closing step (`TransparentClosing.closing`) starts as
`dsig_slab::claim_batch::bind_claims_bound` does: the transcript absorbs the
number of claims and then every claim's value, and the step checks the count
against the receiver's and each value against the one its run exported. A
receiver that has run the runs holds all of those words. It need not be sent
them: it lays its own over the absorbed stream at those places and runs the
transcript on that.

* `Laid`, `Laid.over`: words a receiver lays over the absorbed stream, a word
  and then the words of values of the exports stream, and the streams so laid.
  `closingLaid F C a` is the closing step's: the count at its first absorbed
  word `a`, then each claim's exported value.
* `bind_iff`: the closing step's first two checks (`Checks`: the count word,
  and each absorbed value is the exported one) hold of `S` exactly when laying
  changes nothing of `S`.
* `laid_of_accepts`: on streams the closing step accepts, laying is the
  identity. A check that lays reads the words a check that compares reads.
* `accepts_iff_laid`: the step accepts `S` exactly when it accepts `S` laid
  and `S` has the laid words. So a check that lays accepts every proof a check
  that compares accepts, and what it accepts is, with the laid words written
  where they go, a proof the comparing check accepts.
* `closing_accepts_laid_iff`: what the step checks of laid streams, which is
  what is left of `Checks`.
* `accepts_over_of_avoids`: a program that reads no laid word accepts the
  same streams laid or not; `SolanaSquared.L1.emit` requires it of every other
  step before it writes the laid words for L1 (`dsig_solana_wire::semvm::key`). -/

namespace PanZk.Zkvm.TransparentClosingLaid

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSumcheck
open PanZk.Zkvm.TransparentClosing PanZk.Zkvm.TransparentClosingSpec PanZk.Zkvm.TransparentClosingBatch
open PanZk.Zkvm.TransparentClosingTiling (layout)
open Dsig.BinField

set_option autoImplicit false

variable {F : ChallengeField}

/-! ## Laid words -/

/-- Words a receiver lays over the absorbed stream: at word `first` the word
`word`, and after it the words of each field value of the exports stream that
starts at one of the words `values`, in order. -/
structure Laid where
  first : Nat
  word : BitVec 64
  values : List Nat
  deriving Repr, DecidableEq

/-- One past the last word laid, for values of `w` words. -/
def Laid.last (L : Laid) (w : Nat) : Nat := L.first + 1 + w * L.values.length

/-- The streams `S` with `L` laid over them, for values of the field `F`:
absorbed word `L.first` is `L.word`, word `l` of the `k`-th value after it is
word `l` of the exports stream's value at `L.values[k]`, and every other word
of every stream is the stream's own. -/
def Laid.over (F : ChallengeField) (L : Laid) (S : Streams) : Streams := fun s i =>
  if s = 0 ∧ L.first ≤ i ∧ i < L.last F.words then
    if i = L.first then L.word
    else S 2 (L.values.getD ((i - (L.first + 1)) / F.words) 0 + (i - (L.first + 1)) % F.words)
  else S s i

/-- Laying changes no stream but the absorbed one, and of that no word outside the laid ones. -/
theorem Laid.over_other (L : Laid) (S : Streams) {s i : Nat}
    (h : s ≠ 0 ∨ i < L.first ∨ L.last F.words ≤ i) : L.over F S s i = S s i := by
  unfold Laid.over
  refine ite_eq_right fun hc => ?_
  rcases h with h | h | h
  · exact h hc.1
  · exact Nat.not_le.mpr h hc.2.1
  · exact Nat.not_lt.mpr h hc.2.2

/-- The first laid word. -/
theorem Laid.over_first (L : Laid) (S : Streams) : L.over F S 0 L.first = L.word := by
  unfold Laid.over Laid.last
  rw [ite_eq_left ⟨rfl, Nat.le_refl _, by omega⟩, ite_eq_left rfl]

/-- Word `l` of the `k`-th laid value. -/
theorem Laid.over_value (L : Laid) (S : Streams) {k l : Nat} (hk : k < L.values.length) (hl : l < F.words) :
    L.over F S 0 (L.first + 1 + F.words * k + l) = S 2 (L.values.getD k 0 + l) := by
  have hw : 0 < F.words := Nat.lt_of_le_of_lt (Nat.zero_le l) hl
  have hlt : F.words * k + l < F.words * L.values.length :=
    Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left F.words hk)
  have hsub : L.first + 1 + F.words * k + l - (L.first + 1) = F.words * k + l := by omega
  have hdiv : (F.words * k + l) / F.words = k := by
    rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hl, Nat.add_zero]
  have hmod : (F.words * k + l) % F.words = l := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
  unfold Laid.over Laid.last
  rw [ite_eq_left ⟨rfl, by omega, by omega⟩, ite_eq_right (by omega), hsub, hdiv, hmod]

/-- The `k`-th laid value is the exports stream's. -/
theorem Laid.extAt_over (L : Laid) (S : Streams) {k : Nat} (hk : k < L.values.length) :
    extAt (F := F) (L.over F S) 0 (L.first + 1 + F.words * k) = extAt S 2 (L.values.getD k 0) := by
  unfold extAt
  congr 1
  refine List.map_congr_left fun l hl => ?_
  rw [L.over_value S hk (List.mem_range.mp hl)]

/-- A value read from a stream laying leaves alone. -/
theorem Laid.extAt_other (L : Laid) (S : Streams) {s : Nat} (hs : s ≠ 0) (off : Nat) :
    extAt (F := F) (L.over F S) s off = extAt S s off := by
  unfold extAt
  congr 1
  refine List.map_congr_left fun l _ => ?_
  rw [L.over_other S (Or.inl hs)]

/-- Laying twice is laying once: what is laid is of the exports stream, which laying leaves alone. -/
theorem Laid.over_over (L : Laid) (S : Streams) : L.over F (L.over F S) = L.over F S := by
  funext s i
  show Laid.over F L (Laid.over F L S) s i = Laid.over F L S s i
  unfold Laid.over
  split
  · split
    · rfl
    · rw [ite_eq_right (fun hc => absurd hc.1 (by decide))]
  · rfl

/-! ## Words of a value -/

/-- Field values that are equal have equal words: word `l` of one is word `l` of the other. -/
theorem extAt_words {S S' : Streams} {s s' off off' : Nat}
    (h : extAt (F := F) S s off = extAt S' s' off') {l : Nat} (hl : l < F.words) :
    S s (off + l) = S' s' (off' + l) := by
  unfold extAt ChallengeField.ofLimbs at h
  have hv := congrArg Subtype.val h
  have hg := congrArg (fun v : List GF2_64 => v[l]?) hv
  simp only [List.getElem?_map, List.getElem?_range hl, Option.map_some, List.getD_eq_getElem?_getD,
    Option.getD_some, Option.some.injEq] at hg
  have hn := congrArg GF2_64.val hg
  simp only [GF2_64.ofNat] at hn
  rw [Nat.mod_eq_of_lt (S s (off + l)).isLt, Nat.mod_eq_of_lt (S' s' (off' + l)).isLt] at hn
  exact BitVec.eq_of_toNat_eq hn

/-! ## The closing step's -/

/-- What a receiver lays for the closing step whose first absorbed word is
`a`: the number of claims, then each claim's value as its run exported it
(field `claimVars` of its record, `TransparentClosingSpec.expVal`). -/
def closingLaid (F : ChallengeField) (C : Closing) (a : Nat) : Laid :=
  { first := a
    word := BitVec.ofNat 64 C.claims.length
    values := (List.range C.claims.length).map fun k => exportWords F * ((C.claimVars + 1) * k + C.claimVars) }

theorem closingLaid_value (C : Closing) (a : Nat) {k : Nat} (hk : k < C.claims.length) :
    (closingLaid F C a).values.getD k 0 = exportWords F * ((C.claimVars + 1) * k + C.claimVars) := by
  simp [closingLaid, hk]

theorem closingLaid_length (C : Closing) (a : Nat) : (closingLaid F C a).values.length = C.claims.length := by
  simp [closingLaid]

/-- **The checks of the count and of the values say that the words are the
laid ones.** The closing step's first two checks hold of `S` exactly when
laying changes nothing of `S`. -/
theorem bind_iff (C : Closing) (a : Nat) (S : Streams) :
    (S 0 a = BitVec.ofNat 64 C.claims.length ∧
        ∀ k, k < C.claims.length → extAt (F := F) S 0 (a + 1 + F.words * k) = expVal S C k C.claimVars) ↔
      (closingLaid F C a).over F S = S := by
  constructor
  · rintro ⟨hc, hv⟩
    funext s i
    show Laid.over F (closingLaid F C a) S s i = S s i
    unfold Laid.over
    split
    · rename_i hin
      obtain ⟨rfl, hlo, hhi⟩ := hin
      split
      · rename_i hi
        subst hi
        exact hc.symm
      · rename_i hi
        have hfirst : (closingLaid F C a).first = a := rfl
        rw [hfirst] at hi hlo ⊢
        unfold Laid.last at hhi
        rw [hfirst, closingLaid_length] at hhi
        have hw : 0 < F.words := by
          rcases Nat.eq_zero_or_pos F.words with h0 | h0
          · rw [h0, Nat.zero_mul] at hhi; omega
          · exact h0
        have hq : (i - (a + 1)) / F.words < C.claims.length := by
          rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_comm]; omega
        have hi' : i = a + 1 + F.words * ((i - (a + 1)) / F.words) + (i - (a + 1)) % F.words := by
          have := Nat.div_add_mod (i - (a + 1)) F.words
          omega
        rw [closingLaid_value C a hq]
        have := extAt_words (hv _ hq) (Nat.mod_lt (i - (a + 1)) hw)
        unfold expVal at this
        rw [← this, ← hi']
    · rfl
  · intro h
    refine ⟨?_, fun k hk => ?_⟩
    · have := (closingLaid F C a).over_first (F := F) S
      rw [h] at this
      exact this
    · have := (closingLaid F C a).extAt_over (F := F) S (k := k) (by rw [closingLaid_length]; exact hk)
      rw [h, closingLaid_value C a hk] at this
      exact this

/-- On laid streams the two checks hold, whatever the streams. -/
theorem bind_laid (C : Closing) (a : Nat) (S : Streams) :
    (closingLaid F C a).over F S 0 a = BitVec.ofNat 64 C.claims.length ∧
      ∀ k, k < C.claims.length →
        extAt (F := F) ((closingLaid F C a).over F S) 0 (a + 1 + F.words * k) =
          expVal ((closingLaid F C a).over F S) C k C.claimVars :=
  (bind_iff C a _).mpr ((closingLaid F C a).over_over S)

/-- **Laying is the identity on accepted streams.** Streams the closing step
accepts hold the receiver's count and the runs' own values where the
transcript absorbs them, so a check that lays those words reads what a check
that compares them reads. -/
theorem laid_of_accepts [OneBlock F] (C : Closing) (hok : C.ok = true) (cur : Cursor) (epos : Nat) (S : Streams)
    (h : accepts ((closing (F := F) C).run { cur, epos }).2.prog S) :
    (closingLaid F C cur.apos).over F S = S := by
  obtain ⟨hc, hv, -⟩ := (closing_accepts_iff C hok cur epos).mp h
  exact (bind_iff C cur.apos S).mp ⟨hc, hv⟩

/-- **A check that lays and a check that compares accept the same proofs.**
The closing step accepts `S` exactly when it accepts `S` with the receiver's
words laid over it and `S` has those words. -/
theorem accepts_iff_laid [OneBlock F] (C : Closing) (hok : C.ok = true) (cur : Cursor) (epos : Nat) (S : Streams) :
    accepts ((closing (F := F) C).run { cur, epos }).2.prog S ↔
      accepts ((closing (F := F) C).run { cur, epos }).2.prog ((closingLaid F C cur.apos).over F S) ∧
        (closingLaid F C cur.apos).over F S = S := by
  constructor
  · intro h
    have hl := laid_of_accepts C hok cur epos S h
    exact ⟨by rw [hl]; exact h, hl⟩
  · rintro ⟨h, hl⟩
    rw [hl] at h
    exact h

/-- **What the closing step checks of laid streams**: what is left of
`Checks`, the constant coordinates, the rounds' end and the exported claim,
all of them read from the laid streams. -/
theorem closing_accepts_laid_iff [OneBlock F] (C : Closing) (hok : C.ok = true) (cur : Cursor) (epos : Nat)
    (S : Streams) :
    accepts ((closing (F := F) C).run { cur, epos }).2.prog ((closingLaid F C cur.apos).over F S) ↔
      let T := (closingLaid F C cur.apos).over F S
      (∀ k, k < C.claims.length → ConstOk F T C k (maskOf C k) (bitsOf C k)) ∧
      quadClaim (F := F) T (cur.apos + 1 + F.words * C.claims.length) (cur.sblocks + 1)
          (Dsig.Spine.rlc (gam T cur.sblocks) (vals T C cur.apos)) C.committedVars =
        ePt T C cur.apos * Dsig.Spine.rlc (gam T cur.sblocks) (tws T C (fun z ρ => (layout C).weight z ρ) cur.sblocks) ∧
      (∀ i, i < C.committedVars + 1 →
        extAt (F := F) T 2 (epos + exportWords F * i) = (pt T C cur.sblocks ++ [ePt T C cur.apos]).getD i 0) := by
  rw [closing_accepts_iff C hok cur epos]
  unfold Checks
  have hb := bind_laid (F := F) C cur.apos S
  exact ⟨fun h => h.2.2, fun h => ⟨hb.1, hb.2, h⟩⟩

/-! ## The other steps -/

/-- A step reads no absorbed word of `lo ..< hi`. -/
def avoidsOp (F : ChallengeField) (lo hi : Nat) : VOp F → Bool
  | .input s off => s != 0 || decide (off + F.words ≤ lo) || decide (hi ≤ off)
  | .word s off _ => s != 0 || decide (off < lo) || decide (hi ≤ off)
  | _ => true

/-- A program reads no absorbed word of `lo ..< hi`. -/
def avoids (lo hi : Nat) (prog : List (VOp F)) : Bool := prog.all (avoidsOp F lo hi)

theorem vstep_over (L : Laid) (S : Streams) (st : VSt F) (op : VOp F)
    (h : avoidsOp F L.first (L.last F.words) op = true) : vstep (L.over F S) st op = vstep S st op := by
  cases op with
  | input s off =>
    have he : extAt (F := F) (L.over F S) s off = extAt S s off := by
      unfold extAt
      congr 1
      refine List.map_congr_left fun l hl => ?_
      have hl' := List.mem_range.mp hl
      simp only [avoidsOp, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
      rw [L.over_other S (by omega)]
    simp only [vstep, he]
  | word s off w =>
    simp only [avoidsOp, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    simp only [vstep]
    rw [L.over_other S (by omega)]
  | const => rfl
  | lin => rfl
  | mul => rfl
  | zero => rfl

theorem foldl_over (L : Laid) (S : Streams) : ∀ (prog : List (VOp F)) (st : VSt F),
    avoids L.first (L.last F.words) prog = true → prog.foldl (vstep (L.over F S)) st = prog.foldl (vstep S) st
  | [], _, _ => rfl
  | op :: rest, st, h => by
    unfold avoids at h
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons, List.foldl_cons, vstep_over L S st op h.1]
    exact foldl_over L S rest _ h.2

/-- **A program that reads no laid word accepts the same streams, laid or
not.** The runs, the header and the pinned words of a verifier are such: only
the closing step reads the claim batch's count and values. -/
theorem accepts_over_of_avoids (L : Laid) (prog : List (VOp F))
    (h : avoids L.first (L.last F.words) prog = true) (S : Streams) :
    accepts prog (L.over F S) ↔ accepts prog S := by
  unfold accepts run
  rw [foldl_over L S prog _ h]

#assert_std_axioms Laid.over_other Laid.over_first Laid.over_value Laid.extAt_over Laid.over_over extAt_words bind_iff
  bind_laid laid_of_accepts accepts_iff_laid closing_accepts_laid_iff accepts_over_of_avoids

end PanZk.Zkvm.TransparentClosingLaid
