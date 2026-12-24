-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.CellsSpec
import Dsig.Tactics.StdAxioms

/-!
# `SolanaLift.LastProof.HashSpec` — the hashing's check and the columns' transcript

The section of `mainG` after the rows' check: the rooms of `zh` and `κ`, then as a function of its own whose rooms are free again after
it (`inFunction`, `withRooms`) the hashing's check, then where the circuit has columns the columns' transcript. `hashPart` is that
code; `hashPart_run` says what it adds to a build (`HashGrown`: one `.part` of `hashBodyL`, then `colsL`), and `hash_section` what
those steps do over the values (`HashVals`, `ColsVals`).

**The hashing's check.** `λ` (the digest as it is), `τ'` (`n` draws), the claim from zero, `k + 5` rounds of six elements and six of
five (`hashDeg`), the 42 values taken in, the eleven public tables at the rounds' point (`hashPubsG`), the form (`hashFormG`), and the
check `eq(τ', zh) · form = claim`. What the check found is `AcceptsH`'s field `hash` for the coins `coinsLambda`, `coinsTauh`,
`coinsZh` and what the proof sends, `sentHash` and `sentHv`. Two identities carry it: `hashPubsG` leaves the multilinear extensions
`hashPub k zh j` of the public tables (`pubs_value`, `hashPub_at`), and `hashFormG` leaves `hashForm` of the values (`form_value`).

**The straight-line pieces** (`HashSpec.Ins`): the two are programs of products, sums and copies over rooms numbered from a base and
over elements read from elsewhere. `run_val` says what their steps do over the values from what `runV'` computes of them by numbers,
so their values come from evaluating a closed program (`form_makes` and `pubs_makes` say the code makes exactly those steps).

**The columns' transcript.** `κ` (the first as it is, thirteen drawn), the value `col` known and taken in: `coinsKappa`, `sentCol`.

**Where things are afterwards.** `zh` at `N .. N + 24 n` and `κ` at `N + 24 n ..` (where the circuit has columns), the claim where it
was, holding the hashing's last claim `claimHash`; the hashing's rounds and values known in the input, then the columns' value; what was
below the hashing's rounds in the input and every room below `N` but the claim as before; the transcript `digHashed` (`digCols` with
columns).
-/

namespace SolanaLift.LastProof
open Dsig.LastProof.Ext Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

namespace HashSpec

/-! ## Straight-line pieces by numbers -/

/-- An operand: room `i` of the piece, or the `j`-th of the elements it reads from elsewhere. -/
inductive Opd where
  | r (i : Nat)
  | f (j : Nat)

/-- A product, sum, difference or product added (`FOp`) into room `d`, or a copy. -/
inductive Ins where
  | op (o : FOp) (d : Nat) (a b : Opd)
  | copy (d : Nat) (a : Opd)

def Opd.adr (B : Nat) (fa : Nat → Nat) : Opd → Nat
  | .r i => B + 24 * i
  | .f j => fa j

/-- The step of an instruction, its rooms from `B` and its other elements at `fa`. -/
def Ins.step (B : Nat) (fa : Nat → Nat) : Ins → Step
  | .op o d a b => .op o (B + 24 * d) (a.adr B fa) (b.adr B fa)
  | .copy d a => .copy (B + 24 * d) (a.adr B fa)

def Opd.known (k : Nat → Bool) : Opd → Bool
  | .r i => k i
  | .f _ => true

def Opd.val (g : Nat → Ext) (fv : Nat → Ext) : Opd → Ext
  | .r i => g i
  | .f j => fv j

def Opd.isR (d : Nat) : Opd → Bool
  | .r i => decide (i = d)
  | .f _ => false

def Opd.fits (M F : Nat) : Opd → Bool
  | .r i => decide (i < M)
  | .f j => decide (j < F)

def Ins.dst : Ins → Nat
  | .op _ d _ _ => d
  | .copy d _ => d

/-- Its rooms below `M`, its other elements below `F`. -/
def Ins.fits (M F : Nat) : Ins → Bool
  | .op _ d a b => decide (d < M) && a.fits M F && b.fits M F
  | .copy d a => decide (d < M) && a.fits M F

/-- What the step needs, by the rooms known `k`: what it reads, the room it adds to, and the second operand in its own room only for a
sum or a difference. -/
def Ins.okK (k : Nat → Bool) : Ins → Bool
  | .op o d a b => a.known k && b.known k && (!decide (o = .mulAdd) || k d) && (!b.isR d || decide (o = .add ∨ o = .sub))
  | .copy _ a => a.known k

def Ins.outV (g : Nat → Ext) (fv : Nat → Ext) : Ins → Ext
  | .op o d a b => o.val (g d) (a.val g fv) (b.val g fv)
  | .copy _ a => a.val g fv

def updK (k : Nat → Bool) (d : Nat) : Nat → Bool := fun i => decide (i = d) || k i
def updV (g : Nat → Ext) (d : Nat) (x : Ext) : Nat → Ext := fun i => if i = d then x else g i

theorem updV_apply (g : Nat → Ext) (d : Nat) (x : Ext) (i : Nat) : updV g d x i = if i = d then x else g i := rfl

/-- Every step finds what it needs. -/
def runK : List Ins → (Nat → Bool) → Bool
  | [], _ => true
  | ins :: rest, k => ins.okK k && runK rest (updK k ins.dst)

/-- The rooms known after the steps. -/
def knownAfter : List Ins → (Nat → Bool) → Nat → Bool
  | [], k => k
  | ins :: rest, k => knownAfter rest (updK k ins.dst)

/-- The values after the steps, by numbers. -/
def runV' (fv : Nat → Ext) : List Ins → (Nat → Ext) → Nat → Ext
  | [], g => g
  | ins :: rest, g => runV' fv rest (updV g ins.dst (ins.outV g fv))

/-- The rooms known hold their values. -/
def Agree (B M : Nat) (σ : VSt) (k : Nat → Bool) (g : Nat → Ext) : Prop :=
  ∀ i, i < M → k i = true → σ.elts (B + 24 * i) = some (g i)

/-- The other elements are where `fa` says, with the values `fv`, apart from the rooms. -/
def Fixed (B M F : Nat) (fa : Nat → Nat) (fv : Nat → Ext) (σ : VSt) : Prop :=
  ∀ j, j < F → σ.elts (fa j) = some (fv j) ∧ (fa j + 24 ≤ B ∨ B + 24 * M ≤ fa j)

theorem opd_at {B M F : Nat} {fa : Nat → Nat} {fv : Nat → Ext} {σ : VSt} {k : Nat → Bool} {g : Nat → Ext}
    (hA : Agree B M σ k g) (hX : Fixed B M F fa fv σ) (a : Opd) (ha : a.fits M F = true) (hs : a.known k = true) :
    σ.elts (a.adr B fa) = some (a.val g fv) := by
  cases a with
  | r i =>
    simp only [Opd.fits, decide_eq_true_eq] at ha
    exact hA i ha hs
  | f j =>
    simp only [Opd.fits, decide_eq_true_eq] at ha
    exact (hX j ha).1

theorem opd_sep {B M F : Nat} {fa : Nat → Nat} {fv : Nat → Ext} {σ : VSt} (hX : Fixed B M F fa fv σ) (a : Opd)
    (ha : a.fits M F = true) (d : Nat) (hd : d < M) :
    (a.isR d = true ∧ a.adr B fa = B + 24 * d) ∨ (a.isR d = false ∧ SepN (a.adr B fa) (B + 24 * d)) := by
  cases a with
  | r i =>
    by_cases h : i = d
    · left
      subst h
      exact ⟨by simp [Opd.isR], rfl⟩
    · right
      refine ⟨by simp [Opd.isR, h], ?_⟩
      simp only [SepN, Opd.adr]
      omega
  | f j =>
    simp only [Opd.fits, decide_eq_true_eq] at ha
    right
    refine ⟨rfl, ?_⟩
    have := (hX j ha).2
    simp only [SepN, Opd.adr]
    omega

theorem fop_congr (o : FOp) (x y a b : Ext) (h : o = .mulAdd → x = y) : o.val x a b = o.val y a b := by
  cases o with
  | mulAdd => rw [h rfl]
  | _ => rfl

/-- One step, over the values. -/
theorem ins_val (E : Env) (I : Bytes) {B M F : Nat} {fa : Nat → Nat} {fv : Nat → Ext} (hB : Room B (24 * M)) (ins : Ins)
    (k : Nat → Bool) (g : Nat → Ext) (σ : VSt) (hf : ins.fits M F = true) (hok : ins.okK k = true) (hA : Agree B M σ k g)
    (hX : Fixed B M F fa fv σ) :
    (σ.ok → (Step.val1 E I (ins.step B fa) σ).ok) ∧ (Step.val1 E I (ins.step B fa) σ).facts = σ.facts ∧
      (Step.val1 E I (ins.step B fa) σ).dig = σ.dig ∧ (Step.val1 E I (ins.step B fa) σ).pool = σ.pool ∧
      Agree B M (Step.val1 E I (ins.step B fa) σ) (updK k ins.dst) (updV g ins.dst (ins.outV g fv)) ∧
      ∀ y, y + 24 ≤ B ∨ B + 24 * M ≤ y → (Step.val1 E I (ins.step B fa) σ).elts y = σ.elts y := by
  cases ins with
  | op o d a b =>
    simp only [Ins.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨⟨hd, ha⟩, hb⟩ := hf
    simp only [Ins.okK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨sa, sb⟩, hm⟩, hbd⟩ := hok
    obtain ⟨at_, far, ok, fc, dg, pl⟩ := op_put E I o (B + 24 * d) (a.adr B fa) (b.adr B fa) σ
    have eA := opd_at hA hX a ha sa
    have eB := opd_at hA hX b hb sb
    have hR : Room (B + 24 * d) 24 := by unfold Room at *; omega
    have fr : ∀ y, y + 24 ≤ B ∨ B + 24 * M ≤ y → (y + 24 ≤ B + 24 * d ∨ B + 24 * d + 24 ≤ y) := fun y hy => by omega
    have hD : o = .mulAdd → σ.elts (B + 24 * d) = some (g d) := fun e => by
      rcases hm with hm | hm
      · exact absurd e hm
      · exact hA d hd hm
    have hval : o.val (σ.val (B + 24 * d)) (σ.val (a.adr B fa)) (σ.val (b.adr B fa)) = Ins.outV g fv (.op o d a b) := by
      simp only [Ins.outV, VSt.val_of _ eA, VSt.val_of _ eB]
      exact fop_congr o _ _ _ _ (fun e => VSt.val_of _ (hD e))
    refine ⟨fun h => ok.mpr ⟨h, hR, VSt.has_of _ eA, VSt.has_of _ eB, fun e => VSt.has_of _ (hD e), ?_, ?_⟩, fc, dg, pl, ?_,
      fun y hy => far y (fr y hy)⟩
    · rcases opd_sep hX a ha d hd with ⟨_, e⟩ | ⟨_, s⟩
      · exact Or.inl e
      · exact Or.inr s
    · rcases opd_sep hX b hb d hd with ⟨e1, e⟩ | ⟨_, s⟩
      · rcases hbd with h | h
        · rw [e1] at h; exact absurd h (by decide)
        · exact Or.inl ⟨h, e⟩
      · exact Or.inr s
    · intro i hi hk
      simp only [updK, Ins.dst, Bool.or_eq_true, decide_eq_true_eq] at hk
      by_cases e : i = d
      · subst e
        simp only [updV_apply, Ins.dst, if_true]
        exact at_.trans (congrArg some hval)
      · simp only [updV_apply, Ins.dst, if_neg e]
        exact (far _ (by omega)).trans (hA i hi (hk.resolve_left (by simp [e])))
  | copy d a =>
    simp only [Ins.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨hd, ha⟩ := hf
    simp only [Ins.okK] at hok
    obtain ⟨at_, far, ok, fc, dg, pl⟩ := copy_put E I (B + 24 * d) (a.adr B fa) σ
    have eA := opd_at hA hX a ha hok
    have hR : Room (B + 24 * d) 24 := by unfold Room at *; omega
    refine ⟨fun h => ok.mpr ⟨h, hR, VSt.has_of _ eA, ?_⟩, fc, dg, pl, ?_, fun y hy => far y (by omega)⟩
    · rcases opd_sep hX a ha d hd with ⟨_, e⟩ | ⟨_, s⟩
      · exact Or.inl e
      · exact Or.inr s
    · intro i hi hk
      simp only [updK, Ins.dst, Bool.or_eq_true, decide_eq_true_eq] at hk
      by_cases e : i = d
      · subst e
        simp only [updV_apply, Ins.dst, if_true]
        exact at_.trans (congrArg some (VSt.val_of _ eA))
      · simp only [updV_apply, Ins.dst, if_neg e]
        exact (far _ (by omega)).trans (hA i hi (hk.resolve_left (by simp [e])))

/-- **A straight-line piece over the values**: where every step finds what it needs (`runK`), its steps leave in each room known after
it the value `runV'` computes, and change nothing outside its rooms. -/
theorem run_val {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) {B M F : Nat} {fa : Nat → Nat} {fv : Nat → Ext}
    (hB : Room B (24 * M)) : ∀ (prog : List Ins) (k : Nat → Bool) (g : Nat → Ext) (σ : VSt), runK prog k = true →
    prog.all (Ins.fits M F) = true → Agree B M σ k g → Fixed B M F fa fv σ →
    (σ.ok → (runS sv (prog.map (Ins.step B fa)) σ).ok) ∧ (runS sv (prog.map (Ins.step B fa)) σ).facts = σ.facts ∧
      (runS sv (prog.map (Ins.step B fa)) σ).dig = σ.dig ∧ (runS sv (prog.map (Ins.step B fa)) σ).pool = σ.pool ∧
      Agree B M (runS sv (prog.map (Ins.step B fa)) σ) (knownAfter prog k) (runV' fv prog g) ∧
      ∀ y, y + 24 ≤ B ∨ B + 24 * M ≤ y → (runS sv (prog.map (Ins.step B fa)) σ).elts y = σ.elts y
  | [], k, g, σ, _, _, hA, _ => ⟨id, rfl, rfl, rfl, hA, fun _ _ => rfl⟩
  | ins :: rest, k, g, σ, hk, hf, hA, hX => by
    simp only [runK, Bool.and_eq_true] at hk
    simp only [List.all_cons, Bool.and_eq_true] at hf
    have hs : (ins.step B fa).isPart = false := by cases ins <;> rfl
    rw [List.map_cons, runS_flat hsv _ _ _ hs]
    obtain ⟨o1, f1, d1, p1, a1, x1⟩ := ins_val E I hB ins k g σ hf.1 hk.1 hA hX
    have hX1 : Fixed B M F fa fv (Step.val1 E I (ins.step B fa) σ) := fun j hj => by
      rw [x1 _ (hX j hj).2]; exact hX j hj
    obtain ⟨o2, f2, d2, p2, a2, x2⟩ := run_val hsv hB rest _ _ _ hk.2 hf.2 a1 hX1
    exact ⟨fun e => o2 (o1 e), by rw [f2, f1], by rw [d2, d1], by rw [p2, p1], a2, fun y hy => by rw [x2 y hy, x1 y hy]⟩

/-! ## What the pieces of `hashFormG` and `hashPubsG` make -/

theorem mk_fMulNew (m : Bool) (N a b : Nat) (h : N ≠ b) : Makes m (fMulNew a b) N N [.op .mul N a b] 1 :=
  makes_congr (makes_bind (N + 24) (makes_room m N 1) (by omega)
    (makes_bind0 (makes_mulTo m (N + 24) N a b h) (makes_pure m _ N))) rfl rfl

theorem mk_fAddNew (m : Bool) (N a b : Nat) : Makes m (fAddNew a b) N N [.op .add N a b] 1 :=
  makes_congr (makes_bind (N + 24) (makes_room m N 1) (by omega)
    (makes_bind0 (makes_put m (N + 24) _) (makes_pure m _ N))) rfl rfl

theorem mk_fSubNew (m : Bool) (N a b : Nat) : Makes m (fSubNew a b) N N [.op .sub N a b] 1 :=
  makes_congr (makes_bind (N + 24) (makes_room m N 1) (by omega)
    (makes_bind0 (makes_put m (N + 24) _) (makes_pure m _ N))) rfl rfl

theorem mk_xorNew (m : Bool) (N x y : Nat) (h : N ≠ y) :
    Makes m (xorNew x y) N N [.op .mul N x y, .op .add N N N, .op .sub N x N, .op .add N N y] 1 :=
  makes_congr (makes_bind (N + 24) (mk_fMulNew m N x y h) (by omega)
    (makes_bind0 (makes_put m _ _) (makes_bind0 (makes_put m _ _) (makes_bind0 (makes_put m _ _) (makes_pure m _ N))))) rfl rfl

/-- The steps of `chiNew b0 b1 b2` in the rooms `N` and `N2`. -/
def chiL (N N2 b0 b1 b2 : Nat) : List Step :=
  [.op .mul N b1 b2, .op .sub N b2 N, .op .mul N2 b0 N, .op .add N2 N2 N2, .op .sub N2 b0 N2, .op .add N2 N2 N]

theorem mk_chiNew (m : Bool) (N N2 b0 b1 b2 : Nat) (h2 : N2 = N + 24) (h : N ≠ b2) :
    Makes m (chiNew b0 b1 b2) N N2 (chiL N N2 b0 b1 b2) 2 :=
  makes_congr (makes_bind N2 (mk_fMulNew m N b1 b2 h) (by omega)
    (makes_bind0 (makes_put m _ _) (mk_xorNew m N2 b0 N (by omega)))) rfl rfl

/-- A loop over a list whose body takes no room. -/
theorem makes_forIn_list0 {β : Type} (m : Bool) {f : β → Unit → Gen (ForInStep Unit)} {N : Nat} (T : β → List Step) :
    ∀ l : List β, (∀ x, x ∈ l → Makes m (f x ()) N (.yield ()) (T x) 0) → Makes m (forIn l () f) N () (l.flatMap T) 0
  | [], _ => by
    rw [List.forIn_nil]
    exact makes_pure m N ()
  | x :: xs, h => by
    rw [List.forIn_cons]
    exact makes_congr (makes_bind0 (h x (List.mem_cons_self ..))
      (makes_forIn_list0 m T xs fun y hy => h y (List.mem_cons_of_mem _ hy))) (List.flatMap_cons ..).symm rfl

/-- A loop over `[a:c]` whose body takes no room. -/
theorem makes_forIn_rl0 (m : Bool) {a c : Nat} {f : Nat → Unit → Gen (ForInStep Unit)} {N : Nat} (T : Nat → List Step)
    (h : ∀ x, a ≤ x → x < c → Makes m (f x ()) N (.yield ()) (T x) 0) :
    Makes m (forIn [a:c] () f) N () ((List.range' a (c - a)).flatMap T) 0 := by
  rw [forIn_range_eq]
  exact makes_forIn_list0 m T _ fun x hx => by
    rw [List.mem_range'_1] at hx
    exact h x hx.1 (by omega)

theorem mk_eqTableNew (m : Bool) (N x : Nat) : Makes m (eqTableNew x 5) N N [.eqTable N x 5] 32 :=
  makes_congr (makes_bind (N + 24 * 32) (makes_room m N (2 ^ 5)) rfl (makes_bind0 (makes_put m _ _) (makes_pure m _ N))) rfl rfl

/-! ## The form (`hashFormG`) -/

-- rooms 46, form at 40, 126 steps
def formProg : List Ins := [
  .op .mul 0 (.f 8) (.f 9),
  .op .add 0 (.r 0) (.r 0),
  .op .sub 0 (.f 8) (.r 0),
  .op .add 0 (.r 0) (.f 9),
  .op .sub 1 (.f 0) (.r 0),
  .op .mul 1 (.r 1) (.f 43),
  .op .mul 2 (.f 33) (.f 27),
  .op .mul 2 (.r 2) (.f 51),
  .op .mulAdd 2 (.f 52) (.f 32),
  .op .add 3 (.f 7) (.f 7),
  .op .add 3 (.r 3) (.f 0),
  .op .add 4 (.f 1) (.f 3),
  .op .add 4 (.r 4) (.f 4),
  .op .add 4 (.r 4) (.f 5),
  .op .add 4 (.r 4) (.f 6),
  .op .sub 5 (.r 3) (.r 4),
  .op .mul 5 (.r 5) (.f 42),
  .op .add 5 (.r 5) (.r 1),
  .op .mul 6 (.f 2) (.f 10),
  .op .add 6 (.r 6) (.r 6),
  .op .sub 6 (.f 2) (.r 6),
  .op .add 6 (.r 6) (.f 10),
  .op .sub 7 (.f 0) (.r 6),
  .op .mul 7 (.r 7) (.f 46),
  .op .mul 8 (.f 34) (.f 1),
  .op .mul 9 (.f 2) (.r 8),
  .op .add 9 (.r 9) (.r 9),
  .op .add 9 (.r 9) (.f 0),
  .op .sub 9 (.r 9) (.f 2),
  .op .sub 9 (.r 9) (.r 8),
  .op .mul 10 (.r 9) (.f 49),
  .op .add 11 (.f 2) (.f 2),
  .op .sub 11 (.r 11) (.f 53),
  .op .mulAdd 10 (.r 11) (.r 2),
  .op .sub 12 (.f 0) (.f 2),
  .op .mulAdd 10 (.f 50) (.r 12),
  .op .sub 13 (.f 53) (.f 34),
  .op .mul 14 (.r 13) (.f 0),
  .op .mul 15 (.r 14) (.f 49),
  .op .mul 16 (.r 13) (.r 2),
  .op .sub 15 (.r 15) (.r 16),
  .op .mulAdd 15 (.f 50) (.f 0),
  .op .mul 17 (.f 12) (.f 13),
  .op .sub 17 (.f 13) (.r 17),
  .op .mul 18 (.f 11) (.r 17),
  .op .add 18 (.r 18) (.r 18),
  .op .sub 18 (.f 11) (.r 18),
  .op .add 18 (.r 18) (.r 17),
  .op .mul 19 (.f 15) (.f 16),
  .op .sub 19 (.f 16) (.r 19),
  .op .mul 20 (.f 14) (.r 19),
  .op .add 20 (.r 20) (.r 20),
  .op .sub 20 (.f 14) (.r 20),
  .op .add 20 (.r 20) (.r 19),
  .op .mul 21 (.f 18) (.f 19),
  .op .sub 21 (.f 19) (.r 21),
  .op .mul 22 (.f 17) (.r 21),
  .op .add 22 (.r 22) (.r 22),
  .op .sub 22 (.f 17) (.r 22),
  .op .add 22 (.r 22) (.r 21),
  .op .add 20 (.r 20) (.r 22),
  .op .mul 23 (.f 21) (.f 22),
  .op .sub 23 (.f 22) (.r 23),
  .op .mul 24 (.f 20) (.r 23),
  .op .add 24 (.r 24) (.r 24),
  .op .sub 24 (.f 20) (.r 24),
  .op .add 24 (.r 24) (.r 23),
  .op .add 20 (.r 20) (.r 24),
  .op .mul 25 (.f 24) (.f 25),
  .op .sub 25 (.f 25) (.r 25),
  .op .mul 26 (.f 23) (.r 25),
  .op .add 26 (.r 26) (.r 26),
  .op .sub 26 (.f 23) (.r 26),
  .op .add 26 (.r 26) (.r 25),
  .op .add 20 (.r 20) (.r 26),
  .op .mul 27 (.r 3) (.f 42),
  .op .mul 28 (.f 44) (.f 26),
  .op .sub 27 (.r 27) (.r 28),
  .op .mul 29 (.f 45) (.r 18),
  .op .sub 27 (.r 27) (.r 29),
  .op .mul 30 (.f 42) (.r 20),
  .op .sub 27 (.r 27) (.r 30),
  .op .add 27 (.r 27) (.r 1),
  .op .mul 31 (.r 18) (.f 27),
  .op .add 31 (.r 31) (.r 31),
  .op .sub 31 (.r 18) (.r 31),
  .op .add 31 (.r 31) (.f 27),
  .op .sub 32 (.f 0) (.r 31),
  .op .mulAdd 27 (.f 48) (.r 32),
  .op .mul 33 (.f 29) (.f 30),
  .op .sub 33 (.f 30) (.r 33),
  .op .mul 34 (.f 28) (.r 33),
  .op .add 34 (.r 34) (.r 34),
  .op .sub 34 (.f 28) (.r 34),
  .op .add 34 (.r 34) (.r 33),
  .op .mul 35 (.r 34) (.f 10),
  .op .add 35 (.r 35) (.r 35),
  .op .sub 35 (.r 34) (.r 35),
  .op .add 35 (.r 35) (.f 10),
  .op .sub 36 (.f 0) (.r 35),
  .op .mul 36 (.r 36) (.f 47),
  .op .mul 37 (.f 31) (.f 10),
  .op .add 37 (.r 37) (.r 37),
  .op .sub 37 (.f 31) (.r 37),
  .op .add 37 (.r 37) (.f 10),
  .op .sub 38 (.f 0) (.r 37),
  .op .mulAdd 36 (.f 44) (.r 38),
  .op .sub 39 (.f 0) (.r 18),
  .op .mul 39 (.r 39) (.f 47),
  .op .mulAdd 39 (.f 44) (.r 32),
  .op .mul 40 (.f 35) (.r 5),
  .op .mulAdd 40 (.f 36) (.r 7),
  .op .mulAdd 40 (.f 37) (.r 10),
  .op .mulAdd 40 (.f 38) (.r 15),
  .op .mulAdd 40 (.f 39) (.r 27),
  .op .mulAdd 40 (.f 40) (.r 36),
  .op .mulAdd 40 (.f 41) (.r 39),
  .op .sub 41 (.f 0) (.f 53),
  .op .mul 41 (.r 41) (.f 0),
  .op .mul 42 (.f 42) (.r 41),
  .op .add 43 (.f 35) (.f 39),
  .op .mul 42 (.r 42) (.r 43),
  .op .mul 44 (.f 46) (.r 41),
  .op .add 45 (.f 37) (.f 38),
  .op .mulAdd 42 (.r 44) (.r 45),
  .op .mulAdd 40 (.f 54) (.r 42)
]

/-- Where the form's other elements are: the 42 values `v`, the eleven public tables `w`, `1` and the coin `λ`. -/
def formFa (one lam : Nat) (w v : Nat → Nat) (j : Nat) : Nat :=
  if j < 42 then v j else if j < 53 then w (j - 42) else if j = 53 then one else lam

/-- Their values. -/
def formFv (o l : Ext) (wv vv : Nat → Ext) (j : Nat) : Ext :=
  if j < 42 then vv j else if j < 53 then wv (j - 42) else if j = 53 then o else l

set_option maxRecDepth 100000 in
/-- **What `hashFormG` makes**: from rooms at `Bf`, the steps of `formProg`, the form in room 40, 46 rooms. -/
theorem form_makes (m : Bool) (one lam : Nat) (w v : Nat → Nat) (Bf : Nat) (hv : ∀ j, j < 42 → Bf + 24 * 46 ≤ v j)
    (hw : ∀ j, j < 11 → w j + 24 ≤ Bf) :
    Makes m (hashFormG one lam w v) (Bf + 24 * 0) (Bf + 24 * 40) (formProg.map (Ins.step Bf (formFa one lam w v))) 46 := by
  unfold hashFormG
  exact makes_congr (
    makes_bind (Bf + 24 * 1) (mk_xorNew m (Bf + 24 * 0) (v 8) (v 9) (by have := hv 9 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 2) (mk_fSubNew m (Bf + 24 * 1) (v 0) (Bf + 24 * 0)) (by omega) <|
    makes_bind0 (makes_mulTo m _ (Bf + 24 * 1) (Bf + 24 * 1) (w 1) (by have := hw 1 (by decide); omega)) <|
    makes_bind (Bf + 24 * 3) (mk_fMulNew m (Bf + 24 * 2) (v 33) (v 27) (by have := hv 27 (by decide); omega)) (by omega) <|
    makes_bind0 (makes_mulTo m _ (Bf + 24 * 2) (Bf + 24 * 2) (w 9) (by have := hw 9 (by decide); omega)) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 4) (mk_fAddNew m (Bf + 24 * 3) (v 7) (v 7)) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 5) (mk_fAddNew m (Bf + 24 * 4) (v 1) (v 3)) (by omega) <|
    makes_bind0 (makes_forIn_rl0 m (fun j => [.op .add (Bf + 24 * 4) (Bf + 24 * 4) (v j)]) (fun j _ _ => makes_bind0 (makes_put m _ _) (makes_pure m _ _))) <|
    makes_bind (Bf + 24 * 6) (mk_fSubNew m (Bf + 24 * 5) (Bf + 24 * 3) (Bf + 24 * 4)) (by omega) <|
    makes_bind0 (makes_mulTo m _ (Bf + 24 * 5) (Bf + 24 * 5) (w 0) (by have := hw 0 (by decide); omega)) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 7) (mk_xorNew m (Bf + 24 * 6) (v 2) (v 10) (by have := hv 10 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 8) (mk_fSubNew m (Bf + 24 * 7) (v 0) (Bf + 24 * 6)) (by omega) <|
    makes_bind0 (makes_mulTo m _ (Bf + 24 * 7) (Bf + 24 * 7) (w 4) (by have := hw 4 (by decide); omega)) <|
    makes_bind (Bf + 24 * 9) (mk_fMulNew m (Bf + 24 * 8) (v 34) (v 1) (by have := hv 1 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 10) (mk_fMulNew m (Bf + 24 * 9) (v 2) (Bf + 24 * 8) (by omega)) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 11) (mk_fMulNew m (Bf + 24 * 10) (Bf + 24 * 9) (w 7) (by have := hw 7 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 12) (mk_fAddNew m (Bf + 24 * 11) (v 2) (v 2)) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 13) (mk_fSubNew m (Bf + 24 * 12) (v 0) (v 2)) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 14) (mk_fSubNew m (Bf + 24 * 13) one (v 34)) (by omega) <|
    makes_bind (Bf + 24 * 15) (mk_fMulNew m (Bf + 24 * 14) (Bf + 24 * 13) (v 0) (by have := hv 0 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 16) (mk_fMulNew m (Bf + 24 * 15) (Bf + 24 * 14) (w 7) (by have := hw 7 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 17) (mk_fMulNew m (Bf + 24 * 16) (Bf + 24 * 13) (Bf + 24 * 2) (by omega)) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 19) (mk_chiNew m (Bf + 24 * 17) (Bf + 24 * 18) (v 11) (v 12) (v 13) (by omega) (by have := hv 13 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 21) (mk_chiNew m (Bf + 24 * 19) (Bf + 24 * 20) (v 14) (v 15) (v 16) (by omega) (by have := hv 16 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 27) (makes_forIn_range m 1 4 _ (Bf + 24 * 21) 2 (fun j => chiL (Bf + 24 * (21 + 2 * j)) (Bf + 24 * (22 + 2 * j)) (v (14 + 3 * (1 + j))) (v (15 + 3 * (1 + j))) (v (16 + 3 * (1 + j))) ++ ([.op .add (Bf + 24 * 20) (Bf + 24 * 20) (Bf + 24 * (22 + 2 * j))] ++ []))
      (fun j hj => by
        rw [show Bf + 24 * 21 + 24 * 2 * j = Bf + 24 * (21 + 2 * j) by omega]
        refine makes_congr (makes_bind (Bf + 24 * (23 + 2 * j)) (mk_chiNew m (Bf + 24 * (21 + 2 * j)) (Bf + 24 * (22 + 2 * j)) (v (14 + 3 * (1 + j))) (v (15 + 3 * (1 + j))) (v (16 + 3 * (1 + j))) (by omega) (by have := hv (16 + 3 * (1 + j)) (by omega); omega)) (by omega) ?_) rfl (rfl : 2 + 0 = 2)
        exact makes_bind0 (makes_put m _ _) (makes_pure m _ _))) (by omega) <|
    makes_bind (Bf + 24 * 28) (mk_fMulNew m (Bf + 24 * 27) (Bf + 24 * 3) (w 0) (by have := hw 0 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 29) (mk_fMulNew m (Bf + 24 * 28) (w 2) (v 26) (by have := hv 26 (by decide); omega)) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 30) (mk_fMulNew m (Bf + 24 * 29) (w 3) (Bf + 24 * 18) (by omega)) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 31) (mk_fMulNew m (Bf + 24 * 30) (w 0) (Bf + 24 * 20) (by omega)) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 32) (mk_xorNew m (Bf + 24 * 31) (Bf + 24 * 18) (v 27) (by have := hv 27 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 33) (mk_fSubNew m (Bf + 24 * 32) (v 0) (Bf + 24 * 31)) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 35) (mk_chiNew m (Bf + 24 * 33) (Bf + 24 * 34) (v 28) (v 29) (v 30) (by omega) (by have := hv 30 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 36) (mk_xorNew m (Bf + 24 * 35) (Bf + 24 * 34) (v 10) (by have := hv 10 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 37) (mk_fSubNew m (Bf + 24 * 36) (v 0) (Bf + 24 * 35)) (by omega) <|
    makes_bind0 (makes_mulTo m _ (Bf + 24 * 36) (Bf + 24 * 36) (w 5) (by have := hw 5 (by decide); omega)) <|
    makes_bind (Bf + 24 * 38) (mk_xorNew m (Bf + 24 * 37) (v 31) (v 10) (by have := hv 10 (by decide); omega)) (by omega) <|
    makes_bind (Bf + 24 * 39) (mk_fSubNew m (Bf + 24 * 38) (v 0) (Bf + 24 * 37)) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 40) (mk_fSubNew m (Bf + 24 * 39) (v 0) (Bf + 24 * 18)) (by omega) <|
    makes_bind0 (makes_mulTo m _ (Bf + 24 * 39) (Bf + 24 * 39) (w 5) (by have := hw 5 (by decide); omega)) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (Bf + 24 * 41) (mk_fMulNew m (Bf + 24 * 40) (v 35) (Bf + 24 * 5) (by omega)) (by omega) <|
    makes_bind0 (makes_forIn_list0 m (fun x => [.op .mulAdd (Bf + 24 * 40) (v x.1) x.2]) _ (fun x _ => by rcases x with ⟨_, _⟩; exact makes_bind0 (makes_put m _ _) (makes_pure m _ _))) <|
    makes_bind (Bf + 24 * 42) (mk_fSubNew m (Bf + 24 * 41) (v 0) one) (by omega) <|
    makes_bind0 (makes_mulTo m _ (Bf + 24 * 41) (Bf + 24 * 41) (v 0) (by have := hv 0 (by decide); omega)) <|
    makes_bind (Bf + 24 * 43) (mk_fMulNew m (Bf + 24 * 42) (w 0) (Bf + 24 * 41) (by omega)) (by omega) <|
    makes_bind (Bf + 24 * 44) (mk_fAddNew m (Bf + 24 * 43) (v 35) (v 39)) (by omega) <|
    makes_bind0 (makes_mulTo m _ (Bf + 24 * 42) (Bf + 24 * 42) (Bf + 24 * 43) (by omega)) <|
    makes_bind (Bf + 24 * 45) (mk_fMulNew m (Bf + 24 * 44) (w 4) (Bf + 24 * 41) (by omega)) (by omega) <|
    makes_bind (Bf + 24 * 46) (mk_fAddNew m (Bf + 24 * 45) (v 37) (v 38)) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_pure m _ (Bf + 24 * 40)
    ) rfl rfl

theorem form_fits : formProg.all (Ins.fits 46 55) = true := by decide +kernel
theorem form_ok : runK formProg (fun _ => false) = true := by decide +kernel
theorem form_known : knownAfter formProg (fun _ => false) 40 = true := by decide +kernel

/-- **The form's value**: room 40 holds `hashForm` of the values. -/
theorem form_value (l : Ext) (wv vv : Nat → Ext) (g0 : Nat → Ext) :
    runV' (formFv CommRingOps.one l wv vv) formProg g0 40 = Dsig.LastProof.hashForm l wv vv := by
  simp only [formProg, runV', updV_apply, Ins.outV, Ins.dst, Opd.val, FOp.val, formFv, Nat.reduceEqDiff, Nat.reduceLT,
    Nat.reduceSub, ↓reduceIte]
  simp only [Dsig.LastProof.hashForm, Dsig.LastProof.hashFormA, Dsig.LastProof.hashFormB, Dsig.LastProof.theta0Form,
    Dsig.LastProof.sigma0Form, Dsig.LastProof.absorbForm, Dsig.LastProof.firstForm, Dsig.LastProof.thetaRowForm,
    Dsig.LastProof.sigmaForm, Dsig.LastProof.outForm, Dsig.LastProof.thetaForm, Dsig.LastProof.padForm, Dsig.LastProof.xorG,
    Dsig.LastProof.chiG, Dsig.LastProof.bitG, natToRing]
  field_alg


/-! ## The public tables (`hashPubsG`) -/

def pubsProg : List Ins := [
  .copy 0 (.f 7),
  .op .add 0 (.r 0) (.f 8),
  .op .add 0 (.r 0) (.f 9),
  .op .add 0 (.r 0) (.f 10),
  .op .add 0 (.r 0) (.f 11),
  .copy 1 (.f 12),
  .op .add 1 (.r 1) (.f 13),
  .op .add 1 (.r 1) (.f 14),
  .op .add 1 (.r 1) (.f 15),
  .op .add 1 (.r 1) (.f 16),
  .copy 2 (.f 39),
  .op .sub 3 (.r 0) (.r 2),
  .copy 7 (.f 17),
  .op .add 7 (.r 7) (.f 18),
  .op .add 7 (.r 7) (.f 19),
  .op .add 7 (.r 7) (.f 20),
  .op .add 7 (.r 7) (.f 21),
  .op .add 7 (.r 7) (.f 22),
  .op .add 7 (.r 7) (.f 23),
  .op .add 7 (.r 7) (.r 0),
  .op .add 7 (.r 7) (.r 1),
  .copy 8 (.f 24),
  .op .add 8 (.r 8) (.f 25),
  .op .add 8 (.r 8) (.f 26),
  .op .add 8 (.r 8) (.f 27),
  .op .add 8 (.r 8) (.f 28),
  .op .add 8 (.r 8) (.f 29),
  .op .add 8 (.r 8) (.f 30),
  .op .add 8 (.r 8) (.f 31),
  .op .add 4 (.r 7) (.r 8),
  .op .sub 5 (.r 4) (.r 2),
  .copy 6 (.f 32),
  .copy 9 (.r 7),
  .op .sub 11 (.f 6) (.f 3),
  .op .mul 9 (.r 9) (.r 11),
  .op .sub 11 (.f 6) (.f 4),
  .op .mul 9 (.r 9) (.r 11),
  .op .sub 11 (.f 6) (.f 5),
  .op .mul 9 (.r 9) (.r 11),
  .copy 10 (.f 23),
  .op .mul 10 (.r 10) (.f 0),
  .op .mul 10 (.r 10) (.f 1),
  .op .mul 10 (.r 10) (.f 2),
  .op .mul 10 (.r 10) (.f 3),
  .op .mul 10 (.r 10) (.f 4),
  .op .mul 10 (.r 10) (.f 5)]

/-- Where the public tables' other elements are: the place's six coordinates at `zp`, `1`, and the table `eq(z_word, ·)` at `e`. -/
def pubsFa (one zp e : Nat) (j : Nat) : Nat :=
  if j < 6 then zp + 24 * j else if j = 6 then one else if j = 39 then e else e + 24 * (j - 7)

/-- Their values. -/
def pubsFv (o : Ext) (zv ev : Nat → Ext) (j : Nat) : Ext :=
  if j < 6 then zv j else if j = 6 then o else if j = 39 then ev 0 else ev (j - 7)

set_option maxRecDepth 100000 in
/-- **What `hashPubsG` makes**: from rooms at `N`, the table `eq(z_word, ·)` in the first 32, then the steps of `pubsProg` from
`N + 24 · 32`; the tables in rooms `32 ..`. -/
theorem pubs_makes (m : Bool) (one zw zp N : Nat) (hzp : zp + 24 * 6 ≤ N) :
    Makes m (hashPubsG one zw zp) N (fun j => N + 24 * 32 + 24 * j)
      (.eqTable N zw 5 :: pubsProg.map (Ins.step (N + 24 * 32) (pubsFa one zp N))) 44 := by
  unfold hashPubsG
  exact makes_congr (
    makes_bind (N + 24 * 32) (mk_eqTableNew m N zw) rfl <|
    makes_bind (N + 24 * 32 + 24 * 11) (makes_room m _ 11) rfl <|
    makes_bind0 (makes_bind0 (makes_put m _ _) (makes_bind0 (makes_forIn_rl0 m
      (fun b => [.op .add (N + 24 * 32 + 24 * 0) (N + 24 * 32 + 24 * 0) (N + 24 * b)])
      (fun _ _ _ => makes_bind0 (makes_put m _ _) (makes_pure m _ _))) (makes_pure m _ ()))) <|
    makes_bind0 (makes_bind0 (makes_put m _ _) (makes_bind0 (makes_forIn_rl0 m
      (fun b => [.op .add (N + 24 * 32 + 24 * 1) (N + 24 * 32 + 24 * 1) (N + 24 * b)])
      (fun _ _ _ => makes_bind0 (makes_put m _ _) (makes_pure m _ _))) (makes_pure m _ ()))) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_bind0 (makes_put m _ _) (makes_bind0 (makes_forIn_rl0 m
      (fun b => [.op .add (N + 24 * 32 + 24 * 7) (N + 24 * 32 + 24 * 7) (N + 24 * b)])
      (fun _ _ _ => makes_bind0 (makes_put m _ _) (makes_pure m _ _))) (makes_pure m _ ()))) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_bind0 (makes_put m _ _) (makes_bind0 (makes_forIn_rl0 m
      (fun b => [.op .add (N + 24 * 32 + 24 * 8) (N + 24 * 32 + 24 * 8) (N + 24 * b)])
      (fun _ _ _ => makes_bind0 (makes_put m _ _) (makes_pure m _ _))) (makes_pure m _ ()))) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (N + 24 * 32 + 24 * 12) (makes_room m _ 1) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_forIn_rl0 m (fun i => [.op .sub (N + 24 * 32 + 24 * 11) one (zp + 24 * i),
        .op .mul (N + 24 * 32 + 24 * 9) (N + 24 * 32 + 24 * 9) (N + 24 * 32 + 24 * 11)])
      (fun _ _ _ => makes_bind0 (makes_put m _ _) (makes_bind0 (makes_mulTo m _ (N + 24 * 32 + 24 * 9) (N + 24 * 32 + 24 * 9)
        (N + 24 * 32 + 24 * 11) (by omega)) (makes_pure m _ _)))) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_forIn_rl0 m (fun i => [.op .mul (N + 24 * 32 + 24 * 10) (N + 24 * 32 + 24 * 10) (zp + 24 * i)])
      (fun i _ hi => makes_bind0 (makes_mulTo m _ (N + 24 * 32 + 24 * 10) (N + 24 * 32 + 24 * 10) (zp + 24 * i) (by omega))
        (makes_pure m _ _))) <|
    makes_pure m _ _) rfl rfl

theorem pubs_fits : pubsProg.all (Ins.fits 12 40) = true := by decide +kernel
theorem pubs_ok : runK pubsProg (fun _ => false) = true := by decide +kernel
theorem pubs_known : ∀ j, j < 11 → knownAfter pubsProg (fun _ => false) j = true := by decide +kernel

/-! ### The public tables are their extensions at the point -/

theorem mle_cons' (v : Nat → Ext) (x : Ext) (rs : List Ext) : mle v (x :: rs) = mle (foldLow v x) rs := rfl

/-- A table of the word times one of the place, at the word's point and the place's: the product of their extensions. -/
theorem mle_split (h : Nat → Ext) (zp : List Ext) : ∀ (zw : List Ext) (f : Nat → Ext),
    mle (fun m => CommRingOps.mul (f (m % 2 ^ zw.length)) (h (m / 2 ^ zw.length))) (zw ++ zp) =
      CommRingOps.mul (mle f zw) (mle h zp)
  | [], f => by
    simp only [List.length_nil, Nat.pow_zero, Nat.mod_one, Nat.div_one, List.nil_append]
    exact mle_scale (f 0) h zp
  | x :: xs, f => by
    have hP : 0 < 2 ^ xs.length := Nat.two_pow_pos _
    have hS : 2 ^ (x :: xs).length = 2 * 2 ^ xs.length := by rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    have key : foldLow (fun m => CommRingOps.mul (f (m % 2 ^ (x :: xs).length)) (h (m / 2 ^ (x :: xs).length))) x =
        fun m => CommRingOps.mul (foldLow f x (m % 2 ^ xs.length)) (h (m / 2 ^ xs.length)) := by
      funext j
      have d1 : 2 * j / (2 * 2 ^ xs.length) = j / 2 ^ xs.length := Nat.mul_div_mul_left j _ (by decide)
      have d2 : (2 * j + 1) / (2 * 2 ^ xs.length) = j / 2 ^ xs.length := by
        rw [← Nat.div_div_eq_div_mul, show (2 * j + 1) / 2 = j by omega]
      have m1 : 2 * j % (2 * 2 ^ xs.length) = 2 * (j % 2 ^ xs.length) := Nat.mul_mod_mul_left 2 j _
      have m2 : (2 * j + 1) % (2 * 2 ^ xs.length) = 2 * (j % 2 ^ xs.length) + 1 := by
        have e := Nat.mod_add_div j (2 ^ xs.length)
        have hl : 2 * (j % 2 ^ xs.length) + 1 < 2 * 2 ^ xs.length := by have := Nat.mod_lt j hP; omega
        rw [show 2 * j + 1 = 2 * (j % 2 ^ xs.length) + 1 + 2 * 2 ^ xs.length * (j / 2 ^ xs.length) by
          rw [Nat.mul_assoc]; generalize 2 ^ xs.length * (j / 2 ^ xs.length) = t at e ⊢; omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]
      simp only [foldLow]
      rw [hS, d1, d2, m1, m2]
      field_alg
    rw [List.cons_append, mle_cons', key, mle_cons' f]
    exact mle_split h zp xs (foldLow f x)

/-- The part of a public table that is of the word. -/
def pwj (j b : Nat) : Bool :=
  if j = 9 then decide (b < 17) else if j = 10 then decide (b = 16) else Dsig.LastProof.pubAt j b 0

/-- The part of a public table that is of the place. -/
def ppj (j u : Nat) : Bool := if j = 9 then decide (u < 8) else if j = 10 then decide (u = 63) else true

theorem bitE_and (a b : Bool) :
    (Dsig.LastProof.bitE (a && b) : Ext) = CommRingOps.mul (Dsig.LastProof.bitE a) (Dsig.LastProof.bitE b) := by
  cases a <;> cases b <;> simp only [Dsig.LastProof.bitE, Bool.and_self, Bool.and_false, Bool.false_and, Bool.true_and,
    ite_true, ite_false, Bool.false_eq_true, mul_one, mul_zero, zero_mul]

theorem pubAt_split (j b u : Nat) (hj : j < 11) :
    (Dsig.LastProof.bitE (Dsig.LastProof.pubAt j b u) : Ext) =
      CommRingOps.mul (Dsig.LastProof.bitE (pwj j b)) (Dsig.LastProof.bitE (ppj j u)) := by
  by_cases h9 : j = 9
  · subst h9; exact bitE_and _ _
  by_cases h10 : j = 10
  · subst h10; exact bitE_and _ _
  have hj9 : j < 9 := by omega
  simp only [pwj, ppj, if_neg h9, if_neg h10, Dsig.LastProof.pubAt_placeFree j b u 0 hj9]
  simp only [Dsig.LastProof.bitE, ite_true, mul_one]

/-- What the place's part is at the place's point. -/
def placeV (j : Nat) (zv : Nat → Ext) : Ext :=
  if j = 9 then CommRingOps.mul (CommRingOps.mul (CommRingOps.sub CommRingOps.one (zv 3)) (CommRingOps.sub CommRingOps.one (zv 4)))
    (CommRingOps.sub CommRingOps.one (zv 5))
  else if j = 10 then CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (CommRingOps.mul (zv 0) (zv 1)) (zv 2)) (zv 3))
    (zv 4)) (zv 5)
  else CommRingOps.one

theorem range6 (zv : Nat → Ext) : (List.range 6).map zv = [zv 0, zv 1, zv 2, zv 3, zv 4, zv 5] := rfl

set_option maxHeartbeats 1000000 in
theorem place_val (j : Nat) (zv : Nat → Ext) :
    mle (fun u => (Dsig.LastProof.bitE (ppj j (u % 64)) : Ext)) ((List.range 6).map zv) = placeV j zv := by
  rw [range6]
  by_cases h9 : j = 9
  · subst h9
    have e : (fun u => (Dsig.LastProof.bitE (ppj 9 (u % 64)) : Ext)) =
        fun u => (fun t => (Dsig.LastProof.bitE (decide (t % 8 = 0)) : Ext)) (u / 2 ^ 3) := by
      funext u
      simp only [ppj, if_true]
      rw [show decide (u % 64 < 8) = decide (u / 2 ^ 3 % 8 = 0) from decide_eq_decide.mpr (by omega)]
    rw [e]
    refine (Dsig.LastProof.mle_high (fun t => (Dsig.LastProof.bitE (decide (t % 8 = 0)) : Ext)) 3 _ (by simp)).trans ?_
    rw [show [zv 0, zv 1, zv 2, zv 3, zv 4, zv 5].drop 3 = [zv 3, zv 4, zv 5] from rfl, ← sum_eq_mul_eq_mle]
    simp only [List.length_cons, List.length_nil, placeV, sumTo, eqTab, Dsig.LastProof.bitE, Nat.reducePow, Nat.reduceAdd,
      Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero, decide_true, decide_false,
      Bool.false_eq_true, if_true]
    field_alg
  by_cases h10 : j = 10
  · subst h10
    rw [← sum_eq_mul_eq_mle]
    simp only [List.length_cons, List.length_nil, ppj, placeV, sumTo, eqTab, Dsig.LastProof.bitE, Nat.reducePow, Nat.reduceAdd,
      Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero, decide_true, decide_false,
      Bool.false_eq_true]
    field_alg
  simp only [ppj, placeV, if_neg h9, if_neg h10, Dsig.LastProof.bitE, ite_true]
  exact mle_const _ _

/-- A public table at the word's point `zw` and the place's coordinates `zv`. -/
def pubAtPoint (zw : List Ext) (zv : Nat → Ext) (j : Nat) : Ext :=
  mle (fun m => Dsig.LastProof.bitE (Dsig.LastProof.pubAt j (m % 32) (m / 32 % 64))) (zw ++ (List.range 6).map zv)

theorem pubAtPoint_eq (zw : List Ext) (hw : zw.length = 5) (zv : Nat → Ext) (j : Nat) (hj : j < 11) :
    pubAtPoint zw zv j = CommRingOps.mul (sumTo (fun b => CommRingOps.mul (eqTab zw b) (Dsig.LastProof.bitE (pwj j b))) 32)
      (placeV j zv) := by
  unfold pubAtPoint
  have e : (fun m => (Dsig.LastProof.bitE (Dsig.LastProof.pubAt j (m % 32) (m / 32 % 64)) : Ext)) =
      fun m => CommRingOps.mul ((fun b => (Dsig.LastProof.bitE (pwj j b) : Ext)) (m % 2 ^ zw.length))
        ((fun u => (Dsig.LastProof.bitE (ppj j (u % 64)) : Ext)) (m / 2 ^ zw.length)) := by
    funext m
    rw [hw, pubAt_split j _ _ hj]
  rw [e, mle_split (fun u => (Dsig.LastProof.bitE (ppj j (u % 64)) : Ext)) _ zw (fun b => Dsig.LastProof.bitE (pwj j b)),
    place_val, ← sum_eq_mul_eq_mle, hw]

/-- **The public tables `hashPubsG` leaves are their extensions** at the word's point and the place's. -/
theorem pubs_value (zw : List Ext) (hw : zw.length = 5) (zv : Nat → Ext) (g0 : Nat → Ext) (j : Nat) (hj : j < 11) :
    runV' (pubsFv CommRingOps.one zv (eqTab zw)) pubsProg g0 j = pubAtPoint zw zv j := by
  rw [pubAtPoint_eq zw hw zv j hj]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp (config := { decide := true }) only [pubsProg, runV', updV_apply, Ins.outV, Ins.dst, Opd.val, FOp.val, pubsFv, placeV, pwj,
    Dsig.LastProof.pubAt, sumTo, Dsig.LastProof.bitE, Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceSub, ↓reduceIte, mul_one,
    mul_zero, add_zero, zero_add] <;>
  field_alg



/-! ## A sum-check whose degree is by round -/

/-- The claim after the challenges `rs`, from the claim `c` before round `i`; round `i` sends `cs i` and is of degree `deg i`. -/
def claimFromD (cs : Nat → Nat → Ext) (deg : Nat → Nat) : Nat → Ext → List Ext → Ext
  | _, c, [] => c
  | i, c, r :: rs => claimFromD cs deg (i + 1) (roundVal c (cs i) r (deg i)) rs

theorem claimFromD_snoc (cs : Nat → Nat → Ext) (deg : Nat → Nat) :
    ∀ (l : List Ext) (i : Nat) (c r : Ext),
      claimFromD cs deg i c (l ++ [r]) = roundVal (claimFromD cs deg i c l) (cs (i + l.length)) r (deg (i + l.length))
  | [], i, _, _ => by simp [claimFromD]
  | x :: l, i, c, r => by
    show claimFromD cs deg (i + 1) (roundVal c (cs i) x (deg i)) (l ++ [r]) = _
    rw [claimFromD_snoc cs deg l (i + 1)]
    have e : i + 1 + l.length = i + (x :: l).length := by simp only [List.length_cons]; omega
    rw [e]
    rfl

/-- **What the prover sends** in a sum-check whose round `i` is of degree `deg i`, from the claim `c0`. -/
def sentPolyD (cs : Nat → Nat → Ext) (deg : Nat → Nat) (c0 : Ext) (pref : List Ext) : UniPoly Ext :=
  roundPoly (claimFromD cs deg 0 c0 pref) (cs pref.length) (deg pref.length)

theorem scRun_sentD (cs : Nat → Nat → Ext) (deg : Nat → Nat) (c0 : Ext) (hd : ∀ i, 2 ≤ deg i) :
    ∀ (rs pref : List Ext), scRun (sentPolyD cs deg c0) deg pref (claimFromD cs deg 0 c0 pref) rs =
      some (claimFromD cs deg 0 c0 (pref ++ rs))
  | [], pref => by simp [scRun]
  | r :: rs, pref => by
    obtain ⟨e1, e2, e3⟩ := roundVal_eval (claimFromD cs deg 0 c0 pref) (cs pref.length) r (deg pref.length) (hd _)
    have hc : (sentPolyD cs deg c0 pref).coeffs.length ≤ deg pref.length + 1 ∧
        CommRingOps.add ((sentPolyD cs deg c0 pref).eval CommRingOps.zero) ((sentPolyD cs deg c0 pref).eval CommRingOps.one) =
          claimFromD cs deg 0 c0 pref := ⟨Nat.le_of_eq e3, e2⟩
    have e : (sentPolyD cs deg c0 pref).eval r = claimFromD cs deg 0 c0 (pref ++ [r]) := by
      rw [claimFromD_snoc, Nat.zero_add]
      exact e1.symm
    simp only [scRun]
    rw [if_pos hc, e, scRun_sentD cs deg c0 hd rs (pref ++ [r])]
    simp

/-- The claims round by round. -/
def claimsD (cs : Nat → Nat → Ext) (zs : Nat → Ext) (deg : Nat → Nat) (c0 : Ext) : Nat → Ext
  | 0 => c0
  | i + 1 => roundVal (claimsD cs zs deg c0 i) (cs i) (zs i) (deg i)

theorem claimsD_eq (cs : Nat → Nat → Ext) (zs : Nat → Ext) (deg : Nat → Nat) (c0 : Ext) :
    ∀ R, claimsD cs zs deg c0 R = claimFromD cs deg 0 c0 ((List.range R).map zs)
  | 0 => rfl
  | R + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, claimFromD_snoc, ← claimsD_eq cs zs deg c0 R]
    simp only [List.length_map, List.length_range, Nat.zero_add]
    rfl

/-- The first rounds, all of degree `d`. -/
theorem claimsD_low (cs : Nat → Nat → Ext) (zs zs' : Nat → Ext) (deg : Nat → Nat) (d : Nat) (c0 : Ext) :
    ∀ R, (∀ i, i < R → deg i = d ∧ zs' i = zs i) → claimsN cs zs' d c0 R = claimsD cs zs deg c0 R
  | 0, _ => rfl
  | R + 1, h => by
    obtain ⟨h1, h2⟩ := h R (by omega)
    show roundVal (claimsN cs zs' d c0 R) (cs R) (zs' R) d = roundVal (claimsD cs zs deg c0 R) (cs R) (zs R) (deg R)
    rw [claimsD_low cs zs zs' deg d c0 R (fun i hi => h i (by omega)), h1, h2]

/-- The later rounds, all of degree `d`, from where the first ended. -/
theorem claimsD_high (cs : Nat → Nat → Ext) (zs zs' : Nat → Ext) (deg : Nat → Nat) (d s : Nat) (c0 : Ext) :
    ∀ R, (∀ i, i < R → deg (s + i) = d ∧ zs' i = zs (s + i)) →
      claimsN (fun i => cs (s + i)) zs' d (claimsD cs zs deg c0 s) R = claimsD cs zs deg c0 (s + R)
  | 0, _ => rfl
  | R + 1, h => by
    obtain ⟨h1, h2⟩ := h R (by omega)
    show roundVal (claimsN (fun i => cs (s + i)) zs' d (claimsD cs zs deg c0 s) R) (cs (s + R)) (zs' R) d =
      roundVal (claimsD cs zs deg c0 (s + R)) (cs (s + R)) (zs (s + R)) (deg (s + R))
    rw [claimsD_high cs zs zs' deg d s c0 R (fun i hi => h i (by omega)), h1, h2]

theorem hashDeg_two (k i : Nat) : 2 ≤ Dsig.LastProof.hashDeg k i := by
  unfold Dsig.LastProof.hashDeg
  split <;> omega

end HashSpec

open HashSpec

/-! ## The transcript and what the proof sends -/

/-- Where the hashing's rounds are in the input; round `i`; the 42 values; the columns' value. -/
def hashAddr (p : Plan) : Nat := proofAt + p.hashAt
def hashRoundAt (p : Plan) (i : Nat) : Nat :=
  if i < p.k + 5 then hashAddr p + 144 * i else hashAddr p + 144 * (p.k + 5) + 120 * (i - (p.k + 5))
def hvAddr (p : Plan) : Nat := hashAddr p + 144 * (p.k + 5) + 120 * 6
def colAddr (p : Plan) : Nat := hvAddr p + 24 * Plan.hashReads

/-- Coefficient `j` of the hashing's round `i` that the proof sends. -/
def hashCoef (p : Plan) (I : Bytes) (i j : Nat) : Ext := elt I (hashRoundAt p i + 24 * j)

/-- The transcript after the hashing's `n` draws and `i` rounds, from the digest `dig` the section starts from. -/
def digH (p : Plan) (I : Bytes) (dig : List UInt8) : Nat → List UInt8
  | 0 => shaN p.n dig
  | i + 1 => sha (digH p I dig i ++ SolanaLift.Asm.bytesAt I (adr (hashRoundAt p i)) (24 * Dsig.LastProof.hashDeg p.k i))

/-- The coin `λ` of a cell's two equations (`CoinsH.lambda`). -/
def coinsLambda (dig : List UInt8) : Ext := coinOf dig
/-- The point `τ'` (`CoinsH.tauh`). -/
def tauhC (dig : List UInt8) (i : Nat) : Ext := coinOf (shaN (i + 1) dig)
def coinsTauh (p : Plan) (dig : List UInt8) : List Ext := (List.range p.n).map (tauhC dig)
/-- The rounds' point `zh` (`CoinsH.zh`). -/
def zhC (p : Plan) (I : Bytes) (dig : List UInt8) (i : Nat) : Ext := coinOf (digH p I dig (i + 1))
def coinsZh (p : Plan) (I : Bytes) (dig : List UInt8) : List Ext := (List.range p.n).map (zhC p I dig)

/-- The hashing's round polynomials (`SentH.hash`). -/
def sentHash (p : Plan) (I : Bytes) : List Ext → UniPoly Ext := sentPolyD (hashCoef p I) (Dsig.LastProof.hashDeg p.k) CommRingOps.zero
/-- The 42 values (`SentH.hv`). -/
def sentHv (p : Plan) (I : Bytes) (j : Nat) : Ext := elt I (hvAddr p + 24 * j)
/-- The claim the hashing's rounds end on. -/
def claimHash (p : Plan) (I : Bytes) (dig : List UInt8) : Ext :=
  claimsD (hashCoef p I) (zhC p I dig) (Dsig.LastProof.hashDeg p.k) CommRingOps.zero p.n

/-- The transcript after the hashing: its rounds and its 42 values. -/
def digHashed (p : Plan) (I : Bytes) (dig : List UInt8) : List UInt8 :=
  sha (digH p I dig p.n ++ SolanaLift.Asm.bytesAt I (adr (hvAddr p)) (24 * Plan.hashReads))

/-- The columns' point `κ` (`CoinsH.kappa`): the first from the digest as it is, the others each from it stepped. -/
def kappaC (p : Plan) (I : Bytes) (dig : List UInt8) (i : Nat) : Ext := coinOf (shaN i (digHashed p I dig))
def coinsKappa (p : Plan) (I : Bytes) (dig : List UInt8) : List Ext := (List.range 14).map (kappaC p I dig)
/-- The columns' value (`SentH.col`). -/
def sentCol (p : Plan) (I : Bytes) : Ext := elt I (colAddr p)
/-- The transcript after the columns. -/
def digCols (p : Plan) (I : Bytes) (dig : List UInt8) : List UInt8 :=
  sha (shaN 13 (digHashed p I dig) ++ SolanaLift.Asm.bytesAt I (adr (colAddr p)) 24)

/-! ## The section's code and what it makes -/

/-- The section of `mainG` after the rows' check: the rooms of `zh` and `κ`, the hashing's check as a function of its own, and the
columns' transcript. `one`, `naught` are the rooms of `1` and `0`, `claim` the claim's. -/
def hashPart (p : Plan) (one naught claim : Nat) : Gen (Nat × Nat) := do
  let n := p.n
  let k := p.k
  let zh ← room n
  let kappa ← room 14
  let hash := proofAt + p.hashAt
  let hv := hash + 144 * (k + 5) + 120 * 6
  let col := hv + 24 * Plan.hashReads
  inFunction <| withRooms do
    let lambda ← room 1
    challengeTo lambda
    let tauh ← room n
    for i in [0:n] do drawTo (tauh + 24 * i)
    copyTo claim naught
    canonical hash (6 * (k + 5) + 5 * 6 + Plan.hashReads)
    roundsG fRound6 hash (k + 5) 6 claim zh
    roundsG (fRound5 p) (hash + 144 * (k + 5)) 6 5 claim (zh + 24 * (k + 5))
    take hv (24 * Plan.hashReads)
    let w ← hashPubsG one (zh + 24 * k) (zh + 24 * (k + 5))
    let ended ← hashFormG one lambda w (fun j => hv + 24 * j)
    mulTo ended ended (← eqOf one tauh zh n)
    same ended claim
  if p.cols.isSome then
    challengeTo kappa
    for i in [1:14] do drawTo (kappa + 24 * i)
    canonical col 1
    take col 24
  return (zh, kappa)

/-- The hashing's function, as `hashPart` has it: `zh` at `zh`. -/
def hashBodyG (p : Plan) (one naught claim zh : Nat) : Gen Unit := do
  let lambda ← room 1
  challengeTo lambda
  let tauh ← room p.n
  for i in [0:p.n] do drawTo (tauh + 24 * i)
  copyTo claim naught
  canonical (proofAt + p.hashAt) (6 * (p.k + 5) + 5 * 6 + Plan.hashReads)
  roundsG fRound6 (proofAt + p.hashAt) (p.k + 5) 6 claim zh
  roundsG (fRound5 p) (proofAt + p.hashAt + 144 * (p.k + 5)) 6 5 claim (zh + 24 * (p.k + 5))
  take (proofAt + p.hashAt + 144 * (p.k + 5) + 120 * 6) (24 * Plan.hashReads)
  let w ← hashPubsG one (zh + 24 * p.k) (zh + 24 * (p.k + 5))
  let ended ← hashFormG one lambda w (fun j => proofAt + p.hashAt + 144 * (p.k + 5) + 120 * 6 + 24 * j)
  mulTo ended ended (← eqOf one tauh zh p.n)
  same ended claim

/-- The rooms of the hashing's function, from `N1`: `λ`, `τ'`, the public tables, the form, `eq(τ', zh)`. -/
def bodyRooms (p : Plan) : Nat := p.n + 94
/-- All the rooms the section's code takes, from `N`: `zh`, `κ`, and the function's. -/
def hashRooms (p : Plan) : Nat := p.n + 14 + bodyRooms p

/-- The count of elements the hashing's canonical check covers: the rounds and the 42 values. -/
def hashCount (p : Plan) : Nat := 6 * (p.k + 5) + 5 * 6 + Plan.hashReads

/-- The steps of the hashing's function: `zh` at `N`, `λ` at `N1`, `τ'` after it, the public tables' rooms from `Bp`, the form's from
`Bf`. -/
def hashBodyAt (p : Plan) (one naught claim N N1 Bp Bf : Nat) : List Step :=
  [.challenge N1] ++ drawsL (N1 + 24) p.n ++ [.copy claim naught, .canon (hashAddr p) (hashCount p)] ++
    roundsL fRound6 (hashAddr p) (p.k + 5) 6 claim N ++
    roundsL (fRound5 p) (hashAddr p + 144 * (p.k + 5)) 6 5 claim (N + 24 * (p.k + 5)) ++
    [.take (hvAddr p) (24 * Plan.hashReads)] ++
    (.eqTable Bp (N + 24 * p.k) 5 :: pubsProg.map (Ins.step (Bp + 24 * 32) (pubsFa one (N + 24 * (p.k + 5)) Bp))) ++
    formProg.map (Ins.step Bf (formFa one N1 (fun j => Bp + 24 * 32 + 24 * j) (fun j => hvAddr p + 24 * j))) ++
    eqOfL one (N1 + 24) N p.n (Bf + 24 * 46) ++
    [.op .mul (Bf + 24 * 40) (Bf + 24 * 40) (Bf + 24 * 46), .same (Bf + 24 * 40) claim]

/-- The steps of the hashing's function, its rooms from `N + 24 (n + 14)`, `zh` at `N`. -/
def hashBodyL (p : Plan) (one naught claim N : Nat) : List Step :=
  hashBodyAt p one naught claim N (N + 24 * (p.n + 14)) (N + 24 * (p.n + 14) + 24 + 24 * p.n)
    (N + 24 * (p.n + 14) + 24 + 24 * p.n + 24 * 44)

/-- The steps of the columns' transcript, `κ` at `K`. -/
def colsL (p : Plan) (K : Nat) : List Step :=
  if p.cols.isSome then [.challenge K] ++ drawsL (K + 24) 13 ++ [.canon (colAddr p) 1, .take (colAddr p) 24]
  else []

theorem hashAddr_ge (p : Plan) : input ≤ hashAddr p := by
  unfold hashAddr proofAt statementAt accountData statementBytes statementWords
  omega

set_option maxRecDepth 100000 in
/-- **What the hashing's function makes**, from rooms at `N1 = N + 24 (n + 14)`. -/
theorem body_makes (m : Bool) (p : Plan) (one naught claim N : Nat) (hone : one + 24 ≤ N)
    (hroom : N + 24 * hashRooms p ≤ input) :
    Makes m (hashBodyG p one naught claim N) (N + 24 * (p.n + 14)) () (hashBodyL p one naught claim N) (bodyRooms p) := by
  have hn : p.n = 11 + p.k := rfl
  have hA := hashAddr_ge p
  unfold hashRooms bodyRooms at hroom
  have hv : ∀ j, j < 42 → N + 24 * (p.n + 14) + 24 + 24 * p.n + 24 * 44 + 24 * 46 ≤ hvAddr p + 24 * j := fun j _ => by
    unfold hvAddr; omega
  unfold hashBodyG
  refine makes_congr (
    makes_bind (N + 24 * (p.n + 14) + 24) (makes_room m _ 1) (by omega) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (N + 24 * (p.n + 14) + 24 + 24 * p.n) (makes_room m _ p.n) rfl <|
    makes_bind0 (makes_forIn_range0 m 0 p.n _ _ (fun j => [.next, .challenge (N + 24 * (p.n + 14) + 24 + 24 * j)])
      (fun j _ => makes_congr (makes_bind0 (makes_drawTo m _ _) (makes_pure m _ _)) (by simp) rfl)) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind0 (makes_roundsG m _ _ _ _ _ _ _) <|
    makes_bind0 (makes_roundsG m _ _ _ _ _ _ _) <|
    makes_bind0 (makes_put m _ _) <|
    makes_bind (N + 24 * (p.n + 14) + 24 + 24 * p.n + 24 * 44 + 24 * 0)
      (pubs_makes m one (N + 24 * p.k) (N + 24 * (p.k + 5)) (N + 24 * (p.n + 14) + 24 + 24 * p.n) (by omega)) (by omega) <|
    makes_bind (N + 24 * (p.n + 14) + 24 + 24 * p.n + 24 * 44 + 24 * 46)
      (form_makes m one (N + 24 * (p.n + 14)) _ _ (N + 24 * (p.n + 14) + 24 + 24 * p.n + 24 * 44) hv
        (fun j hj => by (try dsimp only); omega)) (by omega) <|
    makes_bind (N + 24 * (p.n + 14) + 24 + 24 * p.n + 24 * 44 + 24 * 46 + 72)
      (makes_eqOf m (N + 24 * (p.n + 14) + 24 + 24 * p.n + 24 * 44 + 24 * 46) one (N + 24 * (p.n + 14) + 24) N p.n (fun i hi => by omega)) (by omega) <|
    makes_bind0 (makes_mulTo m _ (N + 24 * (p.n + 14) + 24 + 24 * p.n + 24 * 44 + 24 * 40)
      (N + 24 * (p.n + 14) + 24 + 24 * p.n + 24 * 44 + 24 * 40) (N + 24 * (p.n + 14) + 24 + 24 * p.n + 24 * 44 + 24 * 46)
      (by omega)) <|
    makes_put m _ _) ?_ ?_
  · simp only [hashBodyL, hashBodyAt, drawsL, hashAddr, hvAddr, hashCount, Nat.sub_zero, Nat.zero_add, List.append_assoc, List.cons_append,
      List.singleton_append, List.nil_append, List.append_nil]
  · unfold bodyRooms; omega

/-- What the section's code adds to a build. -/
structure HashGrown (p : Plan) (one naught claim : Nat) (b b' : Build) : Prop where
  steps : b'.steps.toList = b.steps.toList ++
    Step.part (b.partsAt + b.parts.size) (hashBodyL p one naught claim b.next) :: colsL p (b.next + 24 * p.n)
  next : b'.next = b.next + 24 * (p.n + 14)
  top : b'.top = max b.top (b.next + 24 * hashRooms p)
  marks : b'.marks = b.marks
  cuts : b'.cuts = b.cuts
  parts : b'.parts = b.parts.push (.all ((hashBodyL p one naught claim b.next).map Step.code))
  partsAt : b'.partsAt = b.partsAt

set_option maxHeartbeats 1000000 in
/-- **What the section's code adds to a build**: from a build whose `marks` is off, it returns the rooms of `zh` and `κ`, adds the
hashing's function as one `.part` and the columns' steps after it, takes `n + 14` rooms and leaves its function's free. -/
theorem hashPart_run (p : Plan) (one naught claim : Nat) (b : Build) (hone : one + 24 ≤ b.next)
    (hroom : b.next + 24 * hashRooms p ≤ input) (hm : b.marks = false) (ht : b.next ≤ b.top) :
    ((hashPart p one naught claim).run b).1 = (b.next, b.next + 24 * p.n) ∧
      HashGrown p one naught claim b ((hashPart p one naught claim).run b).2 := by
  show LastProof.wpG (hashPart p one naught claim)
    (fun r b' => r = (b.next, b.next + 24 * p.n) ∧ HashGrown p one naught claim b b') b
  unfold hashPart
  dsimp only
  rw [wpG_bind, wpG_room, wpG_bind, wpG_room, wpG_bind, wpG_inFunction, wpG_withRooms]
  refine Makes.wpG (body_makes false p one naught claim b.next hone hroom) ?_ ?_ ?_ (fun bB gB => ?_)
  · simp only; omega
  · exact hm
  · simp only; omega
  obtain ⟨gs, gn, gt, gm, gc, gp, gpa⟩ := gB
  simp only at gs gn gt gm gc gp gpa
  rw [wpG_ite]
  by_cases hc : p.cols.isSome = true
  · rw [if_pos hc]
    refine Makes.wpG (m := false) (N := b.next + 24 * (p.n + 14)) (a := (b.next, b.next + 24 * p.n))
      (L := colsL p (b.next + 24 * p.n)) (k := 0) ?_ ?_ ?_ ?_ (fun b5 g5 => ?_)
    · refine makes_congr (makes_bind0 (makes_put false _ _) (makes_bind0 (makes_forIn_range0 false 1 14 _ _
        (fun j => [.next, .challenge (b.next + 24 * p.n + 24 + 24 * j)]) (fun j _ => makes_congr
          (makes_bind0 (makes_drawTo false _ _) (makes_pure false _ _))
          (by rw [List.append_nil, show b.next + 24 * p.n + 24 * (1 + j) = b.next + 24 * p.n + 24 + 24 * j by omega]) rfl))
        (makes_bind0 (makes_put false _ _) (makes_bind0 (makes_put false _ _) (makes_pure false _ _))))) ?_ rfl
      simp only [colsL, hc, if_true, drawsL, colAddr, hvAddr, hashAddr, List.singleton_append, List.cons_append,
        List.append_assoc, List.append_nil, Nat.reduceSub, List.nil_append]
    · simp only; omega
    · simp only; exact gm.trans hm
    · simp only; rw [gt]; omega
    · obtain ⟨s5, n5, t5, m5, c5, p5, a5⟩ := g5
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [s5]
        simp only [Array.toList_push, gs, Array.toList_empty, List.nil_append, List.append_assoc, List.cons_append, gpa, gp,
          List.singleton_append]
      · rw [n5]; simp only; omega
      · rw [t5, gt]; simp only [hashRooms, bodyRooms]; omega
      · rw [m5]; simp only; exact gm
      · rw [c5]; simp only; exact gc
      · rw [p5]; simp only [gs, gp, Array.toList_empty, List.nil_append]
      · rw [a5]; simp only; exact gpa
  · rw [if_neg hc, wpG_pure]
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Array.toList_push, gs, Array.toList_empty, List.nil_append, colsL, hc, gpa, gp, List.append_assoc,
        List.singleton_append, Bool.false_eq_true, if_false]
    · simp only; omega
    · simp only [gt, hashRooms, bodyRooms]; omega
    · simp only; exact gm
    · simp only; exact gc
    · simp only [gs, gp, Array.toList_empty, List.nil_append]
    · simp only; exact gpa

/-! ## The section over the values -/

/-- The table `eq(x, ·)` of five coordinates, over the values. -/
theorem eqTable5_val (E : Env) (I : Bytes) (t x : Nat) (σ : VSt) (hR : Room t (24 * 32)) (hx : x + 24 * 5 ≤ t)
    (hk : ∀ j, j < 5 → σ.has (x + 24 * j)) :
    (σ.ok → (Step.val1 E I (.eqTable t x 5) σ).ok) ∧ (Step.val1 E I (.eqTable t x 5) σ).facts = σ.facts ∧
      (Step.val1 E I (.eqTable t x 5) σ).dig = σ.dig ∧ (Step.val1 E I (.eqTable t x 5) σ).pool = σ.pool ∧
      (∀ b, b < 32 → (Step.val1 E I (.eqTable t x 5) σ).elts (t + 24 * b) =
        some (eqTab ((List.range 5).map fun j => σ.val (x + 24 * j)) b)) ∧
      ∀ y, y + 24 ≤ t ∨ t + 24 * 32 ≤ y → (Step.val1 E I (.eqTable t x 5) σ).elts y = σ.elts y := by
  refine ⟨fun h => ⟨h, hR, by decide, by decide, Or.inr hx, hk⟩, rfl, rfl, rfl, fun b hb => ?_, fun y hy => ?_⟩
  · show (if t ≤ t + 24 * b ∧ t + 24 * b < t + 24 * 2 ^ 5 ∧ (t + 24 * b - t) % 24 = 0 then
        some (eqTab ((List.range 5).map fun j => σ.val (x + 24 * j)) ((t + 24 * b - t) / 24)) else _) = _
    rw [if_pos ⟨by omega, by simp only [Nat.reducePow]; omega, by omega⟩, show (t + 24 * b - t) / 24 = b by omega]
  · show (if t ≤ y ∧ y < t + 24 * 2 ^ 5 ∧ (y - t) % 24 = 0 then _ else
        if y + 24 ≤ t ∨ t + 24 * 2 ^ 5 ≤ y then σ.elts y else none) = _
    rw [if_neg (by simp only [Nat.reducePow]; omega), if_pos (by simp only [Nat.reducePow]; omega)]

/-- The transcript of the first `k + 5` rounds, as `rounds_val` has it. -/
theorem digH_low (p : Plan) (I : Bytes) (dig : List UInt8) :
    ∀ i, i ≤ p.k + 5 → rDig I (hashAddr p) 6 (shaN p.n dig) i = digH p I dig i
  | 0, _ => rfl
  | i + 1, h => by
    have e1 : hashRoundAt p i = hashAddr p + 24 * 6 * i := by unfold hashRoundAt; rw [if_pos (by omega)]; try omega
    have e2 : Dsig.LastProof.hashDeg p.k i = 6 := by unfold Dsig.LastProof.hashDeg; rw [if_pos (by omega)]
    show sha (rDig I (hashAddr p) 6 (shaN p.n dig) i ++ SolanaLift.Asm.bytesAt I (adr (hashAddr p + 24 * 6 * i)) (24 * 6)) =
      sha (digH p I dig i ++ SolanaLift.Asm.bytesAt I (adr (hashRoundAt p i)) (24 * Dsig.LastProof.hashDeg p.k i))
    rw [digH_low p I dig i (by omega), e1, e2]

/-- The transcript of the last six rounds, as `rounds_val` has it. -/
theorem digH_high (p : Plan) (I : Bytes) (dig : List UInt8) :
    ∀ i, i ≤ 6 → rDig I (hashAddr p + 144 * (p.k + 5)) 5 (digH p I dig (p.k + 5)) i = digH p I dig (p.k + 5 + i)
  | 0, _ => rfl
  | i + 1, h => by
    have e1 : hashRoundAt p (p.k + 5 + i) = hashAddr p + 144 * (p.k + 5) + 24 * 5 * i := by
      unfold hashRoundAt; rw [if_neg (by omega)]; omega
    have e2 : Dsig.LastProof.hashDeg p.k (p.k + 5 + i) = 5 := by unfold Dsig.LastProof.hashDeg; rw [if_neg (by omega)]
    show sha (rDig I (hashAddr p + 144 * (p.k + 5)) 5 (digH p I dig (p.k + 5)) i ++
        SolanaLift.Asm.bytesAt I (adr (hashAddr p + 144 * (p.k + 5) + 24 * 5 * i)) (24 * 5)) =
      sha (digH p I dig (p.k + 5 + i) ++ SolanaLift.Asm.bytesAt I (adr (hashRoundAt p (p.k + 5 + i)))
        (24 * Dsig.LastProof.hashDeg p.k (p.k + 5 + i)))
    rw [digH_high p I dig i (by omega), e1, e2]

/-- The point's last eleven coordinates: the word's five, the place's six. -/
theorem zh_drop (p : Plan) (I : Bytes) (dig : List UInt8) :
    (coinsZh p I dig).drop p.k = (List.range 5).map (fun j => zhC p I dig (p.k + j)) ++
      (List.range 6).map (fun j => zhC p I dig (p.k + 5 + j)) := by
  have hn : p.n = 11 + p.k := rfl
  apply List.ext_getElem
  · simp only [coinsZh, List.length_drop, List.length_map, List.length_range, List.length_append, hn]
    omega
  · intro i h1 h2
    simp only [coinsZh, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [List.getElem_append]
    split
    · simp only [List.getElem_map, List.getElem_range]
    · simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      congr 1
      simp only [List.length_map, List.length_range] at *
      omega

/-- The public tables at the rounds' point. -/
theorem hashPub_at (p : Plan) (I : Bytes) (dig : List UInt8) :
    Dsig.LastProof.hashPub p.k (coinsZh p I dig) =
      pubAtPoint ((List.range 5).map (fun j => zhC p I dig (p.k + j))) (fun j => zhC p I dig (p.k + 5 + j)) := by
  funext j
  have hl : p.k ≤ (coinsZh p I dig).length := by
    simp only [coinsZh, List.length_map, List.length_range]
    show p.k ≤ 11 + p.k
    omega
  rw [Dsig.LastProof.hashPub_eq _ _ _ hl, zh_drop]
  rfl

/-- What the values are after the hashing's function. -/
structure HashVals (p : Plan) (I : Bytes) (dig : List UInt8) (N claim : Nat) (σ0 σ : VSt) : Prop where
  ok : σ0.ok → σ.ok
  hash : σ.facts → σ0.facts ∧ scRun (sentHash p I) (Dsig.LastProof.hashDeg p.k) [] CommRingOps.zero (coinsZh p I dig) =
    some (CommRingOps.mul (mle (eqTab (coinsTauh p dig)) (coinsZh p I dig))
      (Dsig.LastProof.hashForm (coinsLambda dig) (Dsig.LastProof.hashPub p.k (coinsZh p I dig)) (sentHv p I)))
  digest : σ.dig = digHashed p I dig
  pool : σ.pool = σ0.pool
  zh : ∀ i, i < p.n → σ.elts (N + 24 * i) = some (zhC p I dig i)
  claimAt : σ.elts claim = some (claimHash p I dig)
  sent : ∀ j, j < hashCount p → σ.elts (hashAddr p + 24 * j) = some (elt I (hashAddr p + 24 * j))
  frame : ∀ x, (x + 24 ≤ claim ∨ claim + 24 ≤ x) → (x + 24 ≤ N ∨ N + 24 * hashRooms p ≤ x) → x < hashAddr p →
    σ.elts x = σ0.elts x


theorem hashCount_eq (p : Plan) : hashCount p = 6 * (p.k + 5) + 72 := by unfold hashCount Plan.hashReads; omega
theorem colAddr_eq (p : Plan) : colAddr p = hashAddr p + 24 * hashCount p := by
  unfold colAddr hvAddr; rw [hashCount_eq]; unfold Plan.hashReads; omega
theorem hvAddr_eq (p : Plan) : hvAddr p = hashAddr p + 24 * (6 * (p.k + 5) + 30) := by unfold hvAddr; omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The hashing's function over the values, its rooms' bases named. -/
theorem hash_vals_at {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (p : Plan) (one naught claim N N1 Bp Bf : Nat)
    (dig : List UInt8) (σ0 σ : VSt) (hdig : σ0.dig = dig) (h1 : σ0.elts one = some (natToRing 1))
    (h0 : σ0.elts naught = some (natToRing 0)) (hc : Room claim 24) (hcN : claim + 24 ≤ N) (hone : one + 24 ≤ N)
    (hnaught : naught + 24 ≤ N) (hco : one + 24 ≤ claim ∨ claim + 24 ≤ one) (hcn : naught + 24 ≤ claim ∨ claim + 24 ≤ naught)
    (hroom : N + 24 * hashRooms p ≤ input) (hfit : colAddr p + 24 ≤ 2 ^ 64) (hk : p.k < 2 ^ 20)
    (hN1 : N + 24 * (p.n + 14) = N1) (hBp : N1 + 24 + 24 * p.n = Bp) (hBf : Bp + 24 * 44 = Bf)
    (hσ : runS sv (hashBodyAt p one naught claim N N1 Bp Bf) σ0 = σ) : HashVals p I dig N claim σ0 σ := by
  have hn : p.n = 11 + p.k := rfl
  have hA := hashAddr_ge p
  have hhr : hashRooms p = 2 * p.n + 108 := by unfold hashRooms bodyRooms; omega
  rw [hhr] at hroom
  have hcnt := hashCount_eq p
  have hcol := colAddr_eq p
  have hhv := hvAddr_eq p
  have hR42 : Plan.hashReads = 42 := rfl
  have hhi : input = heap + 4294967296 := rfl
  have hN0 : heap + 128 ≤ N := by unfold Room at hc; omega
  generalize hAd : hashAddr p = A at hA hcol hhv
  unfold hashBodyAt at hσ
  rw [hAd] at hσ
  repeat rw [runS_append] at hσ
  repeat rw [runS_flat hsv _ _ _ rfl] at hσ
  repeat rw [runS_nil] at hσ
  -- λ
  obtain ⟨aL, xL, oL, fL, dL, pL⟩ := challenge_put E I N1 σ0
  generalize Step.val1 E I (.challenge N1) σ0 = σL at hσ aL xL oL fL dL pL
  -- τ'
  obtain ⟨dT, pT, fT, oT, eT, xT⟩ := draws_val hsv (N1 + 24) p.n σL _ rfl (by unfold Room; omega)
  generalize runS sv (drawsL (N1 + 24) p.n) σL = σT at hσ dT pT fT oT eT xT
  -- the claim from zero
  have naughtT : σT.elts naught = some (natToRing 0) := by rw [xT _ (by omega), xL _ (by omega)]; exact h0
  obtain ⟨aC, xC, oC, fC, dC, pC⟩ := copy_put E I claim naught σT
  generalize Step.val1 E I (.copy claim naught) σT = σC at hσ aC xC oC fC dC pC
  rw [VSt.val_of _ naughtT] at aC
  -- the rounds and the values known
  generalize hK : Step.val1 E I (.canon A (hashCount p)) σC = σK at hσ
  have eK : σK.elts = (σC.known I A (hashCount p)).elts := by rw [← hK]; rfl
  have pK : σK.pool = σC.pool := by rw [← hK]; rfl
  have dK : σK.dig = σC.dig := by rw [← hK]; rfl
  have oK : σK.ok ↔ σC.ok ∧ (input ≤ A ∧ 1 ≤ hashCount p ∧ hashCount p < 2 ^ 32 ∧ A + 24 * hashCount p ≤ 2 ^ 64) := by
    rw [← hK]; exact Iff.rfl
  have fK : σK.facts = σC.facts := by rw [← hK]; rfl
  have sentK : ∀ j, j < hashCount p → σK.elts (A + 24 * j) = some (elt I (A + 24 * j)) := fun j hj => by
    rw [eK, VSt.known_in _ _ _ _ _ (by omega) (by omega) (by omega)]
  have claimK : σK.elts claim = some (natToRing 0) := by
    rw [eK, VSt.known_out _ _ _ _ _ (by omega)]; exact aC
  have digK : σK.dig = shaN p.n dig := by rw [dK, dC, dT, dL, hdig]
  -- the first `k + 5` rounds
  have hcs1 : ∀ i, i < p.k + 5 → ∀ j, j < 6 → σK.elts (A + 24 * 6 * i + 24 * j) = some (hashCoef p I i j) := fun i hi j hj => by
    have := sentK (6 * i + j) (by omega)
    rw [show A + 24 * (6 * i + j) = A + 24 * 6 * i + 24 * j by omega] at this
    rw [this]
    unfold hashCoef hashRoundAt
    rw [if_pos hi, hAd, show A + 144 * i + 24 * j = A + 24 * 6 * i + 24 * j by omega]
  obtain ⟨dR, pR, fR, oR, zR, cR, xR⟩ := rounds_val hsv fRound6 A 6 claim N (fun i j => hashCoef p I i j) (by omega) (by omega)
    hA hc (p.k + 5) σK _ (natToRing 0) rfl (by omega) (by unfold Room; omega) (Or.inl hcN) hcs1 claimK
  generalize runS sv (roundsL fRound6 A (p.k + 5) 6 claim N) σK = σR at hσ dR pR fR oR zR cR xR
  rw [digK] at dR zR cR
  -- the last six
  have hcs2 : ∀ i, i < 6 → ∀ j, j < 5 →
      σR.elts (A + 144 * (p.k + 5) + 24 * 5 * i + 24 * j) = some (hashCoef p I (p.k + 5 + i) j) := fun i hi j hj => by
    rw [xR _ (by omega) (by omega)]
    have := sentK (6 * (p.k + 5) + 5 * i + j) (by omega)
    rw [show A + 24 * (6 * (p.k + 5) + 5 * i + j) = A + 144 * (p.k + 5) + 24 * 5 * i + 24 * j by omega] at this
    rw [this]
    unfold hashCoef hashRoundAt
    rw [if_neg (by omega), hAd, show A + 144 * (p.k + 5) + 120 * (p.k + 5 + i - (p.k + 5)) + 24 * j =
      A + 144 * (p.k + 5) + 24 * 5 * i + 24 * j by omega]
  obtain ⟨dS, pS, fS, oS, zS, cS, xS⟩ := rounds_val hsv (fRound5 p) (A + 144 * (p.k + 5)) 5 claim (N + 24 * (p.k + 5))
    (fun i j => hashCoef p I (p.k + 5 + i) j) (by omega) (by omega) (by omega) hc 6 σR _ _ rfl (by omega)
    (by unfold Room; omega) (Or.inl (by omega)) hcs2 cR
  generalize runS sv (roundsL (fRound5 p) (A + 144 * (p.k + 5)) 6 5 claim (N + 24 * (p.k + 5))) σR = σS
    at hσ dS pS fS oS zS cS xS
  have digR : σR.dig = digH p I dig (p.k + 5) := by rw [dR, ← hAd, digH_low p I dig _ (Nat.le_refl _)]
  rw [digR] at dS zS cS
  rw [← hAd] at dS zS
  -- the coins
  have zhR : ∀ i, i < p.k + 5 → σR.elts (N + 24 * i) = some (zhC p I dig i) := fun i hi => by
    rw [zR i hi, ← hAd, digH_low p I dig _ (by omega)]; rfl
  have zhS : ∀ i, i < p.n → σS.elts (N + 24 * i) = some (zhC p I dig i) := fun i hi => by
    by_cases h : i < p.k + 5
    · rw [xS _ (by omega) (by omega)]; exact zhR i h
    · have := zS (i - (p.k + 5)) (by omega)
      rw [show N + 24 * (p.k + 5) + 24 * (i - (p.k + 5)) = N + 24 * i by omega,
        digH_high p I dig _ (by omega), show p.k + 5 + (i - (p.k + 5) + 1) = i + 1 by omega] at this
      exact this
  have claimS : σS.elts claim = some (claimHash p I dig) := by
    rw [cS]
    have l1 := claimsD_low (hashCoef p I) (zhC p I dig) (fun i => coinOf (rDig I A 6 (shaN p.n dig) (i + 1)))
      (Dsig.LastProof.hashDeg p.k) 6 (natToRing 0) (p.k + 5) (fun i hi => ⟨by unfold Dsig.LastProof.hashDeg; rw [if_pos hi],
        by rw [← hAd, digH_low p I dig _ (by omega)]; rfl⟩)
    have l2 := claimsD_high (hashCoef p I) (zhC p I dig)
      (fun i => coinOf (rDig I (A + 144 * (p.k + 5)) 5 (digH p I dig (p.k + 5)) (i + 1)))
      (Dsig.LastProof.hashDeg p.k) 5 (p.k + 5) (natToRing 0) 6 (fun i hi => ⟨by unfold Dsig.LastProof.hashDeg; rw [if_neg (by omega)],
        by rw [← hAd, digH_high p I dig _ (by omega)]; rfl⟩)
    rw [show claimHash p I dig = claimsD (hashCoef p I) (zhC p I dig) (Dsig.LastProof.hashDeg p.k) (natToRing 0) (p.k + 5 + 6) by
      unfold claimHash; rw [show p.n = p.k + 5 + 6 by omega]; rfl, ← l2, ← l1]
  -- the 42 values taken in
  generalize hH : Step.val1 E I (.take (hvAddr p) (24 * Plan.hashReads)) σS = σH at hσ
  have eH : σH.elts = σS.elts := by rw [← hH]; rfl
  have pH : σH.pool = σS.pool := by rw [← hH]; rfl
  have dH : σH.dig = sha (σS.dig ++ SolanaLift.Asm.bytesAt I (adr (hvAddr p)) (24 * Plan.hashReads)) := by rw [← hH]; rfl
  have oH : σH.ok ↔ σS.ok ∧ (input ≤ hvAddr p ∧ hvAddr p + 24 * Plan.hashReads ≤ 2 ^ 64 ∧ 24 * Plan.hashReads < 2 ^ 32) := by
    rw [← hH]; exact Iff.rfl
  have fH : σH.facts = σS.facts := by rw [← hH]; rfl
  have digHd : σH.dig = digHashed p I dig := by
    rw [dH, dS, digH_high p I dig _ (Nat.le_refl _), show p.k + 5 + 6 = p.n by omega]
    rfl
  -- the table `eq(z_word, ·)`
  have zwH : ∀ j, j < 5 → σH.elts (N + 24 * p.k + 24 * j) = some (zhC p I dig (p.k + j)) := fun j hj => by
    rw [eH, show N + 24 * p.k + 24 * j = N + 24 * (p.k + j) by omega]; exact zhS _ (by omega)
  obtain ⟨oE, fE, dE, pE, eE, xE⟩ := eqTable5_val E I Bp (N + 24 * p.k) σH (by unfold Room; omega) (by omega)
    (fun j hj => VSt.has_of _ (zwH j hj))
  generalize Step.val1 E I (.eqTable Bp (N + 24 * p.k) 5) σH = σE at hσ oE fE dE pE eE xE
  have hzw : ((List.range 5).map fun j => σH.val (N + 24 * p.k + 24 * j)) =
      (List.range 5).map (fun j => zhC p I dig (p.k + j)) :=
    List.map_congr_left fun j hj => VSt.val_of _ (zwH j (List.mem_range.mp hj))
  rw [hzw] at eE
  -- the public tables
  have hP : HashSpec.Fixed (Bp + 24 * 32) 12 40 (pubsFa one (N + 24 * (p.k + 5)) Bp)
      (pubsFv (natToRing 1) (fun i => zhC p I dig (p.k + 5 + i)) (eqTab ((List.range 5).map (fun j => zhC p I dig (p.k + j)))))
      σE := by
    intro j hj
    unfold pubsFa pubsFv
    by_cases j6 : j < 6
    · rw [if_pos j6, if_pos j6]
      refine ⟨?_, Or.inl (by omega)⟩
      rw [xE _ (by omega), eH, show N + 24 * (p.k + 5) + 24 * j = N + 24 * (p.k + 5 + j) by omega]
      exact zhS _ (by omega)
    rw [if_neg j6, if_neg j6]
    by_cases j7 : j = 6
    · rw [if_pos j7, if_pos j7]
      refine ⟨?_, Or.inl (by omega)⟩
      rw [xE _ (by omega), eH, xS _ (by omega) (by omega), xR _ (by omega) (by omega), eK, VSt.known_out _ _ _ _ _ (by omega),
        xC _ (by omega), xT _ (by omega), xL _ (by omega)]
      exact h1
    rw [if_neg j7, if_neg j7]
    by_cases j39 : j = 39
    · rw [if_pos j39, if_pos j39]
      refine ⟨?_, Or.inl (by omega)⟩
      have := eE 0 (by decide)
      rw [Nat.mul_zero, Nat.add_zero] at this
      exact this
    rw [if_neg j39, if_neg j39]
    exact ⟨eE (j - 7) (by omega), Or.inl (by omega)⟩
  obtain ⟨oP, fP, dP, pP, aP, xP⟩ := run_val hsv (B := Bp + 24 * 32) (M := 12) (F := 40) (by unfold Room; omega) pubsProg
    (fun _ => false) (fun _ => CommRingOps.zero) σE pubs_ok pubs_fits (fun _ _ h => by simp at h) hP
  generalize runS sv (pubsProg.map (Ins.step (Bp + 24 * 32) (pubsFa one (N + 24 * (p.k + 5)) Bp))) σE = σP
    at hσ oP fP dP pP aP xP
  have wP : ∀ j, j < 11 → σP.elts (Bp + 24 * 32 + 24 * j) =
      some (pubAtPoint ((List.range 5).map (fun j => zhC p I dig (p.k + j))) (fun i => zhC p I dig (p.k + 5 + i)) j) :=
    fun j hj => by
      rw [aP j (by omega) (pubs_known j hj), natToRing_one, pubs_value _ (by simp) _ _ j hj]
  -- the form
  have hF : HashSpec.Fixed Bf 46 55 (formFa one N1 (fun j => Bp + 24 * 32 + 24 * j) (fun j => hvAddr p + 24 * j))
      (formFv (natToRing 1) (coinsLambda dig)
        (pubAtPoint ((List.range 5).map (fun j => zhC p I dig (p.k + j))) (fun i => zhC p I dig (p.k + 5 + i))) (sentHv p I)) σP := by
    intro j hj
    unfold formFa formFv
    by_cases j42 : j < 42
    · rw [if_pos j42, if_pos j42]
      show σP.elts (hvAddr p + 24 * j) = some (sentHv p I j) ∧ (hvAddr p + 24 * j + 24 ≤ Bf ∨ Bf + 24 * 46 ≤ hvAddr p + 24 * j)
      refine ⟨?_, Or.inr (by omega)⟩
      rw [xP _ (Or.inr (by omega)), xE _ (by omega), eH, xS _ (by omega) (by omega), xR _ (by omega) (by omega)]
      have := sentK (6 * (p.k + 5) + 30 + j) (by omega)
      rw [show A + 24 * (6 * (p.k + 5) + 30 + j) = hvAddr p + 24 * j by omega] at this
      exact this
    rw [if_neg j42, if_neg j42]
    by_cases j53 : j < 53
    · rw [if_pos j53, if_pos j53]
      show σP.elts (Bp + 24 * 32 + 24 * (j - 42)) = _ ∧ (Bp + 24 * 32 + 24 * (j - 42) + 24 ≤ Bf ∨ Bf + 24 * 46 ≤ Bp + 24 * 32 + 24 * (j - 42))
      exact ⟨wP (j - 42) (by omega), Or.inl (by omega)⟩
    rw [if_neg j53, if_neg j53]
    by_cases j54 : j = 53
    · rw [if_pos j54, if_pos j54]
      refine ⟨?_, Or.inl (by omega)⟩
      rw [xP _ (Or.inl (by omega)), xE _ (by omega), eH, xS _ (by omega) (by omega), xR _ (by omega) (by omega), eK,
        VSt.known_out _ _ _ _ _ (by omega), xC _ (by omega), xT _ (by omega), xL _ (by omega)]
      exact h1
    rw [if_neg j54, if_neg j54]
    refine ⟨?_, Or.inl (by omega)⟩
    rw [xP _ (Or.inl (by omega)), xE _ (by omega), eH, xS _ (by omega) (by omega), xR _ (by omega) (by omega), eK,
      VSt.known_out _ _ _ _ _ (by omega), xC _ (by omega), xT _ (by omega), aL, hdig]
    rfl
  obtain ⟨oF, fF, dF, pF, aF, xF⟩ := run_val hsv (B := Bf) (M := 46) (F := 55) (by unfold Room; omega) formProg
    (fun _ => false) (fun _ => CommRingOps.zero) σP form_ok form_fits (fun _ _ h => by simp at h) hF
  generalize runS sv (formProg.map (Ins.step Bf (formFa one N1 (fun j => Bp + 24 * 32 + 24 * j) (fun j => hvAddr p + 24 * j))))
    σP = σF at hσ oF fF dF pF aF xF
  have formF : σF.elts (Bf + 24 * 40) = some (Dsig.LastProof.hashForm (coinsLambda dig)
      (pubAtPoint ((List.range 5).map (fun j => zhC p I dig (p.k + j))) (fun i => zhC p I dig (p.k + 5 + i))) (sentHv p I)) := by
    rw [aF 40 (by decide) form_known, natToRing_one, form_value]
  -- `eq(τ', zh)`
  have back : ∀ x, x + 24 ≤ Bp → σF.elts x = σH.elts x := fun x hx => by
    rw [xF _ (Or.inl (by omega)), xP _ (Or.inl (by omega)), xE _ (Or.inl hx), eH]
  have oneF : σF.elts one = some (natToRing 1) := by
    rw [back _ (by omega), eH, xS _ (by omega) (by omega), xR _ (by omega) (by omega), eK, VSt.known_out _ _ _ _ _ (by omega),
      xC _ (by omega), xT _ (by omega), xL _ (by omega)]
    exact h1
  have tauF : ∀ i, i < p.n → σF.elts (N1 + 24 + 24 * i) = some (tauhC dig i) := fun i hi => by
    rw [back _ (by omega), eH, xS _ (by omega) (by omega), xR _ (by omega) (by omega), eK, VSt.known_out _ _ _ _ _ (by omega),
      xC _ (by omega), eT i hi, dL, hdig]
    rfl
  have zhF : ∀ i, i < p.n → σF.elts (N + 24 * i) = some (zhC p I dig i) := fun i hi => by
    rw [back _ (by omega), eH]; exact zhS i hi
  obtain ⟨eQ, xQ, oQ, fQ, dQ, pQ⟩ := eqOf_val hsv one (N1 + 24) N (Bf + 24 * 46) (natToRing 1) (tauhC dig) (zhC p I dig)
    (by unfold Room; omega) (by omega) p.n σF _ rfl oneF (fun i hi => ⟨tauF i hi, zhF i hi, by omega, by omega⟩)
  generalize runS sv (eqOfL one (N1 + 24) N p.n (Bf + 24 * 46)) σF = σQ at hσ eQ xQ oQ fQ dQ pQ
  -- the product, and the check
  have formQ : σQ.elts (Bf + 24 * 40) = some (Dsig.LastProof.hashForm (coinsLambda dig)
      (pubAtPoint ((List.range 5).map (fun j => zhC p I dig (p.k + j))) (fun i => zhC p I dig (p.k + 5 + i))) (sentHv p I)) := by
    rw [xQ _ (by omega)]; exact formF
  obtain ⟨aM, xM, oM, fM, dM, pM⟩ := op_put E I .mul (Bf + 24 * 40) (Bf + 24 * 40) (Bf + 24 * 46) σQ
  generalize Step.val1 E I (.op .mul (Bf + 24 * 40) (Bf + 24 * 40) (Bf + 24 * 46)) σQ = σM at hσ aM xM oM fM dM pM
  simp only [FOp.val, VSt.val_of _ formQ, VSt.val_of _ eQ] at aM
  -- what the function leaves, back to where it starts
  have toK : ∀ x, (x + 24 ≤ claim ∨ claim + 24 ≤ x) → (x + 24 ≤ N ∨ N + 24 * p.n ≤ x) →
      (x + 24 ≤ N1 ∨ Bf + 24 * 46 + 72 ≤ x) → σM.elts x = σK.elts x := fun x c1 c2 c4 => by
    rw [xM _ (by omega), xQ _ (by omega), xF _ (by omega), xP _ (by omega), xE _ (by omega), eH,
      xS _ (by omega) (by omega), xR _ (by omega) (by omega)]
  have claimM : σM.elts claim = some (claimHash p I dig) := by
    rw [xM _ (by omega), xQ _ (by omega), xF _ (by omega), xP _ (by omega), xE _ (by omega), eH]
    exact claimS
  have hsame : σ = (σM.need (σM.has (Bf + 24 * 40) ∧ σM.has claim)).fact (σM.val (Bf + 24 * 40) = σM.val claim) := hσ.symm
  subst hsame
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- every step found known what it reads
    have sL := oL.mpr ⟨h, by unfold Room; omega⟩
    have sT := oT sL
    have sC := oC.mpr ⟨sT, hc, VSt.has_of _ naughtT, Or.inr (by unfold SepN; omega)⟩
    have sK := oK.mpr ⟨sC, hA, by omega, by omega, by omega⟩
    have sS := oS (oR sK)
    have sH := oH.mpr ⟨sS, by omega, by omega, by rw [hR42]; omega⟩
    have sQ := oQ (oF (oP (oE sH)))
    have sM := oM.mpr ⟨sQ, by unfold Room; omega, VSt.has_of _ formQ, VSt.has_of _ eQ, (by intro e; cases e), Or.inl rfl,
      Or.inr (by unfold SepN; omega)⟩
    exact ⟨sM, VSt.has_of _ aM, VSt.has_of _ claimM⟩
  · -- what the check found
    obtain ⟨h0', h1'⟩ := h
    refine ⟨?_, ?_⟩
    · have h0'' : σM.facts := h0'
      rw [fM, fQ, fF, fP, fE, fH, fS, fR, fK, fC, fT, fL] at h0''
      exact h0''
    · rw [VSt.val_of _ aM, VSt.val_of _ claimM] at h1'
      have e1 : scRun (sentHash p I) (Dsig.LastProof.hashDeg p.k) [] CommRingOps.zero (coinsZh p I dig) =
          some (claimHash p I dig) := by
        have := scRun_sentD (hashCoef p I) (Dsig.LastProof.hashDeg p.k) CommRingOps.zero (hashDeg_two p.k) (coinsZh p I dig) []
        rw [List.nil_append] at this
        unfold sentHash claimHash
        rw [claimsD_eq]
        exact this
      rw [e1, ← h1', natToRing_one, eqAcc_eqPoints, ← mle_eqTab _ _ (by simp), hashPub_at, mul_comm]
      try rfl
  · show σM.dig = _
    rw [dM, dQ, dF, dP, dE, digHd]
  · show σM.pool = _
    rw [pM, pQ, pF, pP, pE, pH, pS, pR, pK, pC, pT, pL]
  · intro i hi
    show σM.elts _ = _
    rw [xM _ (by omega), xQ _ (by omega)]
    exact zhF i hi
  · exact claimM
  · intro j hj
    show σM.elts _ = _
    rw [hAd]
    rw [xM _ (by omega), xQ _ (by omega), xF _ (by omega), xP _ (by omega), xE _ (by omega), eH, xS _ (by omega) (by omega),
      xR _ (by omega) (by omega)]
    exact sentK j hj
  · intro x c1 c2 c3
    show σM.elts _ = _
    rw [hAd] at c3
    rw [hhr] at c2
    rw [toK x c1 (by omega) (by omega), eK, VSt.known_out _ _ _ _ _ (by omega), xC _ (by omega),
      xT _ (by omega), xL _ (by omega)]

/-- **The hashing's check over the values**: from values with `1` and `0` in their rooms and the digest `dig`, the function's steps
need only what is known, find `AcceptsH`'s field `hash` for the coins `coinsLambda`, `coinsTauh`, `coinsZh` and what the proof sends,
`sentHash` and `sentHv`, and leave `zh`, the claim and the transcript `digHashed`. -/
theorem hash_vals {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (p : Plan) (one naught claim N : Nat)
    (dig : List UInt8) (σ0 σ : VSt) (hdig : σ0.dig = dig) (h1 : σ0.elts one = some (natToRing 1))
    (h0 : σ0.elts naught = some (natToRing 0)) (hc : Room claim 24) (hcN : claim + 24 ≤ N) (hone : one + 24 ≤ N)
    (hnaught : naught + 24 ≤ N) (hco : one + 24 ≤ claim ∨ claim + 24 ≤ one) (hcn : naught + 24 ≤ claim ∨ claim + 24 ≤ naught)
    (hroom : N + 24 * hashRooms p ≤ input) (hfit : colAddr p + 24 ≤ 2 ^ 64) (hk : p.k < 2 ^ 20)
    (hσ : runS sv (hashBodyL p one naught claim N) σ0 = σ) : HashVals p I dig N claim σ0 σ :=
  hash_vals_at hsv p one naught claim N _ _ _ dig σ0 σ hdig h1 h0 hc hcN hone hnaught hco hcn hroom hfit hk rfl rfl rfl hσ

/-- What the values are after the columns' transcript. -/
structure ColsVals (p : Plan) (I : Bytes) (dig : List UInt8) (K : Nat) (σ0 σ : VSt) : Prop where
  ok : σ0.ok → σ.ok
  facts : σ.facts = σ0.facts
  digest : σ.dig = digCols p I dig
  pool : σ.pool = σ0.pool
  kappa : ∀ i, i < 14 → σ.elts (K + 24 * i) = some (kappaC p I dig i)
  col : σ.elts (colAddr p) = some (sentCol p I)
  frame : ∀ x, (x + 24 ≤ K ∨ K + 24 * 14 ≤ x) → (x < colAddr p ∨ colAddr p + 24 ≤ x) → σ.elts x = σ0.elts x

/-- **The columns' transcript over the values**: `κ` drawn from the digest after the hashing, the value known and taken in. -/
theorem cols_vals {E : Env} {I : Bytes} {sv : Step → VSt → VSt} (hsv : FlatSV E I sv) (p : Plan) (hcol : p.cols.isSome = true)
    (dig : List UInt8) (K : Nat) (σ0 σ : VSt) (hdig : σ0.dig = digHashed p I dig) (hK : Room K (24 * 14))
    (hfit : colAddr p + 24 ≤ 2 ^ 64) (hσ : runS sv (colsL p K) σ0 = σ) : ColsVals p I dig K σ0 σ := by
  have hA : input ≤ colAddr p := by
    have := hashAddr_ge p
    unfold colAddr hvAddr
    omega
  unfold colsL at hσ
  rw [if_pos hcol] at hσ
  repeat rw [runS_append] at hσ
  repeat rw [runS_flat hsv _ _ _ rfl] at hσ
  repeat rw [runS_nil] at hσ
  obtain ⟨aL, xL, oL, fL, dL, pL⟩ := challenge_put E I K σ0
  generalize Step.val1 E I (.challenge K) σ0 = σL at hσ aL xL oL fL dL pL
  obtain ⟨dT, pT, fT, oT, eT, xT⟩ := draws_val hsv (K + 24) 13 σL _ rfl (by unfold Room at *; omega)
  generalize runS sv (drawsL (K + 24) 13) σL = σT at hσ dT pT fT oT eT xT
  generalize hC : Step.val1 E I (.canon (colAddr p) 1) σT = σC at hσ
  have eC : σC.elts = (σT.known I (colAddr p) 1).elts := by rw [← hC]; rfl
  have pC : σC.pool = σT.pool := by rw [← hC]; rfl
  have dC : σC.dig = σT.dig := by rw [← hC]; rfl
  have oC : σC.ok ↔ σT.ok ∧ (input ≤ colAddr p ∧ 1 ≤ 1 ∧ 1 < 2 ^ 32 ∧ colAddr p + 24 * 1 ≤ 2 ^ 64) := by rw [← hC]; exact Iff.rfl
  have fC : σC.facts = σT.facts := by rw [← hC]; rfl
  have hsame : σ = { σC.need (input ≤ colAddr p ∧ colAddr p + 24 ≤ 2 ^ 64 ∧ 24 < 2 ^ 32) with
      dig := sha (σC.dig ++ SolanaLift.Asm.bytesAt I (adr (colAddr p)) 24) } := hσ.symm
  subst hsame
  refine ⟨fun h => ⟨oC.mpr ⟨oT (oL.mpr ⟨h, by unfold Room at *; omega⟩), hA, Nat.le_refl 1, by decide, by omega⟩, hA, hfit,
    by decide⟩, by show σC.facts = _; rw [fC, fT, fL], ?_, by show σC.pool = _; rw [pC, pT, pL], fun i hi => ?_, ?_,
    fun x c1 c2 => ?_⟩
  · show sha (σC.dig ++ _) = _
    rw [dC, dT, dL, hdig]
    rfl
  · show σC.elts _ = _
    rw [eC, VSt.known_out _ _ _ _ _ (by unfold Room at *; omega)]
    by_cases h0 : i = 0
    · subst h0
      rw [xT _ (by omega), Nat.mul_zero, Nat.add_zero, aL, hdig]
      rfl
    · have := eT (i - 1) (by omega)
      rw [show K + 24 + 24 * (i - 1) = K + 24 * i by omega, dL, hdig, show i - 1 + 1 = i by omega] at this
      exact this
  · show σC.elts _ = _
    rw [eC, VSt.known_in _ _ _ _ _ (by omega) (by omega) (by omega)]
    rfl
  · show σC.elts _ = _
    rw [eC, VSt.known_out _ _ _ _ _ (by omega), xT _ (by omega), xL _ (by omega)]

/-- **The section over the values**: the hashing's function as the `.part` it is, then the columns' steps. -/
theorem hash_section (E : Env) (I : Bytes) (p : Plan) (one naught claim N f : Nat) (dig : List UInt8) (σ0 : VSt)
    (hdig : σ0.dig = dig) (h1 : σ0.elts one = some (natToRing 1)) (h0 : σ0.elts naught = some (natToRing 0))
    (hc : Room claim 24) (hcN : claim + 24 ≤ N) (hone : one + 24 ≤ N) (hnaught : naught + 24 ≤ N)
    (hco : one + 24 ≤ claim ∨ claim + 24 ≤ one) (hcn : naught + 24 ≤ claim ∨ claim + 24 ≤ naught)
    (hroom : N + 24 * hashRooms p ≤ input) (hfit : colAddr p + 24 ≤ 2 ^ 64) (hk : p.k < 2 ^ 20) :
    HashVals p I dig N claim σ0 (Step.val E I (.part f (hashBodyL p one naught claim N)) σ0) ∧
      (p.cols.isSome = true → ColsVals p I dig (N + 24 * p.n) (Step.val E I (.part f (hashBodyL p one naught claim N)) σ0)
        (runV E I (.part f (hashBodyL p one naught claim N) :: colsL p (N + 24 * p.n)) σ0)) ∧
      (p.cols.isSome = false →
        runV E I (.part f (hashBodyL p one naught claim N) :: colsL p (N + 24 * p.n)) σ0 =
          Step.val E I (.part f (hashBodyL p one naught claim N)) σ0) := by
  have hv := hash_vals (flat_val1 E I) p one naught claim N dig σ0 _ hdig h1 h0 hc hcN hone hnaught hco hcn hroom hfit hk
    (val_part E I f _ σ0).symm
  refine ⟨hv, fun hcol => ?_, fun hcol => ?_⟩
  · rw [runV_eq, runS_cons]
    have hr : hashRooms p = p.n + 14 + bodyRooms p := rfl
    exact cols_vals (flat_val E I) p hcol dig _ _ _ hv.digest (by unfold Room; unfold Room at hc; omega) hfit rfl
  · rw [runV_eq, runS_cons]
    unfold colsL
    rw [if_neg (by simp [hcol])]
    rfl

#assert_std_axioms SolanaLift.LastProof.hash_section SolanaLift.LastProof.hash_vals SolanaLift.LastProof.cols_vals
  SolanaLift.LastProof.hashPart_run SolanaLift.LastProof.body_makes SolanaLift.LastProof.HashSpec.run_val
  SolanaLift.LastProof.HashSpec.form_makes SolanaLift.LastProof.HashSpec.form_value SolanaLift.LastProof.HashSpec.pubs_makes
  SolanaLift.LastProof.HashSpec.pubs_value SolanaLift.LastProof.HashSpec.scRun_sentD

end SolanaLift.LastProof
