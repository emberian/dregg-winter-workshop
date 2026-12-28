-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.UnifiedSchedC
import Dsig.Verifier.UnifiedCOrder

/-! # The replay of a child's unified argument follows the compiled verifier

`Dsig.Sheetpan.UnifiedSchedC.run` is the program `dsig-sheetpan` runs to replay a cycle child's unified argument into
the slots of its segment. Here it is run at a model instance whose token is the list of its steps (`events`), and its
steps are read as transcript calls (`kinds`: a step that absorbs `n` values is `n` values received, a draw is one
challenge, a kept slot is none).

* `kinds_events`: the calls of the replay, in closed form.
* `kinds_run`: for statement words `w` of a spec with word and extension regions, an FFT-GKR argument, a transcript and
  a squeeze part (what `record_dynamic` requires of a child), the calls of the replay at the sizes `dynK` reads from `w`
  are `Dsig.Verifier.UnifiedCOrder.order w`: the calls of the compiled verifier `Dsig.Verifier.UnifiedC.dynK` itself.
  So the `k`-th value the replay absorbs is the `k`-th value `dynK` receives and the `j`-th challenge it draws is
  `dynK`'s `j`-th, which `Dsig.Verifier.UnifiedCDynK.dynK_eq` makes `UnifiedDyn.dyn`'s `ch j`.

What this does not say: which slot each step names (the layout is `run`'s own, and the rows that read the slots are
the pieces `standard_unified.rs` installs at the same lanes), and that Rust passes `run` the sizes of the child's spec. -/
namespace Dsig.Sheetpan.UnifiedSched

open Dsig.Sheetpan.UnifiedSchedC
open Dsig.Verifier.UnifiedCOrder (order closed order_eq queryDraws Rec flatMap_const flatten_single)
open Dsig.Verifier.UnifiedC (maxOuterK)

set_option autoImplicit false

/-- One step of the replay. -/
structure Ev where
  kind : UInt64
  tag : UInt64
  slot : UInt64
  n : UInt64
  deriving Repr, DecidableEq, Inhabited

/-- The model instance: the token is the list of steps so far. -/
instance model : Ops (List Ev) := ⟨fun t kind tag slot n => t ++ [⟨kind, tag, slot, n⟩]⟩

/-- The steps of the replay, in order. -/
def events (m kw kbe d bb nl ts tln tr tl tp bv : UInt64) : List Ev :=
  run (T := List Ev) [] m kw kbe d bb nl ts tln tr tl tp bv

/-- A step as transcript calls: `false` for a value received, `true` for a challenge drawn. -/
def kindOf (e : Ev) : List Bool :=
  if e.kind = 0 then List.replicate e.n.toNat false else if e.kind = 1 then [true] else []

def kinds (es : List Ev) : List Bool := es.flatMap kindOf

theorem kinds_append (a b : List Ev) : kinds (a ++ b) = kinds a ++ kinds b := List.flatMap_append

/-! ## Loops -/

theorem loop_from {α : Type} (n : UInt64) (f : α → UInt64 → α) (i : UInt64) (acc : α) :
    loop n f i acc =
      (List.range' i.toNat (n.toNat - i.toNat)).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  induction i, acc using loop.induct n f with
  | case1 i acc h ih =>
    rw [loop, dite_eq_left_of_eq_true (eq_true h), ih]
    have h' : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.1 h
    have hn : n.toNat < 2 ^ 64 := n.toNat_lt
    have hi : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [hi, show n.toNat - i.toNat = (n.toNat - (i.toNat + 1)) + 1 by omega, List.range'_succ]
    simp [UInt64.ofNat_toNat]
  | case2 i acc h =>
    rw [loop, dite_eq_right_of_eq_false (eq_false h)]
    have : n.toNat ≤ i.toNat := by
      have := mt UInt64.lt_iff_toNat_lt.2 h; omega
    simp [show n.toNat - i.toNat = 0 by omega]

theorem loop_eq {α : Type} (n : UInt64) (f : α → UInt64 → α) (acc : α) :
    loop n f 0 acc = (List.range n.toNat).foldl (fun a k => f a (UInt64.ofNat k)) acc := by
  rw [loop_from]; simp [List.range_eq_range']

/-- A loop whose body adds the calls `c i` at index `i` adds them in order. -/
theorem kinds_loop (n : UInt64) (f : List Ev → UInt64 → List Ev) (c : UInt64 → List Bool)
    (h : ∀ t i, kinds (f t i) = kinds t ++ c i) (t : List Ev) :
    kinds (loop n f 0 t) = kinds t ++ (List.range n.toNat).flatMap fun k => c (UInt64.ofNat k) := by
  rw [loop_eq]
  generalize n.toNat = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append]
    simp [h, ih, List.flatMap_append, List.append_assoc]

/-! ## The steps -/

theorem kinds_absorb (t : List Ev) (g s n : UInt64) :
    kinds (absorb t g s n) = kinds t ++ List.replicate n.toNat false := by
  simp [absorb, Ops.step, kinds, kindOf]

theorem kinds_draw (t : List Ev) (g s : UInt64) : kinds (draw t g s) = kinds t ++ [true] := by
  simp [draw, Ops.step, kinds, kindOf]

theorem kinds_keep (t : List Ev) (g s : UInt64) : kinds (keep t g s) = kinds t := by
  simp [keep, Ops.step, kinds, kindOf]

theorem kinds_draws (t : List Ev) (g b n : UInt64) :
    kinds (draws t g b n) = kinds t ++ List.replicate n.toNat true := by
  unfold draws
  rw [kinds_loop n _ (fun _ => [true]) (fun t i => kinds_draw t g (b + i)), flatMap_const, flatten_single]

theorem kinds_msgs (t : List Ev) (g b c n : UInt64) :
    kinds (msgs t g b c n) = kinds t ++ (List.replicate n.toNat (List.replicate c.toNat false)).flatten := by
  unfold msgs
  rw [kinds_loop n _ (fun _ => List.replicate c.toNat false) (fun t i => kinds_absorb t g (b + c * i) c), flatMap_const]

theorem kinds_rounds (t : List Ev) (mt rt s c n : UInt64) :
    kinds (rounds t mt rt s c n) = kinds t ++ Dsig.Verifier.UnifiedCOrder.rounds c.toNat n.toNat := by
  unfold rounds
  rw [kinds_loop n _ (fun _ => List.replicate c.toNat false ++ [true]) (fun t i => by
    rw [kinds_draw, kinds_absorb, List.append_assoc]), flatMap_const]
  rfl

theorem kinds_fftLayer (d f : UInt64) (t : List Ev) (l : UInt64) :
    kinds (fftLayer d f t l) =
      kinds t ++ (Dsig.Verifier.UnifiedCOrder.rounds 4 (d - 2 * l - 2).toNat ++ List.replicate 4 false ++ [true, true]) := by
  unfold fftLayer
  simp only [kinds_draws, kinds_absorb, kinds_rounds]
  simp [List.append_assoc]

/-- **The calls of the replay.** -/
theorem kinds_events (m kw kbe d bb nl ts tln tr tl tp bv : UInt64) :
    kinds (events m kw kbe d bb nl ts tln tr tl tp bv) =
      List.replicate m.toNat true ++ [true] ++ Dsig.Verifier.UnifiedCOrder.rounds 3 m.toNat ++
        (List.replicate kw.toNat (List.replicate 3 false)).flatten ++
        (List.replicate kbe.toNat (List.replicate 3 false)).flatten ++
        List.replicate d.toNat true ++ List.replicate bb.toNat true ++ [false] ++
        ((List.range nl.toNat).flatMap fun l =>
          Dsig.Verifier.UnifiedCOrder.rounds 4 (d - 2 * UInt64.ofNat l - 2).toNat ++ List.replicate 4 false ++
            [true, true]) ++
        [true, true, true] ++ List.replicate 9 true ++ List.replicate ts.toNat true ++
        List.replicate tln.toNat true ++ List.replicate 6 true ++ List.replicate tr.toNat true ++
        List.replicate tl.toNat true ++ List.replicate tp.toNat true ++ [true, true, true, true, true] ++
        Dsig.Verifier.UnifiedCOrder.rounds 2 bv.toNat ++ [false] := by
  unfold events run
  simp only [kinds_absorb, kinds_draw, kinds_keep, kinds_draws, kinds_msgs, kinds_rounds,
    kinds_loop nl _ _ (fun t l => kinds_fftLayer d _ t l)]
  simp [kinds, List.append_assoc]

theorem rep_add (a b : Nat) (x : Bool) : List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ, List.cons_append, ih, show a + 1 + b = (a + b) + 1 by omega, List.replicate_succ]

theorem rep3 (n : Nat) : (List.replicate n (List.replicate 3 false)).flatten = List.replicate (3 * n) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, rep_add]
    congr 1
    omega

/-- **The replay's calls are the compiled verifier's.** `w` are the statement words `dynK` reads
    (`Dsig.Verifier.UnifiedC`, "The statement's words"): word and extension regions (`hw`, `he`), tails of nine bit draws
    and `ts` slot and `tln` lane draws (`h3`), a transcript, a squeeze and an FFT-GKR part (`h14`, `h15`, `h16`), and
    sizes below `2 ^ 16` as `wordsOkK` requires (`hb`, `hm`, `hts`, `htln`). The replay at the sizes `dynK` computes
    from `w` makes `dynK`'s transcript calls in `dynK`'s order. -/
theorem kinds_run (w : UInt64 → UInt64) (ts tln : UInt64) (hw : w 0 ≠ 0) (he : w 1 ≠ 0) (h3 : w 3 = 9 + ts + tln)
    (h14 : w 14 = 1) (h15 : w 15 = 1) (h16 : w 16 = 1) (hb : ∀ i, (w i).toNat < 65536)
    (hm : (maxOuterK (Rec w) (w 0 + w 1)).toNat < 65536) (hts : ts.toNat < 65536) (htln : tln.toNat < 65536) :
    kinds (events (Dsig.Verifier.UnifiedC.maxOuterK (Rec w) (w 0 + w 1)) (w 0) (w 1) (w 9 + w 10) (w 11) (w 9 / 2) ts tln
      (w 4) (w 5) (w 6) (w 2)) = order w := by
  have b0 := hb 0; have b1 := hb 1; have b4 := hb 4; have b5 := hb 5; have b6 := hb 6
  have b9 := hb 9; have b10 := hb 10; have b11 := hb 11
  have n0 : (w 0).toNat ≠ 0 := fun h => hw (UInt64.toNat_inj.1 h)
  have n1 : (w 1).toNat ≠ 0 := fun h => he (UInt64.toNat_inj.1 h)
  have hk : (w 0 + w 1 == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg UInt64.toNat h
    simp [UInt64.toNat_add] at this
    omega
  have e1 : (Dsig.Verifier.UnifiedC.maxOuterK (Rec w) (w 0 + w 1) + 1).toNat =
      (Dsig.Verifier.UnifiedC.maxOuterK (Rec w) (w 0 + w 1)).toNat + 1 := by
    simp [UInt64.toNat_add]; omega
  have e2 : (3 * (w 0 + w 1)).toNat = 3 * (w 0).toNat + 3 * (w 1).toNat := by
    simp [UInt64.toNat_add, UInt64.toNat_mul]; omega
  have e3 : (w 9 + w 10 + w 11).toNat = (w 9 + w 10).toNat + (w 11).toNat := by
    simp [UInt64.toNat_add]; omega
  have e4 : (queryDraws w).toNat = 3 + (9 + (ts.toNat + (tln.toNat + (6 + ((w 4).toNat + ((w 5).toNat + ((w 6).toNat + 5))))))) := by
    have c0 : (w 0 == 0) = false := by rw [beq_eq_false_iff_ne]; exact hw
    have c1 : (w 1 == 0) = false := by rw [beq_eq_false_iff_ne]; exact he
    simp [queryDraws, c0, c1, h3, h14, h15, UInt64.toNat_add]
    omega
  rw [kinds_events, order_eq]
  have c16 : (w 16 == 0) = false := by rw [h16]; decide
  simp only [closed, hk, c16, Bool.false_eq_true, if_false, e1, e2, e3, e4, rep3, ← rep_add, List.append_assoc]
  rfl

#assert_std_axioms kinds_events kinds_run

end Dsig.Sheetpan.UnifiedSched
