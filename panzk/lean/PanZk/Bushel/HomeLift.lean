import PanZk.Bushel.ClassCell
import PanZk.Bushel.Relocate
import PanZk.Bushel.VoiceCell
import PanZk.Bushel.CapCell

/-!
# A class of the kit moved into a home layout

A registration of the recursive cycle has one step program, so classes whose cells are joined to
each other have to be operations of one program: a home. Every cell of a home has the same
layout: `N` argument words, then one class word, `K` state words and `R` result words. A class
`X` uses the first `k` state words after the class word, and its operations are named by the
home tag `X * 256 + op`.

`Lift cl H` moves a class `cl` of the kit into a home `H` without touching the class's program:
each arm of `cl.parms` is renamed by the layout map `lay` (`PanZk.Bushel.Relocate`) and becomes
an arm of the home (`Lift.arm`) that

* binds the class's own tag, the home tag less `X * 256`, where the class read argument `0`;
* checks first that the cell is of class `X` (an arm that opens a cell also takes a vacant cell,
  class word `0`), refusing with the home's code `miss` otherwise;
* then makes the class's checks and runs the class's body at the home's slots;
* in an arm that opens a cell, writes the class word `X` when the call is accepted.

`Lift.run`: on any home call whose tag names the arm and any home state, the moved arm commits
`Lift.cells` of the class's own step (`Class.stepOf`) on the class's view of the call and the
state, when the cell is of class `X` (or vacant, for an opening arm); and the home's refusal
with `miss`, which leaves the state as it was, on a cell of another class. Nothing about the
class is evaluated again: the proof is the class's own `run`, the relocation theorem and the
layout facts. `Lift.run_view` reads it on a home state that is `X`, the class's state words and
zeros. `Lift.arm_wf`, `Lift.arm_maxLoop` and `Lift.arm_ticks` are what the home's `Class.ok` and
`Class.ticks` need of each moved arm: it passes the scope check at the home's starting depth, and
its loops and ticks are the class arm's.

Not established here: the home itself as one `Kit.Class` over the concatenated table of moved
arms. That needs the home's call, state and result types with their word maps, a `dispatch_run`
over the union from `Lift.run` (home tags distinct across classes: distinct `X`, tags below
`256`), the home's `Arm`s whose step on a cell of class `X` is the class's step on its view, and
`ok` from `arm_wf` with the dispatch's tag tests.

`voiceLift` and `capLift` instantiate it for the voice and the capability in one home of 38
argument words, 36 state words and 4 result words.
-/

namespace PanZk.Bushel.Kit

open PanZk.Bushel
open PanZk.Pancake (boolWord wordCmp Word)

set_option autoImplicit false

/-! ## A home layout -/

/-- A home: `N` argument words, one class word, `K` state words and `R` result words, the
first of which is the refusal code. -/
structure Home where
  N : Nat
  K : Nat
  R : Nat
  base : W
  n_pos : 1 ≤ N
  r_pos : 1 ≤ R

/-- The first `m` words of a list, zero past its end. -/
def fit (m : Nat) (l : List W) : List W := (List.range m).map fun i => l.getD i 0

theorem fit_eq (l : List W) (m : Nat) (h : l.length = m) : fit m l = l := by
  subst h
  apply List.ext_getElem (by simp [fit])
  intro i h1 h2
  simp [fit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

namespace Home

variable (H : Home)

def sg : ProgSig := ⟨H.N, 1 + H.K + H.R, H.base⟩

/-- The home's refusal code: home result `0`. -/
def why : Nat := H.N + 1 + H.K

/-- The environment of a home call `a` on a home state `hs` (the class word and the state
words): the call words, the state, zero results, the accept flag. -/
def env (a hs : List W) : List W := opEnv (fit H.N a) (fit (1 + H.K) hs ++ List.replicate H.R 0)

/-- The home cells of a refusal with code `y`: the state as it was, and `y` as the refusal
code. -/
def refuse (hs : List W) (y : W) : List W := fit (1 + H.K) hs ++ (List.replicate H.R 0).set 0 y

theorem env_eq (a hs : List W) (ha : a.length = H.N) (hhs : hs.length = 1 + H.K) :
    H.env a hs = opEnv a (hs ++ List.replicate H.R 0) := by
  rw [env, fit_eq a _ ha, fit_eq hs _ hhs]

theorem cellsOf_opEnv (sg : ProgSig) (a c : List W) (ha : a.length = sg.nargs)
    (hc : c.length = sg.ncells) : cellsOf sg (opEnv a c) = c := by
  apply List.ext_getElem (by simp [cellsOf, hc])
  intro j h1 h2
  simp only [cellsOf, List.getElem_map, List.getElem_range]
  rw [getD_opEnv, ha, ite_eq_right (by omega), ite_eq_left (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- The home's two sides, with its refusal code as the reason. -/
def shape : Shape (List W) (List W) (List W) W where
  sg := H.sg
  why := H.why
  code := id
  env := H.env
  cells := id
  refuse := H.refuse
  tag a := a.getD 0 0
  tag_env a hs := by
    have np := H.n_pos
    rw [env, getD_opEnv]
    simp only [fit, List.length_map, List.length_range]
    rw [ite_eq_left (by omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range np]
    rfl
  refuse_cells a hs y := by
    have hr := H.r_pos
    have e : (H.env a hs).set H.why y =
        opEnv (fit H.N a) (fit (1 + H.K) hs ++ (List.replicate H.R 0).set 0 y) := by
      simp only [env, opEnv, why]
      rw [List.append_assoc, List.set_append_right _ _ (by simp [fit]; omega),
        List.set_append_left _ _ (by simp [fit]; omega),
        List.set_append_right _ _ (by simp [fit]; omega)]
      simp only [fit, List.length_map, List.length_range]
      rw [show H.N + 1 + H.K - H.N - (1 + H.K) = 0 by omega]
      simp only [List.append_assoc]
    show cellsOf H.sg ((H.env a hs).set H.why y) = H.refuse hs y
    rw [e, cellsOf_opEnv]
    · rfl
    · simp [fit, sg]
    · simp [fit, sg] <;> omega

end Home

/-! ## Facts about programs the lift needs -/

variable {ρ : Nat → Nat}

def G.rename (ρ : Nat → Nat) : G → G
  | .cmp c a b => .cmp c (a.rename ρ) (b.rename ρ)
  | .and a b => .and (a.rename ρ) (b.rename ρ)
  | .or a b => .or (a.rename ρ) (b.rename ρ)

theorem G.exp_rename : ∀ g : G, (g.rename ρ).exp = g.exp.rename ρ
  | .cmp _ _ _ => rfl
  | .and a b => by
    show BExp.op _ (a.rename ρ).exp (b.rename ρ).exp = _
    rw [G.exp_rename a, G.exp_rename b]; rfl
  | .or a b => by
    show BExp.op _ (a.rename ρ).exp (b.rename ρ).exp = _
    rw [G.exp_rename a, G.exp_rename b]; rfl

theorem binds_rename (ls : List BExp) (k : BushelProg) :
    (binds ls k).rename ρ = binds (ls.map (·.rename ρ)) (k.rename ρ) := by
  induction ls with
  | nil => rfl
  | cons x r ih => simp only [binds, BushelProg.rename, List.map_cons, ih]

theorem BBody.sets_rename : ∀ b : BBody, (b.rename ρ).sets = b.sets.map ρ
  | .skip | .tick => rfl
  | .set _ _ => rfl
  | .seq a b => by
    simp only [BBody.rename, BBody.sets, BBody.sets_rename a, BBody.sets_rename b, List.map_append]
  | .letE _ b => by simp only [BBody.rename, BBody.sets, BBody.sets_rename b]
  | .ite _ t f => by
    simp only [BBody.rename, BBody.sets, BBody.sets_rename t, BBody.sets_rename f, List.map_append]
  | .forRange _ b => by simp only [BBody.rename, BBody.sets, BBody.sets_rename b]

theorem bound_length (ls : List BExp) (e : List W) : (bound ls e).length = e.length + ls.length := by
  induction ls generalizing e with
  | nil => rfl
  | cons x r ih =>
    simp only [bound, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem bound_getD (ls : List BExp) (e : List W) (i : Nat) (h : i < e.length) :
    (bound ls e).getD i 0 = e.getD i 0 := by
  induction ls generalizing e with
  | nil => rfl
  | cons x r ih =>
    simp only [bound]
    rw [ih _ (by simp; omega), getD_lt _ _ _ _ h]

theorem cellsOf_append (sg : ProgSig) (e x : List W) (h : sg.nargs + sg.ncells ≤ e.length) :
    cellsOf sg (e ++ x) = cellsOf sg e :=
  List.map_congr_left fun j hj => getD_lt _ _ _ _ (by have := List.mem_range.mp hj; omega)

theorem bound_cells (sg : ProgSig) (ls : List BExp) (e : List W) (h : sg.nargs + sg.ncells ≤ e.length) :
    cellsOf sg (bound ls e) = cellsOf sg e :=
  List.map_congr_left fun j hj => bound_getD _ _ _ (by have := List.mem_range.mp hj; omega)

/-- **The dispatch runs the first arm of its tag**: on an environment whose slot `0` is an arm's
tag, the dispatch of a table in which no earlier arm has that tag runs that arm. -/
theorem dispatch_first {C S R Y : Type} (K : Shape C S R Y) (pa : PArm Y) (post : List (PArm Y))
    (e : List W) (he : e.getD 0 0 = BitVec.ofNat 64 pa.tag) :
    ∀ pre : List (PArm Y), (∀ q ∈ pre, (BitVec.ofNat 64 q.tag : W) ≠ BitVec.ofNat 64 pa.tag) →
      (dispatch K (pre ++ pa :: post)).run K.sg e = (pa.prog K).run K.sg e
  | [], _ => by
    show (if boolWord (e.getD 0 0 == BitVec.ofNat 64 pa.tag) = 0 then _ else _) = _
    rw [he, beq_self_eq_true]
    exact ite_eq_right (by decide)
  | q :: pre, hq => by
    show (if boolWord (e.getD 0 0 == BitVec.ofNat 64 q.tag) = 0 then _ else _) = _
    have ne := hq q (List.mem_cons_self ..)
    have f : (e.getD 0 0 == BitVec.ofNat 64 q.tag) = false := by
      rw [he]; simp [Ne.symm ne]
    have z : boolWord false = 0 := rfl
    rw [f, z, ite_eq_left rfl]
    exact dispatch_first K pa post e he pre fun q' m => hq q' (List.mem_cons_of_mem _ m)

theorem cellsOf_getD (sg : ProgSig) (l : List W) (j : Nat) (h : j < sg.ncells) :
    (cellsOf sg l).getD j 0 = l.getD (sg.nargs + j) 0 := by
  simp [cellsOf, List.getD_eq_getElem?_getD, h]

/-- `cellsOf` at the home's signature of an environment with the class word assigned: the
cells with cell `0` assigned. -/
theorem cellsOf_set0 (sg : ProgSig) (l : List W) (x : W) (h : sg.nargs < l.length) :
    cellsOf sg (l.set sg.nargs x) = (cellsOf sg l).set 0 x := by
  apply List.ext_getElem (by simp [cellsOf])
  intro j h1 h2
  rw [List.getElem_set]
  simp only [cellsOf, List.getElem_map, List.getElem_range]
  rw [getD_set_eq]
  by_cases z : j = 0
  · subst z
    simp [h]
  · rw [ite_eq_right (by omega), ite_eq_right (Ne.symm z)]

/-- **An arm that also writes cell `0` on acceptance.** With refusal codes that are never `0`
and a body that leaves the refusal code at `0`, appending "cell `0` := `x`" to an arm's body
writes `x` into cell `0` exactly of the committed cells whose refusal code is `0`. -/
theorem guards_set0 {C S R Y : Type} (K : Shape C S R Y) (b : BBody) (x : W) (e : List W)
    (hb : K.why ∉ b.sets) (hz : e.getD K.why 0 = 0)
    (hlt : K.sg.nargs < e.length) (hw : K.sg.nargs < K.why) (hc : K.why < K.sg.nargs + K.sg.ncells)
    (hwl : K.why < e.length) :
    ∀ gs : List (G × Y), (∀ g ∈ gs, K.code g.2 ≠ 0) →
      ((guards K gs (.block (.seq b (.set K.sg.nargs (.const x))) .accept)).run K.sg e).1 =
        ((guards K gs (.block b .accept)).run K.sg e).1.map fun cs =>
          if cs.getD (K.why - K.sg.nargs) 0 = 0 then cs.set 0 x else cs
  | [], _ => by
    show some (cellsOf K.sg ((b.run e).1.set K.sg.nargs x)) =
      some (if (cellsOf K.sg (b.run e).1).getD (K.why - K.sg.nargs) 0 = 0
        then (cellsOf K.sg (b.run e).1).set 0 x else cellsOf K.sg (b.run e).1)
    have w0 : (cellsOf K.sg (b.run e).1).getD (K.why - K.sg.nargs) 0 = 0 := by
      rw [cellsOf_getD _ _ _ (by omega), show K.sg.nargs + (K.why - K.sg.nargs) = K.why by omega,
        BBody.run_unset b e K.why hb hwl, hz]
    rw [w0, ite_eq_left rfl, cellsOf_set0 _ _ _ (by rw [BBody.run_length]; exact hlt)]
  | g :: gs, hcode => by
    show (if g.1.exp.eval e = 0 then (refuseP K g.2).run K.sg e else _).1 =
      (if g.1.exp.eval e = 0 then (refuseP K g.2).run K.sg e else _).1.map _
    by_cases h : g.1.exp.eval e = 0
    · rw [ite_eq_left h, ite_eq_left h]
      show some _ = Option.map _ (some (cellsOf K.sg (e.set K.why (K.code g.2))))
      simp only [Option.map_some]
      have : (cellsOf K.sg (e.set K.why (K.code g.2))).getD (K.why - K.sg.nargs) 0 = K.code g.2 := by
        rw [cellsOf_getD _ _ _ (by omega), show K.sg.nargs + (K.why - K.sg.nargs) = K.why by omega,
          getD_set_eq]
        simp [hwl]
      rw [this, ite_eq_right (hcode g (List.mem_cons_self ..))]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
      exact guards_set0 K b x e hb hz hlt hw hc hwl gs fun g' m => hcode g' (List.mem_cons_of_mem _ m)

/-! ## Moving a class into a home -/

/-- **A class moved into a home.** `X` is the class word, `π` places the class's result words
among the home's, `opens` names the tags of the arms that open a cell, and `miss` is the code
of the home's refusal of a call on a cell of another class. Each field is a fact about the
class's own small syntax or numbers, decided where the lift is made: `fits` and `why_at` (the
class's refusal code lands on the home's) by `decide`, `tags_lt` and `tags` by `decide` on the
arm tags, `codes` by the class's lemma that no reason has code `0`, `open_why` (an opening arm's
body leaves the refusal code alone) by `decide` on the body syntax. -/
structure Lift {C S R Y : Type} (cl : Class C S R Y) (H : Home) where
  X : Nat
  π : Nat → Nat
  opens : Nat → Bool
  miss : W
  fits : LayFit cl.K.sg.nargs cl.k (cl.K.sg.ncells - cl.k) H.N H.K H.R π
    (H.N + 1 + H.K + H.R + 1) 1
  why_at : lay cl.K.sg.nargs cl.k (cl.K.sg.ncells - cl.k) H.N H.K H.R π
    (H.N + 1 + H.K + H.R + 1) 1 cl.K.why = H.why
  tags_lt : ∀ pa ∈ cl.parms, pa.tag < 256
  tags : (cl.parms.map (·.tag)).Nodup
  codes : ∀ y, cl.K.code y ≠ 0
  open_why : ∀ pa ∈ cl.parms, opens pa.tag = true → cl.K.why ∉ pa.body.sets

namespace Lift

variable {C S R Y : Type} {cl : Class C S R Y} {H : Home} (L : Lift cl H)

/-- The class's slots at the home's: `lay`, with argument `0` at the word the moved arm binds
first. -/
def slot : Nat → Nat :=
  lay cl.K.sg.nargs cl.k (cl.K.sg.ncells - cl.k) H.N H.K H.R L.π (H.N + 1 + H.K + H.R + 1) 1

/-- The class's tag: the home tag less `X * 256`. -/
def opE : BExp := .sub (.var 0) (.lit (L.X * 256))

/-- The cell is of class `X`, or, for an arm that opens a cell, vacant. -/
def clsG (opening : Bool) : G :=
  if opening then .or (G.eq (.var H.N) (.lit L.X)) (G.eq (.var H.N) (.lit 0))
  else G.eq (.var H.N) (.lit L.X)

/-- **The arm `pa` of the class, moved into the home.** -/
def arm (pa : PArm Y) : PArm W where
  tag := L.X * 256 + pa.tag
  lets := L.opE :: pa.lets.map (·.rename L.slot)
  gs := (L.clsG (L.opens pa.tag), L.miss) :: pa.gs.map fun g => (g.1.rename L.slot, cl.K.code g.2)
  body := if L.opens pa.tag then .seq (pa.body.rename L.slot) (.set H.N (.lit L.X))
    else pa.body.rename L.slot

/-- The class's view of a home call that names its operation `t`: argument `0` is `t`, the
others are the home call's. -/
def call (_L : Lift cl H) (t : Nat) (a : List W) : C := cl.ofWords fun i => if i = 0 then BitVec.ofNat 64 t else a.getD i 0

/-- The class's view of a home state: the `k` words after the class word. -/
def view (_L : Lift cl H) (hs : List W) : S := cl.ofCells fun j => hs.getD (1 + j) 0

/-- The home cells of a result `r` of the class on home state `hs`: the class's cells placed
(`place`), and the class word `X` when the result's refusal code is `0`. -/
def cells (hs : List W) (r : R) : List W :=
  let cs := place cl.k (cl.K.sg.ncells - cl.k) H.K H.R L.π hs (cl.K.cells r)
  if cs.getD (1 + H.K) 0 = 0 then cs.set 0 (BitVec.ofNat 64 L.X) else cs

theorem fits_slot : Fits L.slot (cl.K.sg.nargs + cl.k + (cl.K.sg.ncells - cl.k) + 1)
    (H.N + 1 + H.K + H.R + 1 + 1) := lay_fits L.fits

/-- Renaming an arm's program is the program of the renamed arm at the home's shape. -/
theorem prog_rename (pa : PArm Y) :
    (pa.prog cl.K).rename L.slot = binds (pa.lets.map (·.rename L.slot))
      (guards H.shape (pa.gs.map fun g => (g.1.rename L.slot, cl.K.code g.2))
        (.block (pa.body.rename L.slot) .accept)) := by
  unfold PArm.prog
  rw [binds_rename]
  congr 1
  induction pa.gs with
  | nil => rfl
  | cons g gs ih =>
    show BushelProg.ite (g.1.exp.rename L.slot) ((guards cl.K gs _).rename L.slot)
      (.block (.set (L.slot cl.K.why) (.const (cl.K.code g.2))) .accept) = _
    have w : L.slot cl.K.why = H.why := L.why_at
    rw [ih, w, ← G.exp_rename]
    rfl

include L in
/-- The arm `pa` of the class computes the class's step on every call that names it. -/
theorem parm_run (pa : PArm Y) (mem : pa ∈ cl.parms) (c : C) (s : S)
    (tag : cl.K.tag c = BitVec.ofNat 64 pa.tag) :
    ((pa.prog cl.K).run cl.K.sg (cl.K.env c s)).1 = (cl.stepOf c s).map cl.K.cells := by
  obtain ⟨pre, post, split⟩ := List.mem_iff_append.mp mem
  have nd := L.tags
  rw [split, List.map_append, List.nodup_append] at nd
  have hpre : ∀ q ∈ pre, (BitVec.ofNat 64 q.tag : W) ≠ BitVec.ofNat 64 pa.tag := by
    intro q mq e
    have lq := L.tags_lt q (by rw [split]; exact List.mem_append_left _ mq)
    have lp := L.tags_lt pa mem
    have : q.tag = pa.tag := by
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      omega
    exact nd.2.2 q.tag (List.mem_map_of_mem mq) pa.tag (by simp) this
  show _ = (step cl.K.tag cl.K.refuse cl.arms c s).map cl.K.cells
  rw [← cl.run c s, split, dispatch_first cl.K pa post _ (by rw [cl.K.tag_env, tag]) pre hpre]


theorem cellsOf_agree (sg : ProgSig) (l l' : List W)
    (h : ∀ i, i < sg.nargs + sg.ncells → l.getD i 0 = l'.getD i 0) : cellsOf sg l = cellsOf sg l' :=
  List.map_congr_left fun j hj => h _ (by have := List.mem_range.mp hj; omega)

theorem clsG_val (o : Bool) (e : List W) :
    (L.clsG o).val e =
      decide (e.getD H.N 0 = BitVec.ofNat 64 L.X ∨ (o = true ∧ e.getD H.N 0 = 0)) := by
  cases o <;> simp [clsG, G.val, G.eq, wordCmp, BExp.eval, Bool.beq_eq_decide_eq, Bool.decide_or]

theorem place_getD0 (k r K R : Nat) (π : Nat → Nat) (hs cs : List W) :
    (place k r K R π hs cs).getD 0 0 = hs.getD 0 0 := by
  simp only [place, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show 0 < 1 + K + R by omega)]
  simp

theorem set0_self (l : List W) (v : W) (h : l.getD 0 0 = v) (hl : 1 ≤ l.length) : l.set 0 v = l := by
  match l, hl with
  | x :: t, _ =>
    simp only [List.getD_cons_zero] at h
    subst h
    rfl

/-- **A moved arm computes the class's step at the home's slots.** For every home call `a` of
`N` words whose tag names the arm `pa` of the class (`X * 256 + pa.tag`) and every home state
`hs` (class word and `K` state words): when the class word is `X`, or `0` and `pa` opens a cell,
the moved arm commits the home cells (`Lift.cells`) of the class's own step on the class's view
of the call and the state; otherwise it commits the home's refusal with `miss`, which leaves the
state as it was.

Hypotheses: `mem`, `ha`, `hhs` and `tag` are the home's (its dispatch runs this arm only on a
call that names it, on a call of `N` words and a state of `1 + K`); the lift's fields are
discharged where the lift is made (see `Lift`). -/
theorem run (pa : PArm Y) (mem : pa ∈ cl.parms) (a hs : List W) (ha : a.length = H.N)
    (hhs : hs.length = 1 + H.K) (tag : a.getD 0 0 = BitVec.ofNat 64 (L.X * 256 + pa.tag)) :
    (((L.arm pa).prog H.shape).run H.sg (H.shape.env a hs)).1 =
      if hs.getD 0 0 = BitVec.ofNat 64 L.X ∨ (L.opens pa.tag = true ∧ hs.getD 0 0 = 0) then
        (cl.stepOf (L.call pa.tag a) (L.view hs)).map (L.cells hs)
      else some (H.refuse hs L.miss) := by
  have np := L.fits.n_pos
  have nl := L.fits.n_le
  have kl := L.fits.k_le
  have ck := cl.k_le
  have hr := H.r_pos
  -- the home's environment and the bound class tag
  have e0 : H.shape.env a hs = opEnv a (hs ++ List.replicate H.R 0) := H.env_eq a hs ha hhs
  have e0len : (opEnv a (hs ++ List.replicate H.R 0)).length = H.N + 1 + H.K + H.R + 1 := by
    simp [opEnv_length, ha, hhs]; omega
  have a0 : (opEnv a (hs ++ List.replicate H.R 0)).getD 0 0 = a.getD 0 0 := by
    rw [getD_opEnv, ha, ite_eq_left (by omega)]
  have op : L.opE.eval (opEnv a (hs ++ List.replicate H.R 0)) = BitVec.ofNat 64 pa.tag := by
    show (opEnv a (hs ++ List.replicate H.R 0)).getD 0 0 - BitVec.ofNat 64 (L.X * 256) = _
    rw [a0, tag, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  have unfoldArm : (((L.arm pa).prog H.shape).run H.sg (H.shape.env a hs)).1 =
      ((guards H.shape ((L.clsG (L.opens pa.tag), L.miss) ::
          pa.gs.map fun g => (g.1.rename L.slot, cl.K.code g.2)) (.block (L.arm pa).body .accept)).run
        H.sg (bound (pa.lets.map (·.rename L.slot))
          (opEnv a (hs ++ List.replicate H.R 0) ++ [BitVec.ofNat 64 pa.tag]))).1 := by
    rw [PArm.prog, binds_run]
    show ((guards H.shape ((L.clsG (L.opens pa.tag), L.miss) ::
        pa.gs.map fun g => (g.1.rename L.slot, cl.K.code g.2)) (.block (L.arm pa).body .accept)).run
      H.sg (bound (pa.lets.map (·.rename L.slot))
        (H.shape.env a hs ++ [L.opE.eval (H.shape.env a hs)]))).1 = _
    rw [e0, op]
  rw [unfoldArm]
  generalize hE1 : opEnv a (hs ++ List.replicate H.R 0) ++ [BitVec.ofNat 64 pa.tag] = E1
  -- the class's environment
  generalize hg : (fun i => if i = 0 then BitVec.ofNat 64 pa.tag else a.getD i 0) = g
  generalize hg' : (fun j => hs.getD (1 + j) 0) = g'
  have ec : cl.K.env (L.call pa.tag a) (L.view hs) =
      opEnv ((List.range cl.K.sg.nargs).map g)
        ((List.range cl.k).map g' ++ List.replicate (cl.K.sg.ncells - cl.k) 0) := by
    rw [cl.env_eq, call, view, cl.words_of, cl.cells_of, hg, hg']
    rfl
  have ctag : cl.K.tag (L.call pa.tag a) = BitVec.ofNat 64 pa.tag := by
    rw [← cl.K.tag_env _ (L.view hs), ec, getD_opEnv, List.length_map, List.length_range,
      ite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega), ← hg]
    rfl
  have agree : Agree L.slot (cl.K.env (L.call pa.tag a) (L.view hs)) E1 := by
    rw [ec, ← hE1]
    refine lay_agree L.fits _ _ a hs _ (by simp) (by simp) ha hhs (by simp) ?_ ?_ ?_
    · rw [getD_at _ _ _ _ _ e0len]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), ← hg]
      rfl
    · intro i i1 i2
      simp [← hg, List.getD_eq_getElem?_getD, i2]
      omega
    · intro j hj
      simp [← hg', List.getD_eq_getElem?_getD, hj]
  have fits : Fits L.slot (cl.K.env (L.call pa.tag a) (L.view hs)).length E1.length := by
    rw [ec, ← hE1]
    have h1 : (opEnv ((List.range cl.K.sg.nargs).map g)
        ((List.range cl.k).map g' ++ List.replicate (cl.K.sg.ncells - cl.k) 0)).length =
        cl.K.sg.nargs + cl.k + (cl.K.sg.ncells - cl.k) + 1 := by
      simp [opEnv_length]; omega
    have h2 : (opEnv a (hs ++ List.replicate H.R 0) ++ [BitVec.ofNat 64 pa.tag]).length =
        H.N + 1 + H.K + H.R + 1 + 1 := by
      rw [List.length_append, e0len]; rfl
    rw [h1, h2]
    exact L.fits_slot
  -- the class's arm, renamed, commits the placed cells of the class's step
  generalize hB : bound (pa.lets.map (·.rename L.slot)) E1 = B
  generalize hgs : pa.gs.map (fun g => (g.1.rename L.slot, cl.K.code g.2)) = gs'
  have placed : ((guards H.shape gs' (.block (pa.body.rename L.slot) .accept)).run H.sg B).1 =
      (cl.stepOf (L.call pa.tag a) (L.view hs)).map fun r =>
        place cl.k (cl.K.sg.ncells - cl.k) H.K H.R L.π hs (cl.K.cells r) := by
    have rel := (BushelProg.run_rename cl.K.sg H.sg (pa.prog cl.K) _ _ fits agree).1
    rw [L.parm_run pa mem _ _ ctag, L.prog_rename, binds_run, hB, hgs] at rel
    revert rel
    cases cl.stepOf (L.call pa.tag a) (L.view hs) with
    | none =>
      intro rel
      exact (Commits.none_iff rel).mp rfl
    | some res =>
      generalize ((guards H.shape gs' (.block (pa.body.rename L.slot) .accept)).run H.sg B).1 = o
      intro rel
      cases o with
      | none => exact rel.elim
      | some cs' =>
        obtain ⟨f, f', ag, off, c1, c2⟩ := rel
        rw [c2, Option.map_some, c1]
        rw [← hE1] at off
        have := lay_cells L.fits cl.K.sg.base H.base a hs _ f f' ha hhs ag off
        refine congrArg some (this.trans ?_)
        congr 1
        have kk : cl.k + (cl.K.sg.ncells - cl.k) = cl.K.sg.ncells := by omega
        show (List.range (cl.k + (cl.K.sg.ncells - cl.k))).map (fun j => f.getD (cl.K.sg.nargs + j) 0) =
          (List.range cl.K.sg.ncells).map _
        rw [kk]
  -- the moved arm: the bound tag, the class guard, then the renamed arm
  have e1len : E1.length = H.N + 1 + H.K + H.R + 1 + 1 := by
    rw [← hE1, List.length_append, e0len]; rfl
  have hN : B.getD H.N 0 = hs.getD 0 0 := by
    rw [← hB, bound_getD _ _ _ (by rw [e1len]; omega), ← hE1,
      getD_lt _ _ _ _ (by rw [e0len]; omega), getD_opEnv, ha, ite_eq_right (by omega),
      ite_eq_left (by rw [List.length_append, hhs, List.length_replicate]; omega), getD_app, hhs,
      ite_eq_left (by omega), Nat.sub_self]
  show (if (L.clsG (L.opens pa.tag)).exp.eval B = 0 then (refuseP H.shape L.miss).run H.sg B
    else (guards H.shape gs' _).run H.sg B).1 = _
  rw [G.eval_exp, clsG_val, hN]
  have e1len' : B.length = H.N + 1 + H.K + H.R + 1 + 1 + (pa.lets.map (·.rename L.slot)).length := by
    rw [← hB, bound_length, e1len]
  have same : ∀ i, i < H.N + 1 + H.K + H.R + 1 →
      B.getD i 0 = (opEnv a (hs ++ List.replicate H.R 0)).getD i 0 := by
    intro i hi
    rw [← hB, bound_getD _ _ _ (by rw [e1len]; omega), ← hE1, getD_lt _ _ _ _ (by rw [e0len]; omega)]
  by_cases hc : hs.getD 0 0 = BitVec.ofNat 64 L.X ∨ (L.opens pa.tag = true ∧ hs.getD 0 0 = 0)
  · rw [decide_eq_true hc, ite_eq_right (by decide), ite_eq_left hc]
    unfold arm
    cases hop : L.opens pa.tag with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [placed]
      have x : hs.getD 0 0 = BitVec.ofNat 64 L.X := by simpa [hop] using hc
      refine Option.map_congr fun r _ => ?_
      unfold cells
      simp only
      rw [set0_self _ _ (by rw [place_getD0, x])
        (by simp only [place, List.length_map, List.length_range]; omega)]
      exact (ite_self _).symm
    | true =>
      simp only [ite_true]
      have g0 := guards_set0 H.shape (pa.body.rename L.slot) (BitVec.ofNat 64 L.X) B ?_ ?_ ?_
        (by show H.N < H.N + 1 + H.K; omega) (by show H.N + 1 + H.K < H.N + (1 + H.K + H.R); omega)
        ?_ gs' ?_
      · refine g0.trans ?_
        refine (congrArg (Option.map _) placed).trans ?_
        have wk : H.shape.why - H.shape.sg.nargs = 1 + H.K := show H.N + 1 + H.K - H.N = 1 + H.K by omega
        rw [Option.map_map, wk]
        rfl
      · rw [BBody.sets_rename]
        intro m
        obtain ⟨v, hv, e⟩ := List.mem_map.mp m
        have w : L.slot cl.K.why = H.why := L.why_at
        have := L.fits_slot.inj _ _ (e.trans w.symm)
        exact L.open_why pa mem hop (this ▸ hv)
      · show B.getD (H.N + 1 + H.K) 0 = 0
        rw [same _ (by omega), getD_opEnv, ha, ite_eq_right (by omega),
          ite_eq_left (by rw [List.length_append, hhs, List.length_replicate]; omega), getD_app, hhs,
          ite_eq_right (by omega), getD_zeros]
      · show H.N < B.length
        rw [e1len']; omega
      · show H.N + 1 + H.K < B.length
        rw [e1len']; omega
      · rw [← hgs]
        intro g m
        obtain ⟨g0, _, rfl⟩ := List.mem_map.mp m
        exact L.codes g0.2
  · rw [decide_eq_false hc]
    have z : boolWord false = 0 := rfl
    rw [z, ite_eq_left rfl, ite_eq_right hc]
    show some (cellsOf H.sg (B.set H.why L.miss)) = _
    have rc : cellsOf H.sg ((opEnv a (hs ++ List.replicate H.R 0)).set H.why L.miss) =
        H.refuse hs L.miss := by
      rw [← e0]
      exact H.shape.refuse_cells a hs L.miss
    rw [← rc]
    congr 1
    refine cellsOf_agree _ _ _ fun i hi => ?_
    have hi' : i < H.N + 1 + H.K + H.R + 1 := by simp only [Home.sg] at hi; omega
    rw [getD_set_eq, getD_set_eq, e1len', e0len, same i hi']
    by_cases w : H.why = i
    · have : H.N + 1 + H.K = i := w
      simp only [w, true_and]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · simp only [w, false_and, ite_false]

/-- **On a home state of class `X`**: a home state that is `X`, the class's state words of `s`
and zeros, read through the class's view, is `s`; the moved arm commits the home cells of the
class's step on `s`. -/
theorem run_view (pa : PArm Y) (mem : pa ∈ cl.parms) (a : List W) (s : S) (ha : a.length = H.N)
    (tag : a.getD 0 0 = BitVec.ofNat 64 (L.X * 256 + pa.tag)) :
    (((L.arm pa).prog H.shape).run H.sg
        (H.shape.env a (BitVec.ofNat 64 L.X :: cl.cells s ++ List.replicate (H.K - cl.k) 0))).1 =
      (cl.stepOf (L.call pa.tag a) s).map
        (L.cells (BitVec.ofNat 64 L.X :: cl.cells s ++ List.replicate (H.K - cl.k) 0)) := by
  have kl := L.fits.k_le
  have hhs : (BitVec.ofNat 64 L.X :: cl.cells s ++ List.replicate (H.K - cl.k) 0).length =
      1 + H.K := by
    simp [cl.cells_len]; omega
  rw [L.run pa mem a _ ha hhs tag, ite_eq_left (.inl (by simp))]
  have v : L.view (BitVec.ofNat 64 L.X :: cl.cells s ++ List.replicate (H.K - cl.k) 0) = s := by
    apply cl.cells_inj
    rw [view, cl.cells_of]
    apply List.ext_getElem (by simp [cl.cells_len])
    intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, List.cons_append, List.getD_eq_getElem?_getD]
    rw [show 1 + j = j + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by rw [cl.cells_len]; simpa using h1), List.getElem?_eq_getElem h2]
    rfl
  rw [v]

end Lift

/-! ## The compiler's check and the clock of a moved arm

What the home's `Class.ok` and `Class.ticks` need of each moved arm: it passes the scope check at
the home's starting depth, its loops are the class arm's, and it takes the ticks the class arm
takes. -/

theorem binds_maxTicks (ls : List BExp) (k : BushelProg) : (binds ls k).maxTicks = k.maxTicks := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem binds_maxLoop (ls : List BExp) (k : BushelProg) : (binds ls k).maxLoop = k.maxLoop := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem guards_maxTicks {C S R Y : Type} (K : Shape C S R Y) (k : BushelProg) :
    ∀ gs : List (G × Y), (guards K gs k).maxTicks = k.maxTicks
  | [] => rfl
  | _ :: gs => by
    show max (guards K gs k).maxTicks (0 + 0) = _
    rw [guards_maxTicks K k gs, Nat.add_zero, Nat.max_zero]

theorem guards_maxLoop {C S R Y : Type} (K : Shape C S R Y) (k : BushelProg) :
    ∀ gs : List (G × Y), (guards K gs k).maxLoop = k.maxLoop
  | [] => rfl
  | _ :: gs => by
    show max (guards K gs k).maxLoop (max 0 0) = _
    rw [guards_maxLoop K k gs, Nat.max_self, Nat.max_zero]

/-- An arm's program takes the ticks of its body. -/
theorem PArm.prog_maxTicks {C S R Y : Type} (K : Shape C S R Y) (pa : PArm Y) :
    (pa.prog K).maxTicks = pa.body.maxTicks := by
  unfold PArm.prog
  rw [binds_maxTicks, guards_maxTicks]
  exact Nat.add_zero _

theorem PArm.prog_maxLoop {C S R Y : Type} (K : Shape C S R Y) (pa : PArm Y) :
    (pa.prog K).maxLoop = pa.body.maxLoop := by
  unfold PArm.prog
  rw [binds_maxLoop, guards_maxLoop]
  exact Nat.max_zero _

theorem dispatch_maxTicks_mem {C S R Y : Type} (K : Shape C S R Y) :
    ∀ (pas : List (PArm Y)) (pa : PArm Y), pa ∈ pas → (pa.prog K).maxTicks ≤ (dispatch K pas).maxTicks
  | [], _, m => absurd m List.not_mem_nil
  | q :: r, pa, m => by
    show _ ≤ max (q.prog K).maxTicks (dispatch K r).maxTicks
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (dispatch_maxTicks_mem K r pa m) (Nat.le_max_right _ _)

theorem dispatch_wf_mem {C S R Y : Type} (K : Shape C S R Y) (sg : ProgSig) (d : Nat) :
    ∀ (pas : List (PArm Y)) (pa : PArm Y), pa ∈ pas → (dispatch K pas).wf sg d = true →
      (pa.prog K).wf sg d = true
  | [], _, m, _ => absurd m List.not_mem_nil
  | q :: r, pa, m, hw => by
    have hw' : (BExp.cmp .Equal (.var 0) (.lit q.tag)).wf d = true ∧
        ((q.prog K).wf sg d = true ∧ (dispatch K r).wf sg d = true) := by
      simpa only [dispatch, BushelProg.wf, Bool.and_eq_true] using hw
    rcases List.mem_cons.mp m with rfl | m
    · exact hw'.2.1
    · exact dispatch_wf_mem K sg d r pa m hw'.2.2

theorem binds_wf (sg : ProgSig) (k k' : BushelProg) :
    ∀ (ls : List BExp) (d : Nat), (binds ls k).wf sg d = true →
      (k.wf sg (d + ls.length) = true → k'.wf sg (d + ls.length) = true) →
      (binds ls k').wf sg d = true
  | [], d, hw, hk => hk hw
  | x :: r, d, hw, hk => by
    simp only [binds, BushelProg.wf, Bool.and_eq_true] at hw ⊢
    refine ⟨hw.1, binds_wf sg k k' r (d + 1) hw.2 fun h => ?_⟩
    have e : d + 1 + r.length = d + (x :: r).length := by simp; omega
    rw [e] at h ⊢
    exact hk h

theorem guards_wf {C S R Y : Type} (K : Shape C S R Y) (sg : ProgSig) (k k' : BushelProg) (d : Nat)
    (hk : k.wf sg d = true → k'.wf sg d = true) :
    ∀ gs : List (G × Y), (guards K gs k).wf sg d = true → (guards K gs k').wf sg d = true
  | [], hw => hk hw
  | g :: gs, hw => by
    have hw' : g.1.exp.wf d = true ∧ ((guards K gs k).wf sg d = true ∧
        (refuseP K g.2).wf sg d = true) := by
      simpa only [guards, BushelProg.wf, Bool.and_eq_true] using hw
    show (g.1.exp.wf d && ((guards K gs k').wf sg d && (refuseP K g.2).wf sg d)) = true
    simp only [Bool.and_eq_true]
    exact ⟨hw'.1, guards_wf K sg k k' d hk gs hw'.2.1, hw'.2.2⟩

theorem frozen_contains (H : Home) (v : Nat) (h1 : H.N ≤ v) (h2 : v ≠ H.N + (1 + H.K + H.R)) :
    (frozenOf H.sg).contains v = false := by
  cases hc : (frozenOf H.sg).contains v with
  | false => rfl
  | true =>
    have := List.contains_iff_mem.mp hc
    simp only [frozenOf, Home.sg, List.mem_cons, List.mem_range] at this
    omega

namespace Lift

variable {C S R Y : Type} {cl : Class C S R Y} {H : Home} (L : Lift cl H)

/-- **A moved arm takes the ticks of the class's arm.** -/
theorem arm_maxTicks (pa : PArm Y) : ((L.arm pa).prog H.shape).maxTicks = pa.body.maxTicks := by
  rw [PArm.prog_maxTicks]
  unfold arm
  cases L.opens pa.tag
  · exact BBody.maxTicks_rename _
  · show (pa.body.rename L.slot).maxTicks + 0 = _
    rw [Nat.add_zero]
    exact BBody.maxTicks_rename _

/-- Every moved arm of the class takes at most three ticks (`Class.ticks`). -/
theorem arm_ticks (pa : PArm Y) (mem : pa ∈ cl.parms) :
    ((L.arm pa).prog H.shape).maxTicks ≤ 3 := by
  rw [arm_maxTicks, ← PArm.prog_maxTicks cl.K]
  exact Nat.le_trans (dispatch_maxTicks_mem cl.K _ pa mem) cl.ticks

/-- A moved arm's loops are the class arm's. -/
theorem arm_maxLoop (pa : PArm Y) : ((L.arm pa).prog H.shape).maxLoop = pa.body.maxLoop := by
  rw [PArm.prog_maxLoop]
  unfold arm
  cases L.opens pa.tag
  · exact BBody.maxLoop_rename _
  · show max (pa.body.rename L.slot).maxLoop 0 = _
    rw [Nat.max_zero]
    exact BBody.maxLoop_rename _

/-- **A moved arm passes the home's scope check** at the home's starting depth, for every arm of
the class: the class's own check (`Class.ok`) renamed (`BushelProg.wf_rename`), and the bound
tag, the class guard, the home's refusal and the class word assignment, each in scope and none
assigning an argument or the accept flag. -/
theorem arm_wf (pa : PArm Y) (mem : pa ∈ cl.parms) :
    ((L.arm pa).prog H.shape).wf H.sg (H.N + (1 + H.K + H.R) + 1) = true := by
  have np := L.fits.n_pos
  have nl := L.fits.n_le
  have kl := L.fits.k_le
  have ck := cl.k_le
  have hr := H.r_pos
  have hp : (pa.prog cl.K).wf cl.K.sg (cl.K.sg.nargs + cl.K.sg.ncells + 1) = true :=
    dispatch_wf_mem cl.K _ _ _ pa mem (BushelProg.ok_parts cl.ok).2.2.2
  have hF : Fits L.slot (cl.K.sg.nargs + cl.K.sg.ncells + 1) (H.N + (1 + H.K + H.R) + 1 + 1) := by
    have := L.fits_slot
    rwa [show cl.K.sg.nargs + cl.k + (cl.K.sg.ncells - cl.k) + 1 =
      cl.K.sg.nargs + cl.K.sg.ncells + 1 by omega,
      show H.N + 1 + H.K + H.R + 1 + 1 = H.N + (1 + H.K + H.R) + 1 + 1 by omega] at this
  have hz : ∀ v, v ∉ frozenOf cl.K.sg → L.slot v ∉ frozenOf H.sg := by
    have e : frozenOf cl.K.sg =
        frozenOf ⟨cl.K.sg.nargs, cl.k + (cl.K.sg.ncells - cl.k), cl.K.sg.base⟩ := by
      simp only [frozenOf]
      rw [show cl.k + (cl.K.sg.ncells - cl.k) = cl.K.sg.ncells by omega]
    rw [e]
    exact lay_frozen L.fits cl.K.sg.base H.base
  have hr := BushelProg.wf_rename cl.K.sg H.sg hz (pa.prog cl.K) _ _ hF hp
  rw [L.prog_rename] at hr
  unfold PArm.prog arm
  simp only [binds, BushelProg.wf, Bool.and_eq_true]
  refine ⟨?_, binds_wf H.sg _ _ _ _ hr fun hk => ?_⟩
  · simp only [opE, BExp.wf, decide_eq_true_eq, Bool.and_true]
    omega
  · have hD : H.N + (1 + H.K + H.R) + 1 <
        H.N + (1 + H.K + H.R) + 1 + 1 + (pa.lets.map (·.rename L.slot)).length := by omega
    generalize H.N + (1 + H.K + H.R) + 1 + 1 + (pa.lets.map (·.rename L.slot)).length = D at hk hD ⊢
    have whyD : H.N + 1 + H.K < D := by omega
    show ((L.clsG (L.opens pa.tag)).exp.wf D &&
      ((guards H.shape _ (.block _ .accept)).wf H.sg D && (refuseP H.shape L.miss).wf H.sg D)) = true
    simp only [Bool.and_eq_true]
    refine ⟨?_, guards_wf H.shape H.sg _ _ D (fun hb => ?_) _ hk, ?_⟩
    · cases L.opens pa.tag <;> simp [clsG, G.exp, G.eq, BExp.wf] <;> omega
    · simp only [BushelProg.wf, Bool.and_true] at hb ⊢
      cases L.opens pa.tag
      · exact hb
      · simp only [ite_true, BBody.wf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        exact ⟨hb, by omega, frozen_contains H H.N (Nat.le_refl _) (by omega), rfl⟩
    · simp only [refuseP, BushelProg.wf, BBody.wf, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_eq_true']
      exact ⟨whyD, frozen_contains H (H.N + 1 + H.K) (by omega) (by omega), rfl⟩

end Lift

/-! ## The voice and the capability in one home -/

/-- A home of 38 argument words, a class word, 36 state words and 4 result words: the
capability's sizes, which the voice's fit. -/
def home38 : Home := ⟨38, 36, 4, 8192#64, by decide, by decide⟩

/-- The voice as class `1` of `home38`: its one result word, the refusal code, is home result
`0`; `open` (tag `0`) opens a cell. -/
def voiceLift : Lift Voice.cls home38 where
  X := 1
  π := id
  opens t := t == 0
  miss := 32
  fits := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  why_at := by decide
  tags_lt := by decide
  tags := by decide
  codes := Voice.Why.code_ne_zero
  open_why := by decide

/-- The capability as class `2` of `home38`: its four result words are home results `0 .. 3`,
the refusal code first; `mint` and `derive` (tags `0`, `1`) open a cell. -/
def capLift : Lift Cap.cls home38 where
  X := 2
  π := id
  opens t := t == 0 || t == 1
  miss := 32
  fits := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  why_at := by decide
  tags_lt := by decide
  tags := by decide
  codes := Cap.Why.code_ne_zero
  open_why := by decide

/-- A statement of a voice, moved into the home: on a home cell of class `1` whose state words
are a voice state `s`, it commits the home cells of the voice's own step on `s`. -/
example (a : List W) (s : Voice.St) (ha : a.length = 38)
    (tag : a.getD 0 0 = BitVec.ofNat 64 (1 * 256 + 1)) :
    (((voiceLift.arm Voice.sayP).prog home38.shape).run home38.sg
        (home38.shape.env a (1#64 :: s.cells ++ List.replicate 27 0))).1 =
      (Voice.step (voiceLift.call 1 a) s).map
        (voiceLift.cells (1#64 :: s.cells ++ List.replicate 27 0)) :=
  voiceLift.run_view Voice.sayP (.tail _ (.head _)) a s ha tag

/-- The same arm on a cell of another class (class word `2`) is refused with the home's code
and leaves the state as it was. -/
example (a hs : List W) (ha : a.length = 38) (hhs : hs.length = 37) (other : hs.getD 0 0 = 2#64)
    (tag : a.getD 0 0 = BitVec.ofNat 64 (1 * 256 + 1)) :
    (((voiceLift.arm Voice.sayP).prog home38.shape).run home38.sg (home38.shape.env a hs)).1 =
      some (home38.refuse hs 32) := by
  rw [voiceLift.run Voice.sayP (.tail _ (.head _)) a hs ha hhs tag, other, ite_eq_right (by decide)]
  rfl

/-- A capability's `mint`, moved into the home, on a vacant home cell: it commits the home
cells of the capability's own `mint` on the vacant capability state, with class word `2` when
the mint is accepted. -/
example (a : List W) (ha : a.length = 38) (tag : a.getD 0 0 = BitVec.ofNat 64 (2 * 256 + 0)) :
    (((capLift.arm Cap.mintP).prog home38.shape).run home38.sg
        (home38.shape.env a (List.replicate 37 0))).1 =
      (Cap.step (capLift.call 0 a) (capLift.view (List.replicate 37 0))).map
        (capLift.cells (List.replicate 37 0)) := by
  rw [capLift.run Cap.mintP (.head _) a _ ha (by simp [home38]) tag, ite_eq_left (.inr ⟨rfl, by simp⟩)]
  rfl

example : ∀ pa ∈ Voice.cls.parms, ((voiceLift.arm pa).prog home38.shape).maxTicks ≤ 3 :=
  voiceLift.arm_ticks

example : ∀ pa ∈ Cap.cls.parms,
    ((capLift.arm pa).prog home38.shape).wf home38.sg (home38.N + (1 + home38.K + home38.R) + 1) = true :=
  capLift.arm_wf

#assert_std_axioms dispatch_first guards_set0 Lift.prog_rename Lift.parm_run Lift.run Lift.run_view
#assert_std_axioms Lift.arm_maxTicks Lift.arm_ticks Lift.arm_maxLoop Lift.arm_wf

end PanZk.Bushel.Kit
