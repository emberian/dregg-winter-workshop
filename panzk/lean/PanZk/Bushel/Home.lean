import PanZk.Bushel.HomeLift
import PanZk.Bushel.VoiceCell
import PanZk.Bushel.CapCell
import PanZk.Bushel.EscrowCell

/-!
# The home: classes of the kit as one class

A registration of the recursive cycle has one step program, so classes whose cells are joined to
each other are operations of one class: the home. `Table H` is a list of classes moved into the
home layout `H` (`Lift`, `PanZk.Bushel.HomeLift`), and `Table.cls` is the one `Kit.Class` whose
program is the moved arms of every class and whose step on a cell is, by construction, the step
of the cell's class on its view of the cell. Everything the kit gives a class (`circuit`, `ports`,
`hashPorts`, `relation_step`, `history`, `circuit_fits`, the emitter) applies to it.

* `Table.step_member`: on a cell of class `X` (or a vacant cell, for a call that opens one), a
  call that names an operation of `X` is `Lift.cells` of `X`'s own step on the views of the call
  and the cell. `Table.step_other`: on any other cell it is a recorded refusal with the home's
  code `miss`, which leaves the cell as it was. `Table.step_none`: a call whose tag names no
  operation of any class has no step.
* `Table.ported`: the home's hash ports are every class's, moved through the layout (argument
  `i` to `α i`, state word `j` to `1 + j`), so on every call of every class each class's port
  holds of the class's view of the call and of the cell.
* `home`: the voice (class `1`), the capability (class `2`) and the escrow (class `3`) in one home
  of 42 argument words, a class word, 51 state words and 4 result words. The escrow's digest
  words (its arguments `30 .. 33`) are home arguments `38 .. 41`, past the capability's operands
  (arguments `8 .. 37`), and its refusal code (its result `2`) is home result `0`.
  `home_accepted_pin` is `Escrow.accepted_pin` for a home cell of class `3`.
-/

namespace PanZk.Bushel.Kit

open PanZk.Bushel
open PanZk.Pancake (boolWord wordCmp Word)

set_option autoImplicit false

/-! ## The home's calls, states and results -/

namespace Home

variable (H : Home)

/-- A home call: `N` words, the tag first. -/
def Call : Type := {a : List W // a.length = H.N}

/-- A home state: the class word and `K` state words. -/
def St : Type := {s : List W // s.length = 1 + H.K}

/-- A home result: the state after the call and the result words, the refusal code first. -/
structure Res where
  st : H.St
  res : List W

/-- The home result whose cells are `l`. -/
def toRes (l : List W) : H.Res := ⟨⟨fit (1 + H.K) l, by simp [fit]⟩, l.drop (1 + H.K)⟩

/-- The home's two sides over its types: the shape of `Home.shape` on lists. -/
def kshape : Shape H.Call H.St H.Res W where
  sg := H.sg
  why := H.why
  code := id
  env c s := H.env c.val s.val
  cells r := r.st.val ++ r.res
  refuse s y := ⟨s, (List.replicate H.R 0).set 0 y⟩
  tag c := c.val.getD 0 0
  tag_env c s := H.shape.tag_env c.val s.val
  refuse_cells c s y := by
    have := H.shape.refuse_cells c.val s.val y
    show cellsOf H.sg ((H.env c.val s.val).set H.why y) = s.val ++ _
    rw [show cellsOf H.sg ((H.env c.val s.val).set H.why y) = H.refuse s.val y from this,
      Home.refuse, fit_eq _ _ s.property]

theorem fit_take (l : List W) (m : Nat) (h : m ≤ l.length) : fit m l = l.take m := by
  apply List.ext_getElem (by simp [fit]; omega)
  intro i h1 h2
  simp only [fit, List.length_map, List.length_range] at h1
  simp [fit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by omega)]

theorem toRes_cells (l : List W) (h : 1 + H.K ≤ l.length) : H.kshape.cells (H.toRes l) = l := by
  show fit (1 + H.K) l ++ l.drop (1 + H.K) = l
  rw [fit_take _ _ h, List.take_append_drop]

end Home

/-! ## Programs at the home's two shapes -/

/-- A program of arms at the home's shape over lists is the program at its shape over its
types: the two shapes have the same signature, refusal slot and codes. -/
theorem guards_kshape (H : Home) (k : BushelProg) :
    ∀ gs : List (G × W), guards H.kshape gs k = guards H.shape gs k
  | [] => rfl
  | g :: gs => by
    show BushelProg.ite _ (guards H.kshape gs k) _ = BushelProg.ite _ (guards H.shape gs k) _
    rw [guards_kshape H k gs]
    rfl

theorem prog_kshape (H : Home) (pa : PArm W) : pa.prog H.kshape = pa.prog H.shape := by
  unfold PArm.prog
  rw [guards_kshape]

theorem dispatch_kshape (H : Home) : ∀ pas : List (PArm W), dispatch H.kshape pas = dispatch H.shape pas
  | [] => rfl
  | a :: r => by
    show BushelProg.ite _ (a.prog H.kshape) (dispatch H.kshape r) =
      BushelProg.ite _ (a.prog H.shape) (dispatch H.shape r)
    rw [prog_kshape, dispatch_kshape H r]

/-- An arm's program always commits: the refusal of a failed guard or its body's cells. -/
theorem prog_some {C S R Y : Type} (K : Shape C S R Y) (pa : PArm Y) (e : List W) :
    ∃ cs, ((pa.prog K).run K.sg e).1 = some cs := by
  unfold PArm.prog
  rw [binds_run, guards_run]
  rcases gate_cases (fun y => some (cellsOf K.sg ((bound pa.lets e).set K.why (K.code y))))
    (checksOf pa.gs (bound pa.lets e)) ((BushelProg.block pa.body .accept).run K.sg
      (bound pa.lets e)).1 with ⟨eq, -⟩ | ⟨y, eq⟩
  · exact ⟨_, eq.trans rfl⟩
  · exact ⟨_, eq⟩

/-- **A table of arms computes the step**, from each arm's equation only on the calls that name
it: the dispatch runs an arm only on a call whose tag is the arm's. -/
theorem dispatch_run_named {C S R Y : Type} (K : Shape C S R Y) (pas : List (PArm Y))
    (sas : List (W × Arm C S R Y)) (c : C) (s : S)
    (link : Linked (fun pa sa => BitVec.ofNat 64 pa.tag = sa.1 ∧ (K.tag c = sa.1 →
      ((pa.prog K).run K.sg (K.env c s)).1 = some (K.cells (sa.2.run K.refuse c s)))) pas sas) :
    ((dispatch K pas).run K.sg (K.env c s)).1 = (step K.tag K.refuse sas c s).map K.cells := by
  unfold step
  induction link with
  | nil => rfl
  | @cons pa sa pas sas h _ ih =>
    obtain ⟨tag, run⟩ := h
    show (if boolWord ((K.env c s).getD 0 0 == BitVec.ofNat 64 pa.tag) = 0
      then (dispatch K pas).run K.sg (K.env c s) else (pa.prog K).run K.sg (K.env c s)).1 = _
    rw [K.tag_env, tag, List.find?_cons]
    cases hb : K.tag c == sa.1 with
    | false =>
      have z : boolWord false = 0 := rfl
      rw [z, ite_eq_left rfl, ih]
    | true =>
      have o : ¬ boolWord true = 0 := by decide
      rw [ite_eq_right o, run (eq_of_beq hb)]
      rfl

theorem linked_append {α β : Type} {P : α → β → Prop} {a b : List α} {c d : List β}
    (h1 : Linked P a c) (h2 : Linked P b d) : Linked P (a ++ b) (c ++ d) := by
  induction h1 with
  | nil => exact h2
  | cons p _ ih => exact .cons p ih

theorem linked_map {ι α β : Type} {P : α → β → Prop} (f : ι → α) (g : ι → β) :
    ∀ l : List ι, (∀ x ∈ l, P (f x) (g x)) → Linked P (l.map f) (l.map g)
  | [], _ => .nil
  | x :: l, h => .cons (h x List.mem_cons_self)
      (linked_map f g l fun y m => h y (List.mem_cons_of_mem _ m))

theorem dispatch_wf_all {C S R Y : Type} (K : Shape C S R Y) (sg : ProgSig) (d : Nat) (hd : 0 < d) :
    ∀ pas : List (PArm Y), (∀ pa ∈ pas, (pa.prog K).wf sg d = true) → (dispatch K pas).wf sg d = true
  | [], _ => rfl
  | a :: r, h => by
    show ((BExp.cmp .Equal (.var 0) (.lit a.tag)).wf d && ((a.prog K).wf sg d &&
      (dispatch K r).wf sg d)) = true
    simp only [Bool.and_eq_true, BExp.wf, decide_eq_true_eq, Bool.and_true]
    exact ⟨hd, h a List.mem_cons_self,
      dispatch_wf_all K sg d hd r fun p m => h p (List.mem_cons_of_mem _ m)⟩

theorem dispatch_maxTicks_le {C S R Y : Type} (K : Shape C S R Y) (m : Nat) :
    ∀ pas : List (PArm Y), (∀ pa ∈ pas, (pa.prog K).maxTicks ≤ m) → (dispatch K pas).maxTicks ≤ m
  | [], _ => Nat.zero_le _
  | a :: r, h => by
    show max (a.prog K).maxTicks (dispatch K r).maxTicks ≤ m
    exact Nat.max_le.mpr ⟨h a List.mem_cons_self,
      dispatch_maxTicks_le K m r fun p mm => h p (List.mem_cons_of_mem _ mm)⟩

theorem dispatch_maxLoop_le {C S R Y : Type} (K : Shape C S R Y) (m : Nat) :
    ∀ pas : List (PArm Y), (∀ pa ∈ pas, (pa.prog K).maxLoop ≤ m) → (dispatch K pas).maxLoop ≤ m
  | [], _ => Nat.zero_le _
  | a :: r, h => by
    show max (a.prog K).maxLoop (dispatch K r).maxLoop ≤ m
    exact Nat.max_le.mpr ⟨h a List.mem_cons_self,
      dispatch_maxLoop_le K m r fun p mm => h p (List.mem_cons_of_mem _ mm)⟩

theorem dispatch_maxLoop_mem {C S R Y : Type} (K : Shape C S R Y) :
    ∀ (pas : List (PArm Y)) (pa : PArm Y), pa ∈ pas → (pa.prog K).maxLoop ≤ (dispatch K pas).maxLoop
  | [], _, m => absurd m List.not_mem_nil
  | q :: r, pa, m => by
    show _ ≤ max (q.prog K).maxLoop (dispatch K r).maxLoop
    rcases List.mem_cons.mp m with rfl | m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (dispatch_maxLoop_mem K r pa m) (Nat.le_max_right _ _)

/-! ## A table of classes -/

/-- A class of the kit moved into the home `H`. -/
structure Entry (H : Home) : Type 1 where
  C : Type
  S : Type
  R : Type
  Y : Type
  cl : Class C S R Y
  L : Lift cl H

namespace Entry

variable {H : Home} (e : Entry H)

/-- Whether the moved arm `pa` runs on a home state: the cell is of class `X`, or vacant and
`pa` opens a cell. -/
def admits (pa : PArm e.Y) (s : List W) : Bool :=
  (s.getD 0 0 == BitVec.ofNat 64 e.L.X) || (e.L.opens pa.tag && s.getD 0 0 == 0)

theorem admits_iff (pa : PArm e.Y) (s : List W) :
    e.admits pa s = true ↔
      (s.getD 0 0 = BitVec.ofNat 64 e.L.X ∨ (e.L.opens pa.tag = true ∧ s.getD 0 0 = 0)) := by
  simp [admits]

/-- **The home's operation of the arm `pa` of the class**: on a cell it admits, the home cells
of the class's own step on the views of the call and the cell (`Lift.cells`); on any other, the
home's refusal with `miss`. -/
def arm (pa : PArm e.Y) : Arm H.Call H.St H.Res W where
  checks _ s := [(e.admits pa s.val, e.L.miss)]
  ok c s := H.toRes (((e.cl.stepOf (e.L.call pa.tag c.val) (e.L.view s.val)).map
    (e.L.cells s.val)).getD [])

/-- The home tag of the arm `pa`. -/
def tagOf (pa : PArm e.Y) : Nat := e.L.X * 256 + pa.tag

end Entry

variable {H : Home}

/-- The moved arms of a table, in order. -/
def parmsOf (es : List (Entry H)) : List (PArm W) := es.flatMap fun e => e.cl.parms.map e.L.arm

/-- The home's operations of a table, by home tag, in the same order. -/
def armsOf (es : List (Entry H)) : List (W × Arm H.Call H.St H.Res W) :=
  es.flatMap fun e => e.cl.parms.map fun pa => (BitVec.ofNat 64 (e.tagOf pa), e.arm pa)

/-- The home tags of a table. -/
def tagsOf (es : List (Entry H)) : List Nat := es.flatMap fun e => e.cl.parms.map e.tagOf

/-- A class's hash-port word moved into the home: argument `i` to `α i`, state word `j` to `1 + j`
after the class word. -/
def liftSrc (α : Nat → Nat) : Src → Src
  | .arg i => .arg (α i)
  | .cell j => .cell (1 + j)

/-- A class's hash port moved into the home. -/
def liftPort (α : Nat → Nat) (q : Port) : Port :=
  ⟨q.input.map (liftSrc α), q.output.map α⟩

/-- The home's hash ports: every class's, moved. -/
def hashesOf (es : List (Entry H)) : List Port :=
  es.flatMap fun e => e.cl.hashes.map (liftPort e.L.α)

/-- **A table of classes for one home.** The facts are about the table's small numbers and
syntax, each decided where the table is made: the home tags are distinct words (`tags`,
`tags_lt`), class words are distinct and not `0` (`xs`, `xs_pos`), the home's cells fit the
compiler (`cells_lt`), the header fits (`hdr_le`), and the moved hash ports read no tag and fit
the home (`ports_tag`, `hashes_fit`). -/
structure Table (H : Home) : Type 1 where
  es : List (Entry H)
  hdr : Nat
  tags : (tagsOf es).Nodup
  tags_lt : ∀ t ∈ tagsOf es, t < 2 ^ 64
  xs : (es.map fun e => e.L.X).Nodup
  xs_pos : ∀ e ∈ es, 0 < e.L.X
  cells_lt : 1 + H.K + H.R < 2 ^ 61
  hdr_le : hdr ≤ 1 + H.K + H.R + 1
  ports_tag : ∀ e ∈ es, ∀ q ∈ e.cl.hashes, (∀ s ∈ q.input, s ≠ .arg 0) ∧ ∀ i ∈ q.output, i ≠ 0
  hashes_fit : ∀ q ∈ hashesOf es, q.fits H.N (1 + H.K) = true

namespace Table

variable (T : Table H)

theorem mem_parmsOf {pa' : PArm W} (m : pa' ∈ parmsOf T.es) :
    ∃ e ∈ T.es, ∃ pa ∈ e.cl.parms, pa' = e.L.arm pa := by
  obtain ⟨e, me, m⟩ := List.mem_flatMap.mp m
  obtain ⟨pa, mp, rfl⟩ := List.mem_map.mp m
  exact ⟨e, me, pa, mp, rfl⟩

theorem cells_length (e : Entry H) (hs : List W) (r : e.R) : (e.L.cells hs r).length = 1 + H.K + H.R := by
  unfold Lift.cells
  simp only
  split <;> simp [place]

/-- The step of a class's arm `pa` on a call that names it is some result. -/
theorem stepOf_some (e : Entry H) (pa : PArm e.Y) (mem : pa ∈ e.cl.parms) (c : e.C) (s : e.S)
    (tag : e.cl.K.tag c = BitVec.ofNat 64 pa.tag) : ∃ r, e.cl.stepOf c s = some r := by
  obtain ⟨cs, h⟩ := prog_some e.cl.K pa (e.cl.K.env c s)
  rw [e.L.parm_run pa mem c s tag] at h
  cases hs : e.cl.stepOf c s with
  | none => rw [hs] at h; cases h
  | some r => exact ⟨r, rfl⟩

/-- **The table computes the home's step.** -/
theorem run (c : H.Call) (s : H.St) :
    ((dispatch H.kshape (parmsOf T.es)).run H.kshape.sg (H.kshape.env c s)).1 =
      (step H.kshape.tag H.kshape.refuse (armsOf T.es) c s).map H.kshape.cells := by
  refine dispatch_run_named H.kshape _ _ c s ?_
  unfold parmsOf armsOf
  induction T.es with
  | nil => exact .nil
  | cons e es ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    refine linked_append (linked_map _ _ e.cl.parms fun pa mem => ⟨rfl, fun htag => ?_⟩) ih
    rw [prog_kshape]
    show (((e.L.arm pa).prog H.shape).run H.sg (H.shape.env c.val s.val)).1 = _
    rw [e.L.run pa mem c.val s.val c.property s.property htag]
    show _ = some (H.kshape.cells (if e.admits pa s.val then _ else _))
    by_cases hc : s.val.getD 0 0 = BitVec.ofNat 64 e.L.X ∨
        (e.L.opens pa.tag = true ∧ s.val.getD 0 0 = 0)
    · rw [ite_eq_left hc, ite_eq_left ((e.admits_iff pa s.val).mpr hc)]
      have ctag : e.cl.K.tag (e.L.call pa.tag c.val) = BitVec.ofNat 64 pa.tag := by
        have := e.cl.K.tag_env (e.L.call pa.tag c.val) (e.L.view s.val)
        rw [← this, e.cl.env_eq, Lift.call, e.cl.words_of, getD_opEnv, List.length_map,
          List.length_range, ite_eq_left (by have := e.L.fits.n_pos; omega),
          List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (by have := e.L.fits.n_pos; omega)]
        rfl
      obtain ⟨r, hr⟩ := stepOf_some e pa mem _ (e.L.view s.val) ctag
      show _ = some (H.kshape.cells (H.toRes (((e.cl.stepOf (e.L.call pa.tag c.val)
        (e.L.view s.val)).map (e.L.cells s.val)).getD [])))
      rw [hr, Option.map_some, Option.getD_some, H.toRes_cells _ (by rw [cells_length]; omega)]
    · have nb : e.admits pa s.val = false := by
        cases h : e.admits pa s.val
        · rfl
        · exact absurd ((e.admits_iff pa s.val).mp h) hc
      rw [ite_eq_right hc, nb]
      show some (H.refuse s.val e.L.miss) = some (s.val ++ (List.replicate H.R 0).set 0 e.L.miss)
      rw [Home.refuse, fit_eq _ _ s.property]


theorem ok : (dispatch H.kshape (parmsOf T.es)).ok H.kshape.sg = true := by
  rw [dispatch_kshape]
  show (decide (1 ≤ H.N) && (decide (1 + H.K + H.R < 2 ^ 61) &&
    (decide ((dispatch H.shape (parmsOf T.es)).maxLoop < 2 ^ 64) &&
      (dispatch H.shape (parmsOf T.es)).wf H.sg (H.N + (1 + H.K + H.R) + 1)))) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨H.n_pos, T.cells_lt, ?_, ?_⟩
  · have := dispatch_maxLoop_le H.shape (2 ^ 64 - 1) (parmsOf T.es) fun pa' m => by
      obtain ⟨e, -, pa, mp, rfl⟩ := T.mem_parmsOf m
      rw [e.L.arm_maxLoop, ← PArm.prog_maxLoop e.cl.K]
      have := (BushelProg.ok_parts e.cl.ok).2.2.1
      have := dispatch_maxLoop_mem e.cl.K _ pa mp
      omega
    omega
  · exact dispatch_wf_all H.shape H.sg _ (by omega) _ fun pa' m => by
      obtain ⟨e, -, pa, mp, rfl⟩ := T.mem_parmsOf m
      exact e.L.arm_wf pa mp

theorem ticks : (dispatch H.kshape (parmsOf T.es)).maxTicks ≤ 3 := by
  rw [dispatch_kshape]
  exact dispatch_maxTicks_le H.shape 3 _ fun pa' m => by
    obtain ⟨e, -, pa, mp, rfl⟩ := T.mem_parmsOf m
    exact e.L.arm_ticks pa mp

/-- **The home as one class of the kit.** -/
def cls : Class H.Call H.St H.Res W where
  K := H.kshape
  k := 1 + H.K
  hdr := T.hdr
  parms := parmsOf T.es
  arms := armsOf T.es
  words c := c.val
  ofWords g := ⟨(List.range H.N).map g, by simp⟩
  cells s := s.val
  ofCells g := ⟨(List.range (1 + H.K)).map g, by simp⟩
  results r := r.res
  after r := r.st
  words_of _ := rfl
  cells_of _ := rfl
  cells_len s := s.property
  cells_inj _ _ h := Subtype.ext h
  env_eq c s := by
    show H.env c.val s.val = _
    rw [H.env_eq _ _ c.property s.property,
      show H.kshape.sg.ncells - (1 + H.K) = H.R from show 1 + H.K + H.R - (1 + H.K) = H.R by omega]
    rfl
  cells_eq _ := rfl
  run := T.run
  ok := T.ok
  ticks := T.ticks
  k_le := show 1 + H.K ≤ 1 + H.K + H.R by omega
  hdr_le := T.hdr_le
  hashes := hashesOf T.es
  hashes_fit := T.hashes_fit

/-! ## The home's step is each class's step -/

/-- A class's view of a home call that names its operation `t` has tag `t`. -/
theorem view_tag (e : Entry H) (t : Nat) (a : List W) :
    e.cl.K.tag (e.L.call t a) = BitVec.ofNat 64 t := by
  have := e.cl.K.tag_env (e.L.call t a) e.cl.vacant
  rw [← this, e.cl.env_eq, Lift.call, e.cl.words_of, getD_opEnv, List.length_map,
    List.length_range, ite_eq_left (by have := e.L.fits.n_pos; omega),
    List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by have := e.L.fits.n_pos; omega)]
  rfl

theorem find_key {β : Type} (k : W) (v : β) :
    ∀ l : List (W × β), (l.map Prod.fst).Nodup → (k, v) ∈ l → l.find? (fun a => k == a.1) = some (k, v)
  | [], _, m => absurd m List.not_mem_nil
  | (k', v') :: l, nd, m => by
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.find?_cons]
    rcases List.mem_cons.mp m with e | m
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp
    · have hk : k ∈ l.map Prod.fst := List.mem_map.mpr ⟨(k, v), m, rfl⟩
      have ne : (k == k') = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun e => nd.1 (e ▸ hk)
      rw [ne]
      exact find_key k v l nd.2 m

theorem keys_nodup : ((armsOf T.es).map Prod.fst).Nodup := by
  have e : (armsOf T.es).map Prod.fst = (tagsOf T.es).map (BitVec.ofNat 64) := by
    unfold armsOf tagsOf
    induction T.es with
    | nil => rfl
    | cons e es ih => simp only [List.flatMap_cons, List.map_append, List.map_map, ih]; rfl
  rw [e]
  have := T.tags
  unfold List.Nodup at this ⊢
  rw [List.pairwise_map]
  refine this.imp_of_mem fun ma mb ne eq => ne ?_
  have := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at this
  rwa [Nat.mod_eq_of_lt (T.tags_lt _ ma), Nat.mod_eq_of_lt (T.tags_lt _ mb)] at this

/-- The home's step on a call that names the arm `pa` of a class of the table is that class's
operation at home. -/
theorem step_named (e : Entry H) (me : e ∈ T.es) (pa : PArm e.Y) (mp : pa ∈ e.cl.parms)
    (c : H.Call) (s : H.St) (tag : c.val.getD 0 0 = BitVec.ofNat 64 (e.tagOf pa)) :
    T.cls.stepOf c s = some ((e.arm pa).run H.kshape.refuse c s) := by
  show (List.find? (fun a => H.kshape.tag c == a.1) (armsOf T.es)).map _ = _
  have : H.kshape.tag c = BitVec.ofNat 64 (e.tagOf pa) := tag
  rw [this, find_key _ _ _ T.keys_nodup
    (List.mem_flatMap.mpr ⟨e, me, List.mem_map.mpr ⟨pa, mp, rfl⟩⟩)]
  rfl

/-- **On a cell of class `X`, a call of `X` is `X`'s own step.** On a home state whose class
word is `X` (or `0`, for an arm that opens a cell), the home's step on a call that names the arm
`pa` of class `X` is the home result of `Lift.cells` of `X`'s step on the views of the call and
the state. -/
theorem step_member (e : Entry H) (me : e ∈ T.es) (pa : PArm e.Y) (mp : pa ∈ e.cl.parms)
    (c : H.Call) (s : H.St) (tag : c.val.getD 0 0 = BitVec.ofNat 64 (e.tagOf pa))
    (hc : s.val.getD 0 0 = BitVec.ofNat 64 e.L.X ∨ (e.L.opens pa.tag = true ∧ s.val.getD 0 0 = 0)) :
    T.cls.stepOf c s =
      (e.cl.stepOf (e.L.call pa.tag c.val) (e.L.view s.val)).map
        fun r => H.toRes (e.L.cells s.val r) := by
  rw [T.step_named e me pa mp c s tag]
  obtain ⟨r, hr⟩ := stepOf_some e pa mp _ (e.L.view s.val) (view_tag e pa.tag c.val)
  show some (if e.admits pa s.val then _ else _) = _
  rw [ite_eq_left ((e.admits_iff pa s.val).mpr hc)]
  show some (H.toRes (((e.cl.stepOf (e.L.call pa.tag c.val) (e.L.view s.val)).map
    (e.L.cells s.val)).getD [])) = _
  rw [hr]
  rfl

/-- **A call of another class, or on a cell it does not admit, is a recorded refusal**: the
home result is the home state as it was, with the home's refusal code `miss`. -/
theorem step_other (e : Entry H) (me : e ∈ T.es) (pa : PArm e.Y) (mp : pa ∈ e.cl.parms)
    (c : H.Call) (s : H.St) (tag : c.val.getD 0 0 = BitVec.ofNat 64 (e.tagOf pa))
    (hc : ¬ (s.val.getD 0 0 = BitVec.ofNat 64 e.L.X ∨
      (e.L.opens pa.tag = true ∧ s.val.getD 0 0 = 0))) :
    T.cls.stepOf c s = some (H.kshape.refuse s e.L.miss) := by
  rw [T.step_named e me pa mp c s tag]
  have nb : e.admits pa s.val = false := by
    cases h : e.admits pa s.val
    · rfl
    · exact absurd ((e.admits_iff pa s.val).mp h) hc
  show some (if e.admits pa s.val then _ else _) = _
  rw [nb]
  rfl

/-- **A call whose tag names no operation of any class has no step.** -/
theorem step_none (c : H.Call) (s : H.St) (h : ∀ t ∈ tagsOf T.es, c.val.getD 0 0 ≠ BitVec.ofNat 64 t) :
    T.cls.stepOf c s = none := by
  show (List.find? (fun a => H.kshape.tag c == a.1) (armsOf T.es)).map _ = none
  rw [List.find?_eq_none.mpr]
  · rfl
  intro x m
  obtain ⟨e, me, m⟩ := List.mem_flatMap.mp m
  obtain ⟨pa, mp, rfl⟩ := List.mem_map.mp m
  show ¬ (c.val.getD 0 0 == BitVec.ofNat 64 (e.tagOf pa)) = true
  rw [beq_iff_eq]
  exact h _ (List.mem_flatMap.mpr ⟨e, me, List.mem_map.mpr ⟨pa, mp, rfl⟩⟩)

/-- **The view of a cell after a class's step is the state the step leaves.** -/
theorem view_cells (e : Entry H) (hs : List W) (r : e.R) :
    e.L.view (H.toRes (e.L.cells hs r)).st.val = e.cl.after r := by
  apply e.cl.cells_inj
  have kl := e.L.fits.k_le
  have ck := e.cl.k_le
  rw [Lift.view, e.cl.cells_of]
  apply List.ext_getElem (by simp [e.cl.cells_len])
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range] at h1 ⊢
  show (fit (1 + H.K) (e.L.cells hs r)).getD (1 + j) 0 = _
  rw [fit, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
    Option.map_some, Option.getD_some]
  have cs : (e.L.cells hs r).getD (1 + j) 0 =
      (place e.cl.k (e.cl.K.sg.ncells - e.cl.k) H.K H.R e.L.π hs (e.cl.K.cells r)).getD (1 + j) 0 := by
    unfold Lift.cells
    simp only
    split
    · rw [getD_set_eq, ite_eq_right (by omega)]
    · rfl
  rw [cs, place, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
    Option.map_some, Option.getD_some, ite_eq_left (by omega), e.cl.cells_eq,
    show 1 + j - 1 = j by omega, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [e.cl.cells_len]; exact h1), List.getElem?_eq_getElem h2]
  rfl

/-- **Every class's hash ports hold at home.** A home call that meets the home's hash ports on a
home state meets each class's ports on the class's views of the call and the state: the words a
moved port reads are the home's words at the moved places. The state words a port reads are
the home cell's, whatever the cell's class. -/
theorem ported {h : List W → List W} (e : Entry H) (me : e ∈ T.es) (t : Nat) (c : H.Call) (st : H.St)
    (hp : T.cls.Ported h c st) : e.cl.Ported h (e.L.call t c.val) (e.L.view st.val) := by
  intro q mq
  have hq := hp (liftPort e.L.α q) (List.mem_flatMap.mpr ⟨e, me, List.mem_map_of_mem mq⟩)
  obtain ⟨no0in, no0out⟩ := T.ports_tag e me q mq
  have fit := e.cl.hashes_fit q mq
  simp only [Port.fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at fit
  have word : ∀ i, i < e.cl.K.sg.nargs → i ≠ 0 →
      (e.cl.words (e.L.call t c.val)).getD i 0 = c.val.getD (e.L.α i) 0 := by
    intro i hi h0
    rw [Lift.call, e.cl.words_of, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi]
    simp [h0]
  have cell : ∀ j, j < e.cl.k → (e.cl.cells (e.L.view st.val)).getD j 0 = st.val.getD (1 + j) 0 := by
    intro j hj
    rw [Lift.view, e.cl.cells_of, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj]
    rfl
  have o : q.output.map (fun i => (e.cl.words (e.L.call t c.val)).getD i 0) =
      (liftPort e.L.α q).output.map fun i => (T.cls.words c).getD i 0 := by
    simp only [liftPort, List.map_map]
    exact List.map_congr_left fun i hi => word i (fit.2 i hi) (no0out i hi)
  have ins : q.input.map (Src.read (e.cl.words (e.L.call t c.val)) (e.cl.cells (e.L.view st.val))) =
      (liftPort e.L.α q).input.map (Src.read (T.cls.words c) (T.cls.cells st)) := by
    simp only [liftPort, List.map_map]
    refine List.map_congr_left fun y hy => ?_
    cases y with
    | arg i => exact word i (by simpa [Src.fits] using fit.1 _ hy) (fun h0 => no0in _ hy (by rw [h0]))
    | cell j => exact cell j (by simpa [Src.fits] using fit.1 _ hy)
  rw [o, ins]
  simpa [liftPort] using hq

end Table

/-! ## The voice, the capability and the escrow in one home -/

/-- The home of 42 argument words, a class word, 51 state words and 4 result words. -/
def home : Home := ⟨42, 51, 4, 8192#64, by decide, by decide⟩

/-- The voice as class `1`: its refusal code (its one result) is home result `0`; `open`
(tag `0`) opens a cell. -/
def voiceLift : Lift Voice.cls home where
  X := 1
  π := id
  α := id
  opens t := t == 0
  miss := 32
  fits := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  why_at := by decide
  tags_lt := by decide
  tags := by decide
  codes := Voice.Why.code_ne_zero
  open_why := by decide

/-- The capability as class `2`: its four results are home results `0 .. 3`, the refusal code
first; `mint` and `derive` (tags `0`, `1`) open a cell. -/
def capLift : Lift Cap.cls home where
  X := 2
  π := id
  α := id
  opens t := t == 0 || t == 1
  miss := 32
  fits := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  why_at := by decide
  tags_lt := by decide
  tags := by decide
  codes := Cap.Why.code_ne_zero
  open_why := by decide

/-- The escrow's results `dAsset, dDelta, why, n` at home results `1, 2, 0, 3`. -/
def escrowπ (j : Nat) : Nat := if j = 0 then 1 else if j = 1 then 2 else if j = 2 then 0 else j

/-- The escrow's arguments: its digest words `30 .. 33` at home arguments `38 .. 41`, past the
capability's operands; the others in place. -/
def escrowα (i : Nat) : Nat := if i < 30 then i else i + 8

/-- The escrow as class `3`; `open` (tag `3`) opens a cell. -/
def escrowLift : Lift Escrow.cls home where
  X := 3
  π := escrowπ
  α := escrowα
  opens t := t == 3
  miss := 32
  fits := ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  why_at := by decide
  tags_lt := by decide
  tags := by decide
  codes := Escrow.Why.code_ne_zero
  open_why := by decide

/-- The table of the three classes. -/
def table : Table home where
  es := [⟨_, _, _, _, Voice.cls, voiceLift⟩, ⟨_, _, _, _, Cap.cls, capLift⟩,
    ⟨_, _, _, _, Escrow.cls, escrowLift⟩]
  hdr := 7
  tags := by decide
  tags_lt := by decide
  xs := by decide
  xs_pos := by decide
  cells_lt := by decide
  hdr_le := by decide
  ports_tag := by decide
  hashes_fit := by decide

/-- **The home of the voice, the capability and the escrow**, as the cycle registers it. -/
def cls : Class home.Call home.St home.Res W := table.cls

#assert_std_axioms dispatch_run_named Table.run Table.ok Table.ticks Table.step_named Table.step_member
  Table.step_other Table.step_none Table.view_cells Table.ported

end PanZk.Bushel.Kit
