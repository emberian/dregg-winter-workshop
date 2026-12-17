import PanZk.Bushel.Home

/-!
# The home in the recursive cycle: what its cells' histories say per class

`PanZk.Bushel.Home` makes the home one class of the kit, so `Class.relation_step`,
`Class.history` and `Class.run_inv` apply to it as they stand. This file reads them per class.

* `home_fits`, `homeJoin_fits`: the home's step and Join circuits fit the `WPRG` format.
* `home_accepted_pin`: `Escrow.accepted_pin` for a home cell of class `3`. In every step of the
  home's registered relation at an image `h` of its hash ports, a pin on a cell of class `3` is
  the escrow's own step on the views, and an accepted one leaves the cell pinned to `chainId h`
  of the cell's own name. The escrow's hash port holds on every call of the home, whatever the
  cell's class: on a cell of another class the name words it reads are that cell's state words
  `44 .. 51` (zero on a voice cell).
* `Table.open_refused`: a refused call of an arm that opens a cell leaves the class's state as it
  was; `Table.run_view_inv`: a property of a class's states that holds of its vacant state and
  that the class's steps keep holds of the view of every home cell of that class along any home
  history without Joins from zero starts. `home_cap_sound` applies it to `Cap.sound_step`.
-/

namespace PanZk.Bushel.Kit

open PanZk.Bushel
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-- The counters of the home's circuit fit 32 bits: one number read off its entry statement. -/
theorem home_cost : progWordCost homeCls.K.sg homeCls.padded < 2 ^ 32 := by decide +kernel

/-- The home's circuit fits the `WPRG` format, so its emitted bytes decode to it. -/
theorem home_fits : homeCls.circuit.FitsU32 := homeCls.circuit_fits home_cost

/-- The counters of the home's Join circuit fit 32 bits. -/
theorem homeJoin_cost : progWordCost homeJoin.sg homeJoin.padded < 2 ^ 32 := by decide +kernel

/-- The home's Join circuit fits the `WPRG` format. -/
theorem homeJoin_fits : homeJoin.circuit.FitsU32 := homeJoin.circuit_fits homeJoin_cost

/-- The escrow's entry of the table. -/
def escrowEntry : Entry home := ⟨_, _, _, _, Escrow.cls, escrowLift⟩

/-- **The chain a home cell of class `3` pins is its own.** In every step of the home's
registered relation at the image `h` of its hash ports (`Class.relation_step` of `homeCls`
gives `homeCls.Step h`), a call that names the escrow's `pin` (home tag `3 * 256 + 9`) on a cell
of class `3` is the escrow's own step on the views of the call and the cell, the home result
is its cells at home, and if the escrow accepts it, the cell is pinned to `chainId h` of the
cell's own name, PayWord id, the allowance the call states and the cell's two parties. -/
theorem home_accepted_pin {h : List W → List W} {s x t : List W} (hs : homeCls.Step h s x t) :
    ∃ (c : home.Call) (st : home.St) (r : home.Res) (header : List W), s = st.val ∧
      x = c.val ++ header ++ r.res ∧ t = r.st.val ∧
      (st.val.getD 0 0 = 3 → c.val.getD 0 0 = BitVec.ofNat 64 (3 * 256 + 9) →
        ∃ r', Escrow.step (escrowLift.call 9 c.val) (escrowLift.view st.val) = some r' ∧
          r = home.toRes (escrowLift.cells st.val r') ∧
          (r'.why = 0 → r'.st.pwChain = Escrow.chainId h r'.st.self r'.st.pwId
            (escrowLift.call 9 c.val).allowance r'.st.payer r'.st.payee)) := by
  obtain ⟨c, st, r, header, -, es, run, ex, et, port⟩ := hs
  refine ⟨c, st, r, header, es, ex, et, fun cls tag => ?_⟩
  have me : escrowEntry ∈ homeTable.es := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)
  have mp : Escrow.pinP ∈ Escrow.cls.parms := by
    show Escrow.pinP ∈ Escrow.parms
    simp only [Escrow.parms, List.mem_cons, true_or, or_true]
  have step := homeTable.step_member escrowEntry me Escrow.pinP mp c st tag (.inl cls)
  have run' : homeCls.stepOf c st = some r := run
  rw [show homeCls = homeTable.cls from rfl] at run'
  rw [run'] at step
  obtain ⟨r', hr', e⟩ := Option.map_eq_some_iff.mp step.symm
  refine ⟨r', hr', e.symm, fun why => ?_⟩
  have pinned := Escrow.ported_pinned (homeTable.ported escrowEntry me 9 c st port)
  exact Escrow.pin_chain h pinned ⟨hr', why⟩ rfl

/-! ## Properties of a class's states along home histories -/

theorem inj_of_nodup_map {α : Type 1} {β : Type} (f : α → β) :
    ∀ l : List α, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | [], _, _, ma, _, _, _ => absurd ma List.not_mem_nil
  | x :: l, nd, a, ma, b, mb, e => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp ma with ha | ha <;> rcases List.mem_cons.mp mb with hb | hb
    · rw [ha, hb]
    · subst ha
      have := List.mem_map_of_mem (f := f) hb
      rw [← e] at this
      exact absurd this nd.1
    · subst hb
      have := List.mem_map_of_mem (f := f) ha
      rw [e] at this
      exact absurd this nd.1
    · exact inj_of_nodup_map f l nd.2 a ha b hb e

namespace Lift

variable {C S R Y : Type} {cl : Class C S R Y} {H : Home} (L : Lift cl H)

/-- The class's refusal code is its result `jw` with `π jw = 0`. -/
theorem why_slot : cl.K.sg.nargs + cl.k ≤ cl.K.why ∧
    cl.K.why < cl.K.sg.nargs + cl.k + (cl.K.sg.ncells - cl.k) ∧
    L.π (cl.K.why - (cl.K.sg.nargs + cl.k)) = 0 := by
  have w := L.why_at
  have hf := L.fits
  have kl := hf.k_le
  have hr := H.r_pos
  simp only [lay, Home.why] at w
  repeat' split at w
  all_goals
    (try have := hf.α_lt cl.K.why (by omega) (by omega))
    (try have := hf.π_lt (cl.K.why - (cl.K.sg.nargs + cl.k)) (by omega))
    first | omega | exact ⟨by omega, by omega, by omega⟩

/-- The home's refusal code in the home cells of a class's cells is the class's refusal code. -/
theorem place_why (hs cs : List W) :
    (place cl.k (cl.K.sg.ncells - cl.k) H.K H.R L.π hs cs).getD (1 + H.K) 0 =
      cs.getD (cl.K.why - cl.K.sg.nargs) 0 := by
  obtain ⟨lo, hi, pz⟩ := L.why_slot
  have kl := L.fits.k_le
  have hr := H.r_pos
  rw [place, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
    Option.map_some, Option.getD_some, ite_eq_right (by omega), ite_eq_right (by omega),
    Nat.sub_self]
  split
  · rename_i j hj
    have pj := List.find?_some hj
    have mj := List.mem_range.mp (List.mem_of_find?_eq_some hj)
    simp only [beq_iff_eq] at pj
    have := L.fits.π_inj j mj _ (by omega) (pj.trans pz.symm)
    rw [this]
    congr 1
    omega
  · rename_i hn
    have := List.find?_eq_none.mp hn (cl.K.why - (cl.K.sg.nargs + cl.k)) (List.mem_range.mpr (by omega))
    simp [pz] at this

end Lift

namespace Table

variable {H : Home} (T : Table H)

/-- **A refused call of an arm that opens a cell leaves the class's state as it was**: a result
of the arm whose refusal code is not `0` is a refusal, which keeps the state. Hypothesis `hop`
is the lift's `opens`; the lift's `open_why` (the arm's body leaves the refusal code at `0`) and
the kit's refusal (`refuseP`) do the rest. -/
theorem open_refused (e : Entry H) (pa : PArm e.Y) (mp : pa ∈ e.cl.parms) (hop : e.L.opens pa.tag = true)
    (a : List W) (s : e.S) (r : e.R) (hr : e.cl.stepOf (e.L.call pa.tag a) s = some r)
    (hw : (e.cl.K.cells r).getD (e.cl.K.why - e.cl.K.sg.nargs) 0 ≠ 0) : e.cl.after r = s := by
  obtain ⟨lo, hi, -⟩ := e.L.why_slot
  have ck := e.cl.k_le
  have prun := e.L.parm_run pa mp (e.L.call pa.tag a) s (view_tag e pa.tag a)
  rw [hr] at prun
  generalize henv : e.cl.K.env (e.L.call pa.tag a) s = E at prun
  have hE : E = opEnv ((List.range e.cl.K.sg.nargs).map
      fun i => if i = 0 then BitVec.ofNat 64 pa.tag else a.getD (e.L.α i) 0)
      (e.cl.cells s ++ List.replicate (e.cl.K.sg.ncells - e.cl.k) 0) := by
    rw [← henv, e.cl.env_eq, Lift.call, e.cl.words_of]
    rfl
  have Elen : E.length = e.cl.K.sg.nargs + e.cl.K.sg.ncells + 1 := by
    rw [hE, opEnv_length]
    simp only [List.length_map, List.length_range, List.length_append, e.cl.cells_len,
      List.length_replicate]
    omega
  have Ecell : ∀ i, e.cl.K.sg.nargs ≤ i → i < e.cl.K.sg.nargs + e.cl.K.sg.ncells →
      E.getD i 0 = (e.cl.cells s).getD (i - e.cl.K.sg.nargs) 0 := by
    intro i h1 h2
    rw [hE, getD_opEnv]
    simp only [List.length_map, List.length_range, List.length_append, e.cl.cells_len,
      List.length_replicate]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), getD_app, e.cl.cells_len]
    split
    · rfl
    · rw [getD_zeros, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [e.cl.cells_len]; omega)]
      rfl
  unfold PArm.prog at prun
  rw [binds_run, guards_run] at prun
  generalize hB : bound pa.lets E = B at prun
  have Bget : ∀ i, i < E.length → B.getD i 0 = E.getD i 0 := fun i hi => hB ▸ bound_getD _ _ _ hi
  have Blen : E.length ≤ B.length := by rw [← hB, bound_length]; omega
  rcases gate_cases (fun y => some (cellsOf e.cl.K.sg (B.set e.cl.K.why (e.cl.K.code y))))
    (checksOf pa.gs B) ((BushelProg.block pa.body .accept).run e.cl.K.sg B).1 with ⟨eq, -⟩ | ⟨y, eq⟩
  · rw [eq] at prun
    have cr : cellsOf e.cl.K.sg (pa.body.run B).1 = e.cl.K.cells r := Option.some.inj prun
    refine absurd ?_ hw
    rw [← cr, cellsOf_getD _ _ _ (by omega), show e.cl.K.sg.nargs + (e.cl.K.why - e.cl.K.sg.nargs) =
      e.cl.K.why by omega, BBody.run_unset _ _ _ (e.L.open_why pa mp hop) (by omega),
      Bget _ (by omega), Ecell _ (by omega) (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [e.cl.cells_len]; omega)]
    rfl
  · rw [eq] at prun
    have cr : cellsOf e.cl.K.sg (B.set e.cl.K.why (e.cl.K.code y)) = e.cl.K.cells r :=
      Option.some.inj prun
    apply e.cl.cells_inj
    apply List.ext_getElem (by rw [e.cl.cells_len, e.cl.cells_len])
    intro j h1 h2
    rw [e.cl.cells_len] at h1
    have q : (e.cl.K.cells r).getD j 0 = (e.cl.cells (e.cl.after r)).getD j 0 := by
      rw [e.cl.cells_eq, getD_app, e.cl.cells_len, ite_eq_left h1]
    have v : (e.cl.cells (e.cl.after r)).getD j 0 = (e.cl.cells s).getD j 0 := by
      rw [← q, ← cr, cellsOf_getD _ _ _ (by omega), getD_set_eq, ite_eq_right (by omega),
        Bget _ (by omega), Ecell _ (by omega) (by omega), show e.cl.K.sg.nargs + j -
        e.cl.K.sg.nargs = j by omega]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      List.getElem?_eq_getElem (show j < (e.cl.cells (e.cl.after r)).length by
        rw [e.cl.cells_len]; exact h1), Option.getD_some] at v
    exact v

/-- On a refusal that keeps the class's state, the home cells keep the home state. -/
theorem place_refused (e : Entry H) (hs : List W) (hhs : hs.length = 1 + H.K) (r : e.R)
    (hv : e.cl.after r = e.L.view hs) :
    fit (1 + H.K) (place e.cl.k (e.cl.K.sg.ncells - e.cl.k) H.K H.R e.L.π hs (e.cl.K.cells r)) = hs := by
  have kl := e.L.fits.k_le
  apply List.ext_getElem (by simp [fit, hhs])
  intro p h1 h2
  simp only [fit, List.length_map, List.length_range] at h1
  simp only [fit, List.getElem_map, List.getElem_range]
  rw [place, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
    Option.map_some, Option.getD_some]
  rw [show hs[p] = hs.getD p 0 by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]]
  by_cases c : 1 ≤ p ∧ p < 1 + e.cl.k
  · rw [ite_eq_left c, e.cl.cells_eq, getD_app, e.cl.cells_len, ite_eq_left (by omega), hv,
      e.cells_view hs _ (by omega), show 1 + (p - 1) = p by omega]
  · rw [ite_eq_right c, ite_eq_left (by omega)]

/-- **A property a class's steps keep holds of every home cell of that class.** Along any home
history without Joins from zero starts, the state reached is a home state, and if its class
word is `X` (or `0`, a vacant cell) the class's view of it satisfies `P`, for every property
`P` of the class's states that holds of the vacant state (`init`) and that every step of the
class keeps (`keep`). Steps of other classes never touch a cell of class `X`, a refused opening
leaves a vacant cell vacant (`open_refused`), and every step of `X` on its cell is `X`'s own
step on the view (`step_member`). Hypothesis `zeros` is the registration's constant start, as
`Voice.run_latch` and `Cap.run_lineage` take it. -/
theorem run_view_inv (e : Entry H) (me : e ∈ T.es) (P : e.S → Prop) (init : P e.cl.vacant)
    (keep : ∀ c st r, P st → e.cl.stepOf c st = some r → P (e.cl.after r))
    {h : List W → List W} {start : List W → Prop}
    (zeros : ∀ s, start s → s = List.replicate (1 + H.K) 0) {log : Log} {t : List W}
    (hr : Run (T.cls.Step h) (fun _ _ _ _ => False) start log t) :
    ∃ st : H.St, t = st.val ∧
      (st.val.getD 0 0 = BitVec.ofNat 64 e.L.X ∨ st.val.getD 0 0 = 0 → P (e.L.view st.val)) := by
  have vz : e.L.view (List.replicate (1 + H.K) 0) = e.cl.vacant := by
    unfold Lift.view Class.vacant
    congr 1
    funext j
    exact getD_zeros _ _
  have z0 : (List.replicate (1 + H.K) (0 : W)).getD 0 0 = 0 := getD_zeros _ _
  obtain ⟨st, eq, inv⟩ := T.cls.run_inv (fun _ st =>
      (st.val.getD 0 0 = 0 → st.val = List.replicate (1 + H.K) 0) ∧
      (st.val.getD 0 0 = BitVec.ofNat 64 e.L.X → P (e.L.view st.val)))
    (fun s hs => ⟨⟨List.replicate (1 + H.K) 0, by simp⟩, zeros s hs, fun _ => rfl,
      fun hx => absurd (hx.symm.trans z0) (T.xs_pos e me)⟩)
    (fun _ c st r _ _ inv hs => by
      obtain ⟨i1, i2⟩ := inv
      obtain ⟨a, ma, rfl⟩ := Kit.step_some hs
      obtain ⟨e', me', mm⟩ := List.mem_flatMap.mp ma
      obtain ⟨pa', mp', hpair⟩ := List.mem_map.mp mm
      obtain ⟨htag, rfl⟩ := Prod.mk.inj hpair
      show (fun st : H.St => (st.val.getD 0 0 = 0 → st.val = List.replicate (1 + H.K) 0) ∧
        (st.val.getD 0 0 = BitVec.ofNat 64 e.L.X → P (e.L.view st.val)))
        (if e'.admits pa' st.val then (e'.arm pa').ok c st else H.kshape.refuse st e'.L.miss).st
      cases had : e'.admits pa' st.val with
      | false => exact ⟨i1, i2⟩
      | true =>
        have hc := (e'.admits_iff pa' st.val).mp had
        obtain ⟨r', hr'⟩ := stepOf_some e' pa' mp' (e'.L.call pa'.tag c.val) (e'.L.view st.val)
          (view_tag e' pa'.tag c.val)
        show (fun st : H.St => (st.val.getD 0 0 = 0 → st.val = List.replicate (1 + H.K) 0) ∧
          (st.val.getD 0 0 = BitVec.ofNat 64 e.L.X → P (e.L.view st.val)))
          (H.toRes (((e'.cl.stepOf (e'.L.call pa'.tag c.val) (e'.L.view st.val)).map
            (e'.L.cells st.val)).getD [])).st
        rw [hr', Option.map_some, Option.getD_some]
        have new0 : (H.toRes (e'.L.cells st.val r')).st.val.getD 0 0 =
            if (place e'.cl.k (e'.cl.K.sg.ncells - e'.cl.k) H.K H.R e'.L.π st.val
              (e'.cl.K.cells r')).getD (1 + H.K) 0 = 0 then BitVec.ofNat 64 e'.L.X
            else st.val.getD 0 0 := by
          show (fit (1 + H.K) (e'.L.cells st.val r')).getD 0 0 = _
          rw [fit, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega),
            Option.map_some, Option.getD_some]
          unfold Lift.cells
          simp only
          split
          · rw [getD_set_eq, ite_eq_left ⟨rfl, by
              simp only [place, List.length_map, List.length_range]; omega⟩]
          · rw [Lift.place_getD0]
        have same : ∀ X', e'.L.X = X' → (BitVec.ofNat 64 X' : W) = BitVec.ofNat 64 e.L.X → e' = e :=
          fun X' hx hX => inj_of_nodup_map (fun e => (BitVec.ofNat 64 e.L.X : W)) T.es T.xs e' me' e me
            (by rw [← hX, ← hx])
        have xne := T.xs_pos e' me'
        have xne0 := T.xs_pos e me
        by_cases pw : (place e'.cl.k (e'.cl.K.sg.ncells - e'.cl.k) H.K H.R e'.L.π st.val
            (e'.cl.K.cells r')).getD (1 + H.K) 0 = 0
        · rw [ite_eq_left pw] at new0
          refine ⟨fun z => absurd (new0.symm.trans z) xne, fun x => ?_⟩
          obtain rfl := same _ rfl (new0.symm.trans x)
          rw [view_cells]
          refine keep _ _ _ ?_ hr'
          rcases hc with c1 | ⟨-, c0⟩
          · exact i2 (c1.trans (by rfl))
          · rw [i1 c0, vz]; exact init
        · rw [ite_eq_right pw] at new0
          rcases hc with c1 | ⟨hop, c0⟩
          · refine ⟨fun z => absurd (c1.symm.trans (new0.symm.trans z)) xne, fun x => ?_⟩
            obtain rfl := same _ rfl (c1.symm.trans (new0.symm.trans x))
            rw [view_cells]
            exact keep _ _ _ (i2 (c1.trans rfl)) hr'
          · refine ⟨fun _ => ?_, fun x => absurd ((c0.symm.trans (new0.symm.trans x)).symm) xne0⟩
            have ref := open_refused e' pa' mp' hop c.val _ r' hr'
              (by rw [← e'.L.place_why st.val]; exact pw)
            show fit (1 + H.K) (e'.L.cells st.val r') = _
            unfold Lift.cells
            simp only
            rw [ite_eq_right pw, place_refused e' st.val st.property r' ref, i1 c0])
    hr
  refine ⟨st, eq, fun c => ?_⟩
  rcases c with cx | c0
  · exact inv.2 cx
  · rw [inv.1 c0, vz]
    exact init

end Table

/-- **The capability's soundness at home.** Along any home history without Joins from zero
starts, every home cell of class `2` (or vacant) has a capability view that is `Cap.Sound` of
some list of turns: its meter within its slice, its slice within a word, and, entitled, a
lineage. The transfer is `Table.run_view_inv` applied to `Cap.sound_step`; nothing about the
capability is proved again. -/
theorem home_cap_sound {h : List W → List W} {start : List W → Prop}
    (zeros : ∀ s, start s → s = List.replicate 52 0) {log : Log} {t : List W}
    (hr : Run (homeCls.Step h) (fun _ _ _ _ => False) start log t) :
    ∃ st : home.St, t = st.val ∧ (st.val.getD 0 0 = 2 ∨ st.val.getD 0 0 = 0 →
      ∃ ps, Cap.Sound ps (capLift.view st.val)) :=
  homeTable.run_view_inv capEntry (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun s => ∃ ps, Cap.Sound ps s) ⟨[], fun opened => absurd rfl opened⟩
    (fun _ _ _ ⟨_, inv⟩ run => ⟨_, Cap.sound_step [] inv run⟩) zeros hr

#assert_std_axioms home_fits homeJoin_fits home_accepted_pin Table.open_refused Table.run_view_inv
  home_cap_sound

end PanZk.Bushel.Kit
