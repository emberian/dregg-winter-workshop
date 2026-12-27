-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Bushel.SolanaSquaredConfluent
import PanZk.Bushel.Home

/-!
# A home on SolanaSquared: escrows, capabilities and voices of one owner, and money that moves by its word

The home (`PanZk.Bushel.Kit.home`) is the three classes of the kit as one class with one program. `homeSpec` is it as a bushel,
and `home_books` that a cell holds what its escrow has. A `House` is an account of such cells by name, with lamports and tokens beside
them that are free of any escrow; the machine of `panzk_zkvm::solana_squared::home`, which runs the program Lean emitted for the class
(`home_step.wprog`, `home_join.wprog`) and has nothing else of it. There a principal is the number of an account the owner let in, or of
an author, and the account's leg or the author's post is what makes a call its (`Host.admits`).

* `house_books`: what a house holds, free and in escrow, changes by what its steps move, so its port backs it for good (`home_kept`).
* `free_needs_the_owner`: what is free goes down by the owner's own call, or by a fill under a capability whose root is the owner.
* `fill_within`: such a fill is by the capability's holder, on a venue and for an asset its grant covers, before its expiry, and what it
  spends is added to a meter that stays within the grant's slice.
* `act_within`: a call of a cell for somebody else is by the holder of a capability of theirs that has the operation on that cell.
-/

namespace PanZk.Bushel.SolanaSquaredInterop

open PanZk.Bushel
open PanZk.Bushel.Kit (W Name Home Table Entry Lift fit home homeCls homeJoin homeTable escrowLift capLift voiceLift capEntry)
open PanZk.Zkvm.SolanaSquared (LegStatement)

set_option autoImplicit false

/-! ## A table's step -/

section Tables

variable {H : Home} (T : Table H)

/-- A step of a home is the home's refusal, or the step of the class whose operation the call names. -/
theorem table_cases {c : H.Call} {s : H.St} {r : H.Res} (h : T.cls.stepOf c s = some r) :
    ∃ e ∈ T.es, r = H.kshape.refuse s e.L.miss ∨
      ∃ pa ∈ e.cl.parms, c.val.getD 0 0 = BitVec.ofNat 64 (e.tagOf pa) ∧ ∃ r', e.cl.stepOf (e.L.call pa.tag c.val) (e.L.view s.val) = some r' ∧ r = H.toRes (e.L.cells s.val r') ∧
        (s.val.getD 0 0 = BitVec.ofNat 64 e.L.X ∨ (e.L.opens pa.tag = true ∧ s.val.getD 0 0 = 0)) := by
  obtain ⟨a, mem, rfl⟩ := Kit.step_some h
  obtain ⟨e, me, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨pa, mp, eq⟩ := List.mem_map.1 mem
  obtain ⟨tag, rfl⟩ := Prod.mk.inj eq
  have run : (e.arm pa).run T.cls.K.refuse c s = if e.admits pa s.val = true then
      H.toRes (((e.cl.stepOf (e.L.call pa.tag c.val) (e.L.view s.val)).map (e.L.cells s.val)).getD [])
    else H.kshape.refuse s e.L.miss := rfl
  refine ⟨e, me, ?_⟩
  rw [run]
  by_cases ad : e.admits pa s.val = true
  · obtain ⟨r', hr⟩ := Table.stepOf_some e pa mp _ (e.L.view s.val) (Table.view_tag e pa.tag c.val)
    refine .inr ⟨pa, mp, tag.symm, r', hr, ?_, (e.admits_iff pa s.val).1 ad⟩
    rw [ite_eq_left ad, hr]; rfl
  · rw [ite_eq_right ad]; exact .inl rfl

/-- A class's refusal leaves the home's state. -/
theorem cells_still (e : Entry H) (s : H.St) (r : e.R) (same : e.cl.after r = e.L.view s.val)
    (code : (place e.cl.k (e.cl.K.sg.ncells - e.cl.k) H.K H.R e.L.π s.val (e.cl.K.cells r)).getD (1 + H.K) 0 ≠ 0) :
    (H.toRes (e.L.cells s.val r)).st = s := by
  have kl := e.L.fits.k_le
  refine Subtype.ext ?_
  show fit (1 + H.K) (e.L.cells s.val r) = s.val
  unfold Lift.cells
  simp only [ite_eq_right code]
  apply List.ext_getElem (by simp [fit, s.property])
  intro i h1 h2
  simp only [fit, List.length_map, List.length_range] at h1
  simp only [fit, List.getElem_map, List.getElem_range, place, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show i < 1 + H.K + H.R by omega), Option.map_some, Option.getD_some]
  by_cases c : 1 ≤ i ∧ i < 1 + e.cl.k
  · rw [ite_eq_left c, e.cl.cells_eq, same, Lift.view, e.cl.cells_of,
      List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD]
    rw [show 1 + (i - 1) = i by omega, List.getElem?_eq_getElem h2, Option.getD_some]
  · rw [ite_eq_right c, ite_eq_left h1, List.getElem?_eq_getElem h2, Option.getD_some]

end Tables

/-! ## The home as a bushel -/

/-- The class word of a cell. -/
def clsOf (s : home.St) : W := s.val.getD 0 0

def homeWhy (r : home.Res) : W := r.res.getD 0 0

/-- An escrow's delta is home results `1` and `2` when home result `3` is `1`. The results of the other classes are not deltas. -/
def homeDeltas (r : home.Res) : DeltaVec := if clsOf r.st = 3 ∧ r.res.getD 3 0 = 1 then [⟨r.res.getD 1 0, r.res.getD 2 0⟩] else []

/-- What a cell holds: what its escrow has. -/
def homeHeld (s : home.St) (a : AssetId) : Int := if clsOf s = 3 then escrowHeld (escrowLift.view s.val) a else 0

def homeInv (s : home.St) : Prop := clsOf s = 3 → Escrow.Inv (escrowLift.view s.val)

theorem res_getD (l : List W) (j : Nat) : (home.toRes l).res.getD j 0 = l.getD (52 + j) 0 := by
  show (l.drop 52).getD j 0 = _
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem cls_toRes (l : List W) : clsOf (home.toRes l).st = l.getD 0 0 := by
  show (fit 52 l).getD 0 0 = _
  rfl

theorem placed_escrow (hs : List W) (r : Escrow.Result) (j : Nat) (hj : j < 4) :
    (place 51 4 51 4 Kit.escrowπ hs r.cells).getD (52 + j) 0 = [r.why, r.dAsset, r.dDelta, r.n].getD j 0 := by
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem placed_cap (hs : List W) (r : Cap.Result) : (place 36 4 51 4 id hs r.cells).getD 52 0 = r.why := rfl

theorem placed_voice (hs : List W) (r : Voice.Result) : (place 9 1 51 4 id hs r.cells).getD 52 0 = r.why := rfl

/-- What a step of the home does to a cell: nothing, with a reason; or it leaves a cell of the class it was called for, accepted by
the class's own step, which only a cell of that class, or a vacant one, takes. -/
inductive HomeStep (c : home.Call) (s : home.St) (r : home.Res) : Prop where
  | refused (code : homeWhy r ≠ 0) (st : r.st = s) (quiet : homeDeltas r = [])
  | escrow (t : Nat) (lt : t < 256) (tag : c.val.getD 0 0 = BitVec.ofNat 64 (3 * 256 + t)) (r' : Escrow.Result) (ok : Escrow.step (escrowLift.call t c.val) (escrowLift.view s.val) = some r') (code : r'.why = 0)
      (from_ : clsOf s = 3 ∨ (t = 3 ∧ clsOf s = 0)) (cls : clsOf r.st = 3) (view : escrowLift.view r.st.val = r'.st)
      (why : homeWhy r = 0) (deltas : homeDeltas r = if r'.n = 1 then [⟨r'.dAsset, r'.dDelta⟩] else [])
  | cap (t : Nat) (lt : t < 256) (tag : c.val.getD 0 0 = BitVec.ofNat 64 (2 * 256 + t)) (r' : Cap.Result) (ok : Cap.step (capLift.call t c.val) (capLift.view s.val) = some r') (code : r'.why = 0)
      (from_ : clsOf s = 2 ∨ clsOf s = 0) (cls : clsOf r.st = 2) (view : capLift.view r.st.val = r'.st) (why : homeWhy r = 0)
      (root : r.res.getD 1 0 = r'.root)
  | voice (t : Nat) (lt : t < 256) (tag : c.val.getD 0 0 = BitVec.ofNat 64 (1 * 256 + t)) (from_ : clsOf s = 1 ∨ clsOf s = 0) (cls : clsOf r.st = 1) (why : homeWhy r = 0)

theorem three_ne : ((3 : W) = 2 → False) ∧ ((3 : W) = 1 → False) ∧ ((2 : W) = 3 → False) ∧ ((1 : W) = 3 → False) ∧ ((0 : W) = 3 → False) := by
  decide

theorem home_step {c : home.Call} {s : home.St} {r : home.Res} (h : homeCls.stepOf c s = some r) : HomeStep c s r := by
  have tagged := h
  obtain ⟨e, me, h⟩ := table_cases homeTable h
  have quiet : ∀ y : W, homeDeltas (home.kshape.refuse s y) = [] := fun y => by
    unfold homeDeltas
    rw [ite_eq_right]
    exact fun ⟨_, n⟩ => absurd (show (0 : W) = 1 from n) (by decide)
  simp only [homeTable, List.mem_cons, List.not_mem_nil, or_false] at me
  rcases me with rfl | rfl | rfl
  -- the voice
  · rcases h with rfl | ⟨pa, mp, tag, r', ok, rfl, at_⟩
    · exact .refused (show (32 : W) ≠ 0 by decide) rfl (quiet _)
    replace at_ : clsOf s = 1 ∨ clsOf s = 0 := at_.imp id (·.2)
    have placed := placed_voice s.val r'
    by_cases code : r'.why = 0
    · have cells : voiceLift.cells s.val r' = (place 9 1 51 4 id s.val r'.cells).set 0 1 := by
        show (if (place 9 1 51 4 id s.val r'.cells).getD 52 0 = 0 then _ else _) = _
        rw [placed, ite_eq_left code]; rfl
      refine .voice pa.tag (voiceLift.tags_lt pa mp) tag at_ ?_ ?_
      · show clsOf (home.toRes (voiceLift.cells s.val r')).st = 1
        rw [cls_toRes, cells]; rfl
      · show (home.toRes (voiceLift.cells s.val r')).res.getD 0 0 = 0
        rw [res_getD, cells]; exact code
    · have still := cells_still ⟨_, _, _, _, Voice.cls, voiceLift⟩ s r' (Voice.step_refused ok code)
        (show (place 9 1 51 4 id s.val r'.cells).getD 52 0 ≠ 0 by rw [placed]; exact code)
      have cells : voiceLift.cells s.val r' = place 9 1 51 4 id s.val r'.cells := by
        show (if (place 9 1 51 4 id s.val r'.cells).getD 52 0 = 0 then _ else _) = _
        rw [placed, ite_eq_right code]; rfl
      refine .refused ?_ still ?_
      · show (home.toRes (voiceLift.cells s.val r')).res.getD 0 0 ≠ 0
        rw [res_getD, cells]; exact fun z => code (placed.symm.trans z)
      · unfold homeDeltas
        rw [ite_eq_right]
        rw [show (home.toRes (voiceLift.cells s.val r')).st = s from still]
        rintro ⟨x, _⟩
        rcases at_ with y | y <;> rw [y] at x <;> revert x <;> decide
  -- the capability
  · rcases h with rfl | ⟨pa, mp, tag, r', ok, rfl, at_⟩
    · exact .refused (show (32 : W) ≠ 0 by decide) rfl (quiet _)
    replace at_ : clsOf s = 2 ∨ clsOf s = 0 := at_.imp id (·.2)
    have placed := placed_cap s.val r'
    by_cases code : r'.why = 0
    · have cells : capLift.cells s.val r' = (place 36 4 51 4 id s.val r'.cells).set 0 2 := by
        show (if (place 36 4 51 4 id s.val r'.cells).getD 52 0 = 0 then _ else _) = _
        rw [placed, ite_eq_left code]; rfl
      refine .cap pa.tag (capLift.tags_lt pa mp) tag r' ok code at_ ?_ (Table.view_cells capEntry s.val r') ?_ ?_
      · show clsOf (home.toRes (capLift.cells s.val r')).st = 2
        rw [cls_toRes, cells]; rfl
      · show (home.toRes (capLift.cells s.val r')).res.getD 0 0 = 0
        rw [res_getD, cells]; exact code
      · show (home.toRes (capLift.cells s.val r')).res.getD 1 0 = r'.root
        rw [res_getD, cells]; rfl
    · have still := cells_still capEntry s r' (Cap.step_refused ok code)
        (show (place 36 4 51 4 id s.val r'.cells).getD 52 0 ≠ 0 by rw [placed]; exact code)
      have cells : capLift.cells s.val r' = place 36 4 51 4 id s.val r'.cells := by
        show (if (place 36 4 51 4 id s.val r'.cells).getD 52 0 = 0 then _ else _) = _
        rw [placed, ite_eq_right code]; rfl
      refine .refused ?_ still ?_
      · show (home.toRes (capLift.cells s.val r')).res.getD 0 0 ≠ 0
        rw [res_getD, cells]; exact fun z => code (placed.symm.trans z)
      · unfold homeDeltas
        rw [ite_eq_right]
        rw [show (home.toRes (capLift.cells s.val r')).st = s from still]
        rintro ⟨x, _⟩
        rcases at_ with y | y <;> rw [y] at x <;> revert x <;> decide
  -- the escrow
  · rcases h with rfl | ⟨pa, mp, tag, r', ok, rfl, at_⟩
    · exact .refused (show (32 : W) ≠ 0 by decide) rfl (quiet _)
    replace at_ : clsOf s = 3 ∨ (pa.tag = 3 ∧ clsOf s = 0) := at_.imp id fun x => ⟨by simpa [escrowLift] using x.1, x.2⟩
    have placed := placed_escrow s.val r'
    have p0 : (place 51 4 51 4 Kit.escrowπ s.val r'.cells).getD 52 0 = r'.why := placed 0 (by decide)
    by_cases code : r'.why = 0
    · have cells : escrowLift.cells s.val r' = (place 51 4 51 4 Kit.escrowπ s.val r'.cells).set 0 3 := by
        show (if (place 51 4 51 4 Kit.escrowπ s.val r'.cells).getD 52 0 = 0 then _ else _) = _
        rw [p0, ite_eq_left code]; rfl
      have cls : clsOf (home.toRes (escrowLift.cells s.val r')).st = 3 := by rw [cls_toRes, cells]; rfl
      have res : ∀ j, j < 4 → (home.toRes (escrowLift.cells s.val r')).res.getD j 0 = [r'.why, r'.dAsset, r'.dDelta, r'.n].getD j 0 := by
        intro j hj
        rw [res_getD, cells, ← placed j hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
      refine .escrow pa.tag (escrowLift.tags_lt pa mp) tag r' ok code at_ cls (Table.view_cells ⟨_, _, _, _, Escrow.cls, escrowLift⟩ s.val r') ((res 0 (by decide)).trans code) ?_
      unfold homeDeltas
      rw [res 1 (by decide), res 2 (by decide), res 3 (by decide)]
      simp only [cls, true_and]
      rfl
    · obtain ⟨st, n, -, -⟩ := Escrow.step_refused ok code
      have still := cells_still ⟨_, _, _, _, Escrow.cls, escrowLift⟩ s r' st
        (show (place 51 4 51 4 Kit.escrowπ s.val r'.cells).getD 52 0 ≠ 0 by rw [p0]; exact code)
      have cells : escrowLift.cells s.val r' = place 51 4 51 4 Kit.escrowπ s.val r'.cells := by
        show (if (place 51 4 51 4 Kit.escrowπ s.val r'.cells).getD 52 0 = 0 then _ else _) = _
        rw [p0, ite_eq_right code]; rfl
      have res : ∀ j, j < 4 → (home.toRes (escrowLift.cells s.val r')).res.getD j 0 = [r'.why, r'.dAsset, r'.dDelta, r'.n].getD j 0 := by
        intro j hj; rw [res_getD, cells, placed j hj]
      refine .refused ?_ still ?_
      · show (home.toRes (escrowLift.cells s.val r')).res.getD 0 0 ≠ 0
        rw [res 0 (by decide)]; exact code
      · unfold homeDeltas
        rw [res 3 (by decide), ite_eq_right]
        rintro ⟨_, x⟩
        have : r'.n = 1 := x
        rw [n] at this
        revert this; decide

/-- The words of a home call that are of its context. A home tag is the class times 256 and the operation, and a grant's bits are operations. -/
def homeSpeaks (x : AuthCtx) (c : home.Call) : Bool :=
  c.val.getD 1 0 == x.caller && c.val.getD 2 0 == x.actsFor ((c.val.getD 0 0).toNat % 256) && c.val.getD 3 0 == x.grant.offset &&
    c.val.getD 4 0 == x.sliceEnd && c.val.getD 5 0 == x.verifiedEra

def homeDecides : Decides homeCls where
  why := homeWhy
  deltas := homeDeltas
  speaks := homeSpeaks
  still c s r h w := by
    rcases home_step h with ⟨_, st, _⟩ | ⟨_, _, _, _, _, _, _, _, _, z⟩ | ⟨_, _, _, _, _, _, _, _, _, z⟩ | ⟨_, _, _, _, _, z⟩
    · exact st
    all_goals exact absurd z w

/-- **A cell's books**: its escrow stays well formed, and what it holds changes by the deltas the program published. -/
theorem home_books {c : home.Call} {s : home.St} {r : home.Res} (i : homeInv s) (h : homeCls.stepOf c s = some r) :
    homeInv r.st ∧ ∀ a, homeHeld r.st a = homeHeld s a + DeltaVec.net (homeDeltas r) a := by
  obtain ⟨n32, n31, n23, n13, n03⟩ := three_ne
  have none : ∀ {t : home.St}, clsOf t ≠ 3 → homeInv t ∧ ∀ a, homeHeld t a = 0 := fun ne =>
    ⟨fun e => absurd e ne, fun a => by unfold homeHeld; rw [ite_eq_right ne]⟩
  have bare : ∀ {r : home.Res}, clsOf r.st ≠ 3 → homeDeltas r = [] := fun ne => by unfold homeDeltas; rw [ite_eq_right fun x => ne x.1]
  rcases home_step h with ⟨_, st, q⟩ | ⟨t, _, _, r', ok, code, at_, cls, view, _, deltas⟩ | ⟨_, _, _, _, _, _, at_, cls, _, _, _⟩ | ⟨_, _, _, at_, cls, _⟩
  · rw [st, q]; exact ⟨i, fun a => by simp⟩
  · have inv : Escrow.Inv (escrowLift.view s.val) ∧ ∀ a, homeHeld s a = escrowHeld (escrowLift.view s.val) a := by
      rcases at_ with e | ⟨rfl, e⟩
      · exact ⟨i e, fun a => by unfold homeHeld; rw [ite_eq_left e]⟩
      · -- only an opening is taken on a vacant cell, and it finds nothing in it
        have tag : (escrowLift.call 3 c.val).tag = 3 := rfl
        obtain ⟨all, -⟩ := (show Escrow.Accepted _ _ r' from ⟨ok, code⟩).at (a := Escrow.open_) (by rw [tag]; simp [Escrow.arms])
        have seq := beq_iff_eq.1 (all ((escrowLift.view s.val).seq == 0, .occupied) List.mem_cons_self)
        refine ⟨fun nz => absurd seq nz, fun a => ?_⟩
        unfold homeHeld escrowHeld
        rw [ite_eq_right (by rw [e]; exact n03), show Escrow.escrowed (escrowLift.view s.val) = 0 by
          rw [Escrow.escrowed]; exact ite_eq_left (Or.inl seq)]
        split <;> rfl
    obtain ⟨inv', -⟩ := Escrow.step_conserves ok inv.1
    refine ⟨fun _ => view ▸ inv', fun a => ?_⟩
    rw [inv.2, deltas, homeHeld, ite_eq_left cls, view]
    exact escrow_books ok inv.1 a
  · have e : clsOf r.st ≠ 3 := by rw [cls]; exact n23
    have e' : clsOf s ≠ 3 := at_.elim (fun x => by rw [x]; exact n23) fun x => by rw [x]; exact n03
    exact ⟨(none e).1, fun a => by rw [(none e).2, (none e').2, bare e]; rfl⟩
  · have e : clsOf r.st ≠ 3 := by rw [cls]; exact n13
    have e' : clsOf s ≠ 3 := at_.elim (fun x => by rw [x]; exact n13) fun x => by rw [x]; exact n03
    exact ⟨(none e).1, fun a => by rw [(none e).2, (none e').2, bare e]; rfl⟩

theorem home_vacant : homeInv homeCls.vacant := fun e => absurd e (by decide)

/-- **The home of voices, capabilities and escrows as a bushel.** -/
def homeSpec : BushelSpec := classSpec homeCls homeDecides homeInv home_vacant fun _ _ _ i h => (home_books i h).1

/-- And as an account. -/
def homeHost (H : Nat × home.St → Digest50) (admits : LegStatement → Session homeSpec → Prop) : Host homeSpec where
  p := ()
  H := H
  sense := .takes
  held := homeHeld
  books _ s c _ _ i h a := by
    obtain ⟨r, e, -, rfl, rfl⟩ := classSpec_accepted h
    show _ = _ + 1 * _
    rw [Int.one_mul]
    exact (home_books i e).2 a
  admits := admits

/-! ## A house -/

/-- The name a cell was opened under: seven words, at the place its class has them. A vacant cell has none. -/
def nameOf (s : home.St) : Name :=
  let at_ := if clsOf s = 1 then 3 else if clsOf s = 2 then 30 else 45
  Name.ofFn fun i => s.val.getD (at_ + i) 0

/-- What a venue paid for an order: `amount` of `spends` for `paid` of `gets`, or nothing for nothing. -/
structure Trade where
  venue : Name
  spends : AssetId
  gets : AssetId
  amount : Nat
  paid : Nat

/-- What the trade costs. -/
def Trade.cost (t : Trade) : Nat := if t.paid = 0 then 0 else t.amount

/-- An account's cells by name, and what it has free of them. -/
structure House where
  cells : List (Name × home.St)
  free : AssetId → Nat

inductive HouseOp where
  /-- A call of a cell. -/
  | turn (k : Name) (c : home.Call)
  /-- The holder of the capability `g` calls the cell `k` for the capability's root, by the exercise `e`. -/
  | act (g : Name) (e : home.Call) (k : Name) (c : home.Call)
  /-- The capability `p` vouches for the one derived from it, `k`. Whoever asks: the two cells decide. -/
  | vouch (p k : Name)
  /-- Anybody pays in. -/
  | fund (a : AssetId) (n : Nat)
  /-- The owner pays out. -/
  | pay (a : AssetId) (n : Nat)
  /-- The holder of the capability `k` trades with a venue, by the exercise `c`. -/
  | fill (k : Name) (c : home.Call) (t : Trade)

inductive HouseRefusal where
  | cell (r : ClassRefusal)
  /-- A cell opened under one name, that says another. -/
  | misnamed
  | notOwner
  /-- More than is free, or than an amount can be. -/
  | funds
  /-- Not an exercise for this trade by a holder under the owner's root. -/
  | grant

/-- The owner is the first member of its house. -/
def owner : PrincipalId := 1

/-- The operation a capability has to have for a trade: one no operation of a cell is. -/
def tradeBit : W := 4294967296

/-- An amount an account can move at once. -/
def movable (n : Nat) : Bool := decide (n < 2 ^ 63)

def goes (a : AssetId) (n : Nat) : AssetDelta := ⟨a, -(BitVec.ofNat 64 n)⟩
def comes (a : AssetId) (n : Nat) : AssetDelta := ⟨a, BitVec.ofNat 64 n⟩

/-- The words of an exercise for the trade `t`. -/
def exercises (c : home.Call) (t : Trade) : Bool :=
  c.val.getD 0 0 == 514 && c.val.getD 8 0 == tradeBit && c.val.getD 9 0 == BitVec.ofNat 64 t.cost && c.val.getD 10 0 == t.spends &&
    t.venue.is (c.val.getD 11 0) (c.val.getD 12 0) (c.val.getD 13 0) (c.val.getD 14 0) (c.val.getD 15 0) (c.val.getD 16 0) (c.val.getD 17 0)

/-- The words of an exercise for the call `c` of the cell `k`, which is `s`: the operation, no charge, and the cell. What a call may
draw it checks against the slice it is given. -/
def exercisesFor (e : home.Call) (k : Name) (s : home.St) (c : home.Call) : Bool :=
  e.val.getD 0 0 == 514 && e.val.getD 8 0 == 1#64 <<< ((c.val.getD 0 0).toNat % 256) && e.val.getD 9 0 == 0 && e.val.getD 10 0 == clsOf s &&
    k.is (e.val.getD 11 0) (e.val.getD 12 0) (e.val.getD 13 0) (e.val.getD 14 0) (e.val.getD 15 0) (e.val.getD 16 0) (e.val.getD 17 0)

/-- The words of a call by `x` for the root an exercise published, within the slice it published. -/
def speaksFor (x : AuthCtx) (r : home.Res) (c : home.Call) : Bool :=
  c.val.getD 1 0 == x.caller && c.val.getD 2 0 == r.res.getD 1 0 && c.val.getD 3 0 == r.res.getD 2 0 && c.val.getD 4 0 == r.res.getD 3 0 &&
    c.val.getD 5 0 == x.verifiedEra

def cellAt (s : House) (k : Name) : home.St := (lookup k s.cells).getD homeCls.vacant

def houseStep : StepFn House Unit HouseOp HouseRefusal := fun x _ s o =>
  match o with
  | .turn k c =>
    match homeSpec.step x () (cellAt s k) c with
    | .refused r => .refused (.cell r)
    | .accepted (t, ds) => if nameOf t = k then .accepted ({ s with cells := store k t s.cells }, ds) else .refused .misnamed
  | .act g e k c =>
    if exercisesFor e k (cellAt s k) c && homeSpeaks x e && (x.grant.offset == 0) && decide (g ≠ k) then
      match homeCls.stepOf e (cellAt s g) with
      | none => .refused (.cell .unnamed)
      | some r =>
        if homeWhy r = 0 && speaksFor x r c then
          match homeCls.stepOf c (cellAt s k) with
          | none => .refused (.cell .unnamed)
          | some q =>
            if homeWhy q = 0 then
              if nameOf q.st = k then .accepted ({ s with cells := store k q.st (store g r.st s.cells) }, homeDeltas q)
              else .refused .misnamed
            else .refused (.cell (.code (homeWhy q)))
        else .refused .grant
    else .refused .grant
  | .vouch p k =>
    match Kit.joinStep homeJoin.arms 0 (cellAt s p) (cellAt s k) with
    | none => .refused .grant
    | some t => .accepted ({ s with cells := store k t s.cells }, [])
  | .fund a n => if movable n then .accepted ({ s with free := fun b => if b = a then s.free b + n else s.free b }, [comes a n]) else .refused .funds
  | .pay a n =>
    if x.caller = owner then
      if movable n && decide (n ≤ s.free a) then
        .accepted ({ s with free := fun b => if b = a then s.free b - n else s.free b }, [goes a n])
      else .refused .funds
    else .refused .notOwner
  | .fill k c t =>
    if exercises c t && homeSpeaks x c && (x.grant.offset == 0) then
      match homeCls.stepOf c (cellAt s k) with
      | none => .refused (.cell .unnamed)
      | some r =>
        if homeWhy r = 0 then
          if r.res.getD 1 0 = owner then
            if movable t.cost && movable t.paid && decide (t.cost ≤ s.free t.spends) && decide (t.spends ≠ t.gets) then
              .accepted (⟨store k r.st s.cells, fun b => (if b = t.spends then s.free b - t.cost else s.free b) + if b = t.gets then t.paid else 0⟩,
                [goes t.spends t.cost, comes t.gets t.paid])
            else .refused .funds
          else .refused .grant
        else .refused (.cell (.code (homeWhy r)))
    else .refused .grant

def houseInv (s : House) : Prop := ∀ e ∈ s.cells, homeInv e.2

def houseHeld (s : House) (a : AssetId) : Int := (s.free a : Int) + heldAll homeHeld s.cells a

theorem net_goes {n : Nat} (h : movable n = true) (a b : AssetId) : DeltaVec.net [goes a n] b = if a = b then -(n : Int) else 0 := by
  have h := of_decide_eq_true h
  have e : (-(BitVec.ofNat 64 n)).toInt = -(n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    by_cases z : n = 0
    · subst z; decide
    · rw [Nat.mod_eq_of_lt (by omega)]; split <;> omega
  simp only [goes, DeltaVec.net, e]; split <;> omega

theorem net_comes {n : Nat} (h : movable n = true) (a b : AssetId) : DeltaVec.net [comes a n] b = if a = b then (n : Int) else 0 := by
  have h := of_decide_eq_true h
  have e : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]; split <;> omega
  simp only [comes, DeltaVec.net, e]; split <;> omega

theorem cellAt_inv {s : House} (i : houseInv s) (k : Name) : homeInv (cellAt s k) := by
  unfold cellAt
  cases g : lookup k s.cells with
  | none => exact home_vacant
  | some t => exact i _ (mem_lookup g)

/-- A cell put in the place of the one that was there. -/
theorem held_put {s : House} (k : Name) (t : home.St) (a : AssetId) :
    heldAll homeHeld (store k t s.cells) a = heldAll homeHeld s.cells a - homeHeld (cellAt s k) a + homeHeld t a := by
  rw [heldAll_store]
  unfold cellAt
  cases g : lookup k s.cells with
  | none =>
    have : homeHeld homeCls.vacant a = 0 := by unfold homeHeld; exact ite_eq_right (by decide)
    simp only [Option.getD_none, this]
  | some t => simp only [Option.getD_some]

/-- What an accepted step of a house was. -/
inductive HouseStep (x : AuthCtx) (s s' : House) (ds : DeltaVec) : HouseOp → Prop where
  | turn (k : Name) (c : home.Call) (t : home.St) (ok : homeSpec.step x () (cellAt s k) c = .accepted (t, ds)) (name : nameOf t = k)
      (eq : s' = { s with cells := store k t s.cells }) : HouseStep x s s' ds (.turn k c)
  | act (g : Name) (e : home.Call) (k : Name) (c : home.Call) (r q : home.Res) (words : exercisesFor e k (cellAt s k) c = true)
      (speaks : homeSpeaks x e = true) (ne : g ≠ k) (ok : homeCls.stepOf e (cellAt s g) = some r) (code : homeWhy r = 0)
      (for_ : speaksFor x r c = true) (ok' : homeCls.stepOf c (cellAt s k) = some q) (code' : homeWhy q = 0) (name : nameOf q.st = k)
      (eq : s' = { s with cells := store k q.st (store g r.st s.cells) }) (d : ds = homeDeltas q) : HouseStep x s s' ds (.act g e k c)
  | vouch (p k : Name) (t : home.St) (ok : Kit.joinStep homeJoin.arms 0 (cellAt s p) (cellAt s k) = some t)
      (eq : s' = { s with cells := store k t s.cells }) (d : ds = []) : HouseStep x s s' ds (.vouch p k)
  | fund (a : AssetId) (n : Nat) (m : movable n = true) (eq : s' = { s with free := fun b => if b = a then s.free b + n else s.free b })
      (d : ds = [comes a n]) : HouseStep x s s' ds (.fund a n)
  | pay (a : AssetId) (n : Nat) (own : x.caller = owner) (m : movable n = true) (le : n ≤ s.free a)
      (eq : s' = { s with free := fun b => if b = a then s.free b - n else s.free b }) (d : ds = [goes a n]) : HouseStep x s s' ds (.pay a n)
  | fill (k : Name) (c : home.Call) (t : Trade) (r : home.Res) (words : exercises c t = true) (speaks : homeSpeaks x c = true)
      (ok : homeCls.stepOf c (cellAt s k) = some r) (code : homeWhy r = 0) (root : r.res.getD 1 0 = owner)
      (m : movable t.cost = true) (m' : movable t.paid = true) (le : t.cost ≤ s.free t.spends) (ne : t.spends ≠ t.gets)
      (eq : s' = ⟨store k r.st s.cells, fun b => (if b = t.spends then s.free b - t.cost else s.free b) + if b = t.gets then t.paid else 0⟩)
      (d : ds = [goes t.spends t.cost, comes t.gets t.paid]) : HouseStep x s s' ds (.fill k c t)

theorem house_accepted {x : AuthCtx} {s s' : House} {o : HouseOp} {ds : DeltaVec} (h : houseStep x () s o = .accepted (s', ds)) :
    HouseStep x s s' ds o := by
  cases o with
  | turn k c =>
    simp only [houseStep] at h
    split at h
    · cases h
    · rename_i t ds' e
      split at h
      · rename_i n; cases h; exact .turn k c t e n rfl
      · cases h
  | act g e k c =>
    simp only [houseStep] at h
    split at h
    · rename_i w
      simp only [Bool.and_eq_true, decide_eq_true_eq] at w
      split at h
      · cases h
      · rename_i r ok
        split at h
        · rename_i u
          simp only [Bool.and_eq_true, decide_eq_true_eq] at u
          split at h
          · cases h
          · rename_i q ok'
            split at h
            · rename_i code'
              split at h
              · rename_i name; cases h; exact .act g e k c r q w.1.1.1 w.1.1.2 w.2 ok u.1 u.2 ok' code' name rfl rfl
              · cases h
            · cases h
        · cases h
    · cases h
  | vouch p k =>
    simp only [houseStep] at h
    split at h
    · cases h
    · rename_i t e; cases h; exact .vouch p k t e rfl rfl
  | fund a n =>
    simp only [houseStep] at h
    split at h
    · rename_i m; cases h; exact .fund a n m rfl rfl
    · cases h
  | pay a n =>
    simp only [houseStep] at h
    split at h
    · rename_i own
      split at h
      · rename_i m
        simp only [Bool.and_eq_true, decide_eq_true_eq] at m
        cases h; exact .pay a n own m.1 m.2 rfl rfl
      · cases h
    · cases h
  | fill k c t =>
    simp only [houseStep] at h
    split at h
    · rename_i w
      simp only [Bool.and_eq_true] at w
      split at h
      · cases h
      · rename_i r e
        split at h
        · rename_i code
          split at h
          · rename_i root
            split at h
            · rename_i m
              simp only [Bool.and_eq_true, decide_eq_true_eq] at m
              cases h; exact .fill k c t r w.1.1 w.1.2 e code root m.1.1.1 m.1.1.2 m.1.2 m.2 rfl rfl
            · cases h
          · cases h
        · cases h
    · cases h

theorem exercises_tag {c : home.Call} {t : Trade} (h : exercises c t = true) : c.val.getD 0 0 = 514 := by
  simp only [exercises, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1

theorem exercisesFor_tag {e c : home.Call} {k : Name} {s : home.St} (h : exercisesFor e k s c = true) : e.val.getD 0 0 = 514 := by
  simp only [exercisesFor, Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1

/-- An exercise at home is the capability class's own exercise, on the view of the cell. -/
theorem exercise_step {c : home.Call} {s : home.St} {r : home.Res} (tag : c.val.getD 0 0 = 514) (h : homeCls.stepOf c s = some r)
    (code : homeWhy r = 0) : ∃ r' : Cap.Result, Cap.Accepted (capLift.call 2 c.val) (capLift.view s.val) r' ∧
      capLift.view r.st.val = r'.st ∧ r.res.getD 1 0 = r'.root ∧ clsOf r.st = 2 ∧ (clsOf s = 2 ∨ clsOf s = 0) := by
  have num : ∀ {k u : Nat}, u < 256 → c.val.getD 0 0 = BitVec.ofNat 64 (k * 256 + u) → k < 4 → k * 256 + u = 514 := by
    intro k u lt e lk
    rw [tag] at e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact this.symm
  rcases home_step h with ⟨z, _, _⟩ | ⟨u, lt, tg, _, _, _, _, _, _, _, _⟩ | ⟨u, lt, tg, r', ok, z, at_, cls, view, _, root⟩ | ⟨u, lt, tg, _, _, _⟩
  · exact absurd code z
  · have := num lt tg (by decide); omega
  · obtain rfl : u = 2 := by have := num lt tg (by decide); omega
    exact ⟨r', ⟨ok, z⟩, view, root, cls, at_⟩
  · have := num lt tg (by decide); omega

/-- **A house's books.** Its cells stay well formed, and what it holds of each asset, free and in escrow, changes by what the step moved. -/
theorem house_books {x : AuthCtx} {s s' : House} {o : HouseOp} {ds : DeltaVec} (i : houseInv s) (h : houseStep x () s o = .accepted (s', ds)) :
    houseInv s' ∧ ∀ a, houseHeld s' a = houseHeld s a + DeltaVec.net ds a := by
  have put : ∀ {k : Name} {t : home.St}, homeInv t → ∀ e ∈ store k t s.cells, homeInv e.2 := fun it e m =>
    (mem_store m).elim (fun eq => eq ▸ it) (i e)
  cases house_accepted h with
  | turn k c t ok name eq =>
    subst eq
    obtain ⟨r, e, -, rfl, rfl⟩ := classSpec_accepted ok
    obtain ⟨it, b⟩ := home_books (cellAt_inv i k) e
    refine ⟨put it, fun a => ?_⟩
    have b : homeHeld (homeCls.after r) a = homeHeld (cellAt s k) a + DeltaVec.net (homeDecides.deltas r) a := b a
    simp only [houseHeld, held_put, b]; omega
  | act g e k c r q words speaks ne ok code for_ ok' code' name eq d =>
    subst eq d
    obtain ⟨_, _, _, _, cls, was⟩ := exercise_step (exercisesFor_tag words) ok code
    obtain ⟨ir, _⟩ := home_books (cellAt_inv i g) ok
    obtain ⟨iq, b⟩ := home_books (cellAt_inv i k) ok'
    have apart : cellAt { s with cells := store g r.st s.cells } k = cellAt s k := by unfold cellAt; rw [lookup_store, ite_eq_right ne]
    refine ⟨fun e m => (mem_store m).elim (fun eq => eq ▸ iq) (put ir e), fun a => ?_⟩
    have n : (2 : W) ≠ 3 := by decide
    have h1 : homeHeld r.st a = 0 := by unfold homeHeld; rw [cls]; exact ite_eq_right n
    have h2 : homeHeld (cellAt s g) a = 0 := by unfold homeHeld; exact ite_eq_right (was.elim (fun x => by rw [x]; exact n) fun x => by rw [x]; decide)
    have two := held_put (s := { s with cells := store g r.st s.cells }) k q.st a
    rw [apart] at two
    simp only [houseHeld, two, held_put, b a, h1, h2]; omega
  | vouch p k t ok eq d =>
    subst eq d
    have e : clsOf t = 2 := by
      obtain ⟨-, two, -, eq⟩ := Kit.home_join ok
      show t.val.getD 0 0 = 2
      rw [eq, ← two]; rfl
    have e' : clsOf (cellAt s k) = 2 := (Kit.home_join ok).2.1
    have n : (2 : W) ≠ 3 := by decide
    refine ⟨put fun x => absurd (e.symm.trans x) n, fun a => ?_⟩
    have h1 : homeHeld t a = 0 := by unfold homeHeld; rw [e]; exact ite_eq_right n
    have h2 : homeHeld (cellAt s k) a = 0 := by unfold homeHeld; rw [e']; exact ite_eq_right n
    simp only [houseHeld, held_put, h1, h2, DeltaVec.net_nil]; omega
  | fund a n m eq d =>
    subst eq d
    refine ⟨i, fun b => ?_⟩
    simp only [houseHeld, net_comes m, eq_comm (a := a)]; split <;> push_cast <;> omega
  | pay a n own m le eq d =>
    subst eq d
    refine ⟨i, fun b => ?_⟩
    simp only [houseHeld, net_goes m, eq_comm (a := a)]; split
    · rename_i e; subst e; omega
    · omega
  | fill k c t r words speaks ok code root m m' le ne eq d =>
    subst eq d
    obtain ⟨it, b⟩ := home_books (cellAt_inv i k) ok
    -- an exercise is a call of a capability, whose cell holds nothing
    have still : homeDeltas r = [] := by
      obtain ⟨_, _, _, _, cls, _⟩ := exercise_step (exercises_tag words) ok code
      unfold homeDeltas; rw [cls]; exact ite_eq_right fun x => absurd x.1 (by decide)
    refine ⟨put it, fun a => ?_⟩
    have b := b a
    rw [still, DeltaVec.net_nil] at b
    rw [show [goes t.spends t.cost, comes t.gets t.paid] = [goes t.spends t.cost] ++ [comes t.gets t.paid] from rfl, DeltaVec.net_append,
      net_goes m, net_comes m']
    simp only [houseHeld, held_put, b, eq_comm (a := t.spends), eq_comm (a := t.gets)]
    by_cases e : a = t.spends
    · subst e; simp only [ite_true, ite_eq_right ne]; push_cast; omega
    · simp only [ite_eq_right e]; split <;> push_cast <;> omega

/-- **What is free goes by the owner's word**: it goes down when the owner pays, or by a trade under a capability (`fill_within`). -/
theorem free_needs_the_owner {x : AuthCtx} {s s' : House} {o : HouseOp} {ds : DeltaVec} (h : houseStep x () s o = .accepted (s', ds))
    {a : AssetId} (less : s'.free a < s.free a) :
    (x.caller = owner ∧ ∃ n, o = .pay a n) ∨ ∃ k c t, o = .fill k c t ∧ t.spends = a ∧ s.free a = s'.free a + t.cost := by
  cases house_accepted h with
  | turn k c t ok name eq => subst eq; exact absurd less (Nat.lt_irrefl _)
  | act g e k c r q _ _ _ _ _ _ _ _ _ eq d => subst eq; exact absurd less (Nat.lt_irrefl _)
  | vouch p k t ok eq d => subst eq; exact absurd less (Nat.lt_irrefl _)
  | fund b n m eq d => subst eq; simp only at less; split at less <;> omega
  | pay b n own m le eq d =>
    subst eq; simp only at less
    split at less
    · rename_i e; subst e; exact .inl ⟨own, n, rfl⟩
    · omega
  | fill k c t r words speaks ok code root m m' le ne eq d =>
    subst eq; simp only at less ⊢
    split at less
    · rename_i e; subst e
      refine .inr ⟨k, c, t, rfl, rfl, ?_⟩
      simp only [ite_true, ite_eq_right ne]; omega
    · omega

/-- **A trade stays inside its grant.** The caller of an accepted fill holds the capability it names, whose root is the owner; the
capability was not dropped, and was vouched for by the one it was derived from since its last use, if it was derived; its grant has the
operation, on this venue and for this asset, at the era the ledger is at; and what the trade cost is on its meter, within its slice. -/
theorem fill_within {x : AuthCtx} {s s' : House} {k : Name} {c : home.Call} {t : Trade} {ds : DeltaVec}
    (h : houseStep x () s (.fill k c t) = .accepted (s', ds)) :
    let g := capLift.view (cellAt s k).val
    let g' := capLift.view (cellAt s' k).val
    x.caller = g.holder ∧ g.root = owner ∧ g.dropped = 0 ∧ Cap.Entitled g ∧ g.grant.Admits tradeBit t.spends t.venue x.verifiedEra ∧
      g'.spent.toNat = g.spent.toNat + t.cost ∧ g'.spent.toNat ≤ g.cap.toNat ∧ g'.vouched = 0 := by
  cases house_accepted h with
  | fill _ _ _ r words speaks ok code root m m' le ne eq d =>
    subst eq
    obtain ⟨r', acc, view, rt, _, _⟩ := exercise_step (exercises_tag words) ok code
    obtain ⟨caller, alive, ent, _, admits, sum, room, used, rr, _, _⟩ := Cap.accepted_exercise acc rfl
    simp only [exercises, Bool.and_eq_true, beq_iff_eq] at words
    simp only [homeSpeaks, Bool.and_eq_true, beq_iff_eq] at speaks
    obtain ⟨⟨⟨⟨_, bit⟩, cost⟩, spends⟩, venue⟩ := words
    have after : cellAt ⟨store k r.st s.cells, fun b => (if b = t.spends then s.free b - t.cost else s.free b) + if b = t.gets then t.paid else 0⟩ k
        = r.st := by unfold cellAt; rw [lookup_store, ite_eq_left rfl]; rfl
    have venue := (Kit.Name.is_iff _ _ _ _ _ _ _ _).1 venue
    have pays : ((capLift.call 2 c.val).p1).toNat = t.cost := by
      show (c.val.getD 9 0).toNat = _
      have := of_decide_eq_true m
      rw [cost, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [after, view]
    refine ⟨speaks.1.1.1.1.symm.trans caller, rr.symm.trans (rt.symm.trans root), alive, ent, ?_, by rw [sum, pays], room, used⟩
    rw [venue, ← spends, ← bit, ← speaks.2]; exact admits

/-- **Who acts for another holds its grant.** The caller of an accepted `act` holds the capability it names, which was not dropped and is
vouched for; the capability's grant has the call's operation on this very cell, at the era the ledger is at; and the call acts for the
root of that grant, within its slice. -/
theorem act_within {x : AuthCtx} {s s' : House} {g k : Name} {e c : home.Call} {ds : DeltaVec}
    (h : houseStep x () s (.act g e k c) = .accepted (s', ds)) :
    let q := capLift.view (cellAt s g).val
    x.caller = q.holder ∧ q.dropped = 0 ∧ Cap.Entitled q ∧
      q.grant.Admits (1#64 <<< ((c.val.getD 0 0).toNat % 256)) (clsOf (cellAt s k)) k x.verifiedEra ∧
      c.val.getD 1 0 = x.caller ∧ c.val.getD 2 0 = q.root ∧ c.val.getD 5 0 = x.verifiedEra := by
  cases house_accepted h with
  | act _ _ _ _ r q words speaks ne ok code for_ ok' code' name eq d =>
    obtain ⟨r', acc, _, rt, _, _⟩ := exercise_step (exercisesFor_tag words) ok code
    obtain ⟨caller, alive, ent, _, admits, _, _, _, rr, _, _⟩ := Cap.accepted_exercise acc rfl
    simp only [exercisesFor, Bool.and_eq_true, beq_iff_eq] at words
    simp only [homeSpeaks, Bool.and_eq_true, beq_iff_eq] at speaks
    simp only [speaksFor, Bool.and_eq_true, beq_iff_eq] at for_
    obtain ⟨⟨⟨⟨_, bit⟩, _⟩, cls⟩, target⟩ := words
    have target := (Kit.Name.is_iff _ _ _ _ _ _ _ _).1 target
    refine ⟨speaks.1.1.1.1.symm.trans caller, alive, ent, ?_, for_.1.1.1.1, for_.1.1.1.2.trans (rt.trans rr), for_.2⟩
    rw [← cls, ← bit, ← speaks.2, target]; exact admits

/-- **A house as a bushel.** -/
def houseSpec : BushelSpec where
  State := House
  Params := Unit
  Op := HouseOp
  Refusal := HouseRefusal
  init _ := ⟨[], fun _ => 0⟩
  step := houseStep
  Inv _ s := houseInv s
  inv_init _ _ m := by cases m
  inv_step _ _ _ _ _ _ i h := (house_books i h).1

/-- **A house as an account.** `home_kept` of it: what it has free and in escrow is in its port for good. -/
def houseHost (H : Nat × House → Digest50) (admits : LegStatement → Session houseSpec → Prop) : Host houseSpec where
  p := ()
  H := H
  sense := .takes
  held := houseHeld
  books _ _ _ _ _ i h a := by
    show _ = _ + 1 * _
    rw [Int.one_mul]
    exact (house_books i h).2 a
  admits := admits

/-- Replay all prior calls from the actual initialization. Refused calls
are included in the journal and leave their cell unchanged. -/
theorem house_replayed (calls : List houseSpec.Call) :
    houseInv (houseSpec.fold () (houseSpec.init ()) calls) := by
  suffices replay : ∀ (B : BushelSpec) (p : B.Params) (xs : List B.Call),
      B.Inv p (B.fold p (B.init p) xs) from replay houseSpec () calls
  intro B p xs
  refine IConfluent.fold_inv (B := B) (p := p) (C := fun _ => True) (B.Inv p)
    ?_ xs (B.init p) (fun _ _ => trivial) (B.inv_init p)
  intro x s _ inv
  unfold BushelSpec.next stepNext
  cases h : B.step x.1 p s x.2 with
  | refused => exact inv
  | accepted result =>
    obtain ⟨t, ds⟩ := result
    exact B.inv_step _ _ _ _ _ _ inv h

theorem replayed_house_books (calls : List houseSpec.Call) {x : AuthCtx} {t : House}
    {o : HouseOp} {ds : DeltaVec}
    (ok : houseStep x () (houseSpec.fold () (houseSpec.init ()) calls) o = .accepted (t, ds)) :
    houseInv t ∧ ∀ a, houseHeld t a =
      houseHeld (houseSpec.fold () (houseSpec.init ()) calls) a + DeltaVec.net ds a :=
  house_books (house_replayed calls) ok

/-- The account the ledger has: a house and its board, on which the authors `may` names post digests, of calls to be done later among other
things. `orderless` of it: a set of posts leaves one house. -/
def houseWithBoard (may : PrincipalId → Bool) (H : Nat × (House × Posts Digest50) → Digest50)
    (admits : LegStatement → Session (board houseSpec Digest50 may) → Prop) : Host (board houseSpec Digest50 may) :=
  (houseHost (fun _ => 0) fun _ _ => True).board Digest50 may H admits

theorem house_empty (a : AssetId) : houseHeld (houseSpec.init ()) a = 0 := rfl

#assert_std_axioms table_cases cells_still home_step home_books homeSpec homeHost house_books free_needs_the_owner fill_within act_within houseSpec houseHost
  houseWithBoard

end PanZk.Bushel.SolanaSquaredInterop
