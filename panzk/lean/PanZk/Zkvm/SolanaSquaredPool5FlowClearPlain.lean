-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowClearCollect
import PanZk.Zkvm.SemVmHiddenTiled

/-! Read the logical words of SemVmProgram::assemble_with_room. Its
Keccak I/O slots are sixteen words, with the outputs at columns 8..11.
The committed projection may cut unused rows. The logical pre-cut table
and the pinned room are the inputs here. Reconstruct pointers in time
linear in their one-hot chunks. Prove equality to the existing table
interpretation including the zero fallback on a word with no reading. -/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowClear.Plain

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmLinks (srcTab lg)
open PanZk.Zkvm.HiddenPointer (PLay hostWord tgtWord)
open PanZk.Zkvm.HiddenPlacement PanZk.Zkvm.HiddenLayoutWf
open PanZk.Zkvm.HiddenBookSound (ReadsAs readsAs_unique nameOf shapeTrace readTrace Shape)
open PanZk.Zkvm.HiddenPack (nv widths selector)
open PanZk.Zkvm.HiddenTiled (geometry plan)
open PanZk.Zkvm.SolanaSquared.Book (Dg Word)

set_option autoImplicit false

def digitAt (x off w : Nat) :=
  ((List.range (2 ^ w)).find? (fun j => x.testBit (off+j))).getD 0

def digits (x : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | w :: ws, off => digitAt x off w + 2 ^ w * digits x ws (off + 2 ^ w)

private theorem at_digit {x off w d : Nat} (lt : d < 2 ^ w)
    (one : ∀ j < 2 ^ w, x.testBit (off+j) = decide (j = d)) : digitAt x off w = d := by
  unfold digitAt
  cases h : (List.range (2 ^ w)).find? (fun j => x.testBit (off+j)) with
  | none =>
    have no := List.find?_eq_none.mp h d (List.mem_range.mpr lt)
    exact absurd ((one d lt).trans (decide_eq_true rfl)) no
  | some j =>
    have hj := List.find?_some h
    change x.testBit (off+j) = true at hj
    rw [one j (List.mem_range.mp (List.mem_of_find?_eq_some h))] at hj
    exact of_decide_eq_true hj

private theorem digits_eq (x : Nat) : ∀ (ws : List Nat) (off a : Nat), a < 2 ^ ws.sum →
    (∀ i < ws.length, ∀ v < 2 ^ ws.getD i 0,
      x.testBit (off + ((ws.take i).map (2 ^ ·)).sum + v) =
        decide (v = a / 2 ^ (ws.take i).sum % 2 ^ ws.getD i 0)) →
    digits x ws off = a
  | [], off, a, bound, _ => by simp at bound; simp [digits]; omega
  | w :: ws, off, a, bound, h => by
    have first := h 0 (Nat.zero_lt_succ _)
    simp only [List.getD_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
      Nat.pow_zero, Nat.div_one] at first
    rw [List.sum_cons, Nat.pow_add] at bound
    rw [digits, at_digit (Nat.mod_lt _ (Nat.two_pow_pos w)) first,
      digits_eq x ws _ (a / 2 ^ w) (Nat.div_lt_of_lt_mul bound) ?_, Nat.mod_add_div]
    intro i hi
    have tail := h (i+1) (Nat.succ_lt_succ hi)
    simpa only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ,
      Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_assoc] using tail

def denotes (L : PLay) (x a : Nat) : Bool :=
  decide (a < 2 ^ L.w) && (List.range L.d).all fun i =>
    (List.range (2 ^ L.wd i)).all fun v =>
      x.testBit (L.off i + v) == decide (v = a / 2 ^ L.sh i % 2 ^ L.wd i)

theorem denotes_iff (L : PLay) (x a : Nat) : denotes L x a = true ↔ ReadsAs L x a := by
  simp only [denotes, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq, ReadsAs]

def pointer (L : PLay) (x : Nat) : Word :=
  let a := digits x L.ws 0
  if denotes L x a then BitVec.ofNat 64 a else 0#64

theorem pointer_eq (L : PLay) (x : Nat) : pointer L x = nameOf L x := by
  unfold nameOf pointer
  split
  · rename_i existsName
    have h := Classical.choose_spec existsName
    have eq : digits x L.ws 0 = Classical.choose existsName :=
      digits_eq x _ _ _ h.1 (by simp only [Nat.zero_add]; exact h.2)
    dsimp only
    rw [eq, ite_eq_left ((denotes_iff ..).2 h)]
  · rename_i absent
    dsimp only
    rw [ite_eq_right fun h => absent ⟨_, (denotes_iff ..).1 h⟩]

/-- Share the compiled shape across all word reads from this region.
Keeping the continuation separate prevents the evaluator from moving
compilation and segment selection inside each indexing function. -/
@[noinline] private def prepare {α β : Type} (x : α) (use : α → β) := use x

private def regionTable (G : Geom) (W : Nat → Nat) (src : SemSrc) (lv : Nat) : Tab :=
  prepare (⟨lv, wordVars (compile src), G.sel src, []⟩ : HiddenAligned.AHost) fun host =>
    (src, (List.range (2 ^ lv)).map fun u w => BitVec.ofNat 64 (W (hostWord G.nv host w u)))

private def tables (G : Geom) (b : SemBook) (sh : Shape) (W : Nat → Nat) : SemVmLinks.Trace :=
  { shapeTrace G b sh W with
    tabs := (b.srcs.zip sh.lvs).filterMap fun sl => sl.2.map (regionTable G W sl.1) }

/-- The same lookups as HiddenBookSound.readTrace, with an executable
reader for the link pointers. -/
def read (G : Geom) (b : SemBook) (sh : Shape) (W : Nat → Nat) : SemVmLinks.Trace :=
  let T := tables G b sh W
  let word (x : Nat) : Word := BitVec.ofNat 64 (W x)
  let ptr (L : PLay) (k p u : Nat) : Word := pointer L (W (ptrWord L k p u))
  { T with
    entry := prepare (entryHost G T) fun entry => fun w => word (hostWord G.nv entry w 0)
    arena := (List.range (2 ^ (G.arena.logK - 1))).map fun j =>
      (word (tgtWord G.nv (G.arena.logK - 1) (arenaPart G) 0 j),
       word (tgtWord G.nv (G.arena.logK - 1) (arenaPart G) 1 j))
    sponge := fun j c => word (tgtWord G.nv sh.spongeLg (spongePart G) c j)
    comp := fun src p u c =>
      let t := (srcTab T.tabs src.regionId).getD (src, [])
      word (tgtWord G.nv (lg t.2.length) (compPort G t p ((compile t.1).alignedPorts.idxOf p)) c u)
    execPtr := fun w => ptr (execLay G.sem (G.execP w) T.tabs w)
    arenaPtr := prepare (arenaLay G.sem G.arena G.arenaP T) ptr
    hashPtr := prepare (hashLay G.sem G.hash G.hashP T) ptr }

theorem read_eq (G : Geom) (b : SemBook) (sh : Shape) (W : Nat → Nat) :
    read G b sh W = readTrace G b sh W := by
  unfold read
  rw [show pointer = nameOf from funext fun _ => funext fun _ => pointer_eq ..]
  rfl

/-- From the program's assigned room. Both books have an arena and
lookup hashes. Transparent assembly has no OuterLab padding segment. -/
structure Room where
  lanes : List (Option Nat)
  logK : Nat
  spongeLg : Nat
  mulLg : Option Nat

def Room.shape (r : Room) (abi : StateAbi) (id : Nat) : Shape :=
  ⟨r.lanes, id, false, r.spongeLg, some abi, true⟩

/-- The multiplication records have four words each, the 320-bit mask
segment rounds 5*64 words up to 512. -/
def Room.extra (r : Room) : List Nat :=
  match r.mulLg with
  | none => []
  | some lgN => [lgN + 2, 9]

def Room.geom (r : Room) (b : SemBook) (sh : Shape) : Geom :=
  let layout := HiddenTiled.ordered (plan b sh) r.logK 4 true
  let sel := selector layout r.extra
  let g := geometry (nv (widths layout r.extra)) sel r.logK 12 r.spongeLg
  { g with hash := ⟨10 + r.spongeLg, sel .sponge, 4, (List.range 12).map (64 * ·)⟩ }

/-- Segment coordinates for comparison with Layout::word_range on
the logical table. The two optional intmul segments are at the end of
the plan and participate in the stable placement of all other segments. -/
def Room.ranges (r : Room) (b : SemBook) (abi : StateAbi) (id : Nat) :=
  let layout := orderedLayout r b abi id
  let ws := widths layout r.extra
  (layout.zipIdx.map (fun (kw,i) => (kw.1, HiddenPack.offset ws i, (2 ^ kw.2 : Nat))),
    (2 ^ (nv ws - 6) : Nat))
where
  orderedLayout (r : Room) (b : SemBook) (abi : StateAbi) (id : Nat) :=
    HiddenTiled.ordered (plan b (r.shape abi id)) r.logK 4 true

def load (r : Room) (b : SemBook) (abi : StateAbi) (id : Nat) (words : Array UInt64) :
    Option SemVmLinks.Trace :=
  let sh := r.shape abi id
  let g := r.geom b sh
  if r.lanes.length = b.srcs.length ∧ 2 ≤ r.logK ∧ r.logK % 2 = 0 ∧ 1 ≤ r.spongeLg ∧
      words.size = 2 ^ (g.nv - 6) then
    some (read g b sh (fun i => (words[i]?.getD 0).toNat))
  else none

def execute (g : Installed) (root : Dg) (inbox : Word) (p : Prior) (r : Room)
    (words : Array UInt64) (b : BatchInput) :=
  (load r spendBook ordersAbi ordersId words).bind fun t => executeParent g root inbox p t b

def both (g : Installed) (root : Dg) (inbox : Word) (p : Prior) (r : Room)
    (words : Array UInt64) (b : BatchInput) (c : Room) (owner : Array UInt64) :=
  (load r spendBook ordersAbi ordersId words).bind fun t =>
    (load c Pool5FlowCollect.book Pool5FlowCollect.abi Pool5FlowCollect.entryId owner).bind fun t' =>
      executeBoth g root inbox p t b t'

theorem loaded {r : Room} {book : SemBook} {abi : StateAbi} {id : Nat}
    {words : Array UInt64} {t : SemVmLinks.Trace} (ok : load r book abi id words = some t) :
    let sh := r.shape abi id
    let geom := r.geom book sh
    words.size = 2 ^ (geom.nv - 6) ∧
    t = readTrace geom book sh (fun i => (words[i]?.getD 0).toNat) := by
  dsimp only [load] at ok
  obtain ⟨⟨_, _, _, _, size⟩, result⟩ := guards_passed ok
  exact ⟨size, (Option.some.inj result).symm.trans (read_eq ..)⟩

noncomputable def interpretation (r : Room) (b : SemBook) (abi : StateAbi) (id : Nat)
    (words : Array UInt64) :=
  let sh := r.shape abi id
  readTrace (r.geom b sh) b sh (fun i => (words[i]?.getD 0).toNat)

variable {g : Installed} {root : Dg} {inbox : Word} {p : Prior} {r c : Room}
  {words owner : Array UInt64} {b : BatchInput} {e : Effect}

/-- The actual table interpretation reaches the same public parent and
publishes precisely the order digest it used. -/
theorem execute_sound (ok : execute g root inbox p r words b = some e) :
    let t := interpretation r spendBook ordersAbi ordersId words
    ∃ h : checkTrace t = true, parent g root inbox p (ofTrace t h) b = some e ∧
      Book.dgAt (entrySettledRoots.map t.entry) 0 = e.digest ∧ Received g root inbox p (ofTrace t h) b e := by
  obtain ⟨t, h, run⟩ := Option.bind_eq_some_iff.mp ok
  rw [(loaded h).2] at run
  exact executeParent_sound run

theorem both_sound {k rest post}
    (ok : both g root inbox p r words b c owner = some (e, k, rest, post)) :
    let t := interpretation r spendBook ordersAbi ordersId words
    let u := interpretation c Pool5FlowCollect.book Pool5FlowCollect.abi Pool5FlowCollect.entryId owner
    executeParent g root inbox p t b = some e ∧
      Book.dgAt (entryPreRoots.map u.entry) 0 = e.post ∧
      Book.dgAt (entrySettledRoots.map u.entry) 0 = post ∧
      ∃ h j, collectNext g root inbox p (ofTrace t h) b (collectionOf u j) = some (e, k, rest, post) := by
  obtain ⟨t, ht, run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨u, hu, run⟩ := Option.bind_eq_some_iff.mp run
  rw [(loaded ht).2, (loaded hu).2] at run
  obtain ⟨first, pre, after, _, proof⟩ := both_checked run
  exact ⟨first, pre, after, proof⟩

/-- Low digit 2 of four, high digit 1 of two. Extra or missing bits in
either chunk leave no reading. -/
#tooth two_digits :
    let l : PLay := ⟨0, [], false, [2,1], []⟩
    pointer l 36 = 6 ∧ denotes l 36 6 = true ∧
      pointer l 38 = 0 ∧ denotes l 38 6 = false ∧ pointer l 4 = 0 ∧ denotes l 4 2 = false := by
  decide

#assert_std_axioms pointer_eq read_eq loaded execute_sound both_sound

end PanZk.Zkvm.SolanaSquared.Pool5FlowClear.Plain
