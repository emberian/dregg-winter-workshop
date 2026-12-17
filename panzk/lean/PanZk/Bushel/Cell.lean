import PanZk.Zkvm.CycleTab

/-!
# Cells: every compiled bushel operation as a class of the recursive cycle

A *class* is a `BushelProg` that passes the compiler's check. A *cell* is one
history of it. `ports` are the ports under which the cycle registers the
compiled circuit `progCircuit sg p` of any such program: the first `k`
memory cells are the cell's state, the argument words and the remaining
memory cells after the call are published, and the scratch slots, the
incoming result cells, the clock and the control flags are fixed, with the
returned word after the call fixed to `1`.

`sound` holds for every program that passes `BushelProg.ok` and for every
word trace: a trace that satisfies the compiled circuit and meets the fixed
words is one accepted run of `BushelProg.run` on the trace's own argument and
state words. `relation_turn` puts it as the relation the cycle registers,
and `history` is `CycleSound.reaches` at that relation: outside the failure
event an accepted receipt of size `n` is the root of a tree with `n` inner
nodes whose every Step is a `Turn` of the program. A refused call is a turn
whose program leaves the state words as they were and publishes its reason
in a result cell; a program that rejects has no turn at all, because the
returned word is fixed.

`tab_ports` is the control that this is the registration already in use:
the ports of the tab escrow (`CycleTab.ports`, the file
`panzk-zkvm/artifacts/tab_step.ports`) are `ports` at the tab's shape.

What a turn does not establish: that any principal authorized it. The
argument words are published and chosen by whoever makes the step. A
receiver that holds the calls checks each one's Authmesh presentation and
compares the context words it verified with the published ones
(`CycleTab.Call.at_context` for the escrow).
-/

namespace PanZk.Bushel.Cell

open PanZk.Bushel
open PanZk.Compile PanZk.Compile.Proc
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.CycleSound

set_option autoImplicit false

/-! ## Ports of a compiled operation -/

/-- The cycle ports of an operation with `nargs` argument words, `tmp`
    scratch slots and `ncells` memory cells of which the first `k` are
    state, whose output ports start at word `out`.

    Input ports, in order: the arguments, the scratch slots, the cells,
    the clock, the `ok` flag, the return flag, the returned word, the break
    and continue flags. Words `out ..` are the same ports after the call.

    The first `hdr` scratch slots are the *header* of a turn: published
    like the arguments and fixed to nothing. The compiled operation
    restores its scratch slots and its run does not read them
    (`progBody_exec` holds for every content of them), so a header is words
    every turn publishes and no program can depend on: the object a call is
    on and the digest of the signed call, which the receipt's digest then
    binds in order with everything else the turn published. -/
def ports (nargs hdr tmp ncells k : Nat) (fuel : BitVec 64) (out : Nat) : Ports where
  stateIn := (List.range k).map fun j => nargs + tmp + j
  stateOut := (List.range k).map fun j => out + (nargs + tmp + j)
  pub := List.range nargs ++ ((List.range hdr).map fun j => nargs + j) ++
    (List.range (ncells - k)).map fun j => out + (nargs + tmp + (k + j))
  fixed :=
    ((List.range (tmp - hdr)).map fun j => (nargs + hdr + j, 0#64)) ++
    ((List.range (ncells - k)).map fun j => (nargs + tmp + (k + j), 0#64)) ++
    [(nargs + tmp + ncells, fuel), (nargs + tmp + ncells + 1, 1#64),
     (nargs + tmp + ncells + 2, 0#64), (nargs + tmp + ncells + 3, 0#64),
     (nargs + tmp + ncells + 4, 0#64), (nargs + tmp + ncells + 5, 0#64),
     (out + (nargs + tmp + ncells + 3), 1#64)]

/-- The registered ports of the tab escrow step are `ports` at its shape:
    seven arguments, fifteen scratch slots, twelve cells of which eight are
    state, and the fuel of the small bucket. -/
theorem tab_ports (out : Nat) :
    PanZk.Zkvm.CycleTab.portsAt out = ports 7 0 15 12 8 4#64 out := rfl

/-- The argument words a trace carries. -/
def argsOf (nargs : Nat) (w : Nat → BitVec 64) : List (BitVec 64) :=
  (List.range nargs).map w

/-- The scratch slots a trace starts from: its header words, then zeros. -/
def tmpOf (nargs hdr tmp : Nat) (w : Nat → BitVec 64) : List (BitVec 64) :=
  ((List.range hdr).map fun j => nargs + j).map w ++ List.replicate (tmp - hdr) 0#64

/-- The memory a trace starts from: its state words, then zero result
    cells. -/
def memOf (nargs tmp ncells k : Nat) (w : Nat → BitVec 64) : List (BitVec 64) :=
  ((List.range k).map fun j => nargs + tmp + j).map w ++ List.replicate (ncells - k) 0#64

/-! ## Ports of a machine state -/

theorem encodeP_var (L : Layout) (s : St) (i : Nat) (hi : i < L.nvars) (h : i < nPortsP L) :
    encodeP L s ⟨i, h⟩ = (s.m.vars.getD i 0).toNat := by
  have h1 : i < nPorts L := by simp only [nPorts]; omega
  simp only [encodeP, h1, ↓reduceDIte, encode, hi, ↓reduceIte]

theorem encodeP_clock (L : Layout) (s : St) (h : L.nvars + L.ncells < nPortsP L) :
    encodeP L s ⟨L.nvars + L.ncells, h⟩ = s.m.clock.toNat := by
  have h1 : L.nvars + L.ncells < nPorts L := by simp only [nPorts]; omega
  have h2 : ¬ (L.nvars + L.ncells < L.nvars) := by omega
  simp [encodeP, encode, h1, h2]

theorem encodeP_ok (L : Layout) (s : St) (h : L.nvars + L.ncells + 1 < nPortsP L) :
    encodeP L s ⟨L.nvars + L.ncells + 1, h⟩ = if s.m.ok then 1 else 0 := by
  have h1 : L.nvars + L.ncells + 1 < nPorts L := by simp only [nPorts]; omega
  have h2 : ¬ (L.nvars + L.ncells + 1 < L.nvars) := by omega
  have h3 : ¬ (L.nvars + L.ncells + 1 < L.nvars + L.ncells) := by omega
  simp [encodeP, encode, h1, h2, h3]

theorem encodeP_ret (L : Layout) (s : St) (h : nPorts L < nPortsP L) :
    encodeP L s ⟨nPorts L, h⟩ = if s.ret then 1 else 0 := by
  simp [encodeP]

theorem encodeP_brk (L : Layout) (s : St) (h : nPorts L + 2 < nPortsP L) :
    encodeP L s ⟨nPorts L + 2, h⟩ = if s.brk then 1 else 0 := by
  have h0 : ¬ (nPorts L + 2 < nPorts L) := by omega
  simp [encodeP, h0]

theorem encodeP_cnt (L : Layout) (s : St) (h : nPorts L + 3 < nPortsP L) :
    encodeP L s ⟨nPorts L + 3, h⟩ = if s.cnt then 1 else 0 := by
  have h0 : ¬ (nPorts L + 3 < nPorts L) := by omega
  simp [encodeP, h0]

/-! ## Lists read by index -/

private theorem getD_map_range (f : Nat → BitVec 64) (n i : Nat) (r : List (BitVec 64))
    (h : i < n) : ((List.range n).map f ++ r).getD i 0#64 = f i := by
  have hl : i < ((List.range n).map f).length := by simpa using h
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
  simp [h]

private theorem getD_append_zeros (l : List (BitVec 64)) (n i : Nat) (h : l.length ≤ i) :
    (l ++ List.replicate n 0#64).getD i 0#64 = 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, List.getElem?_replicate]
  split <;> rfl

private theorem getD_append_right' (l r : List (BitVec 64)) (i : Nat) (h : l.length ≤ i) :
    (l ++ r).getD i 0#64 = r.getD (i - l.length) 0#64 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

/-- A list read at `a, a + 1, …, a + n - 1` by a function that agrees with
    it there is the list's segment. -/
private theorem map_range_segment (l : List (BitVec 64)) (g : Nat → BitVec 64) (a n : Nat)
    (h : a + n ≤ l.length) (e : ∀ j, j < n → g j = l.getD (a + j) 0#64) :
    (List.range n).map g = (l.drop a).take n := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have hl : a + i < l.length := by omega
    have ei := e i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at ei
    simp [hi, ei, List.getElem?_eq_getElem hl]
  · simp [hi]
    omega

/-! ## Soundness of the ports, for every program -/

/-- A trace that meets the fixed words of `ports` carries, on the input
    ports of a layout of that shape, the start state of an operation on the
    trace's argument and state words. -/
private theorem ports_in (L : Layout) (nargs hdr tmp ncells k : Nat) (fuel : BitVec 64)
    (out : Nat) (hv : L.nvars = nargs + tmp) (hc : L.ncells = ncells) (hk : k ≤ ncells)
    (hh : hdr ≤ tmp) (w : Nat → BitVec 64)
    (fixed : ∀ q ∈ (ports nargs hdr tmp ncells k fuel out).fixed, w q.1 = q.2) :
    ∀ i : Fin (nPortsP L), (w i.val).toNat =
      encodeP L (progIn (argsOf nargs w) (memOf nargs tmp ncells k w)
        (tmpOf nargs hdr tmp w) fuel) i := by
  have f_tmp : ∀ j, j < tmp - hdr → w (nargs + hdr + j) = 0#64 := fun j hj =>
    fixed (nargs + hdr + j, 0#64) (by
      simp only [ports, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨j, hj, rfl⟩))
  have f_res : ∀ j, j < ncells - k → w (nargs + tmp + (k + j)) = 0#64 := fun j hj =>
    fixed (nargs + tmp + (k + j), 0#64) (by
      simp only [ports, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨j, hj, rfl⟩))
  have f_tail : ∀ q ∈ [(nargs + tmp + ncells, fuel), (nargs + tmp + ncells + 1, 1#64),
      (nargs + tmp + ncells + 2, 0#64), (nargs + tmp + ncells + 3, 0#64),
      (nargs + tmp + ncells + 4, 0#64), (nargs + tmp + ncells + 5, 0#64),
      (out + (nargs + tmp + ncells + 3), (1#64 : BitVec 64))], w q.1 = q.2 := fun q hq =>
    fixed q (by simp only [ports, List.mem_append]; exact Or.inr hq)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at f_tail
  obtain ⟨f_clock, f_ok, f_ret, f_rv, f_brk, f_cnt, _⟩ := f_tail
  have np : nPorts L = nargs + tmp + ncells + 2 := by simp only [nPorts]; omega
  rintro ⟨i, hi⟩
  have hi' : i < nargs + tmp + ncells + 6 := by simp only [nPortsP] at hi; omega
  show (w i).toNat = _
  by_cases c1 : i < nargs
  · rw [encodeP_var L _ i (by omega) hi]
    show (w i).toNat = ((argsOf nargs w ++ tmpOf nargs hdr tmp w).getD i 0#64).toNat
    rw [argsOf, getD_map_range w nargs i _ c1]
  have alen : (argsOf nargs w).length = nargs := by simp [argsOf]
  by_cases c2h : i < nargs + hdr
  · rw [encodeP_var L _ i (by omega) hi]
    show (w i).toNat = ((argsOf nargs w ++ tmpOf nargs hdr tmp w).getD i 0#64).toNat
    obtain ⟨j, rfl⟩ : ∃ j, i = nargs + j := ⟨i - nargs, by omega⟩
    rw [getD_append_right' _ _ _ (by rw [alen]; omega), alen, Nat.add_sub_cancel_left, tmpOf,
      List.map_map, getD_map_range _ hdr j _ (by omega)]
    rfl
  by_cases c2 : i < nargs + tmp
  · rw [encodeP_var L _ i (by omega) hi]
    show (w i).toNat = ((argsOf nargs w ++ tmpOf nargs hdr tmp w).getD i 0#64).toNat
    obtain ⟨j, rfl⟩ : ∃ j, i = nargs + hdr + j := ⟨i - (nargs + hdr), by omega⟩
    rw [getD_append_right' _ _ _ (by rw [alen]; omega), tmpOf,
      getD_append_zeros _ _ _ (by simp [alen]; omega), f_tmp j (by omega)]
  by_cases c3 : i < nargs + tmp + k
  · obtain ⟨j, rfl⟩ : ∃ j, i = L.nvars + j := ⟨i - L.nvars, by omega⟩
    rw [encodeP_mem L _ j (by omega) hi]
    show (w (L.nvars + j)).toNat = ((memOf nargs tmp ncells k w).getD j 0#64).toNat
    rw [memOf, List.map_map, getD_map_range _ k j _ (by omega), hv]
    rfl
  by_cases c4 : i < nargs + tmp + ncells
  · obtain ⟨j, rfl⟩ : ∃ j, i = L.nvars + j := ⟨i - L.nvars, by omega⟩
    rw [encodeP_mem L _ j (by omega) hi]
    show (w (L.nvars + j)).toNat = ((memOf nargs tmp ncells k w).getD j 0#64).toNat
    rw [memOf, getD_append_zeros _ _ _ (by simp; omega)]
    obtain ⟨r, rfl⟩ : ∃ r, j = k + r := ⟨j - k, by omega⟩
    rw [hv, f_res r (by omega)]
  by_cases c5 : i = nargs + tmp + ncells
  · obtain rfl : i = L.nvars + L.ncells := by omega
    rw [encodeP_clock L _ hi]
    show (w (L.nvars + L.ncells)).toNat = fuel.toNat
    rw [hv, hc, f_clock]
  by_cases c6 : i = nargs + tmp + ncells + 1
  · obtain rfl : i = L.nvars + L.ncells + 1 := by omega
    rw [encodeP_ok L _ hi]
    show (w (L.nvars + L.ncells + 1)).toNat = 1
    rw [hv, hc, f_ok]
    rfl
  by_cases c7 : i = nargs + tmp + ncells + 2
  · obtain rfl : i = nPorts L := by omega
    rw [encodeP_ret L _ hi]
    show (w (nPorts L)).toNat = 0
    rw [np, f_ret]
    rfl
  by_cases c8 : i = nargs + tmp + ncells + 3
  · obtain rfl : i = nPorts L + 1 := by omega
    rw [encodeP_rv L _ hi]
    show (w (nPorts L + 1)).toNat = (0#64 : BitVec 64).toNat
    rw [np, f_rv]
  by_cases c9 : i = nargs + tmp + ncells + 4
  · obtain rfl : i = nPorts L + 2 := by omega
    rw [encodeP_brk L _ hi]
    show (w (nPorts L + 2)).toNat = 0
    rw [np, f_brk]
    rfl
  · obtain rfl : i = nPorts L + 3 := by omega
    rw [encodeP_cnt L _ hi]
    show (w (nPorts L + 3)).toNat = 0
    rw [np, f_cnt]
    rfl

/-- **Every satisfying trace under the cell ports is one accepted run of
    the program.** For every program that passes the compiler's check,
    every number `k` of state cells and every word trace of the compiled
    circuit that meets the fixed words: the program, run on the trace's
    argument words and on memory holding the trace's state words and zero
    result cells, accepts, and the trace carries the committed cells on its
    memory ports after the call. The run is the same whatever the `hdr`
    header words are. No assumption is made about how the trace was
    produced.

    `ticks` is the one fact about the program beyond `ok`: its runs fit the
    fuel the ports fix. Each class discharges it from its own tick count
    (the escrow by `padProg`, which fixes the count of every run). -/
theorem sound (sg : ProgSig) (p : BushelProg) (ok : p.ok sg = true) (hdr k : Nat)
    (hk : k ≤ sg.ncells) (hh : hdr ≤ progTmp sg p) (fuel : BitVec 64)
    (ticks : ∀ env, 1 + (p.run sg env).2.2 ≤ fuel.toNat)
    (w : Nat → BitVec 64) (sat : (progCircuit sg p).Sat w)
    (fixed : ∀ q ∈ (ports sg.nargs hdr (progTmp sg p) sg.ncells k fuel
      (progCircuit sg p).outputOffset).fixed, w q.1 = q.2) :
    ∃ cells : List (BitVec 64),
      (p.run sg (opEnv (argsOf sg.nargs w)
        (memOf sg.nargs (progTmp sg p) sg.ncells k w))).1 = some cells ∧
      cells.length = sg.ncells ∧
      ∀ j, j < sg.ncells →
        w ((progCircuit sg p).outputOffset + (sg.nargs + progTmp sg p + j)) =
          cells.getD j 0#64 := by
  have hv : (progLayout sg p).nvars = sg.nargs + progTmp sg p := by
    simp only [progLayout, progTmp]; omega
  have hc : (progLayout sg p).ncells = sg.ncells := rfl
  have hin := ports_in (progLayout sg p) sg.nargs hdr (progTmp sg p) sg.ncells k fuel
    (progCircuit sg p).outputOffset hv hc hk hh w fixed
  have hargs : (argsOf sg.nargs w).length = sg.nargs := by simp [argsOf]
  have hcells : (memOf sg.nargs (progTmp sg p) sg.ncells k w).length = sg.ncells := by
    simp [memOf]; omega
  obtain ⟨rv, mem⟩ := compileBushelProg_wprg_ports sg p ok (argsOf sg.nargs w)
    (memOf sg.nargs (progTmp sg p) sg.ncells k w) (tmpOf sg.nargs hdr (progTmp sg p) w) fuel
    hargs hcells (by simp [tmpOf]; omega) (ticks _) w sat hin
  have one : w ((progCircuit sg p).outputOffset + (nPorts (progLayout sg p) + 1)) = 1#64 := by
    have e : nPorts (progLayout sg p) + 1 = sg.nargs + progTmp sg p + sg.ncells + 3 := by
      simp only [nPorts]; omega
    rw [e]
    exact fixed (_, 1#64) (by simp [ports])
  cases run : (p.run sg (opEnv (argsOf sg.nargs w)
      (memOf sg.nargs (progTmp sg p) sg.ncells k w))).1 with
  | none =>
    rw [run, one] at rv
    exact absurd (show (1#64 : BitVec 64) = 0#64 from rv) (by decide)
  | some cells =>
    refine ⟨cells, rfl, BushelProg.run_cells_length sg p _ cells run, fun j hj => ?_⟩
    have m := mem j hj
    rw [run, hv] at m
    exact m

/-! ## The relation the cycle registers -/

/-- One turn of a class with `k` state cells: from state `s`, publishing
    `x`, to state `t`. Some argument words make the program accept on
    memory holding `s` and zero result cells; `t` is the first `k`
    committed cells, and `x` is the argument words, the `hdr` header words
    and the remaining committed cells. The header is any words: the run
    does not read them. -/
def Turn (sg : ProgSig) (p : BushelProg) (hdr k : Nat) (s x t : List (BitVec 64)) : Prop :=
  ∃ args header cells : List (BitVec 64), args.length = sg.nargs ∧ header.length = hdr ∧
    (p.run sg (opEnv args (s ++ List.replicate (sg.ncells - k) 0#64))).1 = some cells ∧
    x = args ++ header ++ cells.drop k ∧ t = cells.take k

/-- The ports of the class of `p` with `hdr` header words, `k` state cells
    and fuel `fuel`. -/
def classPorts (sg : ProgSig) (p : BushelProg) (hdr k : Nat) (fuel : BitVec 64) : Ports :=
  ports sg.nargs hdr (progTmp sg p) sg.ncells k fuel (progCircuit sg p).outputOffset

/-- The registered relation of a compiled program relates only its turns,
    for every state, published words and successor. -/
theorem relation_turn (sg : ProgSig) (p : BushelProg) (ok : p.ok sg = true) (hdr k : Nat)
    (hk : k ≤ sg.ncells) (hh : hdr ≤ progTmp sg p) (fuel : BitVec 64)
    (ticks : ∀ env, 1 + (p.run sg env).2.2 ≤ fuel.toNat)
    {s x t : List (BitVec 64)}
    (h : Relation (progCircuit sg p) (classPorts sg p hdr k fuel) s x t) :
    Turn sg p hdr k s x t := by
  obtain ⟨w, sat, fixed, rfl, rfl, rfl⟩ := h
  obtain ⟨cells, run, len, mem⟩ := sound sg p ok hdr k hk hh fuel ticks w sat fixed
  refine ⟨argsOf sg.nargs w, ((List.range hdr).map fun j => sg.nargs + j).map w, cells,
    by simp [argsOf], by simp, run, ?_, ?_⟩
  · show (List.range sg.nargs ++ _ ++ _).map w = _
    rw [List.map_append, List.map_append]
    congr 1
    rw [List.map_map, map_range_segment cells _ k (sg.ncells - k) (by omega) (fun j hj => by exact mem (k + j) (by omega)),
      List.take_of_length_le (by rw [List.length_drop]; omega)]
  · show (List.map _ (List.range k)).map w = _
    rw [List.map_map, map_range_segment cells _ 0 k (by omega)
      (fun j hj => by rw [Nat.zero_add]; exact mem j (by omega))]
    rfl

variable {A ι : Type} {L : Leaf} {H : Compress} {G : Combine} {keys : KeyList ι} {play : Play ι}
  {e : Experiment A ι} {a : A} {f : Frame} {κ : Kind}
  {count : PanZk.Zkvm.CycleCounter.Counter} {coins : List PanZk.Zkvm.LineFold.E}
  {J : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}

/-- **The history of a cell.** `CycleSound.reaches` at the relation of any
    compiled program: outside the failure event, an accepted receipt of
    size `n` is the root of a tree with exactly `n` inner nodes, every leaf
    at a start the registration admits, every Step a `Turn` of the program and every
    Join an application of the registered join relation, and the tree
    digest of the leaves' starts and the published words is the receipt's
    digest. Two histories
    advanced separately from one receipt are two such trees over a common
    subtree, and a Join of them is one more node.

    Undischarged premises: `Residual` (its docstring names who discharges
    each field) and `ticks` (the class's own tick count). -/
theorem history (sg : ProgSig) (p : BushelProg) (ok : p.ok sg = true) (hdr k : Nat)
    (hk : k ≤ sg.ncells) (hh : hdr ≤ progTmp sg p) (fuel : BitVec 64)
    (ticks : ∀ env, 1 + (p.run sg env).2.2 ≤ fuel.toNat)
    (res : Residual (Relation (progCircuit sg p) (classPorts sg p hdr k fuel)) J L H G keys play e)
    (accepted : Decision keys e a f κ count coins)
    (clean : ¬ Failure A (Relation (progCircuit sg p) (classPorts sg p hdr k fuel)) J L H G keys play κ
      count coins) :
    ∃ log : Log, log.size = PanZk.Zkvm.CycleCounter.value count ∧
      Run (Turn sg p hdr k) J (e.start a) log f.state ∧ log.digest L H G = f.digest := by
  obtain ⟨log, n, run, d⟩ := reaches res accepted clean
  exact ⟨log, n,
    run.mono (fun _ _ _ r => relation_turn sg p ok hdr k hk hh fuel ticks r) (fun _ _ _ _ j => j), d⟩

/-! ## Joins

A Join program is a compiled operation over two states: its first `2 * k`
cells are the left child's state followed by the right child's, and it
leaves the joined state in the cells that held the right child's. It is
registered as the cycle's join program (`CycleSound.JoinRelation`), so a
Join node of a receipt tree is one accepted run of it on its two children's
states. A program that rejects has no run: two states it does not join have
no Join node. -/

/-- The cycle ports of a Join program over two states of `k` words: the
    ports of an operation whose first `2 * k` cells are the state in, except
    that the state out is the `k` cells that held the right child's state,
    after the call. -/
def joinPorts (nargs hdr tmp ncells k : Nat) (fuel : BitVec 64) (out : Nat) : Ports :=
  { ports nargs hdr tmp ncells (2 * k) fuel out with
    stateOut := (List.range k).map fun j => out + (nargs + tmp + (k + j)) }

/-- One Join of two states of `k` words, given as the left state followed by
    the right: some argument words make the program accept on memory holding
    both and zero result cells; the joined state is cells `k .. 2 * k` it
    commits, and the Join publishes the argument words, the `hdr` header
    words and the committed cells after the two states. -/
def JoinTurn (sg : ProgSig) (p : BushelProg) (hdr k : Nat) (lr x t : List (BitVec 64)) : Prop :=
  ∃ args header cells : List (BitVec 64), args.length = sg.nargs ∧ header.length = hdr ∧
    (p.run sg (opEnv args (lr ++ List.replicate (sg.ncells - 2 * k) 0#64))).1 = some cells ∧
    x = args ++ header ++ cells.drop (2 * k) ∧ t = (cells.drop k).take k

/-- The ports of the Join program `p` over states of `k` words. -/
def joinClassPorts (sg : ProgSig) (p : BushelProg) (hdr k : Nat) (fuel : BitVec 64) : Ports :=
  joinPorts sg.nargs hdr (progTmp sg p) sg.ncells k fuel (progCircuit sg p).outputOffset

/-- **The registered Join relation of a compiled program relates only its
    Joins**, for every two child states, published words and joined state.
    No assumption is made about how the trace was produced, nor about the
    lengths of the two child states: the relation sees them concatenated. -/
theorem relation_join (sg : ProgSig) (p : BushelProg) (ok : p.ok sg = true) (hdr k : Nat)
    (hk : 2 * k ≤ sg.ncells) (hh : hdr ≤ progTmp sg p) (fuel : BitVec 64)
    (ticks : ∀ env, 1 + (p.run sg env).2.2 ≤ fuel.toNat)
    {l r x t : List (BitVec 64)}
    (h : JoinRelation (progCircuit sg p) (joinClassPorts sg p hdr k fuel) l r x t) :
    JoinTurn sg p hdr k (l ++ r) x t := by
  obtain ⟨w, sat, fixed, sin, rfl, rfl⟩ := h
  obtain ⟨cells, run, len, mem⟩ := sound sg p ok hdr (2 * k) hk hh fuel ticks w sat fixed
  refine ⟨argsOf sg.nargs w, ((List.range hdr).map fun j => sg.nargs + j).map w, cells,
    by simp [argsOf], by simp, ?_, ?_, ?_⟩
  · rw [← sin]
    exact run
  · show (List.range sg.nargs ++ _ ++ _).map w = _
    rw [List.map_append, List.map_append]
    congr 1
    rw [List.map_map, map_range_segment cells _ (2 * k) (sg.ncells - 2 * k) (by omega)
      (fun j hj => by exact mem (2 * k + j) (by omega)),
      List.take_of_length_le (by rw [List.length_drop]; omega)]
  · show (List.map _ (List.range k)).map w = _
    rw [List.map_map, map_range_segment cells _ k k (by omega)
      (fun j hj => by exact mem (k + j) (by omega))]

#assert_std_axioms sound relation_turn history relation_join

end PanZk.Bushel.Cell
