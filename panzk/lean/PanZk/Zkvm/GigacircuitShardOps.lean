-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.GigacircuitSparseRamAlgebra

/-!
# The op records of a RAM shard are a run of the RAM

A shard of `PanZk.Zkvm.GigacircuitSparseRam` holds its reads and writes in time order as records,
and a dictionary of the addresses it touches. Each record names the previous and the next op on
its address by index. `opRowOk` and `dictRowOk` are the conditions the shard book's rows trap on
(`gigaShardOpRowSrc`, `gigaShardDictRowSrc`), each reading only the record itself, its two
neighbours and one dictionary record.

`shardCheck_sound`: a dictionary and a list of records that pass them are `ShardRefinesRam`, the
hypothesis `tree_cancelled_sparse_ram_sound` takes at every leaf. From every memory that agrees
with the pre values, running the ops in order succeeds (each read returns what its address holds)
and ends at the post values.

`shardCheck_complete`: conversely every such run that touches exactly the dictionary's addresses
has records that pass, the ones `traceDictRecs` and `traceOpRecs` build.

The neighbours must name each other. With a forward link alone, an op that no op names takes any
value before it: a read of a value its address never held passes every row.
-/

namespace PanZk.Zkvm.GigacircuitSparseRam

set_option autoImplicit false

/-- One op record. `prev1` is zero on the first op of its slot, and otherwise one more than the
index of the previous op on the slot; `next1` likewise names the next op. `curV` is the value the
address holds before the op. -/
structure OpRec where
  isW : Bool
  slot : Nat
  addr : Nat
  val : Nat
  curV : Nat
  prev1 : Nat
  next1 : Nat
  deriving DecidableEq, Repr

/-- The value the address holds after the op. -/
def OpRec.afterV (r : OpRec) : Nat := if r.isW then r.val else r.curV

/-- The op a record stands for. -/
def OpRec.toOp (r : OpRec) : LocalRamOp :=
  if r.isW then .write r.addr r.val else .read r.addr r.val

/-- A dictionary record: a touched address with its values before and after the shard, and the
index of the first op on it. -/
structure DictRec where
  slot : BoundarySlot
  first : Nat
  deriving DecidableEq, Repr

/-- What the row of op `i` checks. -/
def opRowOk (dict : List DictRec) (ops : List OpRec) (i : Nat) (r : OpRec) : Bool :=
  match dict[r.slot]? with
  | none => false
  | some d =>
    d.slot.addr == r.addr &&
    (r.isW || r.val == r.curV) &&
    (if r.prev1 = 0 then r.curV == d.slot.preVal && d.first == i
     else match ops[r.prev1 - 1]? with
       | none => false
       | some p =>
         decide (r.prev1 - 1 < i) && p.slot == r.slot && p.afterV == r.curV && p.next1 == i + 1) &&
    (if r.next1 = 0 then r.afterV == d.slot.postVal
     else match ops[r.next1 - 1]? with
       | none => false
       | some n => decide (i < r.next1 - 1) && n.slot == r.slot && n.prev1 == i + 1)

/-- What the row of dictionary record `k` checks about the ops. -/
def dictRowOk (ops : List OpRec) (k : Nat) (d : DictRec) : Bool :=
  match ops[d.first]? with
  | none => false
  | some f => f.slot == k && f.prev1 == 0

/-- `p i a` for every element `a` at index `i`, counting from `start`. -/
def allFrom {α : Type} (p : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, a :: as => p i a && allFrom p (i + 1) as

/-- Every check of the shard book on its dictionary and op records. -/
def shardCheck (dict : List DictRec) (ops : List OpRec) : Bool :=
  StrictlySortedSlots (dict.map (·.slot)) &&
  allFrom (dictRowOk ops) 0 dict &&
  allFrom (opRowOk dict ops) 0 ops

/-! ## The row checks as propositions -/

private theorem allFrom_iff {α : Type} (p : Nat → α → Bool) :
    ∀ (l : List α) (s : Nat),
      allFrom p s l = true ↔ ∀ i a, l[i]? = some a → p (s + i) a = true
  | [], _ => by simp [allFrom]
  | b :: l, s => by
    rw [allFrom, Bool.and_eq_true, allFrom_iff p l (s + 1)]
    constructor
    · rintro ⟨h0, h1⟩ i a ha
      cases i with
      | zero => simp at ha; subst ha; exact h0
      | succ i =>
        rw [List.getElem?_cons_succ] at ha
        have := h1 i a ha
        rwa [Nat.add_assoc, Nat.add_comm 1 i] at this
    · intro h
      refine ⟨h 0 b rfl, fun i a ha => ?_⟩
      have := h (i + 1) a (by rw [List.getElem?_cons_succ]; exact ha)
      rwa [Nat.add_assoc, Nat.add_comm 1 i]

/-- What an op's row check says. -/
theorem opRowOk_iff (dict : List DictRec) (ops : List OpRec) (i : Nat) (r : OpRec) :
    opRowOk dict ops i r = true ↔
      ∃ d, dict[r.slot]? = some d ∧ d.slot.addr = r.addr ∧ (r.isW = true ∨ r.val = r.curV) ∧
        ((r.prev1 = 0 ∧ r.curV = d.slot.preVal ∧ d.first = i) ∨
          (r.prev1 ≠ 0 ∧ ∃ p, ops[r.prev1 - 1]? = some p ∧ r.prev1 - 1 < i ∧ p.slot = r.slot ∧
            p.afterV = r.curV ∧ p.next1 = i + 1)) ∧
        ((r.next1 = 0 ∧ r.afterV = d.slot.postVal) ∨
          (r.next1 ≠ 0 ∧ ∃ n, ops[r.next1 - 1]? = some n ∧ i < r.next1 - 1 ∧ n.slot = r.slot ∧
            n.prev1 = i + 1)) := by
  unfold opRowOk
  cases hd : dict[r.slot]? with
  | none => simp
  | some d =>
    by_cases hp : r.prev1 = 0 <;> by_cases hn : r.next1 = 0 <;>
      cases hP : ops[r.prev1 - 1]? <;> cases hN : ops[r.next1 - 1]? <;>
      simp [hp, hn, and_assoc]

/-- What a dictionary row's check says. -/
theorem dictRowOk_iff (ops : List OpRec) (k : Nat) (d : DictRec) :
    dictRowOk ops k d = true ↔ ∃ f, ops[d.first]? = some f ∧ f.slot = k ∧ f.prev1 = 0 := by
  unfold dictRowOk
  cases ops[d.first]? <;> simp

/-- The shard's check is the sorted dictionary and every row's check. -/
theorem shardCheck_iff (dict : List DictRec) (ops : List OpRec) :
    shardCheck dict ops = true ↔
      StrictlySortedSlots (dict.map (·.slot)) = true ∧
      (∀ k d, dict[k]? = some d → dictRowOk ops k d = true) ∧
      (∀ i r, ops[i]? = some r → opRowOk dict ops i r = true) := by
  simp only [shardCheck, Bool.and_eq_true, allFrom_iff, Nat.zero_add, and_assoc]

/-- Two slots of a sorted dictionary at one address are one slot. -/
private theorem slot_index_unique {slots : List BoundarySlot}
    (hs : StrictlySortedSlots slots = true) {j k : Nat} {s t : BoundarySlot}
    (hj : slots[j]? = some s) (hk : slots[k]? = some t) (h : s.addr = t.addr) : j = k := by
  have hnd := strictlySortedSlots_nodup slots hs
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
  refine (hnd.getElem_inj (hi := by simpa using hj') (hj := by simpa using hk')).mp ?_
  simpa using h

/-! ## Soundness -/

/-- Following `prev1` from any op reaches a first op of its slot. -/
private theorem exists_first {dict : List DictRec} {ops : List OpRec}
    (hop : ∀ i r, ops[i]? = some r → opRowOk dict ops i r = true) :
    ∀ (i : Nat) (r : OpRec), ops[i]? = some r →
      ∃ d, dict[r.slot]? = some d ∧ d.first ≤ i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro r hr
    obtain ⟨d, hd, -, -, hprev, -⟩ := (opRowOk_iff ..).mp (hop i r hr)
    rcases hprev with ⟨-, -, hf⟩ | ⟨-, p, hp, hlt, hslot, -, -⟩
    · exact ⟨d, hd, by omega⟩
    · obtain ⟨d', hd', hle⟩ := ih _ hlt p hp
      exact ⟨d', by rw [← hslot]; exact hd', by omega⟩

/-- What slot `k`'s cell holds after the first `i` ops: the pre value if none of them is on the
slot, and otherwise what the last of them, `L`, leaves; every earlier one is linked to an op
below `i`. -/
private def CellInv (ops : List OpRec) (i : Nat) (mem : Nat → Nat) (k : Nat) (d : DictRec) : Prop :=
  ((∀ q r, q < i → ops[q]? = some r → r.slot ≠ k) ∧ mem d.slot.addr = d.slot.preVal) ∨
  (∃ L r, L < i ∧ ops[L]? = some r ∧ r.slot = k ∧ mem d.slot.addr = r.afterV ∧
    ∀ q r', q < i → ops[q]? = some r' → r'.slot = k → q ≠ L →
      q < L ∧ r'.next1 ≠ 0 ∧ r'.next1 - 1 < i)

private def RunInv (dict : List DictRec) (ops : List OpRec) (mem₀ : Nat → Nat) (i : Nat)
    (mem : Nat → Nat) : Prop :=
  (∀ a, a ∉ (dict.map (·.slot)).map BoundarySlot.addr → mem a = mem₀ a) ∧
  ∀ k d, dict[k]? = some d → CellInv ops i mem k d

/-- Before the first op every cell holds its pre value. -/
private theorem cellInv_start {ops : List OpRec} {mem : Nat → Nat} {k : Nat} {d : DictRec} (pre : mem d.slot.addr = d.slot.preVal) :
    CellInv ops 0 mem k d :=
  .inl ⟨fun q _ hq => absurd hq (Nat.not_lt_zero q), pre⟩

/-- The cell of an op's slot holds the op's `curV` when its turn comes. -/
private theorem cell_curV {dict : List DictRec} {ops : List OpRec} {mem : Nat → Nat}
    (hop : ∀ i r, ops[i]? = some r → opRowOk dict ops i r = true)
    {i : Nat} {r : OpRec} {d : DictRec} (hr : ops[i]? = some r) (hd : dict[r.slot]? = some d)
    (hc : CellInv ops i mem r.slot d) : mem d.slot.addr = r.curV := by
  obtain ⟨d', hd', -, -, hprev, -⟩ := (opRowOk_iff ..).mp (hop i r hr)
  obtain rfl : d = d' := Option.some.inj (hd.symm.trans hd')
  rcases hc with ⟨hno, hm⟩ | ⟨L, l, hL, hl, hls, hm, hlast⟩
  · rcases hprev with ⟨-, hc, -⟩ | ⟨-, p, hp, hlt, hslot, -, -⟩
    · rw [hm, hc]
    · exact absurd hslot (hno _ p hlt hp)
  · rcases hprev with ⟨-, -, hf⟩ | ⟨-, p, hp, hlt, hslot, haft, hnext⟩
    · obtain ⟨e, he, hle⟩ := exists_first hop L l hl
      rw [hls] at he
      obtain rfl : d = e := Option.some.inj (hd.symm.trans he)
      omega
    · by_cases hpL : r.prev1 - 1 = L
      · rw [hpL, hl] at hp
        obtain rfl := Option.some.inj hp
        rw [hm, haft]
      · have := (hlast _ p hlt hp hslot hpL).2.2
        omega

/-- Op `i` runs, and leaves `afterV` in its cell and every other cell alone. -/
private theorem runInv_step {dict : List DictRec} {ops : List OpRec} {mem₀ mem : Nat → Nat}
    (hs : StrictlySortedSlots (dict.map (·.slot)) = true)
    (hop : ∀ i r, ops[i]? = some r → opRowOk dict ops i r = true)
    {i : Nat} {r : OpRec} (hr : ops[i]? = some r) (hinv : RunInv dict ops mem₀ i mem) :
    ∃ mem', (∀ rest, execLocalRamOps mem (r.toOp :: rest) = execLocalRamOps mem' rest) ∧
      RunInv dict ops mem₀ (i + 1) mem' := by
  obtain ⟨d, hd, haddr, hval, hprev, -⟩ := (opRowOk_iff ..).mp (hop i r hr)
  have hcur := cell_curV hop hr hd (hinv.2 _ d hd)
  obtain ⟨mem', hexec, hat, hoff⟩ : ∃ mem' : Nat → Nat,
      (∀ rest, execLocalRamOps mem (r.toOp :: rest) = execLocalRamOps mem' rest) ∧
      mem' r.addr = r.afterV ∧ ∀ x, x ≠ r.addr → mem' x = mem x := by
    cases hw : r.isW with
    | true =>
      exact ⟨fun x => if x == r.addr then r.val else mem x,
        fun rest => by simp [OpRec.toOp, hw, execLocalRamOps],
        by simp [OpRec.afterV, hw], fun x hx => by simp [hx]⟩
    | false =>
      have hv : r.val = r.curV := by simpa [hw] using hval
      rw [haddr] at hcur
      exact ⟨mem, fun rest => by simp [OpRec.toOp, hw, execLocalRamOps, hcur, hv],
        by simp [OpRec.afterV, hw, hcur], fun _ _ => rfl⟩
  refine ⟨mem', hexec, fun a ha => ?_, fun k e he => ?_⟩
  · rw [hoff a, hinv.1 a ha]
    rintro rfl
    refine ha (List.mem_map.mpr ⟨d.slot, List.mem_map.mpr ⟨d, ?_, rfl⟩, haddr⟩)
    exact List.mem_of_getElem? hd
  · by_cases hk : r.slot = k
    · subst hk
      obtain rfl : d = e := Option.some.inj (hd.symm.trans he)
      refine Or.inr ⟨i, r, Nat.lt_succ_self i, hr, rfl, by rw [haddr, hat], ?_⟩
      intro q r' hq hr' hslot hne
      have hqi : q < i := by omega
      refine ⟨hqi, ?_⟩
      rcases hinv.2 _ d hd with ⟨hno, -⟩ | ⟨L, l, hL, hl, hls, -, hlast⟩
      · exact absurd hslot (hno q r' hqi hr')
      · by_cases hqL : q = L
        · subst hqL
          obtain rfl := Option.some.inj (hr'.symm.trans hl)
          rcases hprev with ⟨-, -, hf⟩ | ⟨-, p, hp, hlt, hps, -, hnext⟩
          · obtain ⟨e, he', hle⟩ := exists_first hop q r' hr'
            rw [hslot] at he'
            obtain rfl : d = e := Option.some.inj (hd.symm.trans he')
            omega
          · by_cases hpq : r.prev1 - 1 = q
            · rw [hpq, hr'] at hp
              obtain rfl := Option.some.inj hp
              omega
            · have := (hlast _ p hlt hp hps hpq).2.2
              omega
        · have := hlast q r' hqi hr' hslot hqL
          omega
    · have hne : e.slot.addr ≠ r.addr := by
        intro h
        refine hk (slot_index_unique hs (s := d.slot) (t := e.slot) ?_ ?_ (haddr.trans h.symm))
        · rw [List.getElem?_map, hd]; rfl
        · rw [List.getElem?_map, he]; rfl
      rcases hinv.2 k e he with ⟨hno, hm⟩ | ⟨L, l, hL, hl, hls, hm, hlast⟩
      · refine Or.inl ⟨fun q r' hq hr' => ?_, by rw [hoff _ hne, hm]⟩
        by_cases hqi : q = i
        · subst hqi
          obtain rfl := Option.some.inj (hr'.symm.trans hr)
          exact hk
        · exact hno q r' (by omega) hr'
      · refine Or.inr ⟨L, l, by omega, hl, hls, by rw [hoff _ hne, hm], ?_⟩
        intro q r' hq hr' hslot hqL
        by_cases hqi : q = i
        · subst hqi
          obtain rfl := Option.some.inj (hr'.symm.trans hr)
          exact absurd hslot hk
        · have := hlast q r' (by omega) hr' hslot hqL
          omega

private theorem runInv_run {dict : List DictRec} {ops : List OpRec} {mem₀ : Nat → Nat}
    (hs : StrictlySortedSlots (dict.map (·.slot)) = true)
    (hop : ∀ i r, ops[i]? = some r → opRowOk dict ops i r = true) :
    ∀ (n i : Nat) (mem : Nat → Nat), i + n = ops.length → RunInv dict ops mem₀ i mem →
      ∃ mem', execLocalRamOps mem ((ops.drop i).map OpRec.toOp) = some mem' ∧
        RunInv dict ops mem₀ ops.length mem'
  | 0, i, mem, hn, hinv => by
    obtain rfl : i = ops.length := hn
    exact ⟨mem, by simp [execLocalRamOps], hinv⟩
  | n + 1, i, mem, hn, hinv => by
    have hi : i < ops.length := by omega
    obtain ⟨mem', hexec, hinv'⟩ := runInv_step hs hop (List.getElem?_eq_getElem hi) hinv
    obtain ⟨mem'', hrun, hend⟩ := runInv_run hs hop n (i + 1) mem' (by omega) hinv'
    exact ⟨mem'', by rw [List.drop_eq_getElem_cons hi, List.map_cons, hexec, hrun], hend⟩

/-- A dictionary and op records that pass every row check are a run of the RAM from the pre
values to the post values. -/
theorem shardCheck_sound (dict : List DictRec) (ops : List OpRec)
    (h : shardCheck dict ops = true) :
    ShardRefinesRam (dict.map (·.slot)) (ops.map OpRec.toOp) := by
  obtain ⟨hs, hdict, hop⟩ := (shardCheck_iff dict ops).mp h
  refine ⟨hs, fun mem₀ hpre => ?_⟩
  have hinit : RunInv dict ops mem₀ 0 mem₀ := by
    refine ⟨fun _ _ => rfl, fun k d hd => cellInv_start ?_⟩
    exact hpre d.slot (List.mem_map.mpr ⟨d, List.mem_of_getElem? hd, rfl⟩)
  obtain ⟨mem, hrun, hout, hcells⟩ := runInv_run hs hop ops.length 0 mem₀ (Nat.zero_add _) hinit
  rw [List.drop_zero] at hrun
  rw [hrun]
  refine congrArg some (funext fun a => ?_)
  by_cases ha : a ∈ (dict.map (·.slot)).map BoundarySlot.addr
  · obtain ⟨s, hsm, rfl⟩ := List.mem_map.mp ha
    rw [applyPost, slotLookup_of_nodup_mem (strictlySortedSlots_nodup _ hs) hsm]
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hsm
    obtain ⟨k, hd⟩ := List.mem_iff_getElem?.mp hdm
    obtain ⟨f, hf, hfs, -⟩ := (dictRowOk_iff ..).mp (hdict k d hd)
    have lt_len : ∀ {q : Nat} {r : OpRec}, ops[q]? = some r → q < ops.length :=
      fun hq => (List.getElem?_eq_some_iff.mp hq).1
    rcases hcells k d hd with ⟨hno, -⟩ | ⟨L, l, hL, hl, hls, hm, hlast⟩
    · exact absurd hfs (hno _ f (lt_len hf) hf)
    · obtain ⟨e, he, -, -, -, hnext⟩ := (opRowOk_iff ..).mp (hop L l hl)
      rw [hls] at he
      obtain rfl : d = e := Option.some.inj (hd.symm.trans he)
      rcases hnext with ⟨-, hpost⟩ | ⟨-, n, hn, hlt, hns, -⟩
      · exact hm.trans hpost
      · have := (hlast _ n (lt_len hn) hn (hns.trans hls) (by omega)).1
        omega
  · rw [applyPost, slotLookup_none_of_not_mem _ _ ha, hout a ha]

/-! ## Completeness: the records of a trace -/

/-- The address an op reads or writes. -/
def LocalRamOp.addr : LocalRamOp → Nat
  | .read a _ => a
  | .write a _ => a

/-- The memory after some ops, without checking the reads. -/
def runMem (mem : Nat → Nat) : List LocalRamOp → Nat → Nat
  | [] => mem
  | .read _ _ :: rest => runMem mem rest
  | .write a v :: rest => runMem (fun x => if x == a then v else mem x) rest

/-- One more than the index of the last op on `a` among the first `i`, or zero. -/
def prevOn (ops : List LocalRamOp) (a : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if ops[i]?.map LocalRamOp.addr = some a then i + 1 else prevOn ops a i

/-- One more than the index of the first op on `a` among the `n` from index `i` on, or zero. -/
def nextOn (ops : List LocalRamOp) (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => if ops[i]?.map LocalRamOp.addr = some a then i + 1 else nextOn ops a n (i + 1)

/-- A memory holding the pre values. -/
def preMem (slots : List BoundarySlot) (a : Nat) : Nat :=
  match slotLookup slots a with
  | some s => s.preVal
  | none => 0

/-- The record of op `i` of a trace. -/
def traceOpRec (slots : List BoundarySlot) (ops : List LocalRamOp) (i : Nat) (op : LocalRamOp) :
    OpRec where
  isW := match op with | .read _ _ => false | .write _ _ => true
  slot := slots.findIdx (fun s => s.addr == op.addr)
  addr := op.addr
  val := match op with | .read _ v => v | .write _ v => v
  curV := runMem (preMem slots) (ops.take i) op.addr
  prev1 := prevOn ops op.addr i
  next1 := nextOn ops op.addr (ops.length - (i + 1)) (i + 1)

/-- The op records of a trace. -/
def traceOpRecs (slots : List BoundarySlot) (ops : List LocalRamOp) : List OpRec :=
  ops.mapIdx (traceOpRec slots ops)

/-- The dictionary records of a trace. -/
def traceDictRecs (slots : List BoundarySlot) (ops : List LocalRamOp) : List DictRec :=
  slots.map fun s => ⟨s, nextOn ops s.addr ops.length 0 - 1⟩

/-- Op `i` of the trace is on address `a`. -/
private def OnAddr (ops : List LocalRamOp) (a i : Nat) : Prop :=
  ops[i]?.map LocalRamOp.addr = some a

private theorem onAddr_iff {ops : List LocalRamOp} {a i : Nat} :
    OnAddr ops a i ↔ ∃ op, ops[i]? = some op ∧ op.addr = a := by
  simp [OnAddr]

private theorem prevOn_spec (ops : List LocalRamOp) (a : Nat) : ∀ i,
    (prevOn ops a i = 0 ∧ ∀ j, j < i → ¬ OnAddr ops a j) ∨
    (∃ j, prevOn ops a i = j + 1 ∧ j < i ∧ OnAddr ops a j ∧
      ∀ q, j < q → q < i → ¬ OnAddr ops a q)
  | 0 => Or.inl ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | i + 1 => by
    rw [prevOn]
    split
    · next h => exact Or.inr ⟨i, rfl, by omega, h, fun q _ _ => by omega⟩
    · next h =>
      have ext : ∀ q, q < i + 1 → (q < i → ¬ OnAddr ops a q) → ¬ OnAddr ops a q := by
        intro q hq hlt
        by_cases hqi : q = i
        · subst hqi; exact h
        · exact hlt (by omega)
      rcases prevOn_spec ops a i with ⟨h0, hno⟩ | ⟨j, hj, hlt, hon, hno⟩
      · exact Or.inl ⟨h0, fun q hq => ext q hq (hno q)⟩
      · exact Or.inr ⟨j, hj, by omega, hon, fun q hjq hq => ext q hq (hno q hjq)⟩

private theorem nextOn_spec (ops : List LocalRamOp) (a : Nat) : ∀ n i,
    (nextOn ops a n i = 0 ∧ ∀ j, i ≤ j → j < i + n → ¬ OnAddr ops a j) ∨
    (∃ j, nextOn ops a n i = j + 1 ∧ i ≤ j ∧ j < i + n ∧ OnAddr ops a j ∧
      ∀ q, i ≤ q → q < j → ¬ OnAddr ops a q)
  | 0, i => Or.inl ⟨rfl, fun j _ _ => by omega⟩
  | n + 1, i => by
    rw [nextOn]
    split
    · next h => exact Or.inr ⟨i, rfl, Nat.le_refl i, by omega, h, fun q _ _ => by omega⟩
    · next h =>
      have ext : ∀ q, i ≤ q → (i + 1 ≤ q → ¬ OnAddr ops a q) → ¬ OnAddr ops a q := by
        intro q hq hlt
        by_cases hqi : q = i
        · subst hqi; exact h
        · exact hlt (by omega)
      rcases nextOn_spec ops a n (i + 1) with ⟨h0, hno⟩ | ⟨j, hj, hle, hlt, hon, hno⟩
      · exact Or.inl ⟨h0, fun q hq hq' => ext q hq (fun h => hno q h (by omega))⟩
      · exact Or.inr ⟨j, hj, by omega, by omega, hon, fun q hq hq' => ext q hq (fun h => hno q h hq')⟩

private theorem runMem_append (xs ys : List LocalRamOp) : ∀ mem : Nat → Nat,
    runMem mem (xs ++ ys) = runMem (runMem mem xs) ys := by
  induction xs with
  | nil => intro _; rfl
  | cons op xs ih => intro mem; cases op <;> simp only [List.cons_append, runMem, ih]

/-- The value an op leaves at its address, given what was there. -/
private def LocalRamOp.leaves (cur : Nat) : LocalRamOp → Nat
  | .read _ _ => cur
  | .write _ v => v

private theorem runMem_take_succ (mem : Nat → Nat) {ops : List LocalRamOp} {i : Nat}
    {op : LocalRamOp} (h : ops[i]? = some op) (a : Nat) :
    runMem mem (ops.take (i + 1)) a =
      if op.addr = a then op.leaves (runMem mem (ops.take i) a) else runMem mem (ops.take i) a := by
  rw [List.take_add_one, h, runMem_append]
  cases op with
  | read b v => simp [runMem, LocalRamOp.leaves]
  | write b v =>
    by_cases hb : a = b
    · subst hb; simp [runMem, LocalRamOp.leaves, LocalRamOp.addr]
    · simp [runMem, LocalRamOp.addr, hb, Ne.symm hb]

/-- Ops on other addresses leave the cell alone. -/
private theorem runMem_take_of_none (mem : Nat → Nat) (ops : List LocalRamOp) (a j : Nat) :
    ∀ n, j + n ≤ ops.length → (∀ q, j ≤ q → q < j + n → ¬ OnAddr ops a q) →
      runMem mem (ops.take (j + n)) a = runMem mem (ops.take j) a
  | 0, _, _ => rfl
  | n + 1, hn, hno => by
    have hq : ops[j + n]? = some ops[j + n] := List.getElem?_eq_getElem (by omega)
    have hne : ¬ (ops[j + n]).addr = a := fun h =>
      hno (j + n) (by omega) (by omega) (onAddr_iff.mpr ⟨_, hq, h⟩)
    rw [← Nat.add_assoc, runMem_take_succ mem hq a, ite_eq_right hne]
    exact runMem_take_of_none mem ops a j n (by omega) (fun q h1 h2 => hno q h1 (by omega))

/-- A run that succeeds ends in `runMem`, and each read returns what `runMem` holds then. -/
private theorem exec_runMem : ∀ (ops : List LocalRamOp) (mem mem' : Nat → Nat),
    execLocalRamOps mem ops = some mem' →
      mem' = runMem mem ops ∧
      ∀ i a v, ops[i]? = some (.read a v) → runMem mem (ops.take i) a = v
  | [], mem, mem', h => by
    refine ⟨(Option.some.inj h).symm, fun i a v hi => by simp at hi⟩
  | .read b w :: rest, mem, mem', h => by
    rw [execLocalRamOps] at h
    split at h
    · next hb =>
      obtain ⟨h1, h2⟩ := exec_runMem rest mem mem' h
      refine ⟨h1, fun i a v hi => ?_⟩
      cases i with
      | zero =>
        simp at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact beq_iff_eq.mp hb
      | succ i => exact h2 i a v (by simpa using hi)
    · exact absurd h (by simp)
  | .write b w :: rest, mem, mem', h => by
    rw [execLocalRamOps] at h
    obtain ⟨h1, h2⟩ := exec_runMem rest _ mem' h
    refine ⟨h1, fun i a v hi => ?_⟩
    cases i with
    | zero => simp at hi
    | succ i => exact h2 i a v (by simpa using hi)

private theorem traceOpRec_toOp (slots : List BoundarySlot) (ops : List LocalRamOp) (i : Nat)
    (op : LocalRamOp) : (traceOpRec slots ops i op).toOp = op := by
  cases op <;> rfl

private theorem traceOpRec_afterV {slots : List BoundarySlot} {ops : List LocalRamOp} {i : Nat}
    {op : LocalRamOp} (h : ops[i]? = some op) :
    (traceOpRec slots ops i op).afterV = runMem (preMem slots) (ops.take (i + 1)) op.addr := by
  rw [runMem_take_succ _ h, ite_eq_left rfl]
  cases op <;> rfl

private theorem traceOpRecs_get {slots : List BoundarySlot} {ops : List LocalRamOp} {i : Nat}
    {op : LocalRamOp} (h : ops[i]? = some op) :
    (traceOpRecs slots ops)[i]? = some (traceOpRec slots ops i op) := by
  rw [traceOpRecs, List.getElem?_mapIdx, h]; rfl

/-- The records built from a run of the RAM that touches exactly the slots pass every check. -/
theorem shardCheck_trace (slots : List BoundarySlot) (ops : List LocalRamOp)
    (href : ShardRefinesRam slots ops)
    (htouch : ∀ s ∈ slots, ∃ op ∈ ops, op.addr = s.addr)
    (hin : ∀ op ∈ ops, ∃ s ∈ slots, s.addr = op.addr) :
    shardCheck (traceDictRecs slots ops) (traceOpRecs slots ops) = true := by
  obtain ⟨hs, hrun⟩ := href
  have hnd := strictlySortedSlots_nodup slots hs
  have hpre : ∀ s ∈ slots, preMem slots s.addr = s.preVal := fun s hsm => by
    rw [preMem, slotLookup_of_nodup_mem hnd hsm]
  obtain ⟨hend, hreads⟩ := exec_runMem ops _ _ (hrun (preMem slots) hpre)
  have hslot : ∀ {k s a}, slots[k]? = some s → s.addr = a →
      slots.findIdx (fun s => s.addr == a) = k := by
    intro k s a hk ha
    have hlt : slots.findIdx (fun s => s.addr == a) < slots.length :=
      List.findIdx_lt_length_of_exists ⟨s, List.mem_of_getElem? hk, by simpa using ha⟩
    refine slot_index_unique hs (List.getElem?_eq_getElem hlt) hk ?_
    have := List.findIdx_getElem (w := hlt)
    rw [ha]
    simpa using this
  have hlen : ∀ {a j}, OnAddr ops a j → j < ops.length := fun hj => by
    obtain ⟨op, hop, -⟩ := onAddr_iff.mp hj
    exact (List.getElem?_eq_some_iff.mp hop).1
  refine (shardCheck_iff _ _).mpr ⟨?_, fun k d hd => ?_, fun i r hr => ?_⟩
  · simpa [traceDictRecs, Function.comp_def] using hs
  · rw [traceDictRecs, List.getElem?_map, Option.map_eq_some_iff] at hd
    obtain ⟨s, hk, rfl⟩ := hd
    obtain ⟨op, hopm, hopa⟩ := htouch s (List.mem_of_getElem? hk)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hopm
    have hon : OnAddr ops s.addr j := onAddr_iff.mpr ⟨op, hj, hopa⟩
    rcases nextOn_spec ops s.addr ops.length 0 with ⟨-, hno⟩ | ⟨f, hf, -, -, hfon, hno⟩
    · exact absurd hon (hno j (Nat.zero_le j) (by have := hlen hon; omega))
    · obtain ⟨g, hg, hga⟩ := onAddr_iff.mp hfon
      refine (dictRowOk_iff ..).mpr ⟨traceOpRec slots ops f g, ?_, ?_, ?_⟩
      · simp only [hf, Nat.add_sub_cancel]; exact traceOpRecs_get hg
      · exact hslot hk hga.symm
      · show prevOn ops g.addr f = 0
        rw [hga]
        rcases prevOn_spec ops s.addr f with ⟨h0, -⟩ | ⟨p, -, hp, hpon, -⟩
        · exact h0
        · exact absurd hpon (hno p (Nat.zero_le p) hp)
  · rw [traceOpRecs, List.getElem?_mapIdx, Option.map_eq_some_iff] at hr
    obtain ⟨op, hi, rfl⟩ := hr
    have hion : OnAddr ops op.addr i := onAddr_iff.mpr ⟨op, hi, rfl⟩
    have hil := hlen hion
    obtain ⟨s, hsm, hsa⟩ := hin op (List.mem_of_getElem? hi)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hsm
    have hidx : (traceOpRec slots ops i op).slot = k := hslot hk hsa
    refine (opRowOk_iff ..).mpr ⟨⟨s, nextOn ops s.addr ops.length 0 - 1⟩, ?_, hsa, ?_, ?_, ?_⟩
    · rw [hidx, traceDictRecs, List.getElem?_map, hk]; rfl
    · cases op with
      | read a v => exact Or.inr (hreads i a v hi).symm
      | write a v => exact Or.inl rfl
    · have hcur : (traceOpRec slots ops i op).curV = runMem (preMem slots) (ops.take i) op.addr := rfl
      have hprev : (traceOpRec slots ops i op).prev1 = prevOn ops op.addr i := rfl
      rw [hcur, hprev]
      rcases prevOn_spec ops op.addr i with ⟨h0, hno⟩ | ⟨p, hp, hpi, hpon, hno⟩
      · refine Or.inl ⟨h0, ?_, ?_⟩
        · have := runMem_take_of_none (preMem slots) ops op.addr 0 i (by omega)
            (fun q _ hq => hno q (by omega))
          rw [Nat.zero_add] at this
          rw [this, ← hsa]
          exact hpre s hsm
        · show nextOn ops s.addr ops.length 0 - 1 = i
          rw [hsa]
          rcases nextOn_spec ops op.addr ops.length 0 with ⟨-, hno'⟩ | ⟨f, hf, -, -, hfon, hno'⟩
          · exact absurd hion (hno' i (Nat.zero_le i) (by omega))
          · have h1 : ¬ f < i := fun h => hno f h hfon
            have h2 : ¬ i < f := fun h => hno' i (Nat.zero_le i) h hion
            omega
      · obtain ⟨g, hg, hga⟩ := onAddr_iff.mp hpon
        refine Or.inr ⟨by omega, traceOpRec slots ops p g, ?_, by omega, ?_, ?_, ?_⟩
        · rw [hp, Nat.add_sub_cancel]; exact traceOpRecs_get hg
        · rw [hidx]; exact hslot hk (hsa.trans hga.symm)
        · rw [traceOpRec_afterV hg, hga]
          have := runMem_take_of_none (preMem slots) ops op.addr (p + 1) (i - (p + 1)) (by omega)
            (fun q h1 h2 => hno q (by omega) (by omega))
          rw [← this, Nat.add_sub_cancel' hpi]
        · show nextOn ops g.addr (ops.length - (p + 1)) (p + 1) = i + 1
          rw [hga]
          rcases nextOn_spec ops op.addr (ops.length - (p + 1)) (p + 1) with
            ⟨-, hno'⟩ | ⟨f, hf, hpf, -, hfon, hno'⟩
          · exact absurd hion (hno' i hpi (by omega))
          · have h1 : ¬ f < i := fun h => hno f hpf h hfon
            have h2 : ¬ i < f := fun h => hno' i hpi h hion
            omega
    · have hnext : (traceOpRec slots ops i op).next1 =
        nextOn ops op.addr (ops.length - (i + 1)) (i + 1) := rfl
      rw [hnext, traceOpRec_afterV hi]
      rcases nextOn_spec ops op.addr (ops.length - (i + 1)) (i + 1) with
        ⟨h0, hno⟩ | ⟨n, hn, hin', -, hnon, hno⟩
      · refine Or.inl ⟨h0, ?_⟩
        have := runMem_take_of_none (preMem slots) ops op.addr (i + 1) (ops.length - (i + 1))
          (by omega) hno
        rw [← this, Nat.add_sub_cancel' hil, List.take_length, ← hend, ← hsa, applyPost,
          slotLookup_of_nodup_mem hnd hsm]
      · obtain ⟨g, hg, hga⟩ := onAddr_iff.mp hnon
        refine Or.inr ⟨by omega, traceOpRec slots ops n g, ?_, by omega, ?_, ?_⟩
        · rw [hn, Nat.add_sub_cancel]; exact traceOpRecs_get hg
        · rw [hidx]; exact hslot hk (hsa.trans hga.symm)
        · show prevOn ops g.addr n = i + 1
          rw [hga]
          rcases prevOn_spec ops op.addr n with ⟨-, hno'⟩ | ⟨p, hp, hpn, hpon, hno'⟩
          · exact absurd hion (hno' i hin')
          · have h1 : ¬ p < i := fun h => hno' i h hin' hion
            have h2 : ¬ i < p := fun h => hno p h hpn hpon
            omega

/-- Every run of the RAM that touches exactly the slots has records that pass the check. -/
theorem shardCheck_complete (slots : List BoundarySlot) (ops : List LocalRamOp)
    (href : ShardRefinesRam slots ops)
    (htouch : ∀ s ∈ slots, ∃ op ∈ ops, op.addr = s.addr)
    (hin : ∀ op ∈ ops, ∃ s ∈ slots, s.addr = op.addr) :
    ∃ dict recs, dict.map (·.slot) = slots ∧ recs.map OpRec.toOp = ops ∧
      shardCheck dict recs = true := by
  refine ⟨traceDictRecs slots ops, traceOpRecs slots ops, ?_, ?_,
    shardCheck_trace slots ops href htouch hin⟩
  · simp [traceDictRecs, Function.comp_def]
  · refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_map, traceOpRecs, List.getElem?_mapIdx, Option.map_map]
    cases ops[i]? with
    | none => rfl
    | some op => exact congrArg some (traceOpRec_toOp slots ops i op)

#assert_std_axioms shardCheck_sound shardCheck_trace shardCheck_complete

end PanZk.Zkvm.GigacircuitSparseRam
