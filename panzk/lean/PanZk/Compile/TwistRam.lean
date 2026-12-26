import PanZk.Compile.Correct
import PanZk.Compile.FoldKnown
import PanZk.Zkvm.BinaryCircuit
import PanZk.Tactics.RegionSimp
import Dsig.Piop.Twist
import Dsig.Tactics.StdAxioms

/-! # First-class Twist-RAM event lowering (four ports per static access)

`PanZk.Compile.ToRegion` models memory inside the circuit: every load and store expands to a
nested `ite` mux chain over all `L.ncells` cells (`loadCells` / `storeCells`), costing
`O(L.ncells)` gates per memory access (and `O(L.ncells^2)` across a pass over memory).

This module lowers any `FStmt` — including `ite` and bounded `while` — into a memory-free
`PureStmt` / `Region` with explicit **RAM event ports** `(live, isWrite, addr, val)` for each
static memory access site. The compiled region has `nv + 2 + 4 * p.ramEvents` ports and zero
memory cell ports. Its size is independent of `L.ncells`. A dynamic enable can still require a
mux per port. Folding the top-level enable removes those muxes on straight-line assignments.

* `texec`: event-emitting unrolled semantics on memory-free states;
* `texec_sound_mexec`: if `texec` ends with `ok = true` and `checkRam` accepts the emitted events
  from `memInit` to `memFinal`, then `mexec` from `memInit` ends with `ok = true` and `memFinal`;
* `checkRam_of_twistRealizes` / `twistRealizes_of_checkRam`: equivalence between `checkRam` and
  `Dsig.Piop.Twist`'s pointwise identities (`ReadId ∧ WriteId`), via
  `Dsig.Piop.Twist.twist_identities_iff`;
* `twistRegion_eval`: the memory-free `Region` computes `texec` on every port;
* `twistRam_sound` / `twistRam_binary_sound`: if the compiled memory-free descriptor (or GF(2)
  gate table) is satisfied and the Twist identities hold over the emitted
  `(live, isWrite, addr, val)` event ports, then `Crep.evaluate` executes from `memInit` to
  `memFinal`;
* `twistRam_complete`: any normal `Crep.evaluate` within loop bounds produces honest event
  responses satisfying both the memory-free descriptor and the Twist identities;
* Teeth: dropping Twist memory consistency allows a forged load; dropping the `live` guard allows
  a forged load when a live access is treated as idle;
* Gate-count win: `twistRegion` has `O(1)` cost independent of `L.ncells`, beating `fragRegion`'s
  mux-tree cost on 16-cell and 64-cell layouts. -/

namespace PanZk.Compile.TwistRam

open PanZk.Pancake
open PanZk.Compile
open PanZk.Tactics.RegionSimp
open Dsig.Ir
open Dsig.Piop
open Dsig.Compiler.PanCatenaWeld
open Dsig.Compiler.RegionDescriptor hiding boolWord

set_option autoImplicit false

/-! ## `LawfulCommRing` instance for 64-bit `Word` -/

instance instCommRingOpsWord : CommRingOps Word where
  zero := 0#64
  one := 1#64
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  sub := (· - ·)

instance instLawfulCommRingWord : LawfulCommRing Word where
  add_assoc := BitVec.add_assoc
  add_comm := BitVec.add_comm
  zero_add := BitVec.zero_add
  add_zero := BitVec.add_zero
  add_left_neg := fun a => by
    show (-a) + a = 0#64
    rw [BitVec.add_comm, ← BitVec.sub_eq_add_neg, BitVec.sub_self]
  sub_eq_add_neg := BitVec.sub_eq_add_neg
  mul_assoc := BitVec.mul_assoc
  mul_comm := BitVec.mul_comm
  one_mul := BitVec.one_mul
  mul_one := BitVec.mul_one
  left_distrib := fun _ _ _ => BitVec.mul_add
  right_distrib := fun _ _ _ => BitVec.add_mul

/-! ## RAM events and consistency against `Dsig.Piop.Twist` -/

/-- One static memory event emitted by the memory-free region. -/
structure RamEvent where
  live : Bool
  isWrite : Bool
  addr : Word
  val : Word
  deriving DecidableEq, Repr

/-- Check and apply one `RamEvent` against a cell array starting at `base`. -/
def stepRam (base : Word) (mem : List Word) (ev : RamEvent) : List Word × Bool :=
  if !ev.live then (mem, true)
  else if ev.isWrite then
    (selStore true mem base ev.addr ev.val, (selLoad mem base ev.addr).2)
  else
    let c := selLoad mem base ev.addr
    (mem, c.2 && (ev.val == c.1))

/-- Check and apply a sequence of `RamEvent`s against `mem`. -/
def checkRam (base : Word) (mem : List Word) : List RamEvent → List Word × Bool
  | [] => (mem, true)
  | ev :: rest =>
    let r := stepRam base mem ev
    let r2 := checkRam base r.1 rest
    (r2.1, r.2 && r2.2)

theorem stepRam_length (base : Word) (mem : List Word) (ev : RamEvent) :
    (stepRam base mem ev).1.length = mem.length := by
  unfold stepRam
  split
  · rfl
  · split
    · exact selStore_length true mem base ev.addr ev.val
    · rfl

theorem checkRam_length (base : Word) : ∀ (mem : List Word) (evs : List RamEvent),
    (checkRam base mem evs).1.length = mem.length
  | _, [] => rfl
  | mem, ev :: rest => by
    simp only [checkRam]
    rw [checkRam_length base (stepRam base mem ev).1 rest, stepRam_length]

theorem checkRam_append (base : Word) : ∀ (mem : List Word) (e1 e2 : List RamEvent),
    checkRam base mem (e1 ++ e2) =
      let r1 := checkRam base mem e1
      let r2 := checkRam base r1.1 e2
      (r2.1, r1.2 && r2.2)
  | _, [], _ => by simp [checkRam]
  | mem, ev :: e1, e2 => by
    simp only [List.cons_append, checkRam, checkRam_append base (stepRam base mem ev).1 e1 e2,
      Bool.and_assoc]

/-! ### Connecting `selLoad` / `selStore` to cell indices and `Dsig.Piop.Twist` -/

/-- Address of cell `k` in a block starting at `base`. -/
def cellAddr (base : Word) (k : Nat) : Word := base + 8#64 * BitVec.ofNat 64 k

theorem cellAddr_succ (base : Word) (k : Nat) :
    cellAddr (base + 8#64) k = cellAddr base (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [cellAddr, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have : 8 * (k + 1) = 8 + 8 * k := by omega
  omega

/-- No address wraparound across a block of `n < 2^61` 8-byte cells: distinct cells have distinct
64-bit addresses. -/
theorem cellAddr_inj {base : Word} {n k1 k2 : Nat} (hn : n < 2 ^ 61)
    (h1 : k1 < n) (h2 : k2 < n) (heq : cellAddr base k1 = cellAddr base k2) : k1 = k2 := by
  have h := congrArg BitVec.toNat heq
  simp only [cellAddr, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at h
  have h1' : k1 < 2 ^ 61 := Nat.lt_trans h1 hn
  have h2' : k2 < 2 ^ 61 := Nat.lt_trans h2 hn
  have hm1 : 8 * (k1 % 2 ^ 64) % 2 ^ 64 = 8 * k1 := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hm2 : 8 * (k2 % 2 ^ 64) % 2 ^ 64 = 8 * k2 := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hm1, hm2] at h
  have hb := base.isLt
  omega

theorem selLoad_cellAddr : ∀ (ms : List Word) (base : Word) (k : Nat),
    ms.length < 2 ^ 61 → k < ms.length →
    selLoad ms base (cellAddr base k) = (ms.getD k 0, true)
  | [], _, _, _, hk => by simp at hk
  | m :: ms, base, 0, _, _ => by
    have h0 : cellAddr base 0 = base := by simp [cellAddr]
    simp [selLoad, h0]
  | m :: ms, base, k + 1, hlen, hk => by
    simp only [List.length_cons] at hlen hk
    have hne : cellAddr base (k + 1) ≠ base := by
      intro heq
      have h0 : cellAddr base 0 = base := by simp [cellAddr]
      have := cellAddr_inj (n := ms.length + 1) hlen (by omega) (by omega) (heq.trans h0.symm)
      omega
    have hbeq : (cellAddr base (k + 1) == base) = false := by simpa using hne
    simp only [selLoad, hbeq, Bool.false_eq_true, ↓reduceIte]
    have h8 : base + 8 = base + 8#64 := rfl
    rw [h8, ← cellAddr_succ base k, selLoad_cellAddr ms (base + 8#64) k (by omega) (by omega)]
    rfl

theorem selStore_cellAddr : ∀ (ms : List Word) (base v : Word) (k : Nat),
    ms.length < 2 ^ 61 → k < ms.length →
    selStore true ms base (cellAddr base k) v = ms.set k v
  | [], _, _, _, _, hk => by simp at hk
  | m :: ms, base, v, 0, _, _ => by
    have h0 : cellAddr base 0 = base := by simp [cellAddr]
    simp [selStore, h0, selStore_false]
  | m :: ms, base, v, k + 1, hlen, hk => by
    simp only [List.length_cons] at hlen hk
    have hne : cellAddr base (k + 1) ≠ base := by
      intro heq
      have h0 : cellAddr base 0 = base := by simp [cellAddr]
      have := cellAddr_inj (n := ms.length + 1) hlen (by omega) (by omega) (heq.trans h0.symm)
      omega
    have hbeq : (cellAddr base (k + 1) == base) = false := by simpa using hne
    simp only [selStore, hbeq, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.and_true, List.set_cons_succ]
    have h8 : base + 8 = base + 8#64 := rfl
    rw [h8, ← cellAddr_succ base k, selStore_cellAddr ms (base + 8#64) v k (by omega) (by omega)]

theorem selLoad_hit_exists : ∀ (ms : List Word) (base a : Word),
    (selLoad ms base a).2 = true →
    ∃ k, k < ms.length ∧ a = cellAddr base k ∧ (selLoad ms base a).1 = ms.getD k 0
  | [], _, _, h => by simp [selLoad] at h
  | m :: ms, base, a, h => by
    by_cases hab : a = base
    · subst hab
      refine ⟨0, by simp, ?_, ?_⟩
      · simp [cellAddr]
      · simp [selLoad]
    · have hb : (a == base) = false := by simpa using hab
      simp only [selLoad, hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨k, hk, ha, hv⟩ := selLoad_hit_exists ms (base + 8#64) a h
      refine ⟨k + 1, by simp; omega, ?_, hv⟩
      rw [ha, cellAddr_succ]

/-- A Twist trace `tr` with increment column `inc` realizes the event sequence `evs` over
`(base, memInit)` when the pointwise Twist identities `(R)` and `(W)` hold and each cycle `j`
matches event `evs[j]`:
* disabled event (`!ev.live`): read-only no-op cycle (`wa = ra ∧ wv = rv`);
* live load: read-only cycle at the cell matching `ev.addr` returning `ev.val`;
* live store: write cycle at the cell matching `ev.addr` writing `ev.val`. -/
structure TwistRealizes (base : Word) (memInit : List Word) (evs : List RamEvent)
    (tr : Nat → Twist.Cycle Word) (inc : Nat → Word) : Prop where
  readId : Twist.ReadId (fun k => memInit.getD k 0) tr inc evs.length
  writeId : Twist.WriteId (fun k => memInit.getD k 0) tr inc evs.length
  events : ∀ (j : Nat) (hj : j < evs.length),
    let ev := evs[j]
    if !ev.live then
      (tr j).wa = (tr j).ra ∧ (tr j).wv = (tr j).rv
    else if ev.isWrite then
      ∃ k, k < memInit.length ∧ ev.addr = cellAddr base k ∧
        (tr j).wa = k ∧ (tr j).wv = ev.val
    else
      ∃ k, k < memInit.length ∧ ev.addr = cellAddr base k ∧
        (tr j).ra = k ∧ (tr j).rv = ev.val ∧ (tr j).wa = k ∧ (tr j).wv = ev.val

/-- Memory image as a list matches `Twist.memAt` on all `k < mem.length`. -/
def MemMatches (mem : List Word) (f : Nat → Word) : Prop :=
  ∀ k, k < mem.length → mem.getD k 0 = f k

theorem checkRam_of_consistent (base : Word) (init : Nat → Word) (tr : Nat → Twist.Cycle Word)
    (T : Nat) (hCons : Twist.Consistent init tr T) :
    ∀ (j : Nat) (evs : List RamEvent) (mem : List Word),
      j + evs.length = T → mem.length < 2 ^ 61 →
      MemMatches mem (Twist.memAt init tr j) →
      (∀ (i : Nat) (hi : i < evs.length),
        let ev := evs[i]
        if !ev.live then
          (tr (j + i)).wa = (tr (j + i)).ra ∧ (tr (j + i)).wv = (tr (j + i)).rv
        else if ev.isWrite then
          ∃ k, k < mem.length ∧ ev.addr = cellAddr base k ∧
            (tr (j + i)).wa = k ∧ (tr (j + i)).wv = ev.val
        else
          ∃ k, k < mem.length ∧ ev.addr = cellAddr base k ∧
            (tr (j + i)).ra = k ∧ (tr (j + i)).rv = ev.val ∧
            (tr (j + i)).wa = k ∧ (tr (j + i)).wv = ev.val) →
      (checkRam base mem evs).2 = true ∧
        MemMatches (checkRam base mem evs).1 (Twist.memAt init tr T)
  | j, [], mem, hlen, _, hmem, _ => by
    have : j = T := by simpa using hlen
    subst this
    exact ⟨rfl, hmem⟩
  | j, ev :: rest, mem, hlen, hlt, hmem, hevs => by
    simp only [List.length_cons] at hlen
    have hj : j < T := by omega
    have h0 := hevs 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have hrv : (tr j).rv = Twist.memAt init tr j (tr j).ra := hCons j hj
    have hstep : (stepRam base mem ev).2 = true ∧
        MemMatches (stepRam base mem ev).1 (Twist.memAt init tr (j + 1)) := by
      cases hlive : ev.live with
      | false =>
        simp only [hlive, Bool.not_false, ↓reduceIte] at h0
        refine ⟨by simp [stepRam, hlive], fun k hk => ?_⟩
        simp only [stepRam, hlive, Bool.not_false, ↓reduceIte] at hk ⊢
        simp only [Twist.memAt]
        split
        · rename_i heq
          rw [h0.2, hrv, ← h0.1, ← heq]
          exact hmem k hk
        · exact hmem k hk
      | true =>
        cases hw : ev.isWrite with
        | false =>
          simp only [hlive, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h0
          obtain ⟨k, hk, haddr, hra, hrv', hwa, hwv⟩ := h0
          have hload := selLoad_cellAddr mem base k hlt hk
          have hval : ev.val = mem.getD k 0 := by
            rw [← hrv', hrv, hra, ← hmem k hk]
          refine ⟨?_, fun k' hk' => ?_⟩
          · simp [stepRam, hlive, hw, haddr, hload, hval]
          · simp only [stepRam, hlive, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hk' ⊢
            simp only [Twist.memAt, hwa, hwv]
            split
            · rename_i heq; subst heq; exact hval.symm
            · exact hmem k' hk'
        | true =>
          simp only [hlive, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h0
          obtain ⟨k, hk, haddr, hwa, hwv⟩ := h0
          have hload := selLoad_cellAddr mem base k hlt hk
          have hstore := selStore_cellAddr mem base ev.val k hlt hk
          refine ⟨?_, fun k' hk' => ?_⟩
          · simp [stepRam, hlive, hw, haddr, hload]
          · simp only [stepRam, hlive, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              haddr, hstore, List.length_set] at hk' ⊢
            simp only [Twist.memAt, hwa, hwv]
            by_cases heq : k' = k
            · subst heq
              simp [List.getD_eq_getElem?_getD, hk]
            · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq), heq]
              have := hmem k' hk'
              simpa [List.getD_eq_getElem?_getD] using this
    have hrest := checkRam_of_consistent base init tr T hCons (j + 1) rest
      (stepRam base mem ev).1 (by omega)
      (by rw [stepRam_length]; exact hlt) hstep.2 (fun i hi => by
        have := hevs (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ, stepRam_length] at this ⊢
        rwa [show j + (i + 1) = j + 1 + i by omega] at this)
    simp only [checkRam, hstep.1, Bool.true_and]
    exact hrest

/-- **Soundness of Twist-RAM realization.** If the pointwise Twist identities `(R)` and `(W)` hold
on a trace realizing `evs` from `memInit`, then `checkRam` accepts `evs` and produces the Twist
final memory `Twist.memAt`. -/
theorem checkRam_of_twistRealizes {base : Word} {memInit : List Word} {evs : List RamEvent}
    {tr : Nat → Twist.Cycle Word} {inc : Nat → Word}
    (hlt : memInit.length < 2 ^ 61)
    (h : TwistRealizes base memInit evs tr inc) :
    (checkRam base memInit evs).2 = true ∧
      MemMatches (checkRam base memInit evs).1
        (Twist.memAt (fun k => memInit.getD k 0) tr evs.length) := by
  have ⟨_, hCons⟩ := (Twist.twist_identities_iff (fun k => memInit.getD k 0) tr inc evs.length).mp
    ⟨h.readId, h.writeId⟩
  exact checkRam_of_consistent base (fun k => memInit.getD k 0) tr evs.length hCons 0 evs memInit
    (Nat.zero_add _) hlt (fun _ _ => rfl) (fun i hi => by simpa using h.events i hi)

/-- Build the honest Twist cycle trace for an accepted `checkRam` run. -/
def buildTwistCycles (base : Word) : List Word → List RamEvent → List (Twist.Cycle Word)
  | _, [] => []
  | mem, ev :: rest =>
    let cyc : Twist.Cycle Word :=
      if !ev.live then
        ⟨0, mem.getD 0 0, 0, mem.getD 0 0⟩
      else
        let idx := (List.range mem.length).find? (fun k => ev.addr == cellAddr base k) |>.getD 0
        if ev.isWrite then
          ⟨idx, mem.getD idx 0, idx, ev.val⟩
        else
          ⟨idx, ev.val, idx, ev.val⟩
    cyc :: buildTwistCycles base (stepRam base mem ev).1 rest

theorem buildTwistCycles_length (base : Word) : ∀ (mem : List Word) (evs : List RamEvent),
    (buildTwistCycles base mem evs).length = evs.length
  | _, [] => rfl
  | _, _ :: _ => by simp [buildTwistCycles, buildTwistCycles_length]

theorem find?_range_cellAddr (base : Word) (n k : Nat) (hn : n < 2 ^ 61) (hk : k < n) :
    (List.range n).find? (fun j => cellAddr base k == cellAddr base j) = some k := by
  rw [List.find?_eq_some_iff_append]
  refine ⟨by simp, List.range k, (List.range (n - k - 1)).map (fun j => k + 1 + j), ?_, ?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < k
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_range (by omega),
        List.getElem?_range hi]
    · by_cases heq : i = k
      · subst heq
        rw [List.getElem?_append_right (by simp), List.length_range, Nat.sub_self,
          List.getElem?_cons_zero, List.getElem?_range hk]
      · rw [List.getElem?_append_right (by simp; omega), List.length_range]
        have hpos : 0 < i - k := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hm, List.getElem?_cons_succ, List.getElem?_map]
        by_cases hin : i < n
        · rw [List.getElem?_range hin, List.getElem?_range (by omega)]
          simp only [Option.map_some, Option.some.injEq]; omega
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl
  · intro b hb
    simp only [List.mem_range] at hb
    have hne : cellAddr base k ≠ cellAddr base b := fun heq => by
      have := cellAddr_inj hn hk (by omega) heq; omega
    simpa using hne

/-- **Completeness of Twist-RAM realization.** Every `checkRam`-accepted event list has a Twist
trace and increment column satisfying `TwistRealizes` (and therefore `ReadId ∧ WriteId`). -/
theorem twistRealizes_of_checkRam {base : Word} {memInit : List Word} {evs : List RamEvent}
    (hlt : memInit.length < 2 ^ 61) (hok : (checkRam base memInit evs).2 = true) :
    ∃ (tr : Nat → Twist.Cycle Word) (inc : Nat → Word),
      TwistRealizes base memInit evs tr inc := by
  let cs := buildTwistCycles base memInit evs
  let tr := Twist.ofList cs
  let init : Nat → Word := fun k => memInit.getD k 0
  let inc : Nat → Word := fun j => CommRingOps.sub (tr j).wv (Twist.memAt init tr j (tr j).wa)
  have aux : ∀ (prefixLen : Nat) (mem : List Word) (rem : List RamEvent)
      (trFull : Nat → Twist.Cycle Word),
      mem.length = memInit.length →
      (∀ k : Nat, mem.getD k 0 = Twist.memAt init trFull prefixLen k) →
      (∀ i, i < rem.length →
        trFull (prefixLen + i) = (buildTwistCycles base mem rem).getD i ⟨0, 0, 0, 0⟩) →
      (checkRam base mem rem).2 = true →
      (∀ i, i < rem.length →
        (trFull (prefixLen + i)).rv = Twist.memAt init trFull (prefixLen + i) (trFull (prefixLen + i)).ra) ∧
      (∀ (i : Nat) (hi : i < rem.length),
        let ev := rem[i]
        if !ev.live then
          (trFull (prefixLen + i)).wa = (trFull (prefixLen + i)).ra ∧
            (trFull (prefixLen + i)).wv = (trFull (prefixLen + i)).rv
        else if ev.isWrite then
          ∃ k, k < memInit.length ∧ ev.addr = cellAddr base k ∧
            (trFull (prefixLen + i)).wa = k ∧ (trFull (prefixLen + i)).wv = ev.val
        else
          ∃ k, k < memInit.length ∧ ev.addr = cellAddr base k ∧
            (trFull (prefixLen + i)).ra = k ∧ (trFull (prefixLen + i)).rv = ev.val ∧
            (trFull (prefixLen + i)).wa = k ∧ (trFull (prefixLen + i)).wv = ev.val) := by
    intro prefixLen mem rem
    induction rem generalizing prefixLen mem with
    | nil =>
      intro _ _ _ _ _
      exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | cons ev rest ih =>
      intro trFull hmlen hmatch htr hok'
      simp only [checkRam, Bool.and_eq_true] at hok'
      obtain ⟨hokEv, hokRest⟩ := hok'
      have htr0 : trFull prefixLen = (buildTwistCycles base mem (ev :: rest)).getD 0 ⟨0, 0, 0, 0⟩ := by
        simpa using htr 0 (by simp)
      have h0 : (trFull prefixLen).rv = Twist.memAt init trFull prefixLen (trFull prefixLen).ra ∧
          (∀ k : Nat, (stepRam base mem ev).1.getD k 0 = Twist.memAt init trFull (prefixLen + 1) k) ∧
          (if !ev.live then
            (trFull prefixLen).wa = (trFull prefixLen).ra ∧
              (trFull prefixLen).wv = (trFull prefixLen).rv
          else if ev.isWrite then
            ∃ k, k < memInit.length ∧ ev.addr = cellAddr base k ∧
              (trFull prefixLen).wa = k ∧ (trFull prefixLen).wv = ev.val
          else
            ∃ k, k < memInit.length ∧ ev.addr = cellAddr base k ∧
              (trFull prefixLen).ra = k ∧ (trFull prefixLen).rv = ev.val ∧
              (trFull prefixLen).wa = k ∧ (trFull prefixLen).wv = ev.val) := by
        cases hlive : ev.live with
        | false =>
          have hcyc : trFull prefixLen = ⟨0, mem.getD 0 0, 0, mem.getD 0 0⟩ := by
            simpa [buildTwistCycles, hlive] using htr0
          refine ⟨by rw [hcyc]; exact hmatch 0, fun k => ?_, by simp [hcyc]⟩
          simp only [stepRam, hlive, Bool.not_false, ↓reduceIte, Twist.memAt, hcyc]
          split
          · rename_i heq; subst heq; rfl
          · exact hmatch k
        | true =>
          cases hw : ev.isWrite with
          | false =>
            simp only [stepRam, hlive, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Bool.and_eq_true, beq_iff_eq] at hokEv
            obtain ⟨k, hk, haddr, hval1⟩ := selLoad_hit_exists mem base ev.addr hokEv.1
            have hval : ev.val = mem.getD k 0 := hokEv.2.trans hval1
            have hfind : (List.range mem.length).find? (fun j => ev.addr == cellAddr base j) = some k := by
              rw [haddr]; exact find?_range_cellAddr base mem.length k (by omega) hk
            have hcyc : trFull prefixLen = ⟨k, ev.val, k, ev.val⟩ := by
              simpa [buildTwistCycles, hlive, hw, hfind] using htr0
            refine ⟨by rw [hcyc, hval]; exact hmatch k, fun k' => ?_, ?_⟩
            · simp only [stepRam, hlive, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Twist.memAt, hcyc]
              split
              · rename_i heq; subst heq; exact hval.symm
              · exact hmatch k'
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact ⟨k, by omega, haddr, by simp [hcyc], by simp [hcyc], by simp [hcyc], by simp [hcyc]⟩
          | true =>
            simp only [stepRam, hlive, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hokEv
            obtain ⟨k, hk, haddr, _⟩ := selLoad_hit_exists mem base ev.addr hokEv
            have hfind : (List.range mem.length).find? (fun j => ev.addr == cellAddr base j) = some k := by
              rw [haddr]; exact find?_range_cellAddr base mem.length k (by omega) hk
            have hcyc : trFull prefixLen = ⟨k, mem.getD k 0, k, ev.val⟩ := by
              simpa [buildTwistCycles, hlive, hw, hfind] using htr0
            have hstore := selStore_cellAddr mem base ev.val k (by omega) hk
            refine ⟨by rw [hcyc]; exact hmatch k, fun k' => ?_, ?_⟩
            · simp only [stepRam, hlive, hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                haddr, hstore, Twist.memAt, hcyc]
              by_cases heq : k' = k
              · subst heq
                simp [List.getD_eq_getElem?_getD, hk]
              · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq), heq]
                have := hmatch k'
                simpa [List.getD_eq_getElem?_getD] using this
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact ⟨k, by omega, haddr, by simp [hcyc], by simp [hcyc]⟩
      have hrest := ih (prefixLen + 1) (stepRam base mem ev).1 trFull
        (by rw [stepRam_length]; exact hmlen) h0.2.1
        (fun i hi => by
          have := htr (i + 1) (by simp; omega)
          rw [show prefixLen + (i + 1) = prefixLen + 1 + i by omega] at this
          simpa [buildTwistCycles] using this)
        hokRest
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · cases i with
        | zero => simpa using h0.1
        | succ i =>
          have := hrest.1 i (by simpa using hi)
          rwa [show prefixLen + 1 + i = prefixLen + (i + 1) by omega] at this
      · cases i with
        | zero => simpa using h0.2.2
        | succ i =>
          have := hrest.2 i (by simpa using hi)
          simp only [List.getElem_cons_succ]
          rwa [show prefixLen + 1 + i = prefixLen + (i + 1) by omega] at this
  have hmain := aux 0 memInit evs tr rfl (fun _ => rfl)
    (fun i _ => by simp only [Nat.zero_add, tr, Twist.ofList, cs]; rfl) hok
  have hCons : Twist.Consistent init tr evs.length := fun j hj => by simpa using hmain.1 j hj
  have hInc : Twist.TrueInc init tr inc evs.length := fun _ _ => rfl
  have ⟨hR, hW⟩ := (Twist.twist_identities_iff init tr inc evs.length).mpr ⟨hInc, hCons⟩
  exact ⟨tr, inc, ⟨hR, hW, fun j hj => by simpa using hmain.2 j hj⟩⟩

/-! ## Event-emitting unrolled semantics (`texec`) for arbitrary `FStmt` -/

/-- Number of static RAM event slots emitted by `p` (independent of `L.ncells`). -/
def _root_.PanZk.Compile.FStmt.ramEvents : FStmt → Nat
  | .skip => 0
  | .assign _ e => e.loads
  | .store a v => a.loads + v.loads + 1
  | .seq a b => a.ramEvents + b.ramEvents
  | .ite c t e => c.loads + t.ramEvents + e.ramEvents
  | .while n c b => n * (c.loads + b.ramEvents) + c.loads

/-- Memory-free state carried by the Twist-RAM region: variables, clock, and `ok`. -/
structure TSt where
  vars : List Word
  clock : Word
  ok : Bool
  deriving DecidableEq, Repr

/-- Evaluate an expression without reading memory, reading load responses from `resps` and
recording one `RamEvent` per `.load`. -/
def texecE (resps : Nat → Word) (en : Bool) (off : Nat) (s : TSt) : FExp → Word × List RamEvent
  | .const w => (w, [])
  | .var i => (s.vars.getD i 0, [])
  | .load a =>
    let ra := texecE resps en off s a
    let v := resps (off + a.loads)
    (v, ra.2 ++ [⟨en, false, ra.1, v⟩])
  | .op o a b =>
    let ra := texecE resps en off s a
    let rb := texecE resps en (off + a.loads) s b
    (binopW o ra.1 rb.1, ra.2 ++ rb.2)
  | .mul a b =>
    let ra := texecE resps en off s a
    let rb := texecE resps en (off + a.loads) s b
    (ra.1 * rb.1, ra.2 ++ rb.2)
  | .cmp c a b =>
    let ra := texecE resps en off s a
    let rb := texecE resps en (off + a.loads) s b
    (boolWord (wordCmp c ra.1 rb.1), ra.2 ++ rb.2)
  | .shift sh a n =>
    let ra := texecE resps en off s a
    (shiftW sh ra.1 n, ra.2)

theorem texecE_length (resps : Nat → Word) (en : Bool) (s : TSt) :
    ∀ (e : FExp) (off : Nat), (texecE resps en off s e).2.length = e.loads
  | .const _, _ => rfl
  | .var _, _ => rfl
  | .load a, off => by simp [texecE, FExp.loads, texecE_length resps en s a off]
  | .op _ a b, off | .mul a b, off | .cmp _ a b, off => by
    simp [texecE, FExp.loads, texecE_length resps en s a off, texecE_length resps en s b _]
  | .shift _ a _, off => by simp [texecE, FExp.loads, texecE_length resps en s a off]

/-- Unrolled loop with explicit event emission. -/
def tloop (resps : Nat → Word) (c : FExp) (body : Bool → Nat → TSt → TSt × List RamEvent)
    (bEvs : Nat) : Nat → Bool → Nat → TSt → TSt × List RamEvent
  | 0, en, off, s =>
    let rc := texecE resps en off s c
    ({ s with ok := s.ok && (!en || rc.1 == 0) }, rc.2)
  | n + 1, en, off, s =>
    let rc := texecE resps en off s c
    let live := en && rc.1 != 0
    let s1 : TSt :=
      { s with
        ok := s.ok && (!live || s.clock != 0)
        clock := if live then s.clock - 1 else s.clock }
    let rb := body live (off + c.loads) s1
    let rr := tloop resps c body bEvs n live (off + c.loads + bEvs) rb.1
    (rr.1, rc.2 ++ rb.2 ++ rr.2)

/-- Event-emitting unrolled semantics of `FStmt`. -/
def texec (resps : Nat → Word) : FStmt → Bool → Nat → TSt → TSt × List RamEvent
  | .skip, _, _, s => (s, [])
  | .assign i e, en, off, s =>
    let re := texecE resps en off s e
    ({ s with vars := if en then s.vars.set i re.1 else s.vars }, re.2)
  | .store a v, en, off, s =>
    let ra := texecE resps en off s a
    let rv := texecE resps en (off + a.loads) s v
    (s, ra.2 ++ rv.2 ++ [⟨en, true, ra.1, rv.1⟩])
  | .seq a b, en, off, s =>
    let ra := texec resps a en off s
    let rb := texec resps b en (off + a.ramEvents) ra.1
    (rb.1, ra.2 ++ rb.2)
  | .ite c t e, en, off, s =>
    let rc := texecE resps en off s c
    let nz := rc.1 != 0
    let rt := texec resps t (en && nz) (off + c.loads) s
    let re := texec resps e (en && !nz) (off + c.loads + t.ramEvents) rt.1
    (re.1, rc.2 ++ rt.2 ++ re.2)
  | .while n c b, en, off, s => tloop resps c (texec resps b) b.ramEvents n en off s

theorem tloop_length (resps : Nat → Word) (c : FExp)
    (body : Bool → Nat → TSt → TSt × List RamEvent) (bEvs : Nat)
    (hb : ∀ en off s, (body en off s).2.length = bEvs) :
    ∀ (n : Nat) (en : Bool) (off : Nat) (s : TSt),
      (tloop resps c body bEvs n en off s).2.length = n * (c.loads + bEvs) + c.loads
  | 0, en, off, s => by simp [tloop, texecE_length]
  | n + 1, en, off, s => by
    simp only [tloop, List.length_append, texecE_length, hb, tloop_length resps c body bEvs hb n]
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem texec_length (resps : Nat → Word) : ∀ (p : FStmt) (en : Bool) (off : Nat) (s : TSt),
    (texec resps p en off s).2.length = p.ramEvents
  | .skip, _, _, _ => rfl
  | .assign _ e, en, off, s => texecE_length resps en s e off
  | .store a v, en, off, s => by simp [texec, FStmt.ramEvents, texecE_length]; omega
  | .seq a b, en, off, s => by
    simp [texec, FStmt.ramEvents, texec_length resps a, texec_length resps b]
  | .ite c t e, en, off, s => by
    simp [texec, FStmt.ramEvents, texecE_length, texec_length resps t, texec_length resps e]; omega
  | .while n c b, en, off, s =>
    tloop_length resps c (texec resps b) b.ramEvents (texec_length resps b) n en off s

theorem texec_vars_length (resps : Nat → Word) : ∀ (p : FStmt) (en : Bool) (off : Nat) (s : TSt),
    (texec resps p en off s).1.vars.length = s.vars.length
  | .skip, _, _, _ => rfl
  | .assign _ _, en, _, _ => by cases en <;> simp [texec]
  | .store _ _, _, _, _ => rfl
  | .seq a b, en, off, s => by
    simp only [texec, texec_vars_length resps b, texec_vars_length resps a]
  | .ite _ t e, en, off, s => by
    simp only [texec, texec_vars_length resps e, texec_vars_length resps t]
  | .while n c b, en, off, s => by
    have aux : ∀ n en off s, (tloop resps c (texec resps b) b.ramEvents n en off s).1.vars.length = s.vars.length := by
      intro n
      induction n with
      | zero => intro _ _ _; rfl
      | succ n ih =>
        intro en off s
        simp only [tloop, ih, texec_vars_length resps b]
    exact aux n en off s

/-- Combine a `TSt` with a concrete memory list into an `MSt`. -/
def withMem (s : TSt) (mem : List Word) : MSt := ⟨s.vars, mem, s.clock, s.ok⟩

/-- If `checkRam` accepts the events of `texecE`, the memory is unchanged and under `en = true`
the expression evaluates identically to `FExp.eval` and is defined. -/
theorem texecE_sound (L : Layout) (resps : Nat → Word) (s : TSt) (mem : List Word) :
    ∀ (e : FExp) (en : Bool) (off : Nat),
      (checkRam L.base mem (texecE resps en off s e).2).2 = true →
      (checkRam L.base mem (texecE resps en off s e).2).1 = mem ∧
        (en = true →
          (e.eval L (withMem s mem)).1 = (texecE resps en off s e).1 ∧
          (e.eval L (withMem s mem)).2 = true)
  | .const _, _, _, _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  | .var _, _, _, _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  | .load a, en, off, h => by
    simp only [texecE, checkRam_append, Bool.and_eq_true] at h ⊢
    obtain ⟨ha, hl⟩ := h
    obtain ⟨hma, hva⟩ := texecE_sound L resps s mem a en off ha
    rw [hma] at hl ⊢
    cases en with
    | false =>
      simp only [checkRam, stepRam, Bool.not_false, ↓reduceIte, Bool.and_true] at hl ⊢
      exact ⟨trivial, fun hf => by cases hf⟩
    | true =>
      simp only [checkRam, stepRam, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hl ⊢
      obtain ⟨hva1, hva2⟩ := hva rfl
      refine ⟨trivial, fun _ => ?_⟩
      simp only [FExp.eval, hva1, hva2, Bool.true_and]
      exact ⟨hl.2.symm, hl.1⟩
  | .op o a b, en, off, h => by
    simp only [texecE, checkRam_append, Bool.and_eq_true] at h ⊢
    obtain ⟨hma, hva⟩ := texecE_sound L resps s mem a en off h.1
    rw [hma] at h ⊢
    obtain ⟨hmb, hvb⟩ := texecE_sound L resps s mem b en (off + a.loads) h.2
    exact ⟨hmb, fun hen => by simp [FExp.eval, (hva hen).1, (hva hen).2, (hvb hen).1, (hvb hen).2]⟩
  | .mul a b, en, off, h => by
    simp only [texecE, checkRam_append, Bool.and_eq_true] at h ⊢
    obtain ⟨hma, hva⟩ := texecE_sound L resps s mem a en off h.1
    rw [hma] at h ⊢
    obtain ⟨hmb, hvb⟩ := texecE_sound L resps s mem b en (off + a.loads) h.2
    exact ⟨hmb, fun hen => by simp [FExp.eval, (hva hen).1, (hva hen).2, (hvb hen).1, (hvb hen).2]⟩
  | .cmp c a b, en, off, h => by
    simp only [texecE, checkRam_append, Bool.and_eq_true] at h ⊢
    obtain ⟨hma, hva⟩ := texecE_sound L resps s mem a en off h.1
    rw [hma] at h ⊢
    obtain ⟨hmb, hvb⟩ := texecE_sound L resps s mem b en (off + a.loads) h.2
    exact ⟨hmb, fun hen => by simp [FExp.eval, (hva hen).1, (hva hen).2, (hvb hen).1, (hvb hen).2]⟩
  | .shift sh a n, en, off, h => by
    simp only [texecE] at h ⊢
    obtain ⟨hma, hva⟩ := texecE_sound L resps s mem a en off h
    refine ⟨hma, fun hen => ?_⟩
    obtain ⟨ha1, ha2⟩ := hva hen
    simp [FExp.eval, ha1, ha2]

/-- **Core simulation (`texec` ⟹ `mexec`).** If the event-emitting run `texec` has consistent RAM
events from `mem`, then `mexec` on `withMem s mem` yields the exact same variables, clock, `ok`,
and final memory `(checkRam L.base mem evs).1`. -/
theorem texec_sound_mexec (L : Layout) (resps : Nat → Word) :
    ∀ (p : FStmt) (en : Bool) (off : Nat) (s : TSt) (mem : List Word),
      (checkRam L.base mem (texec resps p en off s).2).2 = true →
      mexec L p en (withMem s mem) =
        withMem (texec resps p en off s).1 (checkRam L.base mem (texec resps p en off s).2).1
  | .skip, _, _, _, _, _ => rfl
  | .assign i e, en, off, s, mem, h => by
    simp only [texec] at h ⊢
    obtain ⟨hm, hv⟩ := texecE_sound L resps s mem e en off h
    rw [hm]
    cases en with
    | false => cases s; simp [mexec, withMem]
    | true =>
      obtain ⟨hv1, hv2⟩ := hv rfl
      simp only [mexec, hv1, hv2, Bool.not_true, Bool.false_or, Bool.and_true, ↓reduceIte]
      cases s; rfl
  | .store a v, en, off, s, mem, h => by
    simp only [texec, checkRam_append, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨ha, hv⟩, hs⟩ := h
    obtain ⟨hma, hva⟩ := texecE_sound L resps s mem a en off ha
    rw [hma] at hv hs ⊢
    obtain ⟨hmv, hvv⟩ := texecE_sound L resps s mem v en (off + a.loads) hv
    rw [hmv] at hs ⊢
    cases en with
    | false =>
      cases s; simp [mexec, withMem, checkRam, stepRam, selStore_false]
    | true =>
      obtain ⟨ha1, ha2⟩ := hva rfl
      obtain ⟨hv1, hv2⟩ := hvv rfl
      simp only [checkRam, stepRam, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_true] at hs ⊢
      simp only [mexec, ha1, ha2, hv1, hv2, Bool.not_true, Bool.false_or, Bool.true_and]
      change ({ vars := s.vars, mem := selStore true mem L.base _ _, clock := s.clock, ok := s.ok && (selLoad mem L.base _).2 } : MSt) = _
      rw [hs, Bool.and_true]; rfl
  | .seq a b, en, off, s, mem, h => by
    simp only [texec, checkRam_append, Bool.and_eq_true] at h ⊢
    obtain ⟨ha, hb⟩ := h
    have iha := texec_sound_mexec L resps a en off s mem ha
    have ihb := texec_sound_mexec L resps b en (off + a.ramEvents) (texec resps a en off s).1
      (checkRam L.base mem (texec resps a en off s).2).1 hb
    simp only [mexec, iha, ihb]
  | .ite c t e, en, off, s, mem, h => by
    simp only [texec, checkRam_append, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hc, ht⟩, he⟩ := h
    obtain ⟨hmc, hvc⟩ := texecE_sound L resps s mem c en off hc
    rw [hmc] at ht he ⊢
    cases en with
    | false =>
      simp only [Bool.false_and] at ht he ⊢
      have iht := texec_sound_mexec L resps t false (off + c.loads) s mem ht
      have ihe := texec_sound_mexec L resps e false (off + c.loads + t.ramEvents)
        (texec resps t false (off + c.loads) s).1
        (checkRam L.base mem (texec resps t false (off + c.loads) s).2).1 he
      have hs0 : ({ withMem s mem with ok := (withMem s mem).ok && (!false || (c.eval L (withMem s mem)).2) } : MSt) = withMem s mem := by
        cases s; simp [withMem]
      simp only [mexec, Bool.false_and, hs0, iht, ihe]
    | true =>
      obtain ⟨hc1, hc2⟩ := hvc rfl
      have iht := texec_sound_mexec L resps t (true && ((texecE resps true off s c).1 != 0))
        (off + c.loads) s mem ht
      have ihe := texec_sound_mexec L resps e (true && !((texecE resps true off s c).1 != 0))
        (off + c.loads + t.ramEvents)
        (texec resps t (true && ((texecE resps true off s c).1 != 0)) (off + c.loads) s).1
        (checkRam L.base mem (texec resps t (true && ((texecE resps true off s c).1 != 0)) (off + c.loads) s).2).1 he
      have hs0 : ({ withMem s mem with ok := (withMem s mem).ok && (!true || (c.eval L (withMem s mem)).2) } : MSt) = withMem s mem := by
        rw [hc2]; cases s; simp [withMem]
      simp only [mexec, hc1, hs0, iht, ihe]
  | .while n c b, en, off, s, mem, h => by
    have ihb := texec_sound_mexec L resps b
    have aux : ∀ (n : Nat) (en : Bool) (off : Nat) (s : TSt) (mem : List Word),
        (checkRam L.base mem (tloop resps c (texec resps b) b.ramEvents n en off s).2).2 = true →
        mloop L c (mexec L b) n en (withMem s mem) =
          withMem (tloop resps c (texec resps b) b.ramEvents n en off s).1
            (checkRam L.base mem (tloop resps c (texec resps b) b.ramEvents n en off s).2).1 := by
      intro n
      induction n with
      | zero =>
        intro en off s mem h0
        simp only [tloop] at h0 ⊢
        obtain ⟨hmc, hvc⟩ := texecE_sound L resps s mem c en off h0
        rw [hmc]
        cases en with
        | false => cases s; simp [mloop, withMem]
        | true =>
          obtain ⟨hc1, hc2⟩ := hvc rfl
          simp only [mloop, hc1, hc2, Bool.not_true, Bool.false_or, Bool.true_and]
          cases s; rfl
      | succ n ih =>
        intro en off s mem h1
        simp only [tloop, checkRam_append] at h1 ⊢
        obtain ⟨h1a, hr⟩ := Bool.and_eq_true _ _ |>.mp h1
        obtain ⟨hc, hb⟩ := Bool.and_eq_true _ _ |>.mp h1a
        obtain ⟨hmc, hvc⟩ := texecE_sound L resps s mem c en off hc
        rw [hmc] at hb hr ⊢
        let live := en && (texecE resps en off s c).1 != 0
        let s1 : TSt :=
          { s with
            ok := s.ok && (!live || s.clock != 0)
            clock := if live then s.clock - 1 else s.clock }
        have hliveEq : (en && (c.eval L (withMem s mem)).1 != 0) = live := by
          cases en with
          | false => rfl
          | true => simp [live, (hvc rfl).1]
        have hs1Eq :
            ({ withMem s mem with
              ok := (withMem s mem).ok && (!en || (c.eval L (withMem s mem)).2) &&
                (!(en && (c.eval L (withMem s mem)).1 != 0) || (withMem s mem).clock != 0)
              clock := if en && (c.eval L (withMem s mem)).1 != 0 then (withMem s mem).clock - 1 else (withMem s mem).clock } : MSt) =
            withMem s1 mem := by
          rw [hliveEq]
          cases en with
          | false => cases s; simp [withMem, s1, live]
          | true =>
            rw [(hvc rfl).2]
            cases s; simp [withMem, s1, live]
        have hb' := ihb live (off + c.loads) s1 mem hb
        have hr' := ih live (off + c.loads + b.ramEvents) (texec resps b live (off + c.loads) s1).1
          (checkRam L.base mem (texec resps b live (off + c.loads) s1).2).1 hr
        show mloop L c (mexec L b) n (en && (c.eval L (withMem s mem)).1 != 0)
          (mexec L b (en && (c.eval L (withMem s mem)).1 != 0) _) = _
        rw [hs1Eq, hliveEq, hb', hr']
    exact aux n en off s mem h

private abbrev getD_append_left := @getD_append_left_lt
private abbrev getD_append_right := @getD_append_right_le

/-! ### Completeness of `texec`: extracting honest load responses from `mexec` -/

/-- Compute the honest load-response list for an expression `e` under `s` and `mem`. -/
def honestRespsE (L : Layout) (s : MSt) : FExp → List Word
  | .const _ | .var _ => []
  | .load a =>
    let ra := a.eval L s
    honestRespsE L s a ++ [(selLoad s.mem L.base ra.1).1]
  | .op _ a b | .mul a b | .cmp _ a b => honestRespsE L s a ++ honestRespsE L s b
  | .shift _ a _ => honestRespsE L s a

theorem honestRespsE_length (L : Layout) (s : MSt) : ∀ e : FExp, (honestRespsE L s e).length = e.loads
  | .const _ | .var _ => rfl
  | .load a => by simp [honestRespsE, FExp.loads, honestRespsE_length L s a]
  | .op _ a b | .mul a b | .cmp _ a b => by
    simp [honestRespsE, FExp.loads, honestRespsE_length L s a, honestRespsE_length L s b]
  | .shift _ a _ => honestRespsE_length L s a

def honestRespsLoop (L : Layout) (c : FExp) (body : Bool → MSt → MSt)
    (hBody : Bool → MSt → List Word) : Nat → Bool → MSt → List Word
  | 0, _, s => honestRespsE L s c
  | n + 1, en, s =>
    let r := c.eval L s
    let live := en && r.1 != 0
    let s1 : MSt :=
      { s with
        ok := s.ok && (!en || r.2) && (!live || s.clock != 0)
        clock := if live then s.clock - 1 else s.clock }
    honestRespsE L s c ++ hBody live s1 ++ honestRespsLoop L c body hBody n live (body live s1)

/-- Compute the honest load-response list for a statement `p` (length `p.ramEvents`). -/
def honestResps (L : Layout) : FStmt → Bool → MSt → List Word
  | .skip, _, _ => []
  | .assign _ e, _, s => honestRespsE L s e
  | .store a v, _, s => honestRespsE L s a ++ honestRespsE L s v ++ [0]
  | .seq a b, en, s => honestResps L a en s ++ honestResps L b en (mexec L a en s)
  | .ite c t e, en, s =>
    let r := c.eval L s
    let nz := r.1 != 0
    let s0 : MSt := { s with ok := s.ok && (!en || r.2) }
    honestRespsE L s c ++ honestResps L t (en && nz) s0 ++
      honestResps L e (en && !nz) (mexec L t (en && nz) s0)
  | .while n c b, en, s => honestRespsLoop L c (mexec L b) (honestResps L b) n en s

private theorem honestRespsE_ok_bin (L : Layout) (s : MSt) (resps : Nat → Word) (a b : FExp)
    (_en : Bool) (off : Nat)
    (hresp : ∀ i, i < a.loads + b.loads → resps (off + i) = (honestRespsE L s a ++ honestRespsE L s b).getD i 0) :
    (∀ i, i < a.loads → resps (off + i) = (honestRespsE L s a).getD i 0) ∧
    (∀ i, i < b.loads → resps (off + a.loads + i) = (honestRespsE L s b).getD i 0) :=
  ⟨fun i hi => by
     rw [hresp i (by omega), getD_append_left 0 _ _ i (by rw [honestRespsE_length]; exact hi)],
   fun i hi => by
     rw [show off + a.loads + i = off + (a.loads + i) by omega, hresp (a.loads + i) (by omega),
       getD_append_right 0 _ _ (a.loads + i) (by rw [honestRespsE_length]; omega),
       honestRespsE_length, Nat.add_sub_cancel_left]⟩

theorem honestRespsE_ok (L : Layout) (s : MSt) (resps : Nat → Word) :
    ∀ (e : FExp) (en : Bool) (off : Nat),
      (en = true → (e.eval L s).2 = true) →
      (∀ i, i < e.loads → resps (off + i) = (honestRespsE L s e).getD i 0) →
      (checkRam L.base s.mem (texecE resps en off ⟨s.vars, s.clock, s.ok⟩ e).2).2 = true ∧
        (en = true → (texecE resps en off ⟨s.vars, s.clock, s.ok⟩ e).1 = (e.eval L s).1)
  | .const _, _, _, _, _ => ⟨rfl, fun _ => rfl⟩
  | .var _, _, _, _, _ => ⟨rfl, fun _ => rfl⟩
  | .load a, en, off, hdef, hresp => by
    have hdefA : en = true → (a.eval L s).2 = true := fun hen => by
      have h := hdef hen; simp only [FExp.eval, Bool.and_eq_true] at h; exact h.1
    have hrespA : ∀ i, i < a.loads → resps (off + i) = (honestRespsE L s a).getD i 0 := fun i hi => by
      rw [hresp i (by simp [FExp.loads]; omega)]
      exact getD_append_left 0 _ _ i (by rw [honestRespsE_length]; exact hi)
    obtain ⟨hca, hva⟩ := honestRespsE_ok L s resps a en off hdefA hrespA
    have hma := (texecE_sound L resps ⟨s.vars, s.clock, s.ok⟩ s.mem a en off hca).1
    have hlast : resps (off + a.loads) = (selLoad s.mem L.base (a.eval L s).1).1 := by
      rw [hresp a.loads (by simp [FExp.loads]), honestRespsE,
        getD_append_right 0 _ _ a.loads (by rw [honestRespsE_length]; exact Nat.le_refl _),
        honestRespsE_length, Nat.sub_self]
      rfl
    simp only [texecE, checkRam_append, hca, Bool.true_and, hma]
    cases en with
    | false => exact ⟨by simp [checkRam, stepRam], fun hf => by cases hf⟩
    | true =>
      have hdef' := hdef rfl
      simp only [FExp.eval, Bool.and_eq_true] at hdef'
      refine ⟨?_, fun _ => by simp [FExp.eval, hlast]⟩
      simp [checkRam, stepRam, hva rfl, hlast, hdef'.2]
  | .op o a b, en, off, hdef, hresp => by
    obtain ⟨hrespA, hrespB⟩ := honestRespsE_ok_bin L s resps a b en off hresp
    obtain ⟨hca, hva⟩ := honestRespsE_ok L s resps a en off (fun hen => (Bool.and_eq_true _ _ |>.mp (hdef hen)).1) hrespA
    obtain ⟨hcb, hvb⟩ := honestRespsE_ok L s resps b en (off + a.loads) (fun hen => (Bool.and_eq_true _ _ |>.mp (hdef hen)).2) hrespB
    have hma := (texecE_sound L resps ⟨s.vars, s.clock, s.ok⟩ s.mem a en off hca).1
    exact ⟨by simp [texecE, checkRam_append, hca, hma, hcb], fun hen => by simp [texecE, FExp.eval, hva hen, hvb hen]⟩
  | .mul a b, en, off, hdef, hresp => by
    obtain ⟨hrespA, hrespB⟩ := honestRespsE_ok_bin L s resps a b en off hresp
    obtain ⟨hca, hva⟩ := honestRespsE_ok L s resps a en off (fun hen => (Bool.and_eq_true _ _ |>.mp (hdef hen)).1) hrespA
    obtain ⟨hcb, hvb⟩ := honestRespsE_ok L s resps b en (off + a.loads) (fun hen => (Bool.and_eq_true _ _ |>.mp (hdef hen)).2) hrespB
    have hma := (texecE_sound L resps ⟨s.vars, s.clock, s.ok⟩ s.mem a en off hca).1
    exact ⟨by simp [texecE, checkRam_append, hca, hma, hcb], fun hen => by simp [texecE, FExp.eval, hva hen, hvb hen]⟩
  | .cmp c a b, en, off, hdef, hresp => by
    obtain ⟨hrespA, hrespB⟩ := honestRespsE_ok_bin L s resps a b en off hresp
    obtain ⟨hca, hva⟩ := honestRespsE_ok L s resps a en off (fun hen => (Bool.and_eq_true _ _ |>.mp (hdef hen)).1) hrespA
    obtain ⟨hcb, hvb⟩ := honestRespsE_ok L s resps b en (off + a.loads) (fun hen => (Bool.and_eq_true _ _ |>.mp (hdef hen)).2) hrespB
    have hma := (texecE_sound L resps ⟨s.vars, s.clock, s.ok⟩ s.mem a en off hca).1
    exact ⟨by simp [texecE, checkRam_append, hca, hma, hcb], fun hen => by simp [texecE, FExp.eval, hva hen, hvb hen]⟩
  | .shift sh a n, en, off, hdef, hresp => by
    obtain ⟨hca, hva⟩ := honestRespsE_ok L s resps a en off hdef hresp
    exact ⟨hca, fun hen => by simp [texecE, FExp.eval, hva hen]⟩

theorem honestResps_length (L : Layout) : ∀ (p : FStmt) (en : Bool) (s : MSt),
    (honestResps L p en s).length = p.ramEvents
  | .skip, _, _ => rfl
  | .assign _ e, _, s => honestRespsE_length L s e
  | .store a v, _, s => by simp [honestResps, FStmt.ramEvents, honestRespsE_length]; omega
  | .seq a b, en, s => by
    simp [honestResps, FStmt.ramEvents, honestResps_length L a, honestResps_length L b]
  | .ite c t e, en, s => by
    simp [honestResps, FStmt.ramEvents, honestRespsE_length, honestResps_length L t, honestResps_length L e]; omega
  | .while n c b, en, s => by
    have aux : ∀ n en s,
        (honestRespsLoop L c (mexec L b) (honestResps L b) n en s).length = n * (c.loads + b.ramEvents) + c.loads := by
      intro n
      induction n with
      | zero => intro _ s; simpa [honestRespsLoop] using honestRespsE_length L s c
      | succ n ih =>
        intro en s
        simp only [honestRespsLoop, List.length_append, honestRespsE_length, honestResps_length L b, ih]
        rw [Nat.add_mul, Nat.one_mul]; omega
    exact aux n en s

/-- **Completeness of `texec`.** Whenever `mexec L p en s` ends with `ok = true`, the honest
responses make `checkRam` accept all emitted events of `texec`, producing the exact same final
state and memory as `mexec`. -/
theorem texec_complete_mexec (L : Layout) (resps : Nat → Word) :
    ∀ (p : FStmt) (en : Bool) (off : Nat) (s : MSt),
      (mexec L p en s).ok = true →
      (∀ i, i < p.ramEvents → resps (off + i) = (honestResps L p en s).getD i 0) →
      (checkRam L.base s.mem (texec resps p en off ⟨s.vars, s.clock, s.ok⟩).2).2 = true ∧
        mexec L p en s =
          withMem (texec resps p en off ⟨s.vars, s.clock, s.ok⟩).1
            (checkRam L.base s.mem (texec resps p en off ⟨s.vars, s.clock, s.ok⟩).2).1
  | .skip, _, _, s, _, _ => ⟨rfl, by cases s; rfl⟩
  | .assign i e, en, off, s, hok, hresp => by
    have hdef : en = true → (e.eval L s).2 = true := fun hen => by
      simp only [mexec, hen, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok; exact hok.2
    obtain ⟨hc, _⟩ := honestRespsE_ok L s resps e en off hdef hresp
    exact ⟨hc, texec_sound_mexec L resps (.assign i e) en off ⟨s.vars, s.clock, s.ok⟩ s.mem hc⟩
  | .store a v, en, off, s, hok, hresp => by
    have hdefA : en = true → (a.eval L s).2 = true := fun hen => by
      simp only [mexec, hen, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok; exact hok.2.1.1
    have hdefV : en = true → (v.eval L s).2 = true := fun hen => by
      simp only [mexec, hen, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok; exact hok.2.1.2
    have hrespA : ∀ i, i < a.loads → resps (off + i) = (honestRespsE L s a).getD i 0 := fun i hi => by
      rw [hresp i (by simp [FStmt.ramEvents]; omega), honestResps, List.append_assoc,
        getD_append_left 0 _ _ i (by rw [honestRespsE_length]; exact hi)]
    have hrespV : ∀ i, i < v.loads → resps (off + a.loads + i) = (honestRespsE L s v).getD i 0 := fun i hi => by
      rw [show off + a.loads + i = off + (a.loads + i) by omega,
        hresp (a.loads + i) (by simp [FStmt.ramEvents]; omega), honestResps, List.append_assoc,
        getD_append_right 0 _ _ (a.loads + i) (by rw [honestRespsE_length]; omega),
        honestRespsE_length, Nat.add_sub_cancel_left,
        getD_append_left 0 _ _ i (by rw [honestRespsE_length]; exact hi)]
    obtain ⟨hca, hva⟩ := honestRespsE_ok L s resps a en off hdefA hrespA
    obtain ⟨hcv, _⟩ := honestRespsE_ok L s resps v en (off + a.loads) hdefV hrespV
    have hma := (texecE_sound L resps ⟨s.vars, s.clock, s.ok⟩ s.mem a en off hca).1
    have hmv := (texecE_sound L resps ⟨s.vars, s.clock, s.ok⟩ s.mem v en (off + a.loads) hcv).1
    have hc : (checkRam L.base s.mem (texec resps (.store a v) en off ⟨s.vars, s.clock, s.ok⟩).2).2 = true := by
      simp only [texec, checkRam_append, hca, hma, hcv, hmv, Bool.true_and]
      cases en with
      | false => simp [checkRam, stepRam]
      | true =>
        simp only [mexec, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok
        simp [checkRam, stepRam, hva rfl, hok.2.2]
    exact ⟨hc, texec_sound_mexec L resps (.store a v) en off ⟨s.vars, s.clock, s.ok⟩ s.mem hc⟩
  | .seq a b, en, off, s, hok, hresp => by
    have hoka := mexec_ok_mono L b en _ hok
    have hrespA : ∀ i, i < a.ramEvents → resps (off + i) = (honestResps L a en s).getD i 0 := fun i hi => by
      rw [hresp i (by simp [FStmt.ramEvents]; omega), honestResps,
        getD_append_left 0 _ _ i (by rw [honestResps_length]; exact hi)]
    have hrespB : ∀ i, i < b.ramEvents →
        resps (off + a.ramEvents + i) = (honestResps L b en (mexec L a en s)).getD i 0 := fun i hi => by
      rw [show off + a.ramEvents + i = off + (a.ramEvents + i) by omega,
        hresp (a.ramEvents + i) (by simp [FStmt.ramEvents]; omega), honestResps,
        getD_append_right 0 _ _ (a.ramEvents + i) (by rw [honestResps_length]; omega),
        honestResps_length, Nat.add_sub_cancel_left]
    obtain ⟨hca, hea⟩ := texec_complete_mexec L resps a en off s hoka hrespA
    obtain ⟨hcb, _⟩ := texec_complete_mexec L resps b en (off + a.ramEvents) (mexec L a en s) hok hrespB
    rw [hea] at hcb
    have hc : (checkRam L.base s.mem (texec resps (.seq a b) en off ⟨s.vars, s.clock, s.ok⟩).2).2 = true := by
      simp only [texec, checkRam_append, hca, Bool.true_and]
      exact hcb
    exact ⟨hc, texec_sound_mexec L resps (.seq a b) en off ⟨s.vars, s.clock, s.ok⟩ s.mem hc⟩
  | .ite c t e, en, off, s, hok, hresp => by
    let r := c.eval L s
    let nz := r.1 != 0
    let s0 : MSt := { s with ok := s.ok && (!en || r.2) }
    have hokt := mexec_ok_mono L e (en && !nz) _ hok
    have hok0 := mexec_ok_mono L t (en && nz) _ hokt
    have hdefC : en = true → (c.eval L s).2 = true := fun hen => by
      simp only [hen, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok0; exact hok0.2
    have hrespC : ∀ i, i < c.loads → resps (off + i) = (honestRespsE L s c).getD i 0 := fun i hi => by
      rw [hresp i (by simp [FStmt.ramEvents]; omega), honestResps, List.append_assoc,
        getD_append_left 0 _ _ i (by rw [honestRespsE_length]; exact hi)]
    have hrespT : ∀ i, i < t.ramEvents → resps (off + c.loads + i) = (honestResps L t (en && nz) s0).getD i 0 := fun i hi => by
      rw [show off + c.loads + i = off + (c.loads + i) by omega,
        hresp (c.loads + i) (by simp [FStmt.ramEvents]; omega), honestResps, List.append_assoc,
        getD_append_right 0 _ _ (c.loads + i) (by rw [honestRespsE_length]; omega),
        honestRespsE_length, Nat.add_sub_cancel_left,
        getD_append_left 0 _ _ i (by rw [honestResps_length]; exact hi)]
    have hrespE : ∀ i, i < e.ramEvents →
        resps (off + c.loads + t.ramEvents + i) = (honestResps L e (en && !nz) (mexec L t (en && nz) s0)).getD i 0 := fun i hi => by
      rw [show off + c.loads + t.ramEvents + i = off + (c.loads + t.ramEvents + i) by omega,
        hresp (c.loads + t.ramEvents + i) (by simp [FStmt.ramEvents]; omega), honestResps,
        getD_append_right 0 _ _ (c.loads + t.ramEvents + i)
          (by rw [List.length_append, honestRespsE_length, honestResps_length]; omega),
        List.length_append, honestRespsE_length, honestResps_length, Nat.add_sub_cancel_left]
    obtain ⟨hcc, hvc⟩ := honestRespsE_ok L s resps c en off hdefC hrespC
    have hmc := (texecE_sound L resps ⟨s.vars, s.clock, s.ok⟩ s.mem c en off hcc).1
    have hs0eq : s0 = s := by
      cases s with
      | mk vs ms ck ok =>
        cases en with
        | false => simp [s0]
        | true => simp [s0, r, hdefC rfl]
    have hnzEq : (en && ((texecE resps en off ⟨s.vars, s.clock, s.ok⟩ c).1 != 0)) = (en && nz) := by
      cases en with
      | false => rfl
      | true => simp [nz, r, hvc rfl]
    have hnnzEq : (en && !((texecE resps en off ⟨s.vars, s.clock, s.ok⟩ c).1 != 0)) = (en && !nz) := by
      cases en with
      | false => rfl
      | true => simp [nz, r, hvc rfl]
    have hokt' : (mexec L t (en && nz) s).ok = true := by rw [← hs0eq]; exact hokt
    have hoke' : (mexec L e (en && !nz) (mexec L t (en && nz) s)).ok = true := by rw [← hs0eq]; exact hok
    rw [hs0eq] at hrespT hrespE
    obtain ⟨hct, het⟩ := texec_complete_mexec L resps t (en && nz) (off + c.loads) s hokt' hrespT
    obtain ⟨hce, _⟩ := texec_complete_mexec L resps e (en && !nz) (off + c.loads + t.ramEvents)
      (mexec L t (en && nz) s) hoke' hrespE
    rw [het] at hce
    have hc : (checkRam L.base s.mem (texec resps (.ite c t e) en off ⟨s.vars, s.clock, s.ok⟩).2).2 = true := by
      simp only [texec, checkRam_append, hcc, hmc, hnzEq, hnnzEq, Bool.true_and, hct]
      exact hce
    exact ⟨hc, texec_sound_mexec L resps (.ite c t e) en off ⟨s.vars, s.clock, s.ok⟩ s.mem hc⟩
  | .while n c b, en, off, s, hok, hresp => by
    have ihb := texec_complete_mexec L resps b
    have aux : ∀ (n : Nat) (en : Bool) (off : Nat) (s : MSt),
        (mloop L c (mexec L b) n en s).ok = true →
        (∀ i, i < n * (c.loads + b.ramEvents) + c.loads →
          resps (off + i) = (honestRespsLoop L c (mexec L b) (honestResps L b) n en s).getD i 0) →
        (checkRam L.base s.mem (tloop resps c (texec resps b) b.ramEvents n en off ⟨s.vars, s.clock, s.ok⟩).2).2 = true := by
      intro n
      induction n with
      | zero =>
        intro en off s hok0 hresp0
        have hdefC : en = true → (c.eval L s).2 = true := fun hen => by
          simp only [mloop, hen, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hok0
          exact hok0.2.1
        exact (honestRespsE_ok L s resps c en off hdefC (fun i hi => hresp0 i (by omega))).1
      | succ n ih =>
        intro en off s hok1 hresp1
        let r := c.eval L s
        let live := en && r.1 != 0
        let s1 : MSt :=
          { s with
            ok := s.ok && (!en || r.2) && (!live || s.clock != 0)
            clock := if live then s.clock - 1 else s.clock }
        have hokb := mloop_ok_mono L c (mexec L b) (fun en s h => mexec_ok_mono L b en s h) n live _ hok1
        have hokPre := mexec_ok_mono L b live s1 hokb
        have hdefC : en = true → (c.eval L s).2 = true := fun hen => by
          simp only [s1, hen, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hokPre
          exact hokPre.1.2
        have hrespC : ∀ i, i < c.loads → resps (off + i) = (honestRespsE L s c).getD i 0 := fun i hi => by
          rw [hresp1 i (by rw [Nat.add_mul, Nat.one_mul]; omega), honestRespsLoop, List.append_assoc,
            getD_append_left 0 _ _ i (by rw [honestRespsE_length]; exact hi)]
        have hrespB : ∀ i, i < b.ramEvents → resps (off + c.loads + i) = (honestResps L b live s1).getD i 0 := fun i hi => by
          rw [show off + c.loads + i = off + (c.loads + i) by omega,
            hresp1 (c.loads + i) (by rw [Nat.add_mul, Nat.one_mul]; omega), honestRespsLoop, List.append_assoc,
            getD_append_right 0 _ _ (c.loads + i) (by rw [honestRespsE_length]; omega),
            honestRespsE_length, Nat.add_sub_cancel_left,
            getD_append_left 0 _ _ i (by rw [honestResps_length]; exact hi)]
        have hrespR : ∀ i, i < n * (c.loads + b.ramEvents) + c.loads →
            resps (off + c.loads + b.ramEvents + i) =
              (honestRespsLoop L c (mexec L b) (honestResps L b) n live (mexec L b live s1)).getD i 0 := fun i hi => by
          rw [show off + c.loads + b.ramEvents + i = off + (c.loads + b.ramEvents + i) by omega,
            hresp1 (c.loads + b.ramEvents + i) (by rw [Nat.add_mul, Nat.one_mul]; omega), honestRespsLoop,
            getD_append_right 0 _ _ (c.loads + b.ramEvents + i)
              (by rw [List.length_append, honestRespsE_length, honestResps_length]; omega),
            List.length_append, honestRespsE_length, honestResps_length, Nat.add_sub_cancel_left]
        obtain ⟨hcc, hvc⟩ := honestRespsE_ok L s resps c en off hdefC hrespC
        have hmc := (texecE_sound L resps ⟨s.vars, s.clock, s.ok⟩ s.mem c en off hcc).1
        have hliveEq : (en && (texecE resps en off ⟨s.vars, s.clock, s.ok⟩ c).1 != 0) = live := by
          cases en with
          | false => rfl
          | true => simp [live, r, hvc rfl]
        have hs1T : (TSt.mk s.vars (if live then s.clock - 1 else s.clock)
            (s.ok && (!live || s.clock != 0))) = ⟨s1.vars, s1.clock, s1.ok⟩ := by
          cases en with
          | false => simp [s1, live]
          | true => simp [s1, live, r, hdefC rfl]
        obtain ⟨hcb, heb⟩ := ihb live (off + c.loads) s1 hokb hrespB
        have hs1mem : s1.mem = s.mem := rfl
        rw [hs1mem] at hcb heb
        have hcr := ih live (off + c.loads + b.ramEvents) (mexec L b live s1) hok1 hrespR
        rw [heb] at hcr
        simp only [tloop, checkRam_append, hcc, hmc, hliveEq, Bool.true_and, hs1T]
        simp only [hcb, Bool.true_and]
        exact hcr
    have hc := aux n en off s hok hresp
    exact ⟨hc, texec_sound_mexec L resps (.while n c b) en off ⟨s.vars, s.clock, s.ok⟩ s.mem hc⟩

/-! ## Lowering `FStmt` to a memory-free `PureStmt` & `Region` with Twist event ports -/

/-- Port count of the Twist-RAM region: `nv` variables, `clock`, `ok`, and 4 ports
`(live, isWrite, addr, val)` per static RAM event. Completely independent of `L.ncells`. -/
def nPortsT (nv E : Nat) : Nat := nv + 2 + 4 * E

/-- Base port index of event `k < E`. -/
def evBase (nv k : Nat) : Nat := nv + 2 + 4 * k

/-- Enable-flag nesting depth needed for `trT`. -/
def _root_.PanZk.Compile.FStmt.enDepth : FStmt → Nat
  | .skip | .assign _ _ | .store _ _ => 0
  | .seq a b => max a.enDepth b.enDepth
  | .ite _ t e => max t.enDepth e.enDepth + 2
  | .while _ _ b => b.enDepth + 1

def ixT (nv E m i : Nat) : Fin (nPortsT nv E + m) :=
  ⟨i % (nPortsT nv E + m), Nat.mod_lt _ (by unfold nPortsT; omega)⟩

theorem ixT_val {nv E m i : Nat} (h : i < nPortsT nv E + m) : (ixT nv E m i).val = i :=
  Nat.mod_eq_of_lt h

def pvT (nv E m i : Nat) : PureExp (nPortsT nv E + m) := .var (ixT nv E m i)

def ssetT (nv E m i : Nat) (e : PureExp (nPortsT nv E + m)) : PureStmt (nPortsT nv E + m) :=
  .assign (ixT nv E m i) e

def nopT (nv E m : Nat) : PureStmt (nPortsT nv E + m) :=
  ssetT nv E m (nv + 1) (pvT nv E m (nv + 1))

theorem pvT_eval {nv E m i : Nat} (σ : State) (h : i < nPortsT nv E + m) :
    (pvT nv E m i).toP.eval σ = σ.vars i := by
  simp only [pvT, PureExp.toP, PExp.eval, ixT_val h]

theorem step_ssetT {nv E m : Nat} (i : Nat) (e : PureExp (nPortsT nv E + m)) (σ : State) (d : Nat)
    (h : i < nPortsT nv E + m) {w : Nat} (he : e.toP.eval σ = w) :
    ∃ σ', Runs ((ssetT nv E m i e).toP d) σ σ' ∧ σ'.vars i = w ∧
      ∀ x, x ≠ i → σ'.vars x = σ.vars x := by
  refine ⟨σ.setVar i w, ?_, setVar_eq _ _ _, fun x hx => setVar_ne _ _ _ _ hx⟩
  have := runs_assign i e.toP σ
  rw [he] at this
  simpa only [ssetT, PureStmt.toP, ixT_val h] using this

theorem runs_nopT (nv E m : Nat) (σ : State) (d : Nat) : Runs ((nopT nv E m).toP d) σ σ := by
  have h : nv + 1 < nPortsT nv E + m := by unfold nPortsT; omega
  have := runs_assign (nv + 1) (pvT nv E m (nv + 1)).toP σ
  rw [pvT_eval σ h, setVar_self] at this
  simpa only [nopT, ssetT, PureStmt.toP, ixT_val h] using this

section Lower

variable (nv E m : Nat)

/-- Pure expression of `e` reading each `.load` directly from its dedicated `val_k` event port. -/
def trTV : FExp → Nat → PureExp (nPortsT nv E + m)
  | .const w, _ => cw w
  | .var i, _ => pvT nv E m i
  | .load a, off => pvT nv E m (evBase nv (off + a.loads) + 3)
  | .op f a b, off => .bin (binE f) (trTV a off) (trTV b (off + a.loads))
  | .mul a b, off => .bin .mul (trTV a off) (trTV b (off + a.loads))
  | .cmp c a b, off => cmpE c (trTV a off) (trTV b (off + a.loads))
  | .shift sh a n, off => shiftE sh (trTV a off) (pvT nv E m 0) n

/-- Emit `(live, isWrite = 0, addr)` into event ports for every `.load` in `e`.
Emits three assignments per load and uses no scratch temporaries. -/
def trTE (enSlot : Nat) : FExp → Nat → List (PureStmt (nPortsT nv E + m))
  | .const _, _ | .var _, _ => []
  | .load a, off =>
    let k := off + a.loads
    trTE enSlot a off ++
      [ ssetT nv E m (evBase nv k + 2) (trTV nv E m a off),
        ssetT nv E m (evBase nv k + 0) (pvT nv E m enSlot),
        ssetT nv E m (evBase nv k + 1) (cb false) ]
  | .op _ a b, off | .mul a b, off | .cmp _ a b, off =>
    trTE enSlot a off ++ trTE enSlot b (off + a.loads)
  | .shift _ a _, off => trTE enSlot a off

/-- Unrolled loop lowering with distinct per-iteration event slots `off + iter * stride`. -/
def trTLoop (c : FExp) (trBody : Nat → Nat → Nat → PureStmt (nPortsT nv E + m)) (bEvs : Nat)
    (enLoop lv : Nat) : Nat → Nat → PureStmt (nPortsT nv E + m)
  | 0, off =>
    pre (trTE nv E m enLoop c off)
      (.ite (pvT nv E m enLoop)
        (ssetT nv E m (nv + 1) (flagZ (pvT nv E m (nv + 1)) (trTV nv E m c off)))
        (nopT nv E m))
  | n + 1, off =>
    .seq (pre (trTE nv E m enLoop c off)
      (ssetT nv E m enLoop (flagNZ (pvT nv E m enLoop) (trTV nv E m c off))))
      (.seq
        (.ite (pvT nv E m enLoop)
          (.seq
            (ssetT nv E m (nv + 1) (flagNZ (pvT nv E m (nv + 1)) (pvT nv E m nv)))
            (ssetT nv E m nv (.bin .sub (pvT nv E m nv) (pvT nv E m enLoop))))
          (nopT nv E m))
        (.seq (trBody enLoop lv (off + c.loads))
          (trTLoop c trBody bEvs enLoop lv n (off + c.loads + bEvs))))

/-- Memory-free Twist-RAM lowering of an arbitrary `FStmt` under enable slot `enSlot`, with next
free enable scratch slot `nPortsT nv E + lv` and next static event index `off`. -/
def trT : FStmt → Nat → Nat → Nat → PureStmt (nPortsT nv E + m)
  | .skip, _, _, _ => nopT nv E m
  | .assign i e, enSlot, _, off =>
    pre (trTE nv E m enSlot e off)
      (.ite (pvT nv E m enSlot) (ssetT nv E m i (trTV nv E m e off)) (nopT nv E m))
  | .store a v, enSlot, _, off =>
    let k := off + a.loads + v.loads
    pre (trTE nv E m enSlot a off ++ trTE nv E m enSlot v (off + a.loads))
      (.seq (ssetT nv E m (evBase nv k + 2) (trTV nv E m a off))
        (.seq (ssetT nv E m (evBase nv k + 3) (trTV nv E m v (off + a.loads)))
          (.seq (ssetT nv E m (evBase nv k + 0) (pvT nv E m enSlot))
            (ssetT nv E m (evBase nv k + 1) (cb true)))))
  | .seq a b, enSlot, lv, off =>
    .seq (trT a enSlot lv off) (trT b enSlot lv (off + a.ramEvents))
  | .ite c t e, enSlot, lv, off =>
    let enT := nPortsT nv E + lv
    let enE := nPortsT nv E + lv + 1
    pre (trTE nv E m enSlot c off)
      (.seq (ssetT nv E m enT (flagNZ (pvT nv E m enSlot) (trTV nv E m c off)))
        (.seq (ssetT nv E m enE (flagZ (pvT nv E m enSlot) (trTV nv E m c off)))
          (.seq (trT t enT (lv + 2) (off + c.loads))
            (trT e enE (lv + 2) (off + c.loads + t.ramEvents)))))
  | .while n c b, enSlot, lv, off =>
    let enLoop := nPortsT nv E + lv
    .seq (ssetT nv E m enLoop (pvT nv E m enSlot))
      (trTLoop nv E m c (fun es l o => trT b es l o) b.ramEvents enLoop (lv + 1) n off)

/-- The same expression traversal as for cell loads, writing event ports
instead of scratch temporaries. -/
private def trTEAcc (enSlot : Nat) (write : Bool) :=
  lowerExpAcc (pvT nv E m) (fun k => pvT nv E m (evBase nv k + 3)) fun k addr out =>
    if write then
      let i := evBase nv k
      let out := out.push (ssetT nv E m (i + 2) addr)
      let out := out.push (ssetT nv E m i (pvT nv E m enSlot))
      out.push (ssetT nv E m (i + 1) (cb false))
    else out

private theorem trTEAcc_eq (en : Nat) (write : Bool) (e : FExp) (o : Nat)
    (out : Array (PureStmt (nPortsT nv E + m))) :
    trTEAcc nv E m en write e o out =
      (o + e.loads, trTV nv E m e o, if write then (out.toList ++ trTE nv E m en e o).toArray else out) := by
  unfold trTEAcc
  cases write <;> induction e generalizing o out <;>
    simp_all [lowerExpAcc, trTV, trTE, FExp.loads, Nat.add_assoc]

def trTEFast (en : Nat) (e : FExp) (o : Nat) := (trTEAcc nv E m en true e o #[]).2.2.toList
def trTVFast (e : FExp) (o : Nat) := (trTEAcc nv E m 0 false e o #[]).2.1

@[csimp] theorem trTE_eq_fast : trTE = trTEFast := by
  funext nv E m en e o
  simp [trTEFast, trTEAcc_eq]

@[csimp] theorem trTV_eq_fast : trTV = trTVFast := by
  funext nv E m e o
  simp [trTVFast, trTEAcc_eq]

/-- Each unrolled copy starts directly at the offset returned by its
predecessor. Even the zero-copy case emits the final condition. -/
private def trTLoopAcc (c : FExp)
    (body : Nat → Nat → Nat → Nat × PureStmt (nPortsT nv E + m)) (en lv : Nat) :
    Nat → Nat → Nat × PureStmt (nPortsT nv E + m)
  | 0, off =>
    let (i, x, out) := trTEAcc nv E m en true c off #[]
    (i, pre out.toList (.ite (pvT nv E m en)
      (ssetT nv E m (nv + 1) (flagZ (pvT nv E m (nv + 1)) x)) (nopT nv E m)))
  | n + 1, off =>
    let (i, x, out) := trTEAcc nv E m en true c off #[]
    let (j, b) := body en lv i
    let (k, rest) := trTLoopAcc c body en lv n j
    (k, .seq (pre out.toList (ssetT nv E m en (flagNZ (pvT nv E m en) x)))
      (.seq (.ite (pvT nv E m en)
        (.seq (ssetT nv E m (nv + 1) (flagNZ (pvT nv E m (nv + 1)) (pvT nv E m nv)))
          (ssetT nv E m nv (.bin .sub (pvT nv E m nv) (pvT nv E m en))))
        (nopT nv E m)) (.seq b rest)))

private theorem trTLoopAcc_eq (c : FExp) (b : FStmt) (en lv n off : Nat) :
    trTLoopAcc nv E m c (fun e l o => (o + b.ramEvents, trT nv E m b e l o)) en lv n off =
      (off + (n * (c.loads + b.ramEvents) + c.loads),
        trTLoop nv E m c (trT nv E m b) b.ramEvents en lv n off) := by
  induction n generalizing off <;>
    simp_all [trTLoopAcc, trTLoop, trTEAcc_eq, Nat.succ_mul, Nat.add_assoc]
  omega

private def trTAcc : FStmt → Nat → Nat → Nat → Nat × PureStmt (nPortsT nv E + m)
  | .skip, _, _, off => (off, nopT nv E m)
  | .assign i e, en, _, off =>
    let (j, x, out) := trTEAcc nv E m en true e off #[]
    (j, pre out.toList (.ite (pvT nv E m en) (ssetT nv E m i x) (nopT nv E m)))
  | .store a v, en, _, off =>
    let (i, x, out) := trTEAcc nv E m en true a off #[]
    let (k, y, out) := trTEAcc nv E m en true v i out
    (k + 1, pre out.toList
      (.seq (ssetT nv E m (evBase nv k + 2) x)
        (.seq (ssetT nv E m (evBase nv k + 3) y)
          (.seq (ssetT nv E m (evBase nv k) (pvT nv E m en))
            (ssetT nv E m (evBase nv k + 1) (cb true))))))
  | .seq a b, en, lv, off =>
    let (i, x) := trTAcc a en lv off
    let (j, y) := trTAcc b en lv i
    (j, .seq x y)
  | .ite c t e, en, lv, off =>
    let enT := nPortsT nv E + lv
    let enE := enT + 1
    let (i, v, out) := trTEAcc nv E m en true c off #[]
    let (j, x) := trTAcc t enT (lv + 2) i
    let (k, y) := trTAcc e enE (lv + 2) j
    (k, pre out.toList
      (.seq (ssetT nv E m enT (flagNZ (pvT nv E m en) v))
        (.seq (ssetT nv E m enE (flagZ (pvT nv E m en) v)) (.seq x y))))
  | .while n c b, en, lv, off =>
    let enLoop := nPortsT nv E + lv
    let (i, loop) := trTLoopAcc nv E m c (fun es l o => trTAcc b es l o) enLoop (lv + 1) n off
    (i, .seq (ssetT nv E m enLoop (pvT nv E m en)) loop)

private theorem trTAcc_eq (p : FStmt) (en lv off : Nat) :
    trTAcc nv E m p en lv off = (off + p.ramEvents, trT nv E m p en lv off) := by
  induction p generalizing en lv off <;>
    simp_all [trTAcc, trT, trTEAcc_eq, FStmt.ramEvents, trTLoopAcc_eq, Nat.add_assoc]

def trTFast (p : FStmt) (en lv off : Nat) := (trTAcc nv E m p en lv off).2

@[csimp] theorem trT_eq_fast : trT = trTFast := by
  funext nv E m p en lv off
  simp only [trTFast, trTAcc_eq]

#assert_std_axioms trTE_eq_fast trTV_eq_fast trT_eq_fast

end Lower

/-! ### Semantics and correctness of `trT` -/

/-- State `σ` encodes memory-free state `s`, has response `resps k` at `val_k` for all remaining
event slots `k ≥ off` (with `k < E`), and holds `evs` on event slots `baseOff .. baseOff + evs.length - 1`. -/
structure EncT (nv E : Nat) (σ : State) (s : TSt) (resps : Nat → Word) (off : Nat) : Prop where
  vars : ∀ i, i < nv → σ.vars i = (s.vars.getD i 0).toNat
  clock : σ.vars nv = s.clock.toNat
  ok : σ.vars (nv + 1) = (boolWord s.ok).toNat
  resps : ∀ k, off ≤ k → k < E → σ.vars (evBase nv k + 3) = (resps k).toNat

/-- Event slots `[off, off + evs.length)` in `σ` hold `evs`. -/
def EvsAt (nv : Nat) (σ : State) (off : Nat) (evs : List RamEvent) : Prop :=
  ∀ (j : Nat) (hj : j < evs.length),
    let ev := evs[j]
    σ.vars (evBase nv (off + j) + 0) = (boolWord ev.live).toNat ∧
    σ.vars (evBase nv (off + j) + 1) = (boolWord ev.isWrite).toNat ∧
    σ.vars (evBase nv (off + j) + 2) = ev.addr.toNat ∧
    σ.vars (evBase nv (off + j) + 3) = ev.val.toNat

/-- Frame predicate: `σ'` agrees with `σ` everywhere outside event slots `[off, off + len)`. -/
def OnlyEvs (nv : Nat) (off len : Nat) (σ σ' : State) : Prop :=
  ∀ x, (x < evBase nv off ∨ evBase nv (off + len) ≤ x) → σ'.vars x = σ.vars x

theorem evBase_mono {nv a b : Nat} (h : a ≤ b) : evBase nv a ≤ evBase nv b := by
  unfold evBase; omega

theorem evBase_lt {nv a b : Nat} (h : a < b) : evBase nv a + 3 < evBase nv b := by
  unfold evBase; omega

theorem trTV_eval_wf {nv E m : Nat} (σ : State) (s : TSt) (resps : Nat → Word) (en : Bool) :
    ∀ (e : FExp) (off : Nat), e.WF ⟨nv, 0, 0⟩ → off + e.loads ≤ E →
      (∀ i, i < nv → σ.vars i = (s.vars.getD i 0).toNat) →
      (∀ k, off ≤ k → k < off + e.loads → σ.vars (evBase nv k + 3) = (resps k).toNat) →
      (trTV nv E m e off).toP.eval σ = (texecE resps en off s e).1.toNat
  | .const _, _, _, _, _, _ => rfl
  | .var i, _, hwf, _, hv, _ => by
    have hi : i < nv := hwf
    rw [trTV, pvT_eval σ (by unfold nPortsT; omega), hv i hi]
    rfl
  | .load a, off, _, hoff, _, hr => by
    simp only [FExp.loads] at hoff
    rw [trTV, pvT_eval σ (by unfold nPortsT evBase; omega),
      hr (off + a.loads) (by omega) (by simp [FExp.loads])]
    rfl
  | .op f a b, off, hwf, hoff, hv, hr => by
    simp only [FExp.loads] at hoff hr
    exact binE_eval σ f
      (trTV_eval_wf σ s resps en a off hwf.1 (by omega) hv (fun k h1 h2 => hr k h1 (by omega)))
      (trTV_eval_wf σ s resps en b (off + a.loads) hwf.2 (by omega) hv (fun k h1 h2 => hr k (by omega) (by omega)))
  | .mul a b, off, hwf, hoff, hv, hr => by
    simp only [FExp.loads] at hoff hr
    exact bin_eval σ
      (trTV_eval_wf σ s resps en a off hwf.1 (by omega) hv (fun k h1 h2 => hr k h1 (by omega)))
      (trTV_eval_wf σ s resps en b (off + a.loads) hwf.2 (by omega) hv (fun k h1 h2 => hr k (by omega) (by omega)))
  | .cmp c a b, off, hwf, hoff, hv, hr => by
    simp only [FExp.loads] at hoff hr
    exact cmpE_eval σ c
      (trTV_eval_wf σ s resps en a off hwf.1 (by omega) hv (fun k h1 h2 => hr k h1 (by omega)))
      (trTV_eval_wf σ s resps en b (off + a.loads) hwf.2 (by omega) hv (fun k h1 h2 => hr k (by omega) (by omega)))
  | .shift sh a n, off, hwf, hoff, hv, hr => by
    simp only [FExp.loads] at hoff hr
    exact shiftE_eval σ sh n hwf.1 (trTV_eval_wf σ s resps en a off hwf.2 hoff hv hr)

theorem trTE_runs {nv E m : Nat} (s : TSt) (resps : Nat → Word) (en : Bool) (enSlot d : Nat)
    (henS : nPortsT nv E ≤ enSlot) (henS' : enSlot < nPortsT nv E + m) :
    ∀ (e : FExp) (off : Nat) (σ : State),
      e.WF ⟨nv, 0, 0⟩ → off + e.loads ≤ E →
      EncT nv E σ s resps off →
      σ.vars enSlot = (boolWord en).toNat →
      ∃ σ₁, Pre (trTE nv E m enSlot e off) d σ σ₁ ∧
        EncT nv E σ₁ s resps (off + e.loads) ∧
        EvsAt nv σ₁ off (texecE resps en off s e).2 ∧
        OnlyEvs nv off e.loads σ σ₁ ∧
        (∀ k, off ≤ k → k < off + e.loads → σ₁.vars (evBase nv k + 3) = (resps k).toNat)
  | .const _, off, σ, _, _, henc, _ =>
    ⟨σ, Pre.nil σ, henc, fun _ hj => absurd hj (by simp [texecE]), fun _ _ => rfl,
      fun _ h1 h2 => by simp [FExp.loads] at h2; omega⟩
  | .var _, off, σ, _, _, henc, _ =>
    ⟨σ, Pre.nil σ, henc, fun _ hj => absurd hj (by simp [texecE]), fun _ _ => rfl,
      fun _ h1 h2 => by simp [FExp.loads] at h2; omega⟩
  | .load a, off, σ, hwf, hoff, henc, henV => by
    simp only [FExp.loads] at hoff
    obtain ⟨σa, pa, enca, evsa, fra, respa⟩ := trTE_runs s resps en enSlot d henS henS' a off σ
      hwf (by omega) henc henV
    have hVa : (trTV nv E m a off).toP.eval σa = (texecE resps en off s a).1.toNat :=
      trTV_eval_wf σa s resps en a off hwf (by omega) enca.vars respa
    have henA : σa.vars enSlot = (boolWord en).toNat := by
      rw [fra enSlot (Or.inr (by unfold nPortsT evBase at *; omega))]; exact henV
    let k := off + a.loads
    obtain ⟨σ1, r1, v1, f1⟩ := step_ssetT (nv := nv) (E := E) (m := m) (evBase nv k + 2)
      (trTV nv E m a off) σa d (by unfold nPortsT evBase k; omega) hVa
    obtain ⟨σ2, r2, v2, f2⟩ := step_ssetT (nv := nv) (E := E) (m := m) (evBase nv k + 0)
      (pvT nv E m enSlot) σ1 d (by unfold nPortsT evBase k; omega)
      ((pvT_eval σ1 henS').trans ((f1 _ (by unfold nPortsT evBase k at *; omega)).trans henA))
    obtain ⟨σ3, r3, v3, f3⟩ := step_ssetT (nv := nv) (E := E) (m := m) (evBase nv k + 1)
      (cb false) σ2 d (by unfold nPortsT evBase k; omega) (cb_eval σ2 false)
    have hfr3 : ∀ x, x ≠ evBase nv k + 2 → x ≠ evBase nv k + 0 → x ≠ evBase nv k + 1 →
        σ3.vars x = σa.vars x := fun x h1 h2 h3 => by rw [f3 x h3, f2 x h2, f1 x h1]
    refine ⟨σ3, pa.append (Pre.cons r1 (Pre.cons r2 (Pre.one r3))), ?_, ?_, ?_, ?_⟩
    · refine ⟨fun i hi => ?_, ?_, ?_, fun j hj1 hj2 => ?_⟩
      · rw [hfr3 i (by unfold evBase k; omega) (by unfold evBase k; omega) (by unfold evBase k; omega)]
        exact enca.vars i hi
      · rw [hfr3 nv (by unfold evBase k; omega) (by unfold evBase k; omega) (by unfold evBase k; omega)]
        exact enca.clock
      · rw [hfr3 (nv + 1) (by unfold evBase k; omega) (by unfold evBase k; omega) (by unfold evBase k; omega)]
        exact enca.ok
      · rw [hfr3 _ (by unfold evBase k; omega) (by unfold evBase k; omega) (by unfold evBase k; omega)]
        exact enca.resps j (by simp [FExp.loads] at hj1; omega) hj2
    · intro j hj
      simp only [texecE, List.length_append, List.length_singleton, texecE_length] at hj
      by_cases hlt : j < a.loads
      · have hprev := evsa j (by rw [texecE_length]; exact hlt)
        have hget : (texecE resps en off s (.load a)).2[j] = (texecE resps en off s a).2[j]'(by rw [texecE_length]; exact hlt) := by
          simp only [texecE]
          exact List.getElem_append_left (by rw [texecE_length]; exact hlt)
        rw [hget]
        have hne : ∀ c, c < 4 → evBase nv (off + j) + c ≠ evBase nv k + 2 ∧
            evBase nv (off + j) + c ≠ evBase nv k + 0 ∧
            evBase nv (off + j) + c ≠ evBase nv k + 1 := fun c hc => by
          unfold evBase k; omega
        exact ⟨by rw [hfr3 _ (hne 0 (by omega)).1 (hne 0 (by omega)).2.1 (hne 0 (by omega)).2.2]; exact hprev.1,
          by rw [hfr3 _ (hne 1 (by omega)).1 (hne 1 (by omega)).2.1 (hne 1 (by omega)).2.2]; exact hprev.2.1,
          by rw [hfr3 _ (hne 2 (by omega)).1 (hne 2 (by omega)).2.1 (hne 2 (by omega)).2.2]; exact hprev.2.2.1,
          by rw [hfr3 _ (hne 3 (by omega)).1 (hne 3 (by omega)).2.1 (hne 3 (by omega)).2.2]; exact hprev.2.2.2⟩
      · have hjeq : j = a.loads := by omega
        subst hjeq
        have hget : (texecE resps en off s (.load a)).2[a.loads] = ⟨en, false, (texecE resps en off s a).1, resps (off + a.loads)⟩ := by
          simp only [texecE]
          rw [List.getElem_append_right (by rw [texecE_length]; exact Nat.le_refl _)]
          simp [texecE_length]
        rw [hget]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [f3 _ (by unfold evBase k; omega), v2]
        · exact v3
        · rw [f3 _ (by unfold evBase k; omega), f2 _ (by unfold evBase k; omega), v1]
        · rw [hfr3 _ (by unfold evBase k; omega) (by unfold evBase k; omega) (by unfold evBase k; omega)]
          exact enca.resps k (by omega) (by omega)
    · intro x hx
      simp only [FExp.loads] at hx
      rw [hfr3 x (by unfold evBase k at *; omega) (by unfold evBase k at *; omega) (by unfold evBase k at *; omega),
        fra x (by unfold evBase at *; omega)]
    · intro j hj1 hj2
      simp only [FExp.loads] at hj2
      rw [hfr3 _ (by unfold evBase k; omega) (by unfold evBase k; omega) (by unfold evBase k; omega)]
      by_cases hlt : j < off + a.loads
      · exact respa j hj1 hlt
      · have : j = k := by omega
        subst this
        exact enca.resps k (by omega) (by omega)
  | .op f a b, off, σ, hwf, hoff, henc, henV => by
    simp only [FExp.loads] at hoff
    obtain ⟨σa, pa, enca, evsa, fra, respa⟩ := trTE_runs s resps en enSlot d henS henS' a off σ
      hwf.1 (by omega) henc henV
    have henA : σa.vars enSlot = (boolWord en).toNat := by
      rw [fra enSlot (Or.inr (by unfold nPortsT evBase at *; omega))]; exact henV
    obtain ⟨σb, pb, encb, evsb, frb, respb⟩ := trTE_runs s resps en enSlot d henS henS' b (off + a.loads) σa
      hwf.2 (by omega) enca henA
    refine ⟨σb, pa.append pb, by rw [Nat.add_assoc] at encb; exact encb, ?_, ?_, ?_⟩
    · intro j hj
      simp only [texecE, List.length_append, texecE_length] at hj
      by_cases hlt : j < a.loads
      · have hprev := evsa j (by rw [texecE_length]; exact hlt)
        have hget : (texecE resps en off s (.op f a b)).2[j] = (texecE resps en off s a).2[j]'(by rw [texecE_length]; exact hlt) := by
          simp only [texecE]; exact List.getElem_append_left (by rw [texecE_length]; exact hlt)
        rw [hget]
        exact ⟨by rw [frb _ (Or.inl (by unfold evBase; omega))]; exact hprev.1,
          by rw [frb _ (Or.inl (by unfold evBase; omega))]; exact hprev.2.1,
          by rw [frb _ (Or.inl (by unfold evBase; omega))]; exact hprev.2.2.1,
          by rw [frb _ (Or.inl (by unfold evBase; omega))]; exact hprev.2.2.2⟩
      · have hget : (texecE resps en off s (.op f a b)).2[j] =
            (texecE resps en (off + a.loads) s b).2[j - a.loads]'(by rw [texecE_length]; omega) := by
          simp only [texecE]
          rw [List.getElem_append_right (by rw [texecE_length]; omega)]
          simp [texecE_length]
        rw [hget, show off + j = off + a.loads + (j - a.loads) by omega]
        exact evsb (j - a.loads) (by rw [texecE_length]; omega)
    · intro x hx
      simp only [FExp.loads] at hx
      rw [frb x (by unfold evBase at *; omega), fra x (by unfold evBase at *; omega)]
    · intro j hj1 hj2
      simp only [FExp.loads] at hj2
      by_cases hlt : j < off + a.loads
      · rw [frb _ (Or.inl (by unfold evBase; omega))]
        exact respa j hj1 hlt
      · exact respb j (by omega) (by omega)
  | .mul a b, off, σ, hwf, hoff, henc, henV => by
    simp only [FExp.loads] at hoff
    obtain ⟨σa, pa, enca, evsa, fra, respa⟩ := trTE_runs s resps en enSlot d henS henS' a off σ
      hwf.1 (by omega) henc henV
    have henA : σa.vars enSlot = (boolWord en).toNat := by
      rw [fra enSlot (Or.inr (by unfold nPortsT evBase at *; omega))]; exact henV
    obtain ⟨σb, pb, encb, evsb, frb, respb⟩ := trTE_runs s resps en enSlot d henS henS' b (off + a.loads) σa
      hwf.2 (by omega) enca henA
    refine ⟨σb, pa.append pb, by rw [Nat.add_assoc] at encb; exact encb, ?_, ?_, ?_⟩
    · intro j hj
      simp only [texecE, List.length_append, texecE_length] at hj
      by_cases hlt : j < a.loads
      · have hprev := evsa j (by rw [texecE_length]; exact hlt)
        have hget : (texecE resps en off s (.mul a b)).2[j] = (texecE resps en off s a).2[j]'(by rw [texecE_length]; exact hlt) := by
          simp only [texecE]; exact List.getElem_append_left (by rw [texecE_length]; exact hlt)
        rw [hget]
        exact ⟨by rw [frb _ (Or.inl (by unfold evBase; omega))]; exact hprev.1,
          by rw [frb _ (Or.inl (by unfold evBase; omega))]; exact hprev.2.1,
          by rw [frb _ (Or.inl (by unfold evBase; omega))]; exact hprev.2.2.1,
          by rw [frb _ (Or.inl (by unfold evBase; omega))]; exact hprev.2.2.2⟩
      · have hget : (texecE resps en off s (.mul a b)).2[j] =
            (texecE resps en (off + a.loads) s b).2[j - a.loads]'(by rw [texecE_length]; omega) := by
          simp only [texecE]
          rw [List.getElem_append_right (by rw [texecE_length]; omega)]
          simp [texecE_length]
        rw [hget, show off + j = off + a.loads + (j - a.loads) by omega]
        exact evsb (j - a.loads) (by rw [texecE_length]; omega)
    · intro x hx
      simp only [FExp.loads] at hx
      rw [frb x (by unfold evBase at *; omega), fra x (by unfold evBase at *; omega)]
    · intro j hj1 hj2
      simp only [FExp.loads] at hj2
      by_cases hlt : j < off + a.loads
      · rw [frb _ (Or.inl (by unfold evBase; omega))]
        exact respa j hj1 hlt
      · exact respb j (by omega) (by omega)
  | .cmp c a b, off, σ, hwf, hoff, henc, henV => by
    simp only [FExp.loads] at hoff
    obtain ⟨σa, pa, enca, evsa, fra, respa⟩ := trTE_runs s resps en enSlot d henS henS' a off σ
      hwf.1 (by omega) henc henV
    have henA : σa.vars enSlot = (boolWord en).toNat := by
      rw [fra enSlot (Or.inr (by unfold nPortsT evBase at *; omega))]; exact henV
    obtain ⟨σb, pb, encb, evsb, frb, respb⟩ := trTE_runs s resps en enSlot d henS henS' b (off + a.loads) σa
      hwf.2 (by omega) enca henA
    refine ⟨σb, pa.append pb, by rw [Nat.add_assoc] at encb; exact encb, ?_, ?_, ?_⟩
    · intro j hj
      simp only [texecE, List.length_append, texecE_length] at hj
      by_cases hlt : j < a.loads
      · have hprev := evsa j (by rw [texecE_length]; exact hlt)
        have hget : (texecE resps en off s (.cmp c a b)).2[j] = (texecE resps en off s a).2[j]'(by rw [texecE_length]; exact hlt) := by
          simp only [texecE]; exact List.getElem_append_left (by rw [texecE_length]; exact hlt)
        rw [hget]
        exact ⟨by rw [frb _ (Or.inl (by unfold evBase; omega))]; exact hprev.1,
          by rw [frb _ (Or.inl (by unfold evBase; omega))]; exact hprev.2.1,
          by rw [frb _ (Or.inl (by unfold evBase; omega))]; exact hprev.2.2.1,
          by rw [frb _ (Or.inl (by unfold evBase; omega))]; exact hprev.2.2.2⟩
      · have hget : (texecE resps en off s (.cmp c a b)).2[j] =
            (texecE resps en (off + a.loads) s b).2[j - a.loads]'(by rw [texecE_length]; omega) := by
          simp only [texecE]
          rw [List.getElem_append_right (by rw [texecE_length]; omega)]
          simp [texecE_length]
        rw [hget, show off + j = off + a.loads + (j - a.loads) by omega]
        exact evsb (j - a.loads) (by rw [texecE_length]; omega)
    · intro x hx
      simp only [FExp.loads] at hx
      rw [frb x (by unfold evBase at *; omega), fra x (by unfold evBase at *; omega)]
    · intro j hj1 hj2
      simp only [FExp.loads] at hj2
      by_cases hlt : j < off + a.loads
      · rw [frb _ (Or.inl (by unfold evBase; omega))]
        exact respa j hj1 hlt
      · exact respb j (by omega) (by omega)
  | .shift _ a _, off, σ, hwf, hoff, henc, henV =>
    trTE_runs s resps en enSlot d henS henS' a off σ hwf.2 hoff henc henV

/-- Frame for `trT`: preserves earlier event slots `< off`, later event slots `≥ off + len`,
and enclosing enable slots `< nPortsT nv E + lv`. -/
def FrameT (nv E lv off len : Nat) (σ σ' : State) : Prop :=
  (∀ x, nv + 2 ≤ x → x < evBase nv off → σ'.vars x = σ.vars x) ∧
  (∀ x, evBase nv (off + len) ≤ x → x < nPortsT nv E + lv → σ'.vars x = σ.vars x)

theorem trT_runs (nv E m : Nat) (resps : Nat → Word) :
    ∀ (p : FStmt) (en : Bool) (enSlot lv off : Nat) (σ : State) (s : TSt),
      p.WF ⟨nv, 0, 0⟩ → s.vars.length = nv →
      nPortsT nv E ≤ enSlot → enSlot < nPortsT nv E + lv →
      lv + p.enDepth ≤ m → off + p.ramEvents ≤ E →
      EncT nv E σ s resps off →
      σ.vars enSlot = (boolWord en).toNat →
      ∃ σ', Runs ((trT nv E m p enSlot lv off).toP 0) σ σ' ∧
        EncT nv E σ' (texec resps p en off s).1 resps (off + p.ramEvents) ∧
        EvsAt nv σ' off (texec resps p en off s).2 ∧
        FrameT nv E lv off p.ramEvents σ σ'
  | .skip, _, _, _, off, σ, _, _, _, _, _, _, _, henc, _ =>
    ⟨σ, runs_nopT nv E m σ 0, henc, fun _ hj => absurd hj (by simp [texec]), ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  | .assign i e, en, enSlot, lv, off, σ, s, hwf, hlen, henS, henLt, hlv, hoff, henc, henV => by
    simp only [FStmt.ramEvents, FStmt.enDepth] at hoff hlv
    have hi : i < nv := hwf.1
    obtain ⟨σ1, p1, enc1, evs1, fr1, resp1⟩ := trTE_runs (nv := nv) (E := E) (m := m) s resps en enSlot 0 henS (by omega) e off σ
      hwf.2 hoff henc henV
    have hen1 : σ1.vars enSlot = (boolWord en).toNat := by
      rw [fr1 enSlot (Or.inr (by unfold nPortsT evBase at *; omega))]; exact henV
    have hVe : (trTV nv E m e off).toP.eval σ1 = (texecE resps en off s e).1.toNat :=
      trTV_eval_wf σ1 s resps en e off hwf.2 hoff enc1.vars resp1
    cases en with
    | false =>
      refine ⟨σ1, p1 (.ite (pvT nv E m enSlot) (ssetT nv E m i (trTV nv E m e off)) (nopT nv E m)) σ1
        (runs_ite_false ((pvT_eval σ1 (by omega)).trans hen1) (runs_nopT nv E m σ1 0)),
        enc1, evs1, ⟨fun x _ h2 => fr1 x (Or.inl h2), fun x h1 _ => fr1 x (Or.inr h1)⟩⟩
    | true =>
      obtain ⟨σ2, r2, v2, f2⟩ := step_ssetT (nv := nv) (E := E) (m := m) i (trTV nv E m e off)
        σ1 0 (by unfold nPortsT; omega) hVe
      refine ⟨σ2, p1 (.ite (pvT nv E m enSlot) (ssetT nv E m i (trTV nv E m e off)) (nopT nv E m)) σ2
        (runs_ite_true (ne_zero_of_true ((pvT_eval σ1 (by omega)).trans hen1)) r2),
        ?_, ?_, ?_⟩
      · refine ⟨fun i' hi' => ?_, ?_, ?_, fun k hk1 hk2 => ?_⟩
        · by_cases heq : i' = i
          · subst heq; simp [texec, v2, List.getD_eq_getElem?_getD, hlen, hi]
          · rw [f2 i' heq, enc1.vars i' hi']
            simp [texec, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm heq)]
        · rw [f2 nv (by omega)]; exact enc1.clock
        · rw [f2 (nv + 1) (by omega)]; exact enc1.ok
        · rw [f2 _ (by unfold evBase; omega)]; exact enc1.resps k hk1 hk2
      · intro j hj
        have hprev := evs1 j hj
        exact ⟨by rw [f2 _ (by unfold evBase; omega)]; exact hprev.1,
          by rw [f2 _ (by unfold evBase; omega)]; exact hprev.2.1,
          by rw [f2 _ (by unfold evBase; omega)]; exact hprev.2.2.1,
          by rw [f2 _ (by unfold evBase; omega)]; exact hprev.2.2.2⟩
      · exact ⟨fun x h1 h2 => by rw [f2 x (by omega), fr1 x (Or.inl h2)],
          fun x h1 _ => by rw [f2 x (by unfold evBase at *; omega), fr1 x (Or.inr h1)]⟩
  | .store a v, en, enSlot, lv, off, σ, s, hwf, _, henS, henLt, hlv, hoff, henc, henV => by
    simp only [FStmt.ramEvents, FStmt.enDepth] at hoff hlv
    obtain ⟨σa, pa, enca, evsa, fra, respa⟩ := trTE_runs (nv := nv) (E := E) (m := m) s resps en enSlot 0 henS (by omega) a off σ
      hwf.1 (by omega) henc henV
    have henA : σa.vars enSlot = (boolWord en).toNat := by
      rw [fra enSlot (Or.inr (by unfold nPortsT evBase at *; omega))]; exact henV
    obtain ⟨σv, pv, encv, evsv, frv, respv⟩ := trTE_runs (nv := nv) (E := E) (m := m) s resps en enSlot 0 henS (by omega) v
      (off + a.loads) σa hwf.2 (by omega) enca henA
    have henV' : σv.vars enSlot = (boolWord en).toNat := by
      rw [frv enSlot (Or.inr (by unfold nPortsT evBase at *; omega))]; exact henA
    have hVa : (trTV nv E m a off).toP.eval σv = (texecE resps en off s a).1.toNat :=
      trTV_eval_wf σv s resps en a off hwf.1 (by omega) encv.vars
        (fun k hk1 hk2 => by rw [frv _ (Or.inl (by unfold evBase; omega))]; exact respa k hk1 hk2)
    have hVv : (trTV nv E m v (off + a.loads)).toP.eval σv = (texecE resps en (off + a.loads) s v).1.toNat :=
      trTV_eval_wf σv s resps en v (off + a.loads) hwf.2 (by omega) encv.vars respv
    let k := off + a.loads + v.loads
    obtain ⟨σ1, r1, v1, f1⟩ := step_ssetT (nv := nv) (E := E) (m := m) (evBase nv k + 2)
      (trTV nv E m a off) σv 0 (by unfold nPortsT evBase k; omega) hVa
    have hVv1 : (trTV nv E m v (off + a.loads)).toP.eval σ1 = (texecE resps en (off + a.loads) s v).1.toNat :=
      trTV_eval_wf σ1 s resps en v (off + a.loads) hwf.2 (by omega)
        (fun i hi => by rw [f1 i (by unfold evBase k; omega)]; exact encv.vars i hi)
        (fun j hj1 hj2 => by rw [f1 _ (by unfold evBase k; omega)]; exact respv j hj1 hj2)
    obtain ⟨σ2, r2, v2, f2⟩ := step_ssetT (nv := nv) (E := E) (m := m) (evBase nv k + 3)
      (trTV nv E m v (off + a.loads)) σ1 0 (by unfold nPortsT evBase k; omega) hVv1
    obtain ⟨σ3, r3, v3, f3⟩ := step_ssetT (nv := nv) (E := E) (m := m) (evBase nv k + 0)
      (pvT nv E m enSlot) σ2 0 (by unfold nPortsT evBase k; omega)
      ((pvT_eval σ2 (by omega)).trans ((f2 _ (by unfold nPortsT evBase k at *; omega)).trans
        ((f1 _ (by unfold nPortsT evBase k at *; omega)).trans henV')))
    obtain ⟨σ4, r4, v4, f4⟩ := step_ssetT (nv := nv) (E := E) (m := m) (evBase nv k + 1)
      (cb true) σ3 0 (by unfold nPortsT evBase k; omega) (cb_eval σ3 true)
    have hfr4 : ∀ x, (x < evBase nv k ∨ evBase nv (k + 1) ≤ x) → σ4.vars x = σv.vars x := fun x hx => by
      rw [f4 x (by unfold evBase k at *; omega), f3 x (by unfold evBase k at *; omega),
        f2 x (by unfold evBase k at *; omega), f1 x (by unfold evBase k at *; omega)]
    refine ⟨σ4, (pa.append pv)
      (.seq (ssetT nv E m (evBase nv k + 2) (trTV nv E m a off))
        (.seq (ssetT nv E m (evBase nv k + 3) (trTV nv E m v (off + a.loads)))
          (.seq (ssetT nv E m (evBase nv k + 0) (pvT nv E m enSlot))
            (ssetT nv E m (evBase nv k + 1) (cb true))))) σ4
      (runs_seq r1 (runs_seq r2 (runs_seq r3 r4))), ?_, ?_, ?_⟩
    · refine ⟨fun i hi => ?_, ?_, ?_, fun j hj1 hj2 => ?_⟩
      · rw [hfr4 i (Or.inl (by unfold evBase k; omega))]; exact encv.vars i hi
      · rw [hfr4 nv (Or.inl (by unfold evBase k; omega))]; exact encv.clock
      · rw [hfr4 (nv + 1) (Or.inl (by unfold evBase k; omega))]; exact encv.ok
      · simp only [FStmt.ramEvents] at hj1
        rw [hfr4 _ (Or.inr (by unfold evBase k; omega))]; exact encv.resps j (by omega) hj2
    · intro j hj
      simp only [texec, List.length_append, List.length_singleton, texecE_length] at hj
      by_cases h1 : j < a.loads
      · have hprev := evsa j (by rw [texecE_length]; exact h1)
        have hget : (texec resps (.store a v) en off s).2[j] = (texecE resps en off s a).2[j]'(by rw [texecE_length]; exact h1) := by
          simp only [texec]
          rw [List.getElem_append_left (by simp [texecE_length]; omega),
            List.getElem_append_left (by rw [texecE_length]; exact h1)]
        rw [hget]
        exact ⟨by rw [hfr4 _ (Or.inl (by unfold evBase k; omega)), frv _ (Or.inl (by unfold evBase; omega))]; exact hprev.1,
          by rw [hfr4 _ (Or.inl (by unfold evBase k; omega)), frv _ (Or.inl (by unfold evBase; omega))]; exact hprev.2.1,
          by rw [hfr4 _ (Or.inl (by unfold evBase k; omega)), frv _ (Or.inl (by unfold evBase; omega))]; exact hprev.2.2.1,
          by rw [hfr4 _ (Or.inl (by unfold evBase k; omega)), frv _ (Or.inl (by unfold evBase; omega))]; exact hprev.2.2.2⟩
      · by_cases h2 : j < a.loads + v.loads
        · have hprev := evsv (j - a.loads) (by rw [texecE_length]; omega)
          have hget : (texec resps (.store a v) en off s).2[j] =
              (texecE resps en (off + a.loads) s v).2[j - a.loads]'(by rw [texecE_length]; omega) := by
            simp only [texec]
            rw [List.getElem_append_left (by simp [texecE_length]; omega),
              List.getElem_append_right (by rw [texecE_length]; omega)]
            simp [texecE_length]
          rw [hget, show off + j = off + a.loads + (j - a.loads) by omega]
          exact ⟨by rw [hfr4 _ (Or.inl (by unfold evBase k; omega))]; exact hprev.1,
            by rw [hfr4 _ (Or.inl (by unfold evBase k; omega))]; exact hprev.2.1,
            by rw [hfr4 _ (Or.inl (by unfold evBase k; omega))]; exact hprev.2.2.1,
            by rw [hfr4 _ (Or.inl (by unfold evBase k; omega))]; exact hprev.2.2.2⟩
        · have hjeq : j = a.loads + v.loads := by omega
          subst hjeq
          have hget : (texec resps (.store a v) en off s).2[a.loads + v.loads] =
              ⟨en, true, (texecE resps en off s a).1, (texecE resps en (off + a.loads) s v).1⟩ := by
            simp only [texec]
            rw [List.getElem_append_right (by simp [texecE_length])]
            simp [texecE_length]
          rw [hget, show off + (a.loads + v.loads) = k by omega]
          exact ⟨by rw [f4 _ (by unfold evBase k; omega), v3],
            v4,
            by rw [f4 _ (by unfold evBase k; omega), f3 _ (by unfold evBase k; omega),
              f2 _ (by unfold evBase k; omega), v1],
            by rw [f4 _ (by unfold evBase k; omega), f3 _ (by unfold evBase k; omega), v2]⟩
    · exact ⟨fun x _ h2 => by
        rw [hfr4 x (Or.inl (by unfold evBase k at *; omega)), frv x (Or.inl (by unfold evBase at *; omega)),
          fra x (Or.inl h2)],
        fun x h1 _ => by
        simp only [FStmt.ramEvents] at h1
        rw [hfr4 x (Or.inr (by unfold evBase k at *; omega)), frv x (Or.inr (by unfold evBase at *; omega)),
          fra x (Or.inr (by unfold evBase at *; omega))]⟩
  | .seq a b, en, enSlot, lv, off, σ, s, hwf, hlen, henS, henLt, hlv, hoff, henc, henV => by
    simp only [FStmt.ramEvents, FStmt.enDepth] at hoff hlv
    obtain ⟨σ1, r1, enc1, evs1, fr1⟩ := trT_runs nv E m resps a en enSlot lv off σ s
      hwf.1 hlen henS henLt (by omega) (by omega) henc henV
    have hen1 : σ1.vars enSlot = (boolWord en).toNat := by
      rw [fr1.2 enSlot (by unfold nPortsT evBase at *; omega) henLt]; exact henV
    obtain ⟨σ2, r2, enc2, evs2, fr2⟩ := trT_runs nv E m resps b en enSlot lv (off + a.ramEvents) σ1
      (texec resps a en off s).1 hwf.2 (by rw [texec_vars_length]; exact hlen) henS henLt
      (by omega) (by omega) enc1 hen1
    refine ⟨σ2, runs_seq r1 r2, by rw [Nat.add_assoc] at enc2; exact enc2, ?_, ?_⟩
    · intro j hj
      simp only [texec, List.length_append, texec_length] at hj
      by_cases h1 : j < a.ramEvents
      · have hprev := evs1 j (by rw [texec_length]; exact h1)
        have hget : (texec resps (.seq a b) en off s).2[j] = (texec resps a en off s).2[j]'(by rw [texec_length]; exact h1) := by
          simp only [texec]; exact List.getElem_append_left (by rw [texec_length]; exact h1)
        rw [hget]
        twist_frame_evs fr2.1, hprev with [evBase]
      · have hget : (texec resps (.seq a b) en off s).2[j] =
            (texec resps b en (off + a.ramEvents) (texec resps a en off s).1).2[j - a.ramEvents]'(by rw [texec_length]; omega) := by
          simp only [texec]
          rw [List.getElem_append_right (by rw [texec_length]; omega)]
          simp [texec_length]
        rw [hget, show off + j = off + a.ramEvents + (j - a.ramEvents) by omega]
        exact evs2 (j - a.ramEvents) (by rw [texec_length]; omega)
    · exact ⟨fun x h1 h2 => by rw [fr2.1 x h1 (by unfold evBase at *; omega), fr1.1 x h1 h2],
        fun x h1 h2 => by
          simp only [FStmt.ramEvents] at h1
          rw [fr2.2 x (by unfold evBase at *; omega) h2, fr1.2 x (by unfold evBase at *; omega) h2]⟩
  | .ite c t e, en, enSlot, lv, off, σ, s, hwf, hlen, henS, henLt, hlv, hoff, henc, henV => by
    simp only [FStmt.ramEvents, FStmt.enDepth] at hoff hlv
    obtain ⟨σc, pc, encc, evsc, frc, respc⟩ := trTE_runs (nv := nv) (E := E) (m := m) s resps en enSlot 0 henS (by omega) c off σ
      hwf.1 (by omega) henc henV
    have henC : σc.vars enSlot = (boolWord en).toNat := by
      rw [frc enSlot (Or.inr (by unfold nPortsT evBase at *; omega))]; exact henV
    have hVc : (trTV nv E m c off).toP.eval σc = (texecE resps en off s c).1.toNat :=
      trTV_eval_wf σc s resps en c off hwf.1 (by omega) encc.vars respc
    let enT := nPortsT nv E + lv
    let enE := nPortsT nv E + lv + 1
    obtain ⟨σ1, r1, v1, f1⟩ := step_ssetT (nv := nv) (E := E) (m := m) enT
      (flagNZ (pvT nv E m enSlot) (trTV nv E m c off)) σc 0 (by omega)
      (flagNZ_eval σc ((pvT_eval σc (by omega)).trans henC) hVc)
    have hVc1 : (trTV nv E m c off).toP.eval σ1 = (texecE resps en off s c).1.toNat :=
      trTV_eval_wf σ1 s resps en c off hwf.1 (by omega)
        (fun i hi => by rw [f1 i (by simp only [enT, nPortsT]; omega)]; exact encc.vars i hi)
        (fun j hj1 hj2 => by rw [f1 _ (by simp only [enT, nPortsT, evBase]; omega)]; exact respc j hj1 hj2)
    obtain ⟨σ2, r2, v2, f2⟩ := step_ssetT (nv := nv) (E := E) (m := m) enE
      (flagZ (pvT nv E m enSlot) (trTV nv E m c off)) σ1 0 (by omega)
      (flagZ_eval σ1 ((pvT_eval σ1 (by omega)).trans ((f1 _ (by omega)).trans henC)) hVc1)
    have hfr2 : ∀ x, x < nPortsT nv E + lv → σ2.vars x = σc.vars x := fun x hx => by
      rw [f2 x (by omega), f1 x (by omega)]
    have enc2 : EncT nv E σ2 s resps (off + c.loads) :=
      ⟨fun i hi => by rw [hfr2 i (by unfold nPortsT; omega)]; exact encc.vars i hi,
       by rw [hfr2 nv (by unfold nPortsT; omega)]; exact encc.clock,
       by rw [hfr2 (nv + 1) (by unfold nPortsT; omega)]; exact encc.ok,
       fun k hk1 hk2 => by rw [hfr2 _ (by unfold nPortsT evBase; omega)]; exact encc.resps k hk1 hk2⟩
    let nz := (texecE resps en off s c).1 != 0
    have hnotNz : (en && ((texecE resps en off s c).1 == 0)) = (en && !nz) := by
      simp [nz, bne]
    rw [hnotNz] at v2
    obtain ⟨σ3, r3, enc3, evs3, fr3⟩ := trT_runs nv E m resps t (en && nz) enT (lv + 2) (off + c.loads)
      σ2 s hwf.2.1 hlen (by omega) (by omega) (by omega) (by omega) enc2
      (by rw [f2 enT (by omega)]; exact v1)
    have henE3 : σ3.vars enE = (boolWord (en && !nz)).toNat := by
      rw [fr3.2 enE (by simp only [enE, nPortsT, evBase]; omega) (by omega)]; exact v2
    obtain ⟨σ4, r4, enc4, evs4, fr4⟩ := trT_runs nv E m resps e (en && !nz) enE (lv + 2)
      (off + c.loads + t.ramEvents) σ3 (texec resps t (en && nz) (off + c.loads) s).1
      hwf.2.2 (by rw [texec_vars_length]; exact hlen) (by omega) (by omega) (by omega) (by omega)
      enc3 henE3
    refine ⟨σ4, pc
      (.seq (ssetT nv E m enT (flagNZ (pvT nv E m enSlot) (trTV nv E m c off)))
        (.seq (ssetT nv E m enE (flagZ (pvT nv E m enSlot) (trTV nv E m c off)))
          (.seq (trT nv E m t enT (lv + 2) (off + c.loads))
            (trT nv E m e enE (lv + 2) (off + c.loads + t.ramEvents))))) σ4
      (runs_seq r1 (runs_seq r2 (runs_seq r3 r4))),
      by simpa only [texec, nz, FStmt.ramEvents, Nat.add_assoc] using enc4, ?_, ?_⟩
    · intro j hj
      simp only [texec, List.length_append, texecE_length, texec_length] at hj
      by_cases h1 : j < c.loads
      · have hprev := evsc j (by rw [texecE_length]; exact h1)
        have hget : (texec resps (.ite c t e) en off s).2[j] = (texecE resps en off s c).2[j]'(by rw [texecE_length]; exact h1) := by
          simp only [texec]
          rw [List.getElem_append_left (by simp [texecE_length, texec_length]; omega),
            List.getElem_append_left (by rw [texecE_length]; exact h1)]
        rw [hget]
        have heq : ∀ x, evBase nv (off + j) ≤ x → x < evBase nv (off + c.loads) → σ4.vars x = σc.vars x := fun x hx1 hx2 => by
          rw [fr4.1 x (by unfold evBase at *; omega) (by unfold evBase at *; omega),
            fr3.1 x (by unfold evBase at *; omega) hx2, hfr2 x (by unfold nPortsT evBase at *; omega)]
        twist_frame_evs heq, hprev with [evBase]
      · by_cases h2 : j < c.loads + t.ramEvents
        · have hprev := evs3 (j - c.loads) (by rw [texec_length]; omega)
          have hget : (texec resps (.ite c t e) en off s).2[j] =
              (texec resps t (en && nz) (off + c.loads) s).2[j - c.loads]'(by rw [texec_length]; omega) := by
            simp only [texec]
            rw [List.getElem_append_left (by simp [texecE_length, texec_length]; omega),
              List.getElem_append_right (by rw [texecE_length]; omega)]
            simp [texecE_length]; rfl
          rw [hget, show off + j = off + c.loads + (j - c.loads) by omega]
          twist_frame_evs fr4.1, hprev with [evBase]
        · have hget : (texec resps (.ite c t e) en off s).2[j] =
              (texec resps e (en && !nz) (off + c.loads + t.ramEvents)
                (texec resps t (en && nz) (off + c.loads) s).1).2[j - (c.loads + t.ramEvents)]'(by rw [texec_length]; omega) := by
            simp only [texec]
            rw [List.getElem_append_right (by simp [texecE_length, texec_length]; omega)]
            simp [texecE_length, texec_length]; rfl
          rw [hget, show off + j = off + c.loads + t.ramEvents + (j - (c.loads + t.ramEvents)) by omega]
          exact evs4 (j - (c.loads + t.ramEvents)) (by rw [texec_length]; omega)
    · exact ⟨fun x h1 h2 => by
        rw [fr4.1 x h1 (by unfold evBase at *; omega), fr3.1 x h1 (by unfold evBase at *; omega),
          hfr2 x (by unfold nPortsT evBase at *; omega), frc x (Or.inl h2)],
        fun x h1 h2 => by
        simp only [FStmt.ramEvents] at h1
        rw [fr4.2 x (by unfold evBase at *; omega) (by omega), fr3.2 x (by unfold evBase at *; omega) (by omega),
          hfr2 x h2, frc x (Or.inr (by unfold evBase at *; omega))]⟩
  | .while n c b, en, enSlot, lv, off, σ, s, hwf, hlen, henS, henLt, hlv, hoff, henc, henV => by
    simp only [FStmt.ramEvents, FStmt.enDepth] at hoff hlv
    let enLoop := nPortsT nv E + lv
    obtain ⟨σ0, r0, v0, f0⟩ := step_ssetT (nv := nv) (E := E) (m := m) enLoop
      (pvT nv E m enSlot) σ 0 (by omega) ((pvT_eval σ (by omega)).trans henV)
    have enc0 : EncT nv E σ0 s resps off :=
      ⟨fun i hi => by rw [f0 i (by simp only [enLoop, nPortsT]; omega)]; exact henc.vars i hi,
       by rw [f0 nv (by simp only [enLoop, nPortsT]; omega)]; exact henc.clock,
       by rw [f0 (nv + 1) (by simp only [enLoop, nPortsT]; omega)]; exact henc.ok,
       fun k hk1 hk2 => by rw [f0 _ (by simp only [enLoop, nPortsT, evBase]; omega)]; exact henc.resps k hk1 hk2⟩
    have ihb := trT_runs nv E m resps b
    have aux : ∀ (n : Nat) (en' : Bool) (off' : Nat) (σ' : State) (s' : TSt),
        s'.vars.length = nv → off' + (n * (c.loads + b.ramEvents) + c.loads) ≤ E →
        EncT nv E σ' s' resps off' → σ'.vars enLoop = (boolWord en').toNat →
        ∃ σ'', Runs ((trTLoop nv E m c (fun es l o => trT nv E m b es l o) b.ramEvents enLoop (lv + 1) n off').toP 0) σ' σ'' ∧
          EncT nv E σ'' (tloop resps c (texec resps b) b.ramEvents n en' off' s').1 resps
            (off' + (n * (c.loads + b.ramEvents) + c.loads)) ∧
          EvsAt nv σ'' off' (tloop resps c (texec resps b) b.ramEvents n en' off' s').2 ∧
          FrameT nv E lv off' (n * (c.loads + b.ramEvents) + c.loads) σ' σ'' := by
      intro n
      induction n with
      | zero =>
        intro en' off' σ' s' _ hoff' henc' hen'
        simp only [Nat.zero_mul, Nat.zero_add] at hoff' ⊢
        obtain ⟨σ1, p1, enc1, evs1, fr1, resp1⟩ := trTE_runs (nv := nv) (E := E) (m := m) s' resps en' enLoop 0 (by simp only [enLoop]; omega) (by simp only [enLoop]; omega)
          c off' σ' hwf.1 hoff' henc' hen'
        have hen1 : σ1.vars enLoop = (boolWord en').toNat := by
          rw [fr1 enLoop (Or.inr (by simp only [enLoop, nPortsT, evBase]; omega))]; exact hen'
        have hVc : (trTV nv E m c off').toP.eval σ1 = (texecE resps en' off' s' c).1.toNat :=
          trTV_eval_wf σ1 s' resps en' c off' hwf.1 hoff' enc1.vars resp1
        cases en' with
        | false =>
          refine ⟨σ1, p1 (.ite (pvT nv E m enLoop) (ssetT nv E m (nv + 1) (flagZ (pvT nv E m (nv + 1)) (trTV nv E m c off'))) (nopT nv E m)) σ1
            (runs_ite_false ((pvT_eval σ1 (by simp only [enLoop]; omega)).trans hen1) (runs_nopT nv E m σ1 0)),
            ?_, evs1, ⟨fun x _ h2 => fr1 x (Or.inl h2), fun x h1 _ => fr1 x (Or.inr h1)⟩⟩
          have : ({ s' with ok := s'.ok && (!false || (texecE resps false off' s' c).1 == 0) } : TSt) = s' := by
            cases s'; simp
          simpa [tloop, this] using enc1
        | true =>
          obtain ⟨σ2, r2, v2, f2⟩ := step_ssetT (nv := nv) (E := E) (m := m) (nv + 1)
            (flagZ (pvT nv E m (nv + 1)) (trTV nv E m c off')) σ1 0 (by unfold nPortsT; omega)
            (flagZ_eval σ1 ((pvT_eval σ1 (by unfold nPortsT; omega)).trans enc1.ok) hVc)
          refine ⟨σ2, p1 (.ite (pvT nv E m enLoop) (ssetT nv E m (nv + 1) (flagZ (pvT nv E m (nv + 1)) (trTV nv E m c off'))) (nopT nv E m)) σ2
            (runs_ite_true (ne_zero_of_true ((pvT_eval σ1 (by simp only [enLoop]; omega)).trans hen1)) r2),
            ?_, ?_, ?_⟩
          · refine ⟨fun i hi => by rw [f2 i (by omega)]; exact enc1.vars i hi,
              by rw [f2 nv (by omega)]; exact enc1.clock,
              by simpa [tloop] using v2,
              fun k hk1 hk2 => by rw [f2 _ (by unfold evBase; omega)]; exact enc1.resps k hk1 hk2⟩
          · intro j hj
            have hprev := evs1 j hj
            twist_frame_evs f2, hprev with [evBase]
          · exact ⟨fun x h1 h2 => by rw [f2 x (by omega), fr1 x (Or.inl h2)],
              fun x h1 _ => by rw [f2 x (by unfold evBase at *; omega), fr1 x (Or.inr h1)]⟩
      | succ n ih =>
        intro en' off' σ' s' hlen' hoff' henc' hen'
        have hoffStep : off' + c.loads + b.ramEvents + (n * (c.loads + b.ramEvents) + c.loads) ≤ E := by
          rw [Nat.add_mul, Nat.one_mul] at hoff'; omega
        obtain ⟨σ1, p1, enc1, evs1, fr1, resp1⟩ := trTE_runs (nv := nv) (E := E) (m := m) s' resps en' enLoop 0 (by simp only [enLoop]; omega) (by simp only [enLoop]; omega)
          c off' σ' hwf.1 (by omega) henc' hen'
        have hen1 : σ1.vars enLoop = (boolWord en').toNat := by
          rw [fr1 enLoop (Or.inr (by simp only [enLoop, nPortsT, evBase]; omega))]; exact hen'
        have hVc : (trTV nv E m c off').toP.eval σ1 = (texecE resps en' off' s' c).1.toNat :=
          trTV_eval_wf σ1 s' resps en' c off' hwf.1 (by omega) enc1.vars resp1
        let live := en' && (texecE resps en' off' s' c).1 != 0
        obtain ⟨σ2, r2, v2, f2⟩ := step_ssetT (nv := nv) (E := E) (m := m) enLoop
          (flagNZ (pvT nv E m enLoop) (trTV nv E m c off')) σ1 0 (by simp only [enLoop]; omega)
          (flagNZ_eval σ1 ((pvT_eval σ1 (by simp only [enLoop]; omega)).trans hen1) hVc)
        let s1 : TSt :=
          { s' with
            ok := s'.ok && (!live || s'.clock != 0)
            clock := if live then s'.clock - 1 else s'.clock }
        have hclkStep : ∃ σ3, Runs ((PureStmt.ite (pvT nv E m enLoop)
              (.seq (ssetT nv E m (nv + 1) (flagNZ (pvT nv E m (nv + 1)) (pvT nv E m nv)))
                (ssetT nv E m nv (.bin .sub (pvT nv E m nv) (pvT nv E m enLoop))))
              (nopT nv E m)).toP 0) σ2 σ3 ∧
            EncT nv E σ3 s1 resps (off' + c.loads) ∧
            σ3.vars enLoop = (boolWord live).toNat ∧
            (∀ x, nv + 2 ≤ x → σ3.vars x = σ2.vars x) := by
          cases hlive : live with
          | false =>
            have hs1eq : s1 = s' := by cases s'; simp [s1, hlive]
            have v2' : σ2.vars enLoop = (boolWord false).toNat := by
              rw [v2]; exact congrArg (fun b => (boolWord b).toNat) hlive
            refine ⟨σ2, runs_ite_false ((pvT_eval σ2 (by simp only [enLoop]; omega)).trans v2') (runs_nopT nv E m σ2 0),
              ?_, v2', fun _ _ => rfl⟩
            rw [hs1eq]
            exact ⟨fun i hi => by rw [f2 i (by simp only [enLoop, nPortsT]; omega)]; exact enc1.vars i hi,
              by rw [f2 nv (by simp only [enLoop, nPortsT]; omega)]; exact enc1.clock,
              by rw [f2 (nv + 1) (by simp only [enLoop, nPortsT]; omega)]; exact enc1.ok,
              fun k hk1 hk2 => by rw [f2 _ (by simp only [enLoop, nPortsT, evBase]; omega)]; exact enc1.resps k hk1 hk2⟩
          | true =>
            have v2' : σ2.vars enLoop = (boolWord true).toNat := by
              rw [v2]; exact congrArg (fun b => (boolWord b).toNat) hlive
            obtain ⟨σa, ra, va, fa⟩ := step_ssetT (nv := nv) (E := E) (m := m) (nv + 1)
              (flagNZ (pvT nv E m (nv + 1)) (pvT nv E m nv)) σ2 0 (by unfold nPortsT; omega)
              (flagNZ_eval σ2
                ((pvT_eval σ2 (by unfold nPortsT; omega)).trans ((f2 _ (by simp only [enLoop, nPortsT]; omega)).trans enc1.ok))
                ((pvT_eval σ2 (by unfold nPortsT; omega)).trans ((f2 _ (by simp only [enLoop, nPortsT]; omega)).trans enc1.clock)))
            obtain ⟨σb, rb, vb, fb⟩ := step_ssetT (nv := nv) (E := E) (m := m) nv
              (.bin .sub (pvT nv E m nv) (pvT nv E m enLoop)) σa 0 (by unfold nPortsT; omega)
              (bin_eval σa
                ((pvT_eval σa (by unfold nPortsT; omega)).trans ((fa _ (by omega)).trans ((f2 _ (by simp only [enLoop, nPortsT]; omega)).trans enc1.clock)))
                ((pvT_eval σa (by simp only [enLoop]; omega)).trans ((fa _ (by simp only [enLoop, nPortsT]; omega)).trans v2')))
            refine ⟨σb, runs_ite_true (ne_zero_of_true ((pvT_eval σ2 (by simp only [enLoop]; omega)).trans v2')) (runs_seq ra rb),
              ?_, by rw [fb _ (by simp only [enLoop, nPortsT]; omega), fa _ (by simp only [enLoop, nPortsT]; omega)]; exact v2',
              fun x hx => by rw [fb x (by omega), fa x (by omega)]⟩
            refine ⟨fun i hi => ?_, by simpa [s1, hlive, bvOp, boolWord] using vb, by rw [fb _ (by omega)]; simpa [s1, hlive] using va,
              fun k hk1 hk2 => ?_⟩
            · rw [fb i (by omega), fa i (by omega), f2 i (by simp only [enLoop, nPortsT]; omega)]; exact enc1.vars i hi
            · rw [fb _ (by unfold evBase; omega), fa _ (by unfold evBase; omega),
                f2 _ (by simp only [enLoop, nPortsT, evBase]; omega)]; exact enc1.resps k hk1 hk2
        obtain ⟨σ3, r3, enc3, hen3, fr3⟩ := hclkStep
        obtain ⟨σ4, r4, enc4, evs4, fr4⟩ := ihb live enLoop (lv + 1) (off' + c.loads) σ3 s1
          hwf.2 hlen' (by simp only [enLoop]; omega) (by simp only [enLoop]; omega) (by omega) (by omega) enc3 hen3
        have hen4 : σ4.vars enLoop = (boolWord live).toNat := by
          rw [fr4.2 enLoop (by simp only [enLoop, nPortsT, evBase]; omega) (by simp only [enLoop]; omega)]; exact hen3
        obtain ⟨σ5, r5, enc5, evs5, fr5⟩ := ih live (off' + c.loads + b.ramEvents) σ4
          (texec resps b live (off' + c.loads) s1).1
          (by rw [texec_vars_length]; exact hlen') hoffStep enc4 hen4
        have hlenTotal : off' + c.loads + b.ramEvents + (n * (c.loads + b.ramEvents) + c.loads) =
            off' + ((n + 1) * (c.loads + b.ramEvents) + c.loads) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        refine ⟨σ5, runs_seq (p1 (ssetT nv E m enLoop (flagNZ (pvT nv E m enLoop) (trTV nv E m c off'))) σ2 r2)
          (runs_seq r3 (runs_seq r4 r5)),
          by rw [hlenTotal] at enc5; exact enc5, ?_, ?_⟩
        · intro j hj
          simp only [tloop, List.length_append, texecE_length, texec_length,
            tloop_length resps c (texec resps b) b.ramEvents (texec_length resps b)] at hj
          by_cases h1 : j < c.loads
          · have hprev := evs1 j (by rw [texecE_length]; exact h1)
            have hget : (tloop resps c (texec resps b) b.ramEvents (n + 1) en' off' s').2[j] =
                (texecE resps en' off' s' c).2[j]'(by rw [texecE_length]; exact h1) := by
              simp only [tloop]
              rw [List.getElem_append_left (by simp [texecE_length, texec_length]; omega),
                List.getElem_append_left (by rw [texecE_length]; exact h1)]
            rw [hget]
            have heq : ∀ x, evBase nv (off' + j) ≤ x → x < evBase nv (off' + c.loads) → σ5.vars x = σ1.vars x := fun x hx1 hx2 => by
              rw [fr5.1 x (by unfold evBase at *; omega) (by unfold evBase at *; omega),
                fr4.1 x (by unfold evBase at *; omega) hx2,
                fr3 x (by unfold evBase at *; omega),
                f2 x (by simp only [enLoop, nPortsT, evBase] at *; omega)]
            twist_frame_evs heq, hprev with [evBase]
          · by_cases h2 : j < c.loads + b.ramEvents
            · have hprev := evs4 (j - c.loads) (by rw [texec_length]; omega)
              have hget : (tloop resps c (texec resps b) b.ramEvents (n + 1) en' off' s').2[j] =
                  (texec resps b live (off' + c.loads) s1).2[j - c.loads]'(by rw [texec_length]; omega) :=
                getElem_append3_mid _ _ _ (texecE_length resps en' s' c off')
                  (texec_length resps b live (off' + c.loads) s1) h1 h2 _
              rw [hget, show off' + j = off' + c.loads + (j - c.loads) by omega]
              twist_frame_evs fr5.1, hprev with [evBase]
            · have hget : (tloop resps c (texec resps b) b.ramEvents (n + 1) en' off' s').2[j] =
                  (tloop resps c (texec resps b) b.ramEvents n live (off' + c.loads + b.ramEvents)
                    (texec resps b live (off' + c.loads) s1).1).2[j - (c.loads + b.ramEvents)]'(by
                      rw [tloop_length resps c (texec resps b) b.ramEvents (texec_length resps b)]; omega) :=
                getElem_append3_right _ _ _ (texecE_length resps en' s' c off')
                  (texec_length resps b live (off' + c.loads) s1) h2 _
              rw [hget, show off' + j = off' + c.loads + b.ramEvents + (j - (c.loads + b.ramEvents)) by omega]
              exact evs5 (j - (c.loads + b.ramEvents))
                (by rw [tloop_length resps c (texec resps b) b.ramEvents (texec_length resps b)]; omega)
        · exact ⟨fun x h1 h2 => by
            rw [fr5.1 x h1 (by unfold evBase at *; omega), fr4.1 x h1 (by unfold evBase at *; omega),
              fr3 x h1, f2 x (by simp only [enLoop, nPortsT, evBase] at *; omega), fr1 x (Or.inl h2)],
            fun x h1 h2 => by
            rw [fr5.2 x (by rw [hlenTotal]; exact h1) h2,
              fr4.2 x (by unfold evBase at *; omega) (by omega),
              fr3 x (by unfold evBase at *; omega),
              f2 x (by simp only [enLoop]; omega),
              fr1 x (Or.inr (by unfold evBase at *; omega))]⟩
    obtain ⟨σ', rloop, enc', evs', fr'⟩ := aux n en off σ0 s hlen hoff enc0 v0
    refine ⟨σ', runs_seq r0 rloop, enc', evs', ?_⟩
    exact ⟨fun x h1 h2 => by rw [fr'.1 x h1 h2, f0 x (by simp only [enLoop, nPortsT, evBase] at *; omega)],
      fun x h1 h2 => by rw [fr'.2 x h1 h2, f0 x (by simp only [enLoop]; omega)]⟩

/-! ## Wrapping `trT` into a word `Region` -/

/-- Top-level memory-free `PureStmt` for `p` with `nv` variables and `E = p.ramEvents` event slots.
Scratch slot `nPortsT nv E + 0` holds the top-level enable bit (`1`), followed by `p.enDepth`
enable slots for nested conditionals and loops. -/
def twistStmt (nv : Nat) (p : FStmt) : PureStmt (nPortsT nv p.ramEvents + (1 + p.enDepth)) :=
  .seq (ssetT nv p.ramEvents (1 + p.enDepth) (nPortsT nv p.ramEvents) (cb true))
    (trT nv p.ramEvents (1 + p.enDepth) p (nPortsT nv p.ramEvents) 1 0)

/-- Resolve guards before lowering. No input port has an assumed value. -/
def twistStmtFolded (nv : Nat) (p : FStmt) : PureStmt (nPortsT nv p.ramEvents + (1 + p.enDepth)) :=
  (foldKnown (twistStmt nv p)
    (Array.replicate (nPortsT nv p.ramEvents + (1 + p.enDepth)) none)).1

theorem twistStmtFolded_eval (nv : Nat) (p : FStmt) :
    (lowerPanToRegion (twistStmtFolded nv p)).eval = (lowerPanToRegion (twistStmt nv p)).eval := by
  funext v
  exact (foldKnown_eval (twistStmt nv p) _ v
    (Known.holds_replicate (nPortsT nv p.ramEvents + (1 + p.enDepth)) v)).1

/-- The compiled memory-free `Region` with explicit Twist-RAM event ports. -/
def twistRegion (nv : Nat) (p : FStmt) : Region (nPortsT nv p.ramEvents) (nPortsT nv p.ramEvents) :=
  .seq (.par (.idR (nPortsT nv p.ramEvents)) (zeros (1 + p.enDepth)) :
      Region (nPortsT nv p.ramEvents + 0) (nPortsT nv p.ramEvents + (1 + p.enDepth)))
    (.seq (lowerPanToRegion (twistStmtFolded nv p)) (.wire fun j => ⟨j.val, by omega⟩))

/-- Input port vector: `s` on `0 .. nv + 1`, and `resps k` on `evBase nv k + 3`, `0` elsewhere. -/
def encodeTwistIn (nv E : Nat) (s : TSt) (resps : Nat → Word) : Fin (nPortsT nv E) → Nat := fun i =>
  if i.val < nv then (s.vars.getD i.val 0).toNat
  else if i.val = nv then s.clock.toNat
  else if i.val = nv + 1 then (boolWord s.ok).toNat
  else if (i.val - (nv + 2)) % 4 = 3 then (resps ((i.val - (nv + 2)) / 4)).toNat
  else 0

/-- Output port vector: final `s` on `0 .. nv + 1`, and each `evs[k]` as 4 words
`(live, isWrite, addr, val)` on `evBase nv k + 0..3`. -/
def encodeTwistOut (nv E : Nat) (s : TSt) (evs : List RamEvent) : Fin (nPortsT nv E) → Nat := fun i =>
  if i.val < nv then (s.vars.getD i.val 0).toNat
  else if i.val = nv then s.clock.toNat
  else if i.val = nv + 1 then (boolWord s.ok).toNat
  else
    let k := (i.val - (nv + 2)) / 4
    let f := (i.val - (nv + 2)) % 4
    let ev := evs.getD k ⟨false, false, 0, 0⟩
    match f with
    | 0 => (boolWord ev.live).toNat
    | 1 => (boolWord ev.isWrite).toNat
    | 2 => ev.addr.toNat
    | _ => ev.val.toNat

/-- Decode the `E` `RamEvent`s from an output port vector `out`. -/
def decodeEvents (nv E : Nat) (out : Fin (nPortsT nv E) → Nat) : List RamEvent :=
  (List.range E).map fun k =>
    if h : evBase nv k + 3 < nPortsT nv E then
      ⟨ out ⟨evBase nv k + 0, by omega⟩ != 0,
        out ⟨evBase nv k + 1, by omega⟩ != 0,
        BitVec.ofNat 64 (out ⟨evBase nv k + 2, by omega⟩),
        BitVec.ofNat 64 (out ⟨evBase nv k + 3, by omega⟩) ⟩
    else ⟨false, false, 0, 0⟩

theorem encodeTwistIn_lt (nv E : Nat) (s : TSt) (resps : Nat → Word) (i : Fin (nPortsT nv E)) :
    encodeTwistIn nv E s resps i < W64 := by
  unfold encodeTwistIn
  split
  · exact (s.vars.getD i.val 0).isLt
  · split
    · exact s.clock.isLt
    · split
      · exact (boolWord s.ok).isLt
      · split
        · exact (resps _).isLt
        · decide

theorem encodeTwistOut_lt (nv E : Nat) (s : TSt) (evs : List RamEvent) (i : Fin (nPortsT nv E)) :
    encodeTwistOut nv E s evs i < W64 := by
  unfold encodeTwistOut
  split
  · exact (s.vars.getD i.val 0).isLt
  · split
    · exact s.clock.isLt
    · split
      · exact (boolWord s.ok).isLt
      · dsimp only
        split <;> exact BitVec.isLt _

theorem decodeEvents_encodeTwistOut (nv E : Nat) (s : TSt) (evs : List RamEvent)
    (hlen : evs.length = E) :
    decodeEvents nv E (encodeTwistOut nv E s evs) = evs := by
  apply List.ext_getElem (by simp [decodeEvents, hlen])
  intro k h1 h2
  have hk : k < E := by simpa [decodeEvents] using h1
  have hlt : evBase nv k + 3 < nPortsT nv E := by unfold evBase nPortsT; omega
  simp only [decodeEvents, List.getElem_map, List.getElem_range, hlt, ↓reduceDIte]
  have h0 : encodeTwistOut nv E s evs ⟨evBase nv k + 0, by omega⟩ = (boolWord evs[k].live).toNat := by
    simp only [encodeTwistOut, evBase, show ¬(nv + 2 + 4 * k + 0 < nv) by omega,
      show ¬(nv + 2 + 4 * k + 0 = nv) by omega, show ¬(nv + 2 + 4 * k + 0 = nv + 1) by omega, ↓reduceIte]
    simp [show (4 * k) / 4 = k by omega, show (4 * k) % 4 = 0 by omega, List.getD_eq_getElem?_getD, h2]
  have h1' : encodeTwistOut nv E s evs ⟨evBase nv k + 1, by omega⟩ = (boolWord evs[k].isWrite).toNat := by
    simp only [encodeTwistOut, evBase, show ¬(nv + 2 + 4 * k + 1 < nv) by omega,
      show ¬(nv + 2 + 4 * k + 1 = nv) by omega, show ¬(nv + 2 + 4 * k + 1 = nv + 1) by omega, ↓reduceIte]
    simp [show nv + 2 + 4 * k + 1 - (nv + 2) = 4 * k + 1 by omega, show (4 * k + 1) / 4 = k by omega,
      show (4 * k + 1) % 4 = 1 by omega, List.getD_eq_getElem?_getD, h2]
  have h2' : encodeTwistOut nv E s evs ⟨evBase nv k + 2, by omega⟩ = evs[k].addr.toNat := by
    simp only [encodeTwistOut, evBase, show ¬(nv + 2 + 4 * k + 2 < nv) by omega,
      show ¬(nv + 2 + 4 * k + 2 = nv) by omega, show ¬(nv + 2 + 4 * k + 2 = nv + 1) by omega, ↓reduceIte]
    simp [show nv + 2 + 4 * k + 2 - (nv + 2) = 4 * k + 2 by omega, show (4 * k + 2) / 4 = k by omega,
      show (4 * k + 2) % 4 = 2 by omega, List.getD_eq_getElem?_getD, h2]
  have h3' : encodeTwistOut nv E s evs ⟨evBase nv k + 3, by omega⟩ = evs[k].val.toNat := by
    simp only [encodeTwistOut, evBase, show ¬(nv + 2 + 4 * k + 3 < nv) by omega,
      show ¬(nv + 2 + 4 * k + 3 = nv) by omega, show ¬(nv + 2 + 4 * k + 3 = nv + 1) by omega, ↓reduceIte]
    simp [show nv + 2 + 4 * k + 3 - (nv + 2) = 4 * k + 3 by omega, show (4 * k + 3) / 4 = k by omega,
      show (4 * k + 3) % 4 = 3 by omega, List.getD_eq_getElem?_getD, h2]
  rw [h0, h1', h2', h3']
  cases hev : evs[k] with
  | mk lv iw ad vl =>
    simp only [RamEvent.mk.injEq, BitVec.ofNat_toNat, BitVec.setWidth_eq, and_true]
    exact ⟨by cases lv <;> decide, by cases iw <;> decide⟩

/-! ### `stmtOk` and `IsWord` for `twistRegion` -/

section ShapeT

open Sim

variable (nv E m : Nat)

theorem expOk_trTV : ∀ (e : FExp) (off : Nat), e.WF ⟨nv, 0, 0⟩ → expOk (trTV nv E m e off)
  | .const w, _, _ => expOk_cw w
  | .var _, _, _ | .load _, _, _ => trivial
  | .op f a b, off, h => ⟨by cases f <;> trivial, expOk_trTV a off h.1, expOk_trTV b _ h.2⟩
  | .mul a b, off, h => ⟨trivial, expOk_trTV a off h.1, expOk_trTV b _ h.2⟩
  | .cmp c a b, off, h => expOk_cmpE c (expOk_trTV a off h.1) (expOk_trTV b _ h.2)
  | .shift sh a n, off, h => expOk_shiftE sh n h.1 (expOk_trTV a off h.2) trivial

theorem allOk_trTE (enSlot : Nat) : ∀ (e : FExp) (off : Nat), e.WF ⟨nv, 0, 0⟩ →
    AllS stmtOk (trTE nv E m enSlot e off)
  | .const _, _, _ | .var _, _, _ => AllS.nil
  | .load a, off, h =>
    (allOk_trTE enSlot a off h).append
      (AllS.cons (expOk_trTV nv E m a off h) (AllS.cons trivial (AllS.cons (expOk_cb false) AllS.nil)))
  | .op _ a b, off, h | .mul a b, off, h | .cmp _ a b, off, h =>
    (allOk_trTE enSlot a off h.1).append (allOk_trTE enSlot b _ h.2)
  | .shift _ a _, off, h => allOk_trTE enSlot a off h.2

theorem stmtOk_trT : ∀ (p : FStmt) (enSlot lv off : Nat), p.WF ⟨nv, 0, 0⟩ →
    stmtOk (trT nv E m p enSlot lv off)
  | .skip, _, _, _, _ => trivial
  | .assign _ e, enSlot, _, off, h =>
    stmtOk_pre (allOk_trTE nv E m enSlot e off h.2) ⟨trivial, expOk_trTV nv E m e off h.2, trivial⟩
  | .store a v, enSlot, _, off, h =>
    stmtOk_pre ((allOk_trTE nv E m enSlot a off h.1).append (allOk_trTE nv E m enSlot v _ h.2))
      ⟨expOk_trTV nv E m a off h.1, expOk_trTV nv E m v _ h.2, trivial, expOk_cb true⟩
  | .seq a b, enSlot, lv, off, h =>
    ⟨stmtOk_trT a enSlot lv off h.1, stmtOk_trT b enSlot lv _ h.2⟩
  | .ite c t e, enSlot, lv, off, h =>
    stmtOk_pre (allOk_trTE nv E m enSlot c off h.1)
      ⟨expOk_flagNZ trivial (expOk_trTV nv E m c off h.1),
       expOk_flagZ trivial (expOk_trTV nv E m c off h.1),
       stmtOk_trT t _ (lv + 2) _ h.2.1, stmtOk_trT e _ (lv + 2) _ h.2.2⟩
  | .while n c b, _, lv, off, h => by
    have aux : ∀ n off', stmtOk (trTLoop nv E m c (fun es l o => trT nv E m b es l o) b.ramEvents
        (nPortsT nv E + lv) (lv + 1) n off') := by
      intro n
      induction n with
      | zero =>
        intro off'
        exact stmtOk_pre (allOk_trTE nv E m _ c off' h.1)
          ⟨trivial, expOk_flagZ trivial (expOk_trTV nv E m c off' h.1), trivial⟩
      | succ n ih =>
        intro off'
        exact ⟨stmtOk_pre (allOk_trTE nv E m _ c off' h.1)
            (expOk_flagNZ trivial (expOk_trTV nv E m c off' h.1)),
          ⟨trivial, ⟨expOk_flagNZ trivial trivial, trivial, trivial, trivial⟩, trivial⟩,
          stmtOk_trT b _ (lv + 1) _ h.2, ih _⟩
    exact ⟨trivial, aux n off⟩

theorem repsOk_trT : ∀ (p : FStmt) (enSlot lv off : Nat), (trT nv E m p enSlot lv off).repsOk := by
  have allR : ∀ (enSlot : Nat) (e : FExp) (off : Nat), AllS PureStmt.repsOk (trTE nv E m enSlot e off) := by
    intro enSlot e
    induction e with
    | const _ | var _ => intro _; exact AllS.nil
    | load a ih =>
      intro off
      exact (ih off).append (AllS.cons trivial (AllS.cons trivial (AllS.cons trivial AllS.nil)))
    | op _ a b iha ihb | mul a b iha ihb | cmp _ a b iha ihb =>
      intro off; exact (iha off).append (ihb _)
    | shift _ a _ ih => intro off; exact ih off
  intro p
  induction p with
  | skip => intros; trivial
  | assign _ e => intro enSlot _ off; exact repsOk_pre (allR enSlot e off) ⟨trivial, trivial⟩
  | store a v =>
    intro enSlot _ off
    exact repsOk_pre ((allR enSlot a off).append (allR enSlot v _)) ⟨trivial, trivial, trivial, trivial⟩
  | seq a b iha ihb => intro enSlot lv off; exact ⟨iha enSlot lv off, ihb enSlot lv _⟩
  | ite c t e iht ihe =>
    intro enSlot lv off
    exact repsOk_pre (allR enSlot c off) ⟨trivial, trivial, iht _ (lv + 2) _, ihe _ (lv + 2) _⟩
  | «while» n c b ihb =>
    intro _ lv off
    have aux : ∀ n off', (trTLoop nv E m c (fun es l o => trT nv E m b es l o) b.ramEvents
        (nPortsT nv E + lv) (lv + 1) n off').repsOk := by
      intro n
      induction n with
      | zero => intro off'; exact repsOk_pre (allR _ c off') ⟨trivial, trivial⟩
      | succ n ih =>
        intro off'
        exact ⟨repsOk_pre (allR _ c off') trivial, ⟨⟨trivial, trivial⟩, trivial⟩,
          ihb _ (lv + 1) _, ih _⟩
    exact ⟨trivial, aux n off⟩

end ShapeT

theorem twistStmt_stmtOk (nv : Nat) (p : FStmt) (hwf : p.WF ⟨nv, 0, 0⟩) :
    Sim.stmtOk (twistStmt nv p) :=
  ⟨expOk_cb true, stmtOk_trT nv p.ramEvents (1 + p.enDepth) p _ 1 0 hwf⟩

theorem twistStmt_repsOk (nv : Nat) (p : FStmt) : (twistStmt nv p).repsOk :=
  ⟨trivial, repsOk_trT nv p.ramEvents (1 + p.enDepth) p _ 1 0⟩

theorem twistRegion_isWord (nv : Nat) (p : FStmt) (hwf : p.WF ⟨nv, 0, 0⟩) :
    (twistRegion nv p).IsWord :=
  ⟨⟨trivial, zeros_isWord _⟩,
    lowerPanToRegion_isWord _ (stmtOk_constsOk _ (foldKnown_stmtOk _
      (Array.replicate (nPortsT nv p.ramEvents + (1 + p.enDepth)) none) (twistStmt_stmtOk nv p hwf))), trivial⟩

/-- **Denotation of the Twist-RAM region.** Running `twistRegion nv p` on `encodeTwistIn nv E s resps`
produces `encodeTwistOut nv E s' evs` where `(s', evs) = texec resps p true 0 s`. -/
theorem twistRegion_eval (nv : Nat) (p : FStmt) (s : TSt) (resps : Nat → Word)
    (hs : s.vars.length = nv) (hwf : p.WF ⟨nv, 0, 0⟩) :
    (twistRegion nv p).eval (encodeTwistIn nv p.ramEvents s resps) =
      encodeTwistOut nv p.ramEvents (texec resps p true 0 s).1 (texec resps p true 0 s).2 := by
  let E := p.ramEvents
  let m := 1 + p.enDepth
  let init : Fin (nPortsT nv E + m) → Nat :=
    (Region.par (.idR (nPortsT nv E)) (zeros m) : Region (nPortsT nv E + 0) (nPortsT nv E + m)).eval
      (encodeTwistIn nv E s resps)
  let σ : State := ⟨fun x => if hx : x < nPortsT nv E + m then init ⟨x, hx⟩ else 0, fun _ => 0⟩
  have hres : restrict (nPortsT nv E + m) σ = init := by
    funext x; simp [restrict, σ, x.2]
  have hin : ∀ i : Fin (nPortsT nv E), σ.vars i.val = encodeTwistIn nv E s resps i := by
    intro i
    simp [σ, init, show i.val < nPortsT nv E + m by omega, Region.eval, Region.idR,
      Dsig.Category.appendVec, Dsig.Category.fstVec]
  obtain ⟨σ0, r0, v0, f0⟩ := step_ssetT (nv := nv) (E := E) (m := m) (nPortsT nv E) (cb true)
    σ 0 (by omega) (cb_eval σ true)
  have enc0 : EncT nv E σ0 s resps 0 := by
    refine ⟨fun i hi => ?_, ?_, ?_, fun k _ hk => ?_⟩
    · rw [f0 i (by unfold nPortsT; omega), hin ⟨i, by unfold nPortsT; omega⟩]
      simp [encodeTwistIn, hi]
    · rw [f0 nv (by unfold nPortsT; omega), hin ⟨nv, by unfold nPortsT; omega⟩]
      simp [encodeTwistIn]
    · rw [f0 (nv + 1) (by unfold nPortsT; omega), hin ⟨nv + 1, by unfold nPortsT; omega⟩]
      simp [encodeTwistIn, show ¬(nv + 1 < nv) by omega, boolWord_toNat]
    · rw [f0 _ (by unfold nPortsT evBase; omega), hin ⟨evBase nv k + 3, by unfold nPortsT evBase; omega⟩]
      simp only [encodeTwistIn, evBase, show ¬(nv + 2 + 4 * k + 3 < nv) by omega,
        show ¬(nv + 2 + 4 * k + 3 = nv) by omega, show ¬(nv + 2 + 4 * k + 3 = nv + 1) by omega, ↓reduceIte]
      simp [show nv + 2 + 4 * k + 3 - (nv + 2) = 4 * k + 3 by omega,
        show (4 * k + 3) % 4 = 3 by omega, show (4 * k + 3) / 4 = k by omega]
  obtain ⟨σ1, r1, enc1, evs1, _⟩ := trT_runs nv E m resps p true (nPortsT nv E) 1 0 σ0 s
    hwf hs (by omega) (by omega) (by omega) (by omega) enc0 v0
  obtain ⟨σ2, r2, hreg, -⟩ := lowerPanToRegion_sound (twistStmt nv p) 0 σ (twistStmt_repsOk nv p)
  have heq := Runs.det (runs_seq r0 r1) r2
  subst heq
  funext i
  have hport := congrFun hreg ⟨i.val, by omega⟩
  rw [hres] at hport
  show (lowerPanToRegion (twistStmtFolded nv p)).eval init ⟨i.val, by omega⟩ = _
  rw [twistStmtFolded_eval, ← hport]
  show σ1.vars i.val = encodeTwistOut nv E (texec resps p true 0 s).1 (texec resps p true 0 s).2 i
  unfold encodeTwistOut
  by_cases h1 : i.val < nv
  · simp only [h1, ↓reduceIte]; exact enc1.vars i.val h1
  · by_cases h2 : i.val = nv
    · rw [h2]; simp only [Nat.lt_irrefl, ↓reduceIte]; exact enc1.clock
    · by_cases h3 : i.val = nv + 1
      · rw [h3]; simp only [show ¬(nv + 1 < nv) by omega, show ¬(nv + 1 = nv) by omega, ↓reduceIte]; exact enc1.ok
      · simp only [h1, h2, h3, ↓reduceIte]
        have hi := i.isLt
        unfold nPortsT at hi
        let k := (i.val - (nv + 2)) / 4
        let f := (i.val - (nv + 2)) % 4
        have hk : k < E := by omega
        have hklen : k < (texec resps p true 0 s).2.length := by rw [texec_length]; exact hk
        have hEv := evs1 k hklen
        have hgetD : (texec resps p true 0 s).2.getD k ⟨false, false, 0, 0⟩ = (texec resps p true 0 s).2[k] := by
          simp [List.getD_eq_getElem?_getD, hklen]
        rw [hgetD]
        have hf : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
        rcases hf with hf | hf | hf | hf
        · have hiEq : i.val = evBase nv (0 + k) + 0 := by unfold evBase; omega
          rw [show (i.val - (nv + 2)) % 4 = 0 from hf]; rw [hiEq]; exact hEv.1
        · have hiEq : i.val = evBase nv (0 + k) + 1 := by unfold evBase; omega
          rw [show (i.val - (nv + 2)) % 4 = 1 from hf]; rw [hiEq]; exact hEv.2.1
        · have hiEq : i.val = evBase nv (0 + k) + 2 := by unfold evBase; omega
          rw [show (i.val - (nv + 2)) % 4 = 2 from hf]; rw [hiEq]; exact hEv.2.2.1
        · have hiEq : i.val = evBase nv (0 + k) + 3 := by unfold evBase; omega
          rw [show (i.val - (nv + 2)) % 4 = 3 from hf]; rw [hiEq]; exact hEv.2.2.2

/-- Note: `FExp.WF` depends only on `L.nvars`, not on `L.ncells` or `L.base`. -/
theorem wfE_ignore_mem (L : Layout) : ∀ e : FExp, e.WF L ↔ e.WF ⟨L.nvars, 0, 0⟩
  | .const _ => Iff.rfl
  | .var _ => Iff.rfl
  | .load a => wfE_ignore_mem L a
  | .op _ a b | .mul a b | .cmp _ a b => and_congr (wfE_ignore_mem L a) (wfE_ignore_mem L b)
  | .shift _ a _ => and_congr Iff.rfl (wfE_ignore_mem L a)

theorem wf_ignore_mem (L : Layout) : ∀ p : FStmt, p.WF L ↔ p.WF ⟨L.nvars, 0, 0⟩
  | .skip => Iff.rfl
  | .assign _ e => and_congr Iff.rfl (wfE_ignore_mem L e)
  | .store a v => and_congr (wfE_ignore_mem L a) (wfE_ignore_mem L v)
  | .seq a b => and_congr (wf_ignore_mem L a) (wf_ignore_mem L b)
  | .ite c t e => and_congr (wfE_ignore_mem L c) (and_congr (wf_ignore_mem L t) (wf_ignore_mem L e))
  | .while _ c b => and_congr (wfE_ignore_mem L c) (wf_ignore_mem L b)

/-! ## End-to-End Soundness and Completeness Theorems -/

/-- Shared backend-agnostic core soundness theorem: given any circuit backend proving
`(twistRegion L.nvars p).eval (encodeTwistIn ...) = outW`, together with `TwistRealizes` over the
decoded event ports, `Crep.evaluate p.toCrep` executes cleanly from `memInit` to `memFinal`. -/
theorem twistRam_of_region_eval (L : Layout) (amb : CrepState) (p : FStmt)
    (sIn sOut : TSt) (resps : Nat → Word) (memInit : List Word)
    (tr : Nat → Twist.Cycle Word) (inc : Nat → Word)
    (hwf : p.WF L) (hinV : sIn.vars.length = L.nvars) (houtV : sOut.vars.length = L.nvars)
    (hmemLen : memInit.length = L.ncells) (hmemLt : L.ncells < 2 ^ 61)
    (outW : Fin (nPortsT L.nvars p.ramEvents) → Nat)
    (hreg : (twistRegion L.nvars p).eval (encodeTwistIn L.nvars p.ramEvents { sIn with ok := true } resps) = outW)
    (hOutVars : ∀ i (hi : i < L.nvars), outW ⟨i, by unfold nPortsT; omega⟩ = (sOut.vars.getD i 0).toNat)
    (hOutClk : outW ⟨L.nvars, by unfold nPortsT; omega⟩ = sOut.clock.toNat)
    (hOutOk : outW ⟨L.nvars + 1, by unfold nPortsT; omega⟩ = 1)
    (hTwist : TwistRealizes L.base memInit (decodeEvents L.nvars p.ramEvents outW) tr inc) :
    ∃ memFinal : List Word,
      memFinal.length = L.ncells ∧
      MemMatches memFinal (Twist.memAt (fun k => memInit.getD k 0) tr p.ramEvents) ∧
      Crep.evaluate p.toCrep ((withMem { sIn with ok := true } memInit).toCrep amb L.base) =
        .ok (none, (withMem { sOut with ok := true } memFinal).toCrep amb L.base) := by
  have hwf0 := (wf_ignore_mem L p).mp hwf
  rw [twistRegion_eval L.nvars p { sIn with ok := true } resps hinV hwf0] at hreg
  have hevsEq : decodeEvents L.nvars p.ramEvents outW = (texec resps p true 0 { sIn with ok := true }).2 := by
    rw [← hreg]
    exact decodeEvents_encodeTwistOut L.nvars p.ramEvents _ _ (texec_length resps p true 0 _)
  rw [hevsEq] at hTwist
  have ⟨hcheckOk, hmemFinal⟩ := checkRam_of_twistRealizes (by omega) hTwist
  have hmexec := texec_sound_mexec L resps p true 0 { sIn with ok := true } memInit hcheckOk
  have hokOut : (texec resps p true 0 { sIn with ok := true }).1.ok = true := by
    have h := congrFun hreg ⟨L.nvars + 1, by unfold nPortsT; omega⟩
    rw [hOutOk] at h
    simp only [encodeTwistOut, show ¬(L.nvars + 1 < L.nvars) by omega,
      show ¬(L.nvars + 1 = L.nvars) by omega, ↓reduceIte, boolWord_toNat] at h
    cases hk : (texec resps p true 0 { sIn with ok := true }).1.ok <;> simp [hk] at h ⊢
  have hvarsEq : (texec resps p true 0 { sIn with ok := true }).1.vars = sOut.vars := by
    have hlen1 : (texec resps p true 0 { sIn with ok := true }).1.vars.length = L.nvars := by
      rw [texec_vars_length]; exact hinV
    apply List.ext_getElem (by omega)
    intro i h1 h2
    have hi : i < L.nvars := by omega
    have h := congrFun hreg ⟨i, by unfold nPortsT; omega⟩
    rw [hOutVars i hi] at h
    simp only [encodeTwistOut, hi, ↓reduceIte, BitVec.toNat_inj] at h
    simpa [List.getD_eq_getElem?_getD, h1, h2] using h
  have hclkEq : (texec resps p true 0 { sIn with ok := true }).1.clock = sOut.clock := by
    have h := congrFun hreg ⟨L.nvars, by unfold nPortsT; omega⟩
    rw [hOutClk] at h
    simp only [encodeTwistOut, show ¬(L.nvars < L.nvars) by omega, ↓reduceIte, BitVec.toNat_inj] at h
    exact h
  have hms := mexec_sound L amb p (withMem { sIn with ok := true } memInit) hwf ⟨hinV, hmemLen⟩
    (by rw [hmexec]; exact hokOut)
  rw [hmexec] at hms
  refine ⟨(checkRam L.base memInit (texec resps p true 0 { sIn with ok := true }).2).1,
    by rw [checkRam_length]; exact hmemLen, ?_, ?_⟩
  · simpa [texec_length] using hmemFinal
  · simpa [withMem, MSt.toCrep, hvarsEq, hclkEq] using hms

/-- **End-to-end Soundness of Twist-RAM Compilation (`F_p` descriptor path).**
If the compiled memory-free Twist-RAM descriptor for `p` is satisfied on `(sIn, resps) ↦ (sOut, evs)`
with `sOut.ok = true`, AND the Twist memory-consistency identities (`ReadId ∧ WriteId`) hold over
the emitted `(live, isWrite, addr, val)` event ports from `memInit`, then `Crep.evaluate p.toCrep`
executes from `memInit` to `memFinal` (`Twist.memAt`) and ends normally. -/
theorem twistRam_sound (L : Layout) (amb : CrepState) (p : FStmt)
    (sIn sOut : TSt) (resps : Nat → Word) (memInit : List Word)
    (tr : Nat → Twist.Cycle Word) (inc : Nat → Word)
    (hwf : p.WF L) (hinV : sIn.vars.length = L.nvars) (houtV : sOut.vars.length = L.nvars)
    (hmemLen : memInit.length = L.ncells) (hmemLt : L.ncells < 2 ^ 61)
    (hfit : regionCost (twistRegion L.nvars p) ≤ 2 ^ 24)
    (outW : Fin (nPortsT L.nvars p.ramEvents) → Nat) (houtLt : ∀ j, outW j < W64)
    (wit : TableAssignment)
    (hsat : Sat (compileRegion (twistRegion L.nvars p))
      (regionStatement (twistRegion L.nvars p)
        (encodeTwistIn L.nvars p.ramEvents { sIn with ok := true } resps) outW) wit)
    (hOutVars : ∀ i (hi : i < L.nvars), outW ⟨i, by unfold nPortsT; omega⟩ = (sOut.vars.getD i 0).toNat)
    (hOutClk : outW ⟨L.nvars, by unfold nPortsT; omega⟩ = sOut.clock.toNat)
    (hOutOk : outW ⟨L.nvars + 1, by unfold nPortsT; omega⟩ = 1)
    (hTwist : TwistRealizes L.base memInit (decodeEvents L.nvars p.ramEvents outW) tr inc) :
    ∃ memFinal : List Word,
      memFinal.length = L.ncells ∧
      MemMatches memFinal (Twist.memAt (fun k => memInit.getD k 0) tr p.ramEvents) ∧
      Crep.evaluate p.toCrep ((withMem { sIn with ok := true } memInit).toCrep amb L.base) =
        .ok (none, (withMem { sOut with ok := true } memFinal).toCrep amb L.base) :=
  twistRam_of_region_eval L amb p sIn sOut resps memInit tr inc hwf hinV houtV hmemLen hmemLt outW
    (compileRegion_sound (twistRegion L.nvars p)
      (twistRegion_isWord L.nvars p ((wf_ignore_mem L p).mp hwf)) hfit
      _ (encodeTwistIn_lt _ _ _ _) outW houtLt wit hsat).symm
    hOutVars hOutClk hOutOk hTwist

/-- **End-to-end Soundness of Twist-RAM Compilation (GF(2) binary gate table path).**
Same theorem for `PanZk.Zkvm.BinaryCircuit.RowSat`: zero `ncells` muxes, checked over GF(2)
together with Twist's pointwise identities (`ReadId ∧ WriteId`). -/
theorem twistRam_binary_sound (L : Layout) (amb : CrepState) (p : FStmt)
    (sIn sOut : TSt) (resps : Nat → Word) (memInit : List Word)
    (tr : Nat → Twist.Cycle Word) (inc : Nat → Word)
    (hwf : p.WF L) (hinV : sIn.vars.length = L.nvars) (houtV : sOut.vars.length = L.nvars)
    (hmemLen : memInit.length = L.ncells) (hmemLt : L.ncells < 2 ^ 61)
    (outW : Fin (nPortsT L.nvars p.ramEvents) → Nat) (houtLt : ∀ j, outW j < W64)
    (o x y : Nat → Bool)
    (hsat : PanZk.Zkvm.BinaryCircuit.RowSat
      (PanZk.Zkvm.BinaryCircuit.rows (regionGatesBit (twistRegion L.nvars p)))
      (regionPinBit (encodeTwistIn L.nvars p.ramEvents { sIn with ok := true } resps)) o x y)
    (hio : ∀ d, d < 64 * nPortsT L.nvars p.ramEvents →
      o ((regionGatesBit (twistRegion L.nvars p)).length - 64 * nPortsT L.nvars p.ramEvents + d) =
        regionPinBit outW d)
    (hOutVars : ∀ i (hi : i < L.nvars), outW ⟨i, by unfold nPortsT; omega⟩ = (sOut.vars.getD i 0).toNat)
    (hOutClk : outW ⟨L.nvars, by unfold nPortsT; omega⟩ = sOut.clock.toNat)
    (hOutOk : outW ⟨L.nvars + 1, by unfold nPortsT; omega⟩ = 1)
    (hTwist : TwistRealizes L.base memInit (decodeEvents L.nvars p.ramEvents outW) tr inc) :
    ∃ memFinal : List Word,
      memFinal.length = L.ncells ∧
      MemMatches memFinal (Twist.memAt (fun k => memInit.getD k 0) tr p.ramEvents) ∧
      Crep.evaluate p.toCrep ((withMem { sIn with ok := true } memInit).toCrep amb L.base) =
        .ok (none, (withMem { sOut with ok := true } memFinal).toCrep amb L.base) :=
  twistRam_of_region_eval L amb p sIn sOut resps memInit tr inc hwf hinV houtV hmemLen hmemLt outW
    (PanZk.Zkvm.BinaryCircuit.binary_region_sound (twistRegion L.nvars p)
      (twistRegion_isWord L.nvars p ((wf_ignore_mem L p).mp hwf))
      _ (encodeTwistIn_lt _ _ _ _) outW houtLt o x y hsat hio).symm
    hOutVars hOutClk hOutOk hTwist

private theorem twistRam_of_mexec (L : Layout) (p : FStmt) (sIn : MSt)
    (hwf : p.WF L) (hin : sIn.Shaped L) (hmemLt : L.ncells < 2 ^ 61)
    (hfit : regionCost (twistRegion L.nvars p) ≤ 2 ^ 24)
    (hok : (mexec L p true (accepted sIn)).ok = true) :
    ∃ (resps : Nat → Word) (outW : Fin (nPortsT L.nvars p.ramEvents) → Nat)
      (tr : Nat → Twist.Cycle Word) (inc : Nat → Word),
      Sat (compileRegion (twistRegion L.nvars p))
        (regionStatement (twistRegion L.nvars p)
          (encodeTwistIn L.nvars p.ramEvents ⟨sIn.vars, sIn.clock, true⟩ resps) outW)
        (regionWitness (twistRegion L.nvars p)
          (encodeTwistIn L.nvars p.ramEvents ⟨sIn.vars, sIn.clock, true⟩ resps)) ∧
      TwistRealizes L.base sIn.mem (decodeEvents L.nvars p.ramEvents outW) tr inc ∧
      outW ⟨L.nvars + 1, by unfold nPortsT; omega⟩ = 1 := by
  let rs := honestResps L p true (accepted sIn)
  let resps : Nat → Word := fun i => rs.getD i 0
  obtain ⟨hcheck, hmexec⟩ := texec_complete_mexec L resps p true 0 (accepted sIn) hok
    (fun i _ => by simp [resps, rs])
  have hwf0 := (wf_ignore_mem L p).mp hwf
  let inW := encodeTwistIn L.nvars p.ramEvents ⟨sIn.vars, sIn.clock, true⟩ resps
  let outW := (twistRegion L.nvars p).eval inW
  have hsat := compileRegion_complete (twistRegion L.nvars p) (twistRegion_isWord L.nvars p hwf0)
    hfit inW (encodeTwistIn_lt _ _ _ _)
  have houtEq : outW = encodeTwistOut L.nvars p.ramEvents
      (texec resps p true 0 ⟨sIn.vars, sIn.clock, true⟩).1
      (texec resps p true 0 ⟨sIn.vars, sIn.clock, true⟩).2 :=
    twistRegion_eval L.nvars p ⟨sIn.vars, sIn.clock, true⟩ resps hin.1 hwf0
  have hdec : decodeEvents L.nvars p.ramEvents outW =
      (texec resps p true 0 ⟨sIn.vars, sIn.clock, true⟩).2 := by
    rw [houtEq]
    exact decodeEvents_encodeTwistOut L.nvars p.ramEvents _ _ (texec_length resps p true 0 _)
  have hcheck' : (checkRam L.base sIn.mem (texec resps p true 0 ⟨sIn.vars, sIn.clock, true⟩).2).2 = true := hcheck
  obtain ⟨tr, inc, htr⟩ := twistRealizes_of_checkRam (by rw [hin.2]; exact hmemLt) hcheck'
  refine ⟨resps, outW, tr, inc, hsat, by rw [hdec]; exact htr, ?_⟩
  rw [houtEq]
  have htok : (texec resps p true 0 ⟨sIn.vars, sIn.clock, true⟩).1.ok = true := by
    have := congrArg MSt.ok hmexec
    have h1 : (texec resps p true 0 ⟨sIn.vars, sIn.clock, true⟩).1.ok = (mexec L p true (accepted sIn)).ok := by
      simpa [accepted, withMem] using this.symm
    exact h1.trans hok
  simp [encodeTwistOut, show ¬(L.nvars + 1 < L.nvars) by omega, htok, boolWord_toNat]

/-- **Completeness of Twist-RAM Compilation.** Any normal `Crep.evaluate` run within loop bounds
produces honest responses, a satisfying witness of the memory-free descriptor, AND a Twist trace
satisfying `TwistRealizes` (hence `ReadId ∧ WriteId`). -/
theorem twistRam_complete (L : Layout) (amb : CrepState) (p : FStmt) (sIn : MSt) (cs' : CrepState)
    (hwf : p.WF L) (hin : sIn.Shaped L) (hmemLt : L.ncells < 2 ^ 61)
    (hclock : p.Fits sIn.clock.toNat) (hfit : regionCost (twistRegion L.nvars p) ≤ 2 ^ 24)
    (hev : Crep.evaluate p.toCrep (sIn.toCrep amb L.base) = .ok (none, cs')) :
    ∃ (resps : Nat → Word) (outW : Fin (nPortsT L.nvars p.ramEvents) → Nat)
      (tr : Nat → Twist.Cycle Word) (inc : Nat → Word),
      Sat (compileRegion (twistRegion L.nvars p))
        (regionStatement (twistRegion L.nvars p)
          (encodeTwistIn L.nvars p.ramEvents ⟨sIn.vars, sIn.clock, true⟩ resps) outW)
        (regionWitness (twistRegion L.nvars p)
          (encodeTwistIn L.nvars p.ramEvents ⟨sIn.vars, sIn.clock, true⟩ resps)) ∧
      TwistRealizes L.base sIn.mem (decodeEvents L.nvars p.ramEvents outW) tr inc ∧
      outW ⟨L.nvars + 1, by unfold nPortsT; omega⟩ = 1 := by
  exact twistRam_of_mexec L p sIn hwf hin hmemLt hfit
    (mexec_complete L amb p (accepted sIn) hwf hin rfl hclock cs' hev)

/-- Completeness with a bound for each loop at each dynamic entry. -/
theorem twistRam_complete_tight (L : Layout) (amb : CrepState) (p : FStmt) (sIn : MSt) (cs' : CrepState)
    (hwf : p.WF L) (hin : sIn.Shaped L) (hmemLt : L.ncells < 2 ^ 61)
    (hclock : p.FitsExec L (accepted sIn)) (hfit : regionCost (twistRegion L.nvars p) ≤ 2 ^ 24)
    (hev : Crep.evaluate p.toCrep (sIn.toCrep amb L.base) = .ok (none, cs')) :
    ∃ (resps : Nat → Word) (outW : Fin (nPortsT L.nvars p.ramEvents) → Nat)
      (tr : Nat → Twist.Cycle Word) (inc : Nat → Word),
      Sat (compileRegion (twistRegion L.nvars p))
        (regionStatement (twistRegion L.nvars p)
          (encodeTwistIn L.nvars p.ramEvents ⟨sIn.vars, sIn.clock, true⟩ resps) outW)
        (regionWitness (twistRegion L.nvars p)
          (encodeTwistIn L.nvars p.ramEvents ⟨sIn.vars, sIn.clock, true⟩ resps)) ∧
      TwistRealizes L.base sIn.mem (decodeEvents L.nvars p.ramEvents outW) tr inc ∧
      outW ⟨L.nvars + 1, by unfold nPortsT; omega⟩ = 1 := by
  exact twistRam_of_mexec L p sIn hwf hin hmemLt hfit
    (mexec_complete_tight L amb p (accepted sIn) cs' hwf hin rfl hclock hev)

/-- A zero-trip loop can have bound zero even when the initial clock is positive. -/
example (L : Layout) (s : MSt) (h : 0 < s.clock.toNat) :
    (FStmt.while 0 (.const 0) .skip).FitsExec L s ∧
    ¬ (FStmt.while 0 (.const 0) .skip).Fits s.clock.toNat := by
  exact ⟨fun _ => rfl, fun hf => Nat.not_le_of_lt h hf.1⟩

/-! ## Negative Falsifiers and Concrete Gate-Count Win -/

/-- Simple 1-load program: `x0 := Load 0`. -/
def load0Prog : FStmt := .assign 0 (.load (.const 0))

private def repeatLoad : Nat → FStmt
  | 0 => .skip
  | n + 1 => .seq load0Prog (repeatLoad n)

/-- Four unconditional loads previously took 130 rows. Count both the bound and actual gates. -/
example : regionCost (twistRegion 1 (repeatLoad 4)) = 50 ∧
    (regionGatesW (twistRegion 1 (repeatLoad 4))).length = 50 ∧
    regionCost (twistRegion 1 (repeatLoad 16)) = 170 := by
  decide +kernel

/-- Conditional load program: `if x1 then x0 := Load 0 else skip`. -/
def condLoadProg : FStmt := .ite (.var 1) (.assign 0 (.load (.const 0))) .skip

/-- Negative falsifier 1: dropping Twist memory consistency allows a forged load (`99` when cell
`0` holds `7`) whose input/output ports STILL satisfy `twistRegion`. -/
theorem twist_forged_load_accepted_without_consistency :
    let resps : Nat → Word := fun _ => 99#64
    let sIn : TSt := ⟨[0#64], 0#64, true⟩
    let outW := (twistRegion 1 load0Prog).eval (encodeTwistIn 1 load0Prog.ramEvents sIn resps)
    outW ⟨0, by decide⟩ = 99 ∧
    outW ⟨2, by decide⟩ = 1 ∧
    (checkRam 0#64 [7#64] (decodeEvents 1 load0Prog.ramEvents outW)).2 = false ∧
    (mexec ⟨1, 1, 0#64⟩ load0Prog true ⟨[0#64], [7#64], 0#64, true⟩).vars = [7#64] := by
  decide +kernel

/-- Negative falsifier 2: dropping the `live` guard (treating a live load event as `live = false`)
makes `checkRam` accept a forged load (`99` when cell `0` holds `7`), whereas the real event has
`live = true` and is rejected by `checkRam`. -/
theorem twist_dropped_live_guard_accepts_forged_load :
    let resps : Nat → Word := fun _ => 99#64
    let sIn : TSt := ⟨[0#64, 1#64], 0#64, true⟩
    let outW := (twistRegion 2 condLoadProg).eval (encodeTwistIn 2 condLoadProg.ramEvents sIn resps)
    let evs := decodeEvents 2 condLoadProg.ramEvents outW
    let forgedEvs := evs.map fun ev => { ev with live := false }
    outW ⟨0, by decide⟩ = 99 ∧
    (checkRam 0#64 [7#64] evs).2 = false ∧
    (checkRam 0#64 [7#64] forgedEvs).2 = true := by
  decide +kernel

/-- Swap two cells in memory: `x0 := Load 0; x1 := Load 8; Store 0 x1; Store 8 x0`. -/
def swapProg : FStmt :=
  .seq (.assign 0 (.load (.const 0#64)))
    (.seq (.assign 1 (.load (.const 8#64)))
      (.seq (.store (.const 0#64) (.var 1))
        (.store (.const 8#64) (.var 0))))

/-- **Concrete `O(1)` vs `O(ncells^2)` gate-count win.**
For `swapProg` on 16-cell and 64-cell memories:
* `twistRegion`'s row cost is constant (`regionCost (twistRegion 2 swapProg)` does not depend
  on `ncells` at all);
* `fragRegion`'s mux-tree row cost blows up with `ncells` (`O(ncells^2)` across `gamma` / mux chains),
  so `twistRegion` is strictly smaller than `fragRegion` on both 16-cell and 64-cell layouts, and
  over 10x smaller on 64 cells. -/
theorem twist_gate_count_beats_mux :
    regionCost (twistRegion 2 swapProg) < regionCost (fragRegion ⟨2, 16, 0#64⟩ swapProg) ∧
    10 * regionCost (twistRegion 2 swapProg) < regionCost (fragRegion ⟨2, 64, 0#64⟩ swapProg) := by
  decide +kernel

end PanZk.Compile.TwistRam

#assert_std_axioms PanZk.Compile.TwistRam.twistRam_sound

#assert_std_axioms PanZk.Compile.TwistRam.twistRam_binary_sound

#assert_std_axioms PanZk.Compile.TwistRam.twistRam_complete
#assert_std_axioms PanZk.Compile.TwistRam.twistRam_complete_tight
#assert_std_axioms PanZk.Compile.TwistRam.twistStmtFolded_eval
