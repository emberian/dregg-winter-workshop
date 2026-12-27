-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3OrdinaryRun

/-!
# The ordinary interpreter over a whole tape

`P3OrdinaryTape.encode p` is the prefix of `p` as 32-bit instructions followed by its other
operations as alternating runs of XORs and products, each run behind its length in bytes.

* `encode_bytes`: the bytes of `encode p` are `preBytes` of the first `cut` operations followed
  by `runBytes` of the rest, a list function with the same alternation as `runs`.
  `runBytes_nil` / `runBytes_cons` split `runBytes l kind []` into the header, the instructions
  of the longest prefix of `l` of kind `kind`, and `runBytes` of the rest for the other kind.
* `Alt`: the interpreter at a run boundary: `pos` at the bytes `runBytes` of the operations not
  yet run, `dst` at the next register, every register before it holding the packed word of
  `den n0`, the tape image `T` intact from `0x30000` on.
* `alt_run`: `P3NativeOrdinary.run kind` takes `Alt kind` to `Alt (!kind)` past one run.
* `alt_loop`: the alternation `whileDo more (run false; whenDo more (run true))` of
  `progLayout` ends with every register below `n0 + p.ops.size` holding its `den` value.

`WF p n0 q` collects what a program must satisfy: every operation reads registers below its
own (`P3OrdinaryDag.program_reads`) and `fitsOf n0 p`.
-/

namespace Dreggference.Evm.P3OrdinaryProg
open Jaune Dreggference.Evm Dreggference.Evm.Straight Dreggference.Evm.P3OrdinaryRun
open Dreggference.Evm.P3OrdinaryTape (den regBase opVal runs encode pushU16BE Program planOf fitsOf)
open Dreggference.Evm.P3GateField (F)
open Dreggference.Evm.P3WideField (rep)
open Dreggference.Evm.ViewCall (HaltOk rd upd)
open Dreggference.Evm.P3WideTimes (word word_length rd_upd_word rd_upd_apart)
open Dreggference.Evm.Tactics (EvmHoare hoare_seq)
set_option autoImplicit false

abbrev Op := Bool × Nat × Nat

/-! ## The bytes of a tape -/

def bs (b : ByteArray) : List UInt8 := b.data.toList

theorem bs_push16 (buf : ByteArray) (v : Nat) : bs (pushU16BE buf v) = bs buf ++ u16 v := by
  simp only [bs, pushU16BE, ByteArray.data_push, Array.toList_push, u16, List.append_assoc]; rfl

theorem bs_append (a b : ByteArray) : bs (a ++ b) = bs a ++ bs b := by
  simp [bs, ByteArray.data_append]

theorem bs_empty : bs ByteArray.empty = [] := rfl

theorem bs_length (b : ByteArray) : (bs b).length = b.size := rfl

theorem u16_length (v : Nat) : (u16 v).length = 2 := rfl

/-- One instruction of a run: its two register numbers with `regBase` added. -/
def ins (o : Op) : List UInt8 := u16 (regBase + o.2.1) ++ u16 (regBase + o.2.2)

theorem ins_length (o : Op) : (ins o).length = 4 := rfl

/-- One instruction of the prefix: the product flag in the top bit, then raw register numbers. -/
def pins (o : Op) : List UInt8 := u16 ((if o.1 then 32768 else 0) + o.2.1) ++ u16 o.2.2

theorem pins_length (o : Op) : (pins o).length = 4 := rfl

/-- The bytes `runs` appends: `run` is the pending run of kind `kind`. -/
def runBytes : List Op → Bool → List UInt8 → List UInt8
  | [], _, run => if run = [] then [] else u16 run.length ++ run
  | o :: rest, kind, run =>
    if o.1 = kind then runBytes rest kind (run ++ ins o)
    else u16 run.length ++ run ++ runBytes rest o.1 (ins o)

theorem runs_bytes : ∀ (l : List Op) (kind : Bool) (run tape : ByteArray),
    bs (runs l kind run tape) = bs tape ++ runBytes l kind (bs run)
  | [], kind, run, tape => by
    simp only [runs, runBytes]
    by_cases h : run.size = 0
    · have h' : bs run = [] := List.eq_nil_of_length_eq_zero (by rw [bs_length, h])
      rw [if_pos h, if_pos h', List.append_nil]
    · have h' : bs run ≠ [] := fun e => h (by rw [← bs_length, e]; rfl)
      rw [if_neg h, if_neg h', bs_append, bs_push16, bs_length, List.append_assoc]
  | (k, a, b) :: rest, kind, run, tape => by
    simp only [runs, runBytes]
    by_cases h : k = kind
    · rw [if_pos h, if_pos h, runs_bytes rest, bs_push16, bs_push16]
      simp [ins, List.append_assoc]
    · rw [if_neg h, if_neg h, runs_bytes rest, bs_push16, bs_push16, bs_append, bs_push16, bs_empty,
        bs_length]
      simp [ins, List.append_assoc]

theorem prefix_bytes : ∀ (xs : List Op) (buf : ByteArray),
    bs (xs.foldl (fun buf (o : Op) => pushU16BE (pushU16BE buf ((if o.1 then 32768 else 0) + o.2.1)) o.2.2)
      buf) = bs buf ++ xs.flatMap pins
  | [], buf => by simp
  | o :: xs, buf => by
    rw [List.foldl_cons, prefix_bytes xs, bs_push16, bs_push16]
    simp [pins, List.append_assoc]

/-- **The tape layout**: the prefix instructions, then the runs of the other operations. -/
theorem encode_bytes (p : Program) :
    bs (encode p) = (p.ops.toList.take p.cut).flatMap pins ++
      runBytes (p.ops.toList.drop p.cut) false [] := by
  unfold encode
  simp only
  rw [runs_bytes, bs_empty, ← Array.foldl_toList, prefix_bytes, bs_empty, List.nil_append,
    Array.toList_extract, Array.toList_extract, List.extract_eq_drop_take, List.extract_eq_drop_take,
    List.drop_zero, Nat.sub_zero, show p.ops.size - p.cut = p.ops.toList.length - p.cut by simp,
    List.take_of_length_le (l := List.drop _ _) (by simp)]

/-! ## Runs as chunks -/

theorem flatMap_ins_length (xs : List Op) : (xs.flatMap ins).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons o xs ih => simp [List.flatMap_cons, ih, ins_length]; omega

theorem flatMap_pins_length (xs : List Op) : (xs.flatMap pins).length = 4 * xs.length := by
  induction xs with
  | nil => rfl
  | cons o xs ih => simp [List.flatMap_cons, ih, pins_length]; omega

theorem flatMap_ins_nil {xs : List Op} : xs.flatMap ins = [] ↔ xs = [] := by
  constructor
  · intro h; have := congrArg List.length h; rw [flatMap_ins_length] at this
    exact List.eq_nil_of_length_eq_zero (by simp at this; omega)
  · intro h; rw [h]; rfl

/-- `runBytes` with a pending run `acc` of kind `kind`. -/
theorem runBytes_acc (kind : Bool) : ∀ (l acc : List Op), (∀ o ∈ acc, o.1 = kind) →
    runBytes l kind (acc.flatMap ins) =
      if acc = [] ∧ l = [] then [] else
        u16 (4 * (acc ++ l.takeWhile (·.1 == kind)).length) ++
          (acc ++ l.takeWhile (·.1 == kind)).flatMap ins ++
          runBytes (l.dropWhile (·.1 == kind)) (!kind) []
  | [], acc, _ => by
    by_cases h : acc = []
    · subst h; rfl
    · rw [if_neg (fun e => h e.1)]
      simp only [runBytes, List.takeWhile_nil, List.dropWhile_nil, List.append_nil,
        if_neg (fun e => h (flatMap_ins_nil.mp e)), flatMap_ins_length, if_pos]
  | o :: rest, acc, hacc => by
    by_cases h : o.1 = kind
    · have ih := runBytes_acc kind rest (acc ++ [o]) (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hacc x hx
        · rw [List.mem_singleton.mp hx]; exact h)
      simp only [runBytes, if_pos h]
      rw [show acc.flatMap ins ++ ins o = (acc ++ [o]).flatMap ins by simp, ih,
        if_neg (fun e => by simp at e), if_neg (fun e => by simp at e)]
      simp [h, List.append_assoc]
    · have hk : o.1 = !kind := by cases ho : o.1 <;> cases kind <;> simp_all
      simp only [runBytes, if_neg h]
      rw [if_neg (fun e => by simp at e), flatMap_ins_length]
      simp only [List.takeWhile_cons, List.dropWhile_cons, show (o.1 == kind) = false by simp [h],
        Bool.false_eq_true, ↓reduceIte, List.append_nil]
      rw [runBytes, if_pos hk, hk]
      simp

/-- **One run of a tape**: the header, the instructions of the longest prefix of kind `kind`,
then the runs of the rest, which start with the other kind. -/
theorem runBytes_cons (kind : Bool) {l : List Op} (hl : l ≠ []) :
    runBytes l kind [] =
      u16 (4 * (l.takeWhile (·.1 == kind)).length) ++ (l.takeWhile (·.1 == kind)).flatMap ins ++
        runBytes (l.dropWhile (·.1 == kind)) (!kind) [] := by
  have := runBytes_acc kind l [] (by simp)
  simp only [List.flatMap_nil, List.nil_append] at this
  rw [this, if_neg (fun e => hl e.2)]

theorem runBytes_nil (kind : Bool) : runBytes [] kind [] = [] := rfl

theorem runBytes_ne {l : List Op} (kind : Bool) (hl : l ≠ []) : runBytes l kind [] ≠ [] := by
  rw [runBytes_cons kind hl]; simp [u16]

theorem runBytes_length_le : ∀ (l : List Op) (kind : Bool) (run : List UInt8),
    (runBytes l kind run).length ≤ 6 * l.length + run.length + 2
  | [], _, run => by
    simp only [runBytes]; split
    · omega
    · simp [u16_length]; omega
  | o :: rest, kind, run => by
    simp only [runBytes]; split
    · have := runBytes_length_le rest kind (run ++ ins o)
      simp [ins_length] at this ⊢; omega
    · have := runBytes_length_le rest o.1 (ins o)
      simp [ins_length, u16_length] at this ⊢; omega

theorem takeWhile_drop {kind : Bool} : ∀ {l : List Op},
    l.drop (l.takeWhile (·.1 == kind)).length = l.dropWhile (·.1 == kind)
  | [] => rfl
  | o :: l => by
    by_cases h : (o.1 == kind) = true
    · simp only [List.takeWhile_cons, List.dropWhile_cons, h, ↓reduceIte, List.length_cons,
        List.drop_succ_cons]
      exact takeWhile_drop
    · simp only [List.takeWhile_cons, List.dropWhile_cons, h, Bool.false_eq_true, ↓reduceIte,
        List.length_nil, List.drop_zero]

/-! ## Byte strings in memory -/

/-- The bytes at `P` are `xs`. -/
def Holds (T : Nat → UInt8) (P : Nat) (xs : List UInt8) : Prop := rd T P xs.length = xs

theorem Holds.append {T : Nat → UInt8} {P : Nat} {xs ys : List UInt8} (h : Holds T P (xs ++ ys)) :
    Holds T P xs ∧ Holds T (P + xs.length) ys := by
  unfold Holds at *
  rw [List.length_append, rd_split] at h
  exact List.append_inj h (by rw [rd_length])

theorem Holds.flatMap {T : Nat → UInt8} {f : Op → List UInt8} (hf : ∀ o, (f o).length = 4) :
    ∀ {P : Nat} {xs : List Op}, Holds T P (xs.flatMap f) →
      ∀ j (hj : j < xs.length), Holds T (P + 4 * j) (f xs[j])
  | _, [], _, j, hj => absurd hj (by simp)
  | P, o :: xs, h, j, hj => by
    rw [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := h.append
    cases j with
    | zero => simpa using h1
    | succ j =>
      have := Holds.flatMap hf (P := P + (f o).length) h2 j (by simpa using hj)
      rw [hf] at this
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 4] using this

/-! ## The alternation of runs -/

section Loop
variable (p : Program) (n0 : Nat) (inp : Nat → F) (T : Nat → UInt8) {q : Nat}

/-- What a program must satisfy for the interpreter: every operation reads registers below its
own (`P3OrdinaryDag.program_reads`), and `fitsOf`, which the build evaluates for each shape's
program in `tight`. -/
structure WF (q : Nat) : Prop where
  reads : ∀ k o, p.ops[k]? = some o → o.2.1 < n0 + k ∧ o.2.2 < n0 + k
  fits : fitsOf n0 q p = true

theorem WF.all {p : Program} {n0 q : Nat} (h : WF p n0 q) :
    (n0 + p.cut ≤ 379 ∧ n0 + p.ops.size ≤ 5883 ∧ p.cut ≤ p.ops.size ∧ p.ops.size ≤ 16383) ∧
    (n0 ≤ p.bits0 ∧ n0 ≤ p.bits1 ∧ p.bits0 + 32 ≤ n0 + p.cut ∧ p.bits1 + 32 ≤ n0 + p.cut ∧
      p.constant < n0 + p.ops.size ∧ p.matrix < n0 + p.ops.size) ∧
    ∀ k, k < p.cut → ∀ o, p.ops[k]? = some o →
      (o.2.1 < q ∨ n0 ≤ o.2.1) ∧ (o.2.2 < q ∨ n0 ≤ o.2.2) := by
  have := h.fits
  simp only [fitsOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h5'⟩, h6⟩, h7⟩, hc⟩, hm⟩, h8⟩ := this
  refine ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h5', h6, h7, hc, hm⟩, fun k hk o hop => ?_⟩
  have := h8 k hk
  rw [hop] at this
  simpa [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using this

theorem WF.bounds {p : Program} {n0 q : Nat} (h : WF p n0 q) :
    n0 + p.cut ≤ 379 ∧ n0 + p.ops.size ≤ 5883 ∧ p.cut ≤ p.ops.size ∧ p.ops.size ≤ 16383 :=
  h.all.1

/-- The operations after the first `p.cut + i`. -/
def left (i : Nat) : List Op := p.ops.toList.drop (p.cut + i)

/-- The first byte after the tape. -/
def tapeEnd : Nat := 0x30000 + (encode p).size

theorem tapeEnd_le : tapeEnd p ≤ 0x30000 + 6 * p.ops.size + 2 := by
  unfold tapeEnd
  rw [← bs_length, encode_bytes, List.length_append]
  have h1 : ((p.ops.toList.take p.cut).flatMap pins).length = 4 * (p.ops.toList.take p.cut).length := by
    generalize p.ops.toList.take p.cut = xs
    induction xs with
    | nil => rfl
    | cons o xs ih => simp [List.flatMap_cons, ih, pins_length]; omega
  have h2 := runBytes_length_le (p.ops.toList.drop p.cut) false []
  simp only [List.length_take, List.length_drop, Array.length_toList, List.length_nil] at h1 h2
  omega

/-- The interpreter between two runs: the next run is of kind `kind`; `p.cut + i` operations
are done. -/
structure Alt (kind : Bool) (F : Nat → UInt8) (i : Nat) : Prop where
  tape : Above T F
  hi : p.cut + i ≤ p.ops.size
  hP : 0x30000 ≤ val F 0x400
  code : Holds T (val F 0x400) (runBytes (left p i) kind [])
  fin : val F 0x400 + (runBytes (left p i) kind []).length = tapeEnd p
  dst : val F 0x420 = regAt (n0 + p.cut + i)
  regs : ∀ r, r < n0 + p.cut + i → val F (regAt r) = rep (den n0 p.ops inp r)

variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

/-- The pending bytes split into a length header and exactly the instructions
that the next run reads. The register bounds come from the program's reads. -/
theorem alt_ready (wf : WF p n0 q) (kind : Bool) (i : Nat) (hl : left p i ≠ [])
    {F : Nat → UInt8} (h : Alt p n0 inp T kind F i) :
    Ready p.ops inp n0 kind T F (val F 0x400) (n0 + p.cut + i)
      ((left p i).takeWhile (·.1 == kind)).length := by
  obtain ⟨_, hroom, _, hsz⟩ := wf.bounds
  have hend := tapeEnd_le p
  have hfin := h.fin
  have hhi := h.hi
  have hP0 := h.hP
  have hb := runBytes_cons kind hl
  have hc := h.code
  rw [hb] at hc hfin
  obtain ⟨hc12, _⟩ := hc.append
  obtain ⟨hc1, hc2⟩ := hc12.append
  have hpre := List.takeWhile_prefix (l := left p i) (·.1 == kind)
  have hll : (left p i).length = p.ops.size - (p.cut + i) := by simp [left]
  have htw := hpre.length_le
  generalize hL : (left p i).takeWhile (·.1 == kind) = tw at hc1 hc2 hfin hpre htw ⊢
  simp only [List.length_append, u16_length, flatMap_ins_length] at hfin
  have ready : Ready p.ops inp n0 kind T F (val F 0x400) (n0 + p.cut + i) tw.length := by
    refine ⟨rfl, h.dst, hP0, hc1, by omega, ⟨by omega, by omega, fun j hj => ?_⟩, h.tape, h.regs,
      by omega, by unfold regAt regBase; omega⟩
    have hjl : j < (left p i).length := by omega
    have e1 : tw[j] = (left p i)[j] := hpre.getElem hj
    have hk : (tw[j]).1 = kind := by
      have := List.all_eq_true.mp (hL ▸ List.all_takeWhile (l := left p i) (p := fun o : Op => o.1 == kind)) _
        (List.getElem_mem hj)
      simpa using this
    have hop : p.ops[p.cut + i + j]? = some tw[j] := by
      rw [e1, ← Array.getElem?_toList]
      simp only [left, List.getElem_drop]
      exact (List.getElem?_eq_getElem _).trans rfl
    obtain ⟨ra, rb⟩ := wf.reads _ _ hop
    refine ⟨tw[j].2.1, tw[j].2.2, ?_, by omega, by omega, by unfold regBase; omega,
      by unfold regBase; omega, ?_⟩
    · rw [show n0 + p.cut + i + j - n0 = p.cut + i + j by omega, hop, ← hk]
    · have := Holds.flatMap ins_length hc2 j hj
      rw [u16_length] at this
      exact this
  exact ready

/-- **One run between boundaries**: `run kind` takes the interpreter past the longest prefix of
kind `kind` of the operations left. -/
theorem alt_run (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (wf : WF p n0 q) (kind : Bool) (i : Nat) (hl : left p i ≠ []) :
    EvmHoare fns ctx rank hidden (fun s => ∃ F, Line w F [] s ∧ Alt p n0 inp T kind F i)
      (fun s => ∃ G, Line w G [] s ∧
        Alt p n0 inp T (!kind) G (i + ((left p i).takeWhile (·.1 == kind)).length)) R
      (P3NativeOrdinary.run kind) := by
  intro s ⟨F, hs, h⟩
  obtain ⟨_, hroom, _, hsz⟩ := wf.bounds
  have hend := tapeEnd_le p
  have hfin := h.fin
  have hhi := h.hi
  have hP0 := h.hP
  have hb := runBytes_cons kind hl
  have hc := h.code
  rw [hb] at hc hfin
  obtain ⟨_, hc3⟩ := hc.append
  have hpre := List.takeWhile_prefix (l := left p i) (·.1 == kind)
  have hll : (left p i).length = p.ops.size - (p.cut + i) := by simp [left]
  have htw := hpre.length_le
  generalize hL : (left p i).takeWhile (·.1 == kind) = tw at hc3 hfin hpre htw ⊢
  have hdw : left p (i + tw.length) = (left p i).dropWhile (·.1 == kind) := by
    rw [← takeWhile_drop, hL]; simp only [left, List.drop_drop]; congr 1; omega
  simp only [List.length_append, u16_length, flatMap_ins_length] at hfin hc3
  have ready := alt_ready p n0 inp T wf kind i hl h
  rw [hL] at ready
  have spec := run_spec p.ops inp (fns := fns) (ctx := ctx) (rank := rank) (hidden := hidden) (w := w)
    hR hE hfn hrank n0 kind T (val F 0x400) (n0 + p.cut + i) tw.length s ⟨F, hs, ready⟩
  revert spec
  cases evalStmt fns ctx rank (P3NativeOrdinary.run kind) hidden s with
  | halt out => exact id
  | cont t =>
    intro ⟨G, ht, ha⟩
    refine ⟨G, ht, ha.tape, by omega, by rw [ha.pos]; omega, ?_, ?_, ?_, ?_⟩
    · rw [ha.pos, hdw]
      have := hc3; rw [show val F 0x400 + (2 + 4 * tw.length) = val F 0x400 + 2 + 4 * tw.length by omega]
        at this
      exact this
    · rw [ha.pos, hdw]; omega
    · rw [ha.dst]; congr 1; omega
    · intro r hr; exact ha.regs r (by omega)

#assert_std_axioms alt_run

/-- The loop condition of `progLayout`: `pos` below the tape's end `N`. -/
def moreS (N : Nat) : EvmStmt := EvmDsl.eLt (EvmDsl.eMload (EvmDsl.pushNat 0x400)) (EvmDsl.pushNat N)

theorem more_run (cd : Bytes) (N : Nat) (F : Nat → UInt8) (st : List Nat) :
    prun cd (moreS N) (F, st) = some (F, (if val F 0x400 < N % 2 ^ 256 then 1 else 0) :: st) := by
  simp only [moreS, EvmDsl.eLt, EvmDsl.binOp, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some]
  rfl

theorem Alt.more {kind : Bool} {F : Nat → UInt8} {i : Nat} (h : Alt p n0 inp T kind F i) (wf : WF p n0 q) :
    val F 0x400 < tapeEnd p % 2 ^ 256 ↔ left p i ≠ [] := by
  have := tapeEnd_le p
  have := wf.bounds
  have hf := h.fin
  rw [Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro hlt hnil; rw [hnil, runBytes_nil] at hf; simp at hf; omega
  · intro hne
    have : 0 < (runBytes (left p i) kind []).length := by
      cases e : runBytes (left p i) kind [] with
      | nil => exact absurd e (runBytes_ne kind hne)
      | cons _ _ => simp
    omega

theorem Alt.nil {kind : Bool} {F : Nat → UInt8} {i : Nat} (h : Alt p n0 inp T kind F i)
    (hl : left p i = []) (kind' : Bool) : Alt p n0 inp T kind' F i := by
  have hc := h.code; have hf := h.fin
  rw [hl, runBytes_nil] at hc hf
  exact ⟨h.tape, h.hi, h.hP, by rw [hl, runBytes_nil]; exact hc, by rw [hl, runBytes_nil]; exact hf,
    h.dst, h.regs⟩

theorem Alt.done {kind : Bool} {F : Nat → UInt8} {i : Nat} (h : Alt p n0 inp T kind F i)
    (hl : left p i = []) : i = p.ops.size - p.cut := by
  have := h.hi
  have := List.drop_eq_nil_iff.mp hl
  simp at this; omega

/-- **The alternation of runs**: from a run boundary at the start of a XOR run, the loop of
`progLayout` ends with every operation run. -/
theorem alt_loop (hR : HaltOk R) (hE : ∀ e, R (.error e)) (hfn : fns[0]? = some P3Wide.productFn)
    (hrank : 0 < rank) (wf : WF p n0 q) :
    EvmHoare fns ctx rank hidden (fun s => ∃ F i, Line w F [] s ∧ Alt p n0 inp T false F i)
      (fun s => ∃ F, Line w F [] s ∧ Alt p n0 inp T false F (p.ops.size - p.cut)) R
      (.whileNz (moreS (tapeEnd p)) (.seq (P3NativeOrdinary.run false)
        (.seq (moreS (tapeEnd p)) (.ifNz (P3NativeOrdinary.run true) .skip)))) := by
  have sQ : Stable (fun s => ∃ F i, Line w F [] s ∧ Alt p n0 inp T false F i) :=
    fun s t ⟨F, i, hs, ha⟩ k e => ⟨F, i, line_stable w F [] s t hs k e, ha⟩
  refine hoare_while hR hE
    (Ib := fun s => ∃ F i, Line w F [] s ∧ Alt p n0 inp T false F i ∧ left p i ≠ []) sQ ?_ ?_
  · refine hoare_ex fun F => hoare_ex fun i => ?_
    intro s ⟨hs, ha⟩
    have spec := prun_sound (fns := fns) (rank := rank) (hidden := hidden) (w := w) hR _
      (more_run ctx.calldata (tapeEnd p) F []) s hs
    revert spec
    cases evalStmt fns ctx rank (moreS (tapeEnd p)) hidden s with
    | halt out => exact id
    | cont s' =>
      intro spec
      refine branch_of_line (fun hc t ht => ⟨F, i, ht, ha, ?_⟩) (fun hc t ht => ⟨F, ht, ?_⟩) spec
      · refine (ha.more p n0 inp T wf).mp ?_
        exact Classical.byContradiction fun hn => by rw [if_neg hn] at hc; exact hc rfl
      · have hnil : left p i = [] := by
          exact Classical.byContradiction fun hn => by
            rw [if_pos ((ha.more p n0 inp T wf).mpr hn)] at hc; exact absurd hc (by decide)
        have e := ha.done p n0 inp T hnil
        subst e; exact ha
  · refine hoare_ex fun F => hoare_ex fun i => ?_
    intro s ⟨hs, ha, hl⟩
    refine (hoare_seq (M := fun s => ∃ G j, Line w G [] s ∧ Alt p n0 inp T true G j) ?_ ?_) s hs
    · exact Tactics.hoare_weaken (fun t ht => ⟨F, ht, ha⟩) (fun t ⟨G, ht, hg⟩ => ⟨G, _, ht, hg⟩)
        (fun _ h => h) (alt_run p n0 inp T hR hE hfn hrank wf false i hl)
    · refine hoare_ex fun G => hoare_ex fun j => ?_
      intro t ⟨ht, hg⟩
      refine (hoare_seq (M := Branch (fun s => Line w G [] s ∧ left p j ≠ [])
        (fun s => Line w G [] s ∧ left p j = [])) ?_ ?_) t ht
      · refine Tactics.hoare_weaken (fun _ h => h) (fun u hu => branch_of_line
          (fun hc v hv => ⟨hv, ?_⟩) (fun hc v hv => ⟨hv, ?_⟩) hu) (fun _ h => h)
          (prun_sound hR _ (more_run ctx.calldata (tapeEnd p) G []))
        · refine (hg.more p n0 inp T wf).mp ?_
          exact Classical.byContradiction fun hn => by rw [if_neg hn] at hc; exact hc rfl
        · exact Classical.byContradiction fun hn => by
            rw [if_pos ((hg.more p n0 inp T wf).mpr hn)] at hc; exact absurd hc (by decide)
      · refine hoare_if hR sQ ?_ (Tactics.hoare_skip fun u ⟨hu, hl'⟩ => ⟨G, j, hu, hg.nil p n0 inp T hl' false⟩)
        intro u ⟨hu, hl'⟩
        exact Tactics.hoare_weaken (fun _ h => h) (fun v ⟨G', hv, hg'⟩ => ⟨G', _, hv, hg'⟩) (fun _ h => h)
          (alt_run p n0 inp T hR hE hfn hrank wf true j hl') u ⟨G, hu, hg⟩

#assert_std_axioms alt_loop

/-! ## The checks and the return -/

/-- A run that returns `out` when it finishes normally; any other ending is allowed. -/
def Returns (out : Bytes) : Except Fault Frame.Exit → Prop
  | .ok (.finished o _) => o = out
  | _ => True

theorem returns_haltOk (out : Bytes) : HaltOk (Returns out) := fun _ _ => trivial

theorem returns_error (out : Bytes) (e : Fault) : Returns out (.error e) := trivial

section Tail
variable {fns : Array EvmFn} {ctx : CallContext} {rank hidden : Nat}
  {R : Except Fault Frame.Exit → Prop} {w : World}

theorem pstep_mload (cd : Bytes) (F : Nat → UInt8) (a : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x51) (F, a :: st) = some (F, val F a :: st) := rfl

theorem pstep_mstore (cd : Bytes) (F : Nat → UInt8) (a v : Nat) (st : List Nat) :
    pstep cd (.coreOp 0x52) (F, a :: v :: st) = some (upd F a (word v), st) := rfl

theorem eq_run (cd : Bytes) (a N : Nat) (F : Nat → UInt8) (st : List Nat) :
    prun cd (EvmDsl.eEq (EvmDsl.eMload (EvmDsl.pushNat a)) (EvmDsl.pushNat N)) (F, st) =
      some (F, (if val F (a % 2 ^ 256) = N % 2 ^ 256 then 1 else 0) :: st) := by
  simp only [EvmDsl.eEq, EvmDsl.binOp, EvmDsl.seqList, EvmDsl.eMload, EvmDsl.unOp, prun,
    prun_pushNat, Option.bind_some]
  rfl

/-- `need x` continues when `x` pushes a nonzero word. -/
theorem need_line (hR : HaltOk R) {x : EvmStmt} {F : Nat → UInt8} {v : Nat}
    (hx : prun ctx.calldata x (F, []) = some (F, [v])) (hv : v ≠ 0) :
    EvmHoare fns ctx rank hidden (Line w F []) (Line w F []) R (P3NativeOrdinary.need x) := by
  refine hoare_seq (Tactics.hoare_weaken (fun _ h => h)
    (fun _ h => branch_of_line (Ib := Line w F []) (Q := fun _ => False) (fun _ _ ht => ht)
      (fun h0 => absurd h0 hv) h) (fun _ h => h) (prun_sound hR _ hx)) ?_
  exact hoare_if hR (line_stable w F []) (Tactics.hoare_skip fun _ h => h) (fun _ h => h.elim)

theorem rd_two_words (F : Nat → UInt8) (a b : Nat) :
    rd (upd (upd F 3072 (word a)) 3104 (word b)) 3072 64 = word a ++ word b := by
  rw [show (64 : Nat) = 32 + 32 from rfl, rd_split,
    rd_upd_apart _ _ _ _ _ (by rw [word_length]; omega), rd_upd_word, rd_upd_word]

theorem line_return {Q : Frame.State → Prop} {F : Nat → UInt8} {out : Bytes} (h : rd F 3072 64 = out) :
    EvmHoare fns ctx rank 0 (Line w F [3072, 64]) Q (Returns out) (.halt .returnOp) := by
  intro s hs
  obtain ⟨x, y, rest, hl, hx, hy, hr⟩ := map_cons2 hs.2.2
  have hrest : rest = [] := List.map_eq_nil_iff.mp hr
  have := ViewCall.st_return (fns := fns) (ctx := ctx) (rank := rank) (w0 := w) (F := F) (Q := Q) x y []
    (out := out) (by rw [hx, hy]; exact h) s ⟨hs.1, hs.2.1, by rw [hl, hrest]⟩
  revert this
  cases evalStmt fns ctx rank (.halt .returnOp) 0 s with
  | cont t => exact id
  | halt o =>
    intro ho
    match o, ho with
    | .ok (.finished o t), ho => exact ho.1
    | .ok (.reverted _ _), _ => trivial
    | .ok (.halted _ _), _ => trivial

theorem ms_run (cd : Bytes) (k a : Nat) (F : Nat → UInt8) (st : List Nat) :
    prun cd (EvmDsl.mstore (EvmDsl.pushNat k) (EvmDsl.eMload (EvmDsl.pushNat a))) (F, st) =
      some (upd F (k % 2 ^ 256) (word (val F (a % 2 ^ 256))), st) := by
  simp only [EvmDsl.mstore, EvmDsl.eMload, EvmDsl.unOp, EvmDsl.seqList, prun, prun_pushNat,
    Option.bind_some, pstep_mload, pstep_mstore]

/-- `returnWords [ld a, ld b]` returns the two words at `a` and `b`. -/
theorem return_two (F : Nat → UInt8) (a b : Nat) :
    EvmHoare fns ctx rank 0 (Line w F []) (fun _ => False)
      (Returns (word (val F (a % 2 ^ 256)) ++
        word (val (upd F 3072 (word (val F (a % 2 ^ 256)))) (b % 2 ^ 256))))
      (EvmDsl.returnWords [EvmDsl.eMload (EvmDsl.pushNat a), EvmDsl.eMload (EvmDsl.pushNat b)]) := by
  have hR := returns_haltOk (word (val F (a % 2 ^ 256)) ++
        word (val (upd F 3072 (word (val F (a % 2 ^ 256)))) (b % 2 ^ 256)))
  show EvmHoare _ _ _ _ _ _ _
    (.seq (EvmDsl.mstore (EvmDsl.pushNat 3072) (EvmDsl.eMload (EvmDsl.pushNat a)))
      (.seq (EvmDsl.mstore (EvmDsl.pushNat 3104) (EvmDsl.eMload (EvmDsl.pushNat b)))
        (.seq (EvmDsl.pushNat 64) (.seq (EvmDsl.pushNat 3072) (.halt .returnOp)))))
  refine hoare_seq (prun_sound hR _ (ms_run ctx.calldata 3072 a F []))
    (hoare_seq (prun_sound hR _ (ms_run ctx.calldata 3104 b _ []))
      (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata 64 _ []))
        (hoare_seq (prun_sound hR _ (prun_pushNat ctx.calldata 3072 _ [_])) (line_return ?_))))
  exact rd_two_words _ _ _

end Tail

section End
variable (p : Program) (n0 : Nat) (inp : Nat → F) (T : Nat → UInt8) {q : Nat}
variable {fns : Array EvmFn} {ctx : CallContext} {rank : Nat} {w : World}

theorem left_end (h : p.cut ≤ p.ops.size) : left p (p.ops.size - p.cut) = [] := by
  simp only [left, show p.cut + (p.ops.size - p.cut) = p.ops.size by omega]
  exact List.drop_eq_nil_of_le (by simp)

/-- **The end of the program**: after every operation, the two position checks pass and the
program returns the packed words of the constant and matrix registers. -/
theorem tail_spec (wf : WF p n0 q) (hc : p.constant < n0 + p.ops.size) (hm : p.matrix < n0 + p.ops.size) :
    EvmHoare fns ctx rank 0
      (fun s => ∃ F, Line w F [] s ∧ Alt p n0 inp T false F (p.ops.size - p.cut)) (fun _ => False)
      (Returns (word (rep (den n0 p.ops inp p.constant)) ++ word (rep (den n0 p.ops inp p.matrix))))
      (.seq (P3NativeOrdinary.need
          (EvmDsl.eEq (EvmDsl.eMload (EvmDsl.pushNat 0x400)) (EvmDsl.pushNat (tapeEnd p))))
        (.seq (P3NativeOrdinary.need (EvmDsl.eEq (EvmDsl.eMload (EvmDsl.pushNat 0x420))
            (EvmDsl.pushNat (P3NativeOrdinary.reg (n0 + p.ops.size)))))
          (EvmDsl.returnWords [EvmDsl.eMload (EvmDsl.pushNat (P3NativeOrdinary.reg p.constant)),
            EvmDsl.eMload (EvmDsl.pushNat (P3NativeOrdinary.reg p.matrix))]))) := by
  intro s ⟨F, hs, ha⟩
  obtain ⟨_, hroom, hcut, hsz⟩ := wf.bounds
  have hend := tapeEnd_le p
  have hl := left_end p hcut
  have hf := ha.fin
  rw [hl, runBytes_nil, List.length_nil, Nat.add_zero] at hf
  have hd := ha.dst
  rw [show n0 + p.cut + (p.ops.size - p.cut) = n0 + p.ops.size by omega] at hd
  have hreg (r : Nat) (hr : r ≤ n0 + p.ops.size) : P3NativeOrdinary.reg r % 2 ^ 256 = regAt r := by
    rw [regAt_eq, Nat.mod_eq_of_lt (by unfold regAt regBase; omega)]
  have hR := returns_haltOk (word (rep (den n0 p.ops inp p.constant)) ++ word (rep (den n0 p.ops inp p.matrix)))
  refine hoare_seq (need_line hR (eq_run ctx.calldata 0x400 (tapeEnd p) F []) ?_)
    (hoare_seq (need_line hR (eq_run ctx.calldata 0x420 _ F []) ?_)
      (Tactics.hoare_weaken (fun _ h => h) (fun _ h => h) (fun o h => ?_)
        (return_two F (P3NativeOrdinary.reg p.constant) (P3NativeOrdinary.reg p.matrix)))) s hs
  · rw [Nat.mod_eq_of_lt (by decide : (0x400 : Nat) < 2 ^ 256), hf, Nat.mod_eq_of_lt (by omega),
      if_pos rfl]; decide
  · rw [Nat.mod_eq_of_lt (by decide : (0x420 : Nat) < 2 ^ 256), hd, ← hreg _ (by omega), if_pos rfl]
    decide
  · have rge := regAt_ge p.matrix
    rw [hreg _ (by omega), hreg _ (by omega), val_upd_apart _ _ (word_length _) (by omega),
      ha.regs _ (by omega), ha.regs _ (by omega)] at h
    exact h

#assert_std_axioms tail_spec

end End

/-! ## From the inputs and the prefix to the return -/

/-- The statements of a `seq` spine after the first `n`. -/
def rest : Nat → EvmStmt → EvmStmt
  | 0, s => s
  | n + 1, .seq _ r => rest n r
  | _ + 1, s => s

section FromPub
variable (p : Program) (n0 : Nat) (inp : Nat → F) (T : Nat → UInt8) {q : Nat}
variable {fns : Array EvmFn} {ctx : CallContext} {rank : Nat} {w : World}

theorem rest8_eq (addr : Nat) (sb fb : Nat) : rest 8 (P3NativeOrdinary.progLayout addr (planOf n0 p) sb fb).main =
    .seq (EvmDsl.mstore (EvmDsl.pushNat 0x400) (EvmDsl.pushNat (0x30000 + 4 * p.cut)))
      (.seq (EvmDsl.mstore (EvmDsl.pushNat 0x420)
          (EvmDsl.pushNat (P3NativeOrdinary.reg (n0 + 4 * p.cut / 4))))
        (.seq (.whileNz (moreS (tapeEnd p)) (.seq (P3NativeOrdinary.run false)
            (.seq (moreS (tapeEnd p)) (.ifNz (P3NativeOrdinary.run true) .skip))))
          (.seq (P3NativeOrdinary.need
              (EvmDsl.eEq (EvmDsl.eMload (EvmDsl.pushNat 0x400)) (EvmDsl.pushNat (tapeEnd p))))
            (.seq (P3NativeOrdinary.need (EvmDsl.eEq (EvmDsl.eMload (EvmDsl.pushNat 0x420))
                (EvmDsl.pushNat (P3NativeOrdinary.reg (n0 + p.ops.size)))))
              (EvmDsl.returnWords [EvmDsl.eMload (EvmDsl.pushNat (P3NativeOrdinary.reg p.constant)),
                EvmDsl.eMload (EvmDsl.pushNat (P3NativeOrdinary.reg p.matrix))]))))) := rfl

theorem put_run (cd : Bytes) (k v : Nat) (G : Nat → UInt8) (st : List Nat) :
    prun cd (EvmDsl.mstore (EvmDsl.pushNat k) (EvmDsl.pushNat v)) (G, st) =
      some (upd G (k % 2 ^ 256) (word (v % 2 ^ 256)), st) := by
  simp only [EvmDsl.mstore, EvmDsl.seqList, prun, prun_pushNat, Option.bind_some, pstep_mstore]

/-- What the program holds when the tape's runs begin: the tape image `T` from `0x30000` on and
every register below `n0 + p.cut` holding its `den` value. -/
def Pub (F : Nat → UInt8) : Prop :=
  Above T F ∧ ∀ r, r < n0 + p.cut → val F (regAt r) = rep (den n0 p.ops inp r)

/-- The two stores after projection place the pointers at the first run.
Use the length of the encoded prefix to locate its suffix. -/
theorem first_alt (wf : WF p n0 q) (htape : Holds T 0x30000 (bs (encode p)))
    {F : Nat → UInt8} (htF : Above T F)
    (hregs : ∀ r, r < n0 + p.cut → val F (regAt r) = rep (den n0 p.ops inp r)) :
    let F1 := upd F (0x400 % 2 ^ 256) (word ((0x30000 + 4 * p.cut) % 2 ^ 256))
    let F2 := upd F1 (0x420 % 2 ^ 256) (word (P3NativeOrdinary.reg (n0 + 4 * p.cut / 4) % 2 ^ 256))
    Alt p n0 inp T false F2 0 := by
  dsimp only
  obtain ⟨hpre, hroom, hcut, hsz⟩ := wf.bounds
  let F1 := upd F (0x400 % 2 ^ 256) (word ((0x30000 + 4 * p.cut) % 2 ^ 256))
  let F2 := upd F1 (0x420 % 2 ^ 256) (word (P3NativeOrdinary.reg (n0 + 4 * p.cut / 4) % 2 ^ 256))
  have hb := encode_bytes p
  have ht := htape
  rw [hb] at ht
  obtain ⟨_, hrun⟩ := ht.append
  have hpl : ((p.ops.toList.take p.cut).flatMap pins).length = 4 * p.cut := by
    rw [flatMap_pins_length]; simp; omega
  rw [hpl] at hrun
  have hend : 0x30000 + (bs (encode p)).length = tapeEnd p := by rw [bs_length]; rfl
  rw [hb, List.length_append, hpl] at hend
  have alt0 : Alt p n0 inp T false F2 0 := by
    have v400 : val F2 0x400 = 0x30000 + 4 * p.cut := by
      show val (upd F1 _ _) _ = _
      rw [val_upd_apart _ _ (word_length _) (by decide)]
      show val (upd F _ _) _ = _
      rw [val_word _ _ (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt (by omega)]
    refine ⟨htF.step (above_pointers F ((0x30000 + 4 * p.cut) % 2 ^ 256)
      (P3NativeOrdinary.reg (n0 + 4 * p.cut / 4) % 2 ^ 256)), by omega, by rw [v400]; omega, ?_, ?_, ?_, fun r hr => ?_⟩
    · rw [v400]; simpa [left] using hrun
    · rw [v400]; simp only [left, Nat.add_zero]; omega
    · show val (upd F1 _ _) _ = _
      rw [val_word _ _ (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt (by unfold P3NativeOrdinary.reg P3NativeOrdinary.regs; omega),
        regAt_eq]
      congr 1; omega
    · have := regAt_ge r
      show val (upd F1 _ _) _ = _
      rw [val_upd_apart _ _ (word_length _) (by omega)]
      show val (upd F _ _) _ = _
      rw [val_upd_apart _ _ (word_length _) (by omega)]
      exact hregs r (by omega)
  exact alt0

/-- **The runs and the return**: from `Pub`, with the tape image holding `encode p`, the rest of
`progLayout` returns the packed words of `den` at the constant and matrix registers. -/
theorem from_pub (wf : WF p n0 q) (hc : p.constant < n0 + p.ops.size) (hm : p.matrix < n0 + p.ops.size)
    (htape : Holds T 0x30000 (bs (encode p))) (addr sb fb : Nat) :
    EvmHoare P3Wide.fns ctx P3Wide.fns.size 0 (fun s => ∃ F, Line w F [] s ∧ Pub p n0 inp T F)
      (fun _ => False)
      (Returns (word (rep (den n0 p.ops inp p.constant)) ++ word (rep (den n0 p.ops inp p.matrix))))
      (rest 8 (P3NativeOrdinary.progLayout addr (planOf n0 p) sb fb).main) := by
  have hR := returns_haltOk (word (rep (den n0 p.ops inp p.constant)) ++ word (rep (den n0 p.ops inp p.matrix)))
  have hE := returns_error (word (rep (den n0 p.ops inp p.constant)) ++ word (rep (den n0 p.ops inp p.matrix)))
  rw [rest8_eq]
  intro s ⟨F, hs, htF, hregs⟩
  let F1 := upd F (0x400 % 2 ^ 256) (word ((0x30000 + 4 * p.cut) % 2 ^ 256))
  let F2 := upd F1 (0x420 % 2 ^ 256) (word (P3NativeOrdinary.reg (n0 + 4 * p.cut / 4) % 2 ^ 256))
  have alt0 := first_alt p n0 inp T wf htape htF hregs
  exact hoare_seq (prun_sound hR _ (put_run ctx.calldata 0x400 _ F []))
    (hoare_seq (prun_sound hR _ (put_run ctx.calldata 0x420 _ F1 []))
      (hoare_seq (Tactics.hoare_weaken (fun t ht => ⟨F2, 0, ht, alt0⟩) (fun _ h => h) (fun _ h => h)
        (alt_loop p n0 inp T hR hE P3WideTimes.fns_zero (by decide) wf))
        (tail_spec p n0 inp T wf hc hm))) s hs

#assert_std_axioms alt_ready first_alt from_pub

end FromPub

end Loop

#assert_std_axioms encode_bytes runBytes_cons

end Dreggference.Evm.P3OrdinaryProg
