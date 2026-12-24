import RvLift.Arx.ProgOpt
import RvLift.Arx.Tier

/-!
# A plan's instances with fewer words, checked

The lifter writes, for a region, every register and store the region leaves, because it does not know
which of them the rest of the run reads. The expansion does. `optimizeWith` rewrites the instances a plan
expands to:

* an output no link, access, public word or pin names is dropped, with the ops that only it needed and
  then the inputs that only those ops read (`Rep.gone`), instance by instance back through the run;
* an output that is one of the program's inputs is not committed again: whoever read it reads the word
  the input is linked to, or the port-read word (`Rep.input`); one that is a constant is the constant;
* equal ops of a program are one op (`simOps`);
* the condition registers, which are pinned to `1`, are fields of one word pinned once (`packTs`).

`Opt.search` finds the programs' rewritings, one per program, and `Opt.fill` writes the instances from them.
Neither is trusted. `Opt.ok` checks each program against its old one (`TOpt.ok`: once per
program, not per instance) and each instance's links and pins (`Opt.instOk`), and `optimizeWith_sound` is
what the check means: if the new instances hold of some outputs, the old ones hold of some outputs, under
which the accesses and the public words are what they are under the new.
-/

namespace RvLift.Arx

open RvLift RvLift.Isa Dsig.Compiler.Arx
open Dsig.Compiler.SlabPlan (AVal Outs Inst)

set_option autoImplicit false

/-! ## One program -/

/-- Where the value of an old output is. -/
inductive Rep where
  /-- New output `q`. -/
  | kept (q : Nat)
  /-- The old input that the output is. -/
  | input
  | konst (c : Word)
  /-- Field `j` of pack `g`. -/
  | cond (g j : Nat)
  | gone
  deriving DecidableEq, Repr, Inhabited

/-- A program's rewriting: the new program, how many of its inputs are free words (as many as the
old one's), the old linked inputs it keeps, the new register of each old one, where each old output
is, the packs (a new output and its fields), and the new registers' widths. -/
structure TOpt where
  prog : Prog 64
  np : Nat
  keep : Array Nat
  regs : Array (Option Nat)
  outs : Array Rep
  packs : Array (Nat × List (Nat × Nat))
  wd : Array Nat

instance : Inhabited TOpt := ⟨⟨⟨0, [], []⟩, 0, #[], #[], #[], #[], #[]⟩⟩

def TOpt.μ (t : TOpt) (r : Nat) : Option Nat := t.regs.getD r none

def TOpt.width (t : TOpt) (r : Nat) : Nat := t.wd.getD r 64

/-- Output `q` of the new program is register `r`. -/
def TOpt.at (t : TOpt) (q r : Nat) : Bool := t.prog.outputs[q]? == some r

def TOpt.packOk (t : TOpt) (g : Nat × List (Nat × Nat)) : Bool :=
  (t.prog.outputs[g.1]?).any (fun r => isOp t.prog.inputs t.prog.ops.toArray r (.lin 0 (packTs 0 g.2))) &&
    decide ((g.2.map (·.2)).sum ≤ 64) &&
    g.2.all fun f => decide (1 ≤ f.2) && decide (t.width f.1 ≤ f.2) && decide (f.1 < t.prog.inputs + t.prog.ops.length)

def TOpt.repOk (p : Prog 64) (t : TOpt) (o : Nat) : Rep → Bool
  | .kept q => (t.μ o).any (t.at q)
  | .input => decide (o < p.inputs)
  | .konst c => isOp p.inputs p.ops.toArray o (.lin c [])
  | .cond g j => ((t.packs[g]?).bind fun x => x.2[j]?).any fun f => t.μ o == some f.1
  | .gone => true

/-- `t` rewrites `p`, whose last `np` inputs are free words. -/
def TOpt.ok (p : Prog 64) (np : Nat) (t : TOpt) : Bool :=
  decide (np ≤ p.inputs) && t.np == np && t.prog.inputs == t.keep.size + np &&
  decide (OpsWF p.inputs p.ops) && p.outputs.all (fun o => decide (o < p.inputs + p.ops.length)) &&
  simOps t.prog.inputs t.prog.ops.toArray t.μ p.inputs p.ops &&
  (List.range p.inputs).all (fun i => (t.μ i).all fun j =>
    if i < p.inputs - np then decide (j < t.keep.size) && t.keep[j]? == some i
    else j == t.keep.size + (i - (p.inputs - np))) &&
  decide (OpsWF t.prog.inputs t.prog.ops) && (List.range t.prog.inputs).all (fun i => decide (64 ≤ t.width i)) &&
  widthsOk t.prog.inputs t.width t.prog.inputs t.prog.ops &&
  t.outs.size == p.outputs.length && (p.outputs.zip t.outs.toList).all (fun x => t.repOk p x.1 x.2) &&
  t.packs.all t.packOk

/-- What the check of one program says of any inputs `ins` of the old program, the inputs `ins'` of the
new one being those it keeps and the same free words: with `V` and `V'` the registers, old output `q`
is the new output, the input, the constant or the field that `t.outs` says. -/
theorem TOpt.ok_vals {p : Prog 64} {np : Nat} {t : TOpt} (h : t.ok p np = true) {ins ins' : List Word}
    (hl : ins.length = p.inputs) (hl' : ins'.length = t.prog.inputs)
    (hk : ∀ j i, t.keep[j]? = some i → ins'.getD j 0 = ins.getD i 0)
    (hf : ∀ j < np, ins'.getD (t.keep.size + j) 0 = ins.getD (p.inputs - np + j) 0) {q : Nat}
    (hq : q < p.outputs.length) :
    match t.outs.getD q .gone with
    | .kept q' => q' < t.prog.outputs.length ∧ (p.eval ins).getD q 0 = (t.prog.eval ins').getD q' 0
    | .input => p.outputs.getD q 0 < p.inputs ∧ (p.eval ins).getD q 0 = ins.getD (p.outputs.getD q 0) 0
    | .konst c => (p.eval ins).getD q 0 = c
    | .cond g j => ∃ x, t.packs[g]? = some x ∧ x.1 < t.prog.outputs.length ∧
        ((t.prog.eval ins').getD x.1 0 = packOnes x.2 → (p.eval ins).getD q 0 = 1)
    | .gone => True := by
  simp only [TOpt.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnp, -⟩, hin⟩, hwf⟩, hos⟩, hsim⟩, hmu⟩, hwf'⟩, hwi⟩, hwo⟩, hsz⟩, hrep⟩, hpk⟩ := h
  let V := evalOps ins p.ops
  let V' := evalOps ins' t.prog.ops
  have hv : ∀ r r', r < p.inputs + p.ops.length → t.μ r = some r' → V.getD r 0 = V'.getD r' 0 :=
    sim_vals (ops' := t.prog.ops.toArray) hwf hsim hl hl' fun i j hi hj => by
      have := hmu i (List.mem_range.2 hi)
      rw [hj, Option.all_some] at this
      split at this
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
        exact ⟨by omega, (hk j i this.2).symm⟩
      · rw [beq_iff_eq] at this
        subst this
        have := hf (i - (p.inputs - np)) (by omega)
        rw [show p.inputs - np + (i - (p.inputs - np)) = i by omega] at this
        exact ⟨by omega, this.symm⟩
  have hoq : p.outputs[q]? = some (p.outputs.getD q 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]; rfl
  have hold : (p.eval ins).getD q 0 = V.getD (p.outputs.getD q 0) 0 := by
    rw [Prog.eval, List.getD_eq_getElem?_getD, List.getElem?_map, hoq]; rfl
  have hob : p.outputs.getD q 0 < p.inputs + p.ops.length := hos _ (List.mem_of_getElem? hoq)
  have hnew : ∀ q' r, t.prog.outputs[q']? = some r → (t.prog.eval ins').getD q' 0 = V'.getD r 0 := by
    intro q' r hr
    rw [Prog.eval, List.getD_eq_getElem?_getD, List.getElem?_map, hr]; rfl
  have hqo : q < t.outs.size := by omega
  have hr : t.repOk p (p.outputs.getD q 0) (t.outs.getD q .gone) = true := by
    refine hrep (p.outputs.getD q 0, t.outs.getD q .gone) ?_
    rw [List.mem_iff_getElem?]
    refine ⟨q, ?_⟩
    rw [List.getElem?_zip_eq_some]
    exact ⟨hoq, by simp [Array.getD_eq_getD_getElem?, hqo]⟩
  rw [hold]
  generalize t.outs.getD q .gone = rep at hr
  cases rep with
  | gone => trivial
  | kept q' =>
    obtain ⟨r', hr1, hr2⟩ := (Option.any_eq_true ..).1 hr
    have hr2 := beq_iff_eq.1 hr2
    exact ⟨(List.getElem?_eq_some_iff.1 hr2).1, by rw [hnew _ _ hr2]; exact hv _ _ hob hr1⟩
  | input =>
    have hlt : p.outputs.getD q 0 < p.inputs := of_decide_eq_true hr
    obtain ⟨u, hu, -⟩ := evalOps_prefix p.ops ins
    exact ⟨hlt, by show (evalOps ins p.ops).getD _ 0 = _; rw [hu, getD_append_lt (by omega)]⟩
  | konst c =>
    exact isOp_val hr hl
  | cond g j =>
    simp only [TOpt.repOk] at hr
    obtain ⟨f, hf1, hf2⟩ := (Option.any_eq_true ..).1 hr
    obtain ⟨x, hx, hfx⟩ := Option.bind_eq_some_iff.1 hf1
    have hpo : t.packOk x = true := by
      rw [← Array.all_toList] at hpk
      exact List.all_eq_true.1 hpk x (List.mem_of_getElem? (by simpa using hx))
    simp only [TOpt.packOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpo
    obtain ⟨⟨hpo1, hsum⟩, hfs⟩ := hpo
    obtain ⟨r, hr1, hr2⟩ := (Option.any_eq_true ..).1 hpo1
    refine ⟨x, hx, (List.getElem?_eq_some_iff.1 hr1).1, fun hone => ?_⟩
    rw [hnew _ _ hr1, show V'.getD r 0 = linVal V' 0 (packTs 0 x.2) from isOp_val hr2 hl'] at hone
    have hbel := widths_vals hwf' (fun i hi => hwi i (List.mem_range.2 hi)) hwo hl'
    have hone' := pack_ones (V := V') (fun f hf => (hbel f.1 (hfs f hf).2).mono (hfs f hf).1.2)
      (fun f hf => (hfs f hf).1.1) hsum hone f (List.mem_of_getElem? hfx)
    rw [hv _ _ hob (beq_iff_eq.1 hf2)]
    exact hone'

/-! ## The instances -/

/-- A rewriting of a plan's instances: the programs with their numbers of free words, the programs'
rewritings, the new instances, and per instance where its old links' values are, for the inputs that
something still reads. -/
structure Opt where
  ts : Array (Prog 64 × Nat)
  os : Array TOpt
  insts : Array (Inst Nat)
  links : Array (Array (Option AVal))

/-- An old word as a new one; `none` when it is gone. -/
def Opt.sub (O : Opt) : AVal → Option AVal
  | .const c => some (.const c)
  | .out k q =>
    match O.insts[k]? with
    | none => none
    | some x =>
      match O.ts[x.tmpl]?, O.os[x.tmpl]? with
      | some (p, np), some t =>
        if q < p.outputs.length then
          match t.outs.getD q .gone with
          | .kept q' => some (.out k q')
          | .input =>
            let o := p.outputs.getD q 0
            if o < p.inputs - np then ((O.links[k]?).bind (·[o]?)).join
            else some (.out k (t.prog.outputs.length + (o - (p.inputs - np))))
          | .konst c => some (.const c)
          | _ => none
        else some (.out k (t.prog.outputs.length + (q - p.outputs.length)))
      | _, _ => none

def before (k : Nat) : AVal → Bool
  | .const _ => true
  | .out j _ => decide (j < k)

/-- An old pin holds when the new pins do. -/
def TOpt.pinOk (p : Prog 64) (t : TOpt) (pins : List (Nat × Word)) (x : Nat × Word) : Bool :=
  decide (x.1 < p.outputs.length) &&
    match t.outs.getD x.1 .gone with
    | .kept q => pins.contains (q, x.2)
    | .konst c => c == x.2
    | .cond g _ => x.2 == 1 && (t.packs[g]?).any fun g => pins.contains (g.1, packOnes g.2)
    | _ => false

/-- Old instance `k` is `x`: the new one is of its program's rewriting, its links are the old ones
its program keeps, and its pins imply the old pins. -/
def Opt.instOk (O : Opt) (k : Nat) (x : Inst Nat) : Bool :=
  match O.insts[k]?, O.links[k]?, O.ts[x.tmpl]?, O.os[x.tmpl]? with
  | some y, some ls, some (p, np), some t =>
    y.tmpl == x.tmpl && x.links.length == p.inputs - np && x.links.all (before k) &&
    (x.links.zip ls.toList).all (fun l => l.2.all fun v => O.sub l.1 == some v) && ls.size == x.links.length &&
    y.links.map some == t.keep.toList.map (fun i => (ls[i]?).join) && x.pins.all (t.pinOk p y.pins)
  | _, _, _, _ => false

def Opt.ok (O : Opt) (insts : List (Inst Nat)) : Bool :=
  O.ts.size == O.os.size && (O.ts.zip O.os).all (fun x => x.2.ok x.1.1 x.1.2) && O.insts.size == insts.length &&
    insts.zipIdx.all fun x => O.instOk x.2 x.1

/-- An instance holds of the program its number names in `ts`. -/
def progAt (ts : Array (Prog 64 × Nat)) : Dsig.Compiler.SlabPlan.Rel Nat :=
  fun i ins outs => ∃ t, ts[i]? = some t ∧ progRel t ins outs

/-- The rewritten programs. -/
def Opt.new (O : Opt) : Array (Prog 64 × Nat) := O.os.map fun t => (t.prog, t.np)

/-- `progRel` as an equation: the outputs are the program's on its links and free words. -/
theorem progRel_iff {t : Prog 64 × Nat} {ins : List Word} {outs : Nat → Word} :
    progRel t ins outs ↔ ins.length + t.2 = t.1.inputs ∧ (List.range t.1.outputs.length).map outs =
      t.1.eval (ins ++ (List.range t.2).map fun j => outs (t.1.outputs.length + j)) := by
  constructor
  · rintro ⟨adv, h⟩
    exact ⟨by simpa using h.1, rel_sound _ _ _ _ h⟩
  · rintro ⟨hl, h⟩
    exact ⟨_, h ▸ honest_rel t.1 _ (by simpa using hl)⟩

/-- Old instance `k`'s outputs, from the outputs of the instances before it and the new instances'. -/
def Opt.outsAt (O : Opt) (insts : List (Inst Nat)) (W' : Outs) (k : Nat) (P : Outs) : Nat → Word := fun q =>
  match insts[k]? with
  | none => 0
  | some x =>
    match O.ts[x.tmpl]?, O.os[x.tmpl]? with
    | some (p, np), some t =>
      if q < p.outputs.length then
        (p.eval (x.links.map (AVal.eval P) ++ (List.range np).map fun j => W' k (t.prog.outputs.length + j))).getD q 0
      else W' k (t.prog.outputs.length + (q - p.outputs.length))
    | _, _ => 0

/-- The outputs of the first `n` old instances. -/
def Opt.outsTo (O : Opt) (insts : List (Inst Nat)) (W' : Outs) : Nat → Outs
  | 0 => fun _ _ => 0
  | n + 1 => fun k => if k = n then O.outsAt insts W' n (O.outsTo insts W' n) else O.outsTo insts W' n k

def Opt.back (O : Opt) (insts : List (Inst Nat)) (W' : Outs) : Outs := fun k => O.outsTo insts W' (k + 1) k

section
variable {O : Opt} {insts : List (Inst Nat)} {W' : Outs}

theorem outsTo_eq : ∀ (n k : Nat), k < n → O.outsTo insts W' n k = O.back insts W' k
  | n + 1, k, h => by
    by_cases hk : k = n
    · subst hk; rfl
    · have : O.outsTo insts W' (n + 1) k = O.outsTo insts W' n k := by simp only [Opt.outsTo, hk, ite_false]
      rw [this]; exact outsTo_eq n k (by omega)

theorem eval_before {n : Nat} {v : AVal} (h : before n v = true) :
    v.eval (O.outsTo insts W' n) = v.eval (O.back insts W') := by
  cases v with
  | const c => rfl
  | out j q => exact congrFun (outsTo_eq n j (of_decide_eq_true h)) q

theorem back_eq (k : Nat) : O.back insts W' k = O.outsAt insts W' k (O.outsTo insts W' k) := by
  show O.outsTo insts W' (k + 1) k = _
  simp only [Opt.outsTo, ite_true]

/-- **The rewriting is sound.** -/
theorem Opt.ok_sound (h : O.ok insts = true)
    (hok : ∀ k (hk : k < O.insts.size), (O.insts[k]).Ok (progAt O.new) W' k) :
    (∀ k (hk : k < insts.length), (insts[k]).Ok (progAt O.ts) (O.back insts W') k) ∧
      ∀ v v', O.sub v = some v' → v.eval (O.back insts W') = v'.eval W' := by
  simp only [Opt.ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hsz, htm⟩, hlen⟩, hin⟩ := h
  have htm' : ∀ (i : Nat) p np t, O.ts[i]? = some (p, np) → O.os[i]? = some t → t.ok p np = true := by
    intro i p np t h1 h2
    rw [← Array.all_toList] at htm
    refine List.all_eq_true.1 htm ((p, np), t) ?_
    rw [List.mem_iff_getElem?]
    refine ⟨i, ?_⟩
    rw [Array.toList_zip, List.getElem?_zip_eq_some]
    exact ⟨by simpa using h1, by simpa using h2⟩
  -- one instance, from the words of the instances before it
  have key : ∀ k (hk : k < insts.length),
      (∀ v, before k v = true → ∀ v', O.sub v = some v' → v.eval (O.back insts W') = v'.eval W') →
      (insts[k]).Ok (progAt O.ts) (O.back insts W') k ∧
        ∀ q v', O.sub (.out k q) = some v' → O.back insts W' k q = v'.eval W' := by
    intro k hk ih
    have hi : O.instOk k insts[k] = true := by
      have := List.all_eq_true.1 hin (insts[k], k) (List.mem_zipIdx_iff_getElem?.2 (by simp [hk]))
      exact this
    unfold Opt.instOk at hi
    split at hi
    case h_2 => cases hi
    rename_i y ls p np t hy hls hp ht
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hi
    obtain ⟨⟨⟨⟨⟨⟨hty, hxl⟩, hbf⟩, hsub⟩, hlsz⟩, hyl⟩, hpins⟩ := hi
    have hT := htm' _ _ _ _ hp ht
    have hTnp : np ≤ p.inputs ∧ t.np = np ∧ t.prog.inputs = t.keep.size + np := by
      simp only [TOpt.ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hT
      exact ⟨hT.1.1.1.1.1.1.1.1.1.1.1.1, hT.1.1.1.1.1.1.1.1.1.1.1.2, hT.1.1.1.1.1.1.1.1.1.1.2⟩
    obtain ⟨hnp, htnp, hti⟩ := hTnp
    -- the new instance's outputs
    have hky : k < O.insts.size := by omega
    have hyk : O.insts[k] = y := by simpa [Array.getElem?_eq_getElem hky] using hy
    obtain ⟨⟨t2, ht2, hrel⟩, hpin'⟩ := hok k hky
    rw [hyk] at ht2 hrel hpin'
    have ht2' : t2 = (t.prog, np) := by
      simp only [Opt.new, Array.getElem?_map, hty, ht, Option.map_some, htnp, Option.some.injEq] at ht2
      exact ht2.symm
    subst ht2'
    obtain ⟨hl', hev⟩ := progRel_iff.1 hrel
    let free := (List.range np).map fun j => W' k (t.prog.outputs.length + j)
    let ins := (insts[k]).links.map (AVal.eval (O.back insts W')) ++ free
    let ins' := y.links.map (AVal.eval W') ++ free
    have hinl : ins.length = p.inputs := by simp only [ins, free, List.length_append, List.length_map, List.length_range]; omega
    have hinl' : ins'.length = t.prog.inputs := by
      simp only [ins', free, List.length_append, List.length_map, List.length_range]; simpa using hl'
    have hyll : y.links.length = t.keep.size := by
      have := congrArg List.length hyl; simpa using this
    have hW : ∀ q < t.prog.outputs.length, W' k q = (t.prog.eval ins').getD q 0 := by
      intro q hq
      have := congrArg (·.getD q 0) hev
      simpa only [getD_range_map hq] using this
    -- a link the new instance has a word for
    have hlink : ∀ i v, (ls[i]?).join = some v → i < (insts[k]).links.length ∧ ins.getD i 0 = v.eval W' := by
      intro i v hv
      have ho : ls[i]? = some (some v) := by
        cases h : ls[i]? with
        | none => rw [h] at hv; cases hv
        | some o => rw [h] at hv; exact congrArg some hv
      have hil : i < (insts[k]).links.length := by
        have := (Array.getElem?_eq_some_iff.1 ho).1; omega
      refine ⟨hil, ?_⟩
      have hz := hsub ((insts[k]).links[i], some v) (List.mem_iff_getElem?.2 ⟨i, by
        rw [List.getElem?_zip_eq_some]
        exact ⟨List.getElem?_eq_getElem hil, by simpa using ho⟩⟩)
      simp only [Option.all_some, beq_iff_eq] at hz
      have hb : before k (insts[k]).links[i] = true := hbf _ (List.getElem_mem hil)
      have he := ih _ hb _ hz
      simp only [ins]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hil), List.getElem?_map,
        List.getElem?_eq_getElem hil]
      exact he
    have hkeep : ∀ j i, t.keep[j]? = some i → ins'.getD j 0 = ins.getD i 0 := by
      intro j i hj
      have hjl : j < y.links.length := by have := (Array.getElem?_eq_some_iff.1 hj).1; omega
      have h1 := congrArg (·[j]?) hyl
      simp only [List.getElem?_map, List.getElem?_eq_getElem hjl, Option.map_some, Array.getElem?_toList, hj,
        Option.some.injEq] at h1
      rw [(hlink i _ h1.symm).2]
      simp only [ins']
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hjl), List.getElem?_map,
        List.getElem?_eq_getElem hjl]
      rfl
    have hfree : ∀ j < np, ins'.getD (t.keep.size + j) 0 = ins.getD (p.inputs - np + j) 0 := by
      intro j hj
      simp only [ins, ins']
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map]
      rw [show t.keep.size + j - y.links.length = j by omega, show p.inputs - np + j - (insts[k]).links.length = j by omega]
    have hback : ∀ q, O.back insts W' k q = if q < p.outputs.length then (p.eval ins).getD q 0
        else W' k (t.prog.outputs.length + (q - p.outputs.length)) := by
      intro q
      rw [back_eq]
      unfold Opt.outsAt
      simp only [List.getElem?_eq_getElem hk, hp, ht]
      have : (insts[k]).links.map (AVal.eval (O.outsTo insts W' k)) = (insts[k]).links.map (AVal.eval (O.back insts W')) :=
        List.map_congr_left fun v hv => eval_before (hbf v hv)
      rw [this]
    have hvals := fun q hq => TOpt.ok_vals hT hinl hinl' hkeep hfree (q := q) hq
    refine ⟨⟨⟨(p, np), hp, progRel_iff.2 ⟨by simp only [List.length_map]; omega, ?_⟩⟩, fun x hx => ?_⟩, fun q v' hv => ?_⟩
    · have hports : (List.range np).map (fun j => O.back insts W' k (p.outputs.length + j)) = free :=
        List.map_congr_left fun j _ => by
          rw [hback, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      simp only
      rw [hports]
      apply List.ext_getElem
      · simp [Prog.eval]
      · intro q h1 h2
        simp only [List.length_map, List.length_range] at h1
        simp only [List.getElem_map, List.getElem_range]
        rw [hback, ite_eq_left h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl
    · have hx' := hpins x hx
      simp only [TOpt.pinOk, Bool.and_eq_true, decide_eq_true_eq] at hx'
      obtain ⟨hq, hx'⟩ := hx'
      have hv := hvals x.1 hq
      rw [hback, ite_eq_left hq]
      generalize t.outs.getD x.1 .gone = rep at hv hx'
      cases rep with
      | gone => cases hx'
      | input => cases hx'
      | konst c => rw [hv]; exact beq_iff_eq.1 hx'
      | kept q' => rw [hv.2, ← hW _ hv.1]; exact hpin' (q', x.2) (List.contains_iff_mem.1 hx')
      | cond g j =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hx'
        obtain ⟨g', hg, hg1, hg2⟩ := hv
        rw [hg, Option.any_some] at hx'
        rw [hx'.1]
        exact hg2 (by rw [← hW _ hg1]; exact hpin' _ (List.contains_iff_mem.1 hx'.2))
    · rw [hback]
      simp only [Opt.sub, hy, hty, hp, ht] at hv
      split at hv
      · rename_i hq
        have hvq := hvals q hq
        rw [ite_eq_left hq]
        generalize t.outs.getD q .gone = rep at hv hvq
        cases rep with
        | gone => cases hv
        | cond => cases hv
        | konst c => simp only [Option.some.injEq] at hv; subst hv; exact hvq
        | kept q' => simp only [Option.some.injEq] at hv; subst hv; rw [hvq.2]; exact (hW _ hvq.1).symm
        | input =>
          dsimp only at hv hvq
          rw [hvq.2]
          split at hv
          · rw [hls] at hv
            exact (hlink _ _ hv).2
          · rename_i ho
            simp only [Option.some.injEq] at hv; subst hv
            have := hfree (p.outputs.getD q 0 - (p.inputs - np)) (by omega)
            rw [show p.inputs - np + (p.outputs.getD q 0 - (p.inputs - np)) = p.outputs.getD q 0 by omega] at this
            rw [← this]
            simp only [ins', AVal.eval]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
            simp only [List.length_map, free]
            rw [show t.keep.size + (p.outputs.getD q 0 - (p.inputs - np)) - y.links.length = p.outputs.getD q 0 - (p.inputs - np) by omega,
              List.getElem?_map, List.getElem?_range (by omega)]
            rfl
      · rename_i hq
        rw [ite_eq_right hq]
        simp only [Option.some.injEq] at hv; subst hv; rfl
  have all : ∀ k, ∀ q v', O.sub (.out k q) = some v' → O.back insts W' k q = v'.eval W' := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro q v' hv
      by_cases hk : k < insts.length
      · refine (key k hk fun v hb v'' hv'' => ?_).2 q v' hv
        cases v with
        | const c => simp only [Opt.sub, Option.some.injEq] at hv''; subst hv''; rfl
        | out j r => exact ih j (of_decide_eq_true hb) r v'' hv''
      · simp only [Opt.sub, Array.getElem?_eq_none (show O.insts.size ≤ k by omega)] at hv
        cases hv
  have allv : ∀ v v', O.sub v = some v' → v.eval (O.back insts W') = v'.eval W' := by
    intro v v' hv
    cases v with
    | const c => simp only [Opt.sub, Option.some.injEq] at hv; subst hv; rfl
    | out k q => exact all k q v' hv
  exact ⟨fun k hk => (key k hk fun v _ v' hv => allv v v' hv).1, allv⟩

end

/-! ## Writing the rewriting -/

instance : Inhabited AOp := ⟨.lin 0 []⟩
instance : Inhabited (Prog 64) := ⟨⟨0, [], []⟩⟩
instance : Inhabited (Inst Nat) := ⟨⟨0, [], []⟩⟩

/-- The registers of `p` that the registers marked in `live` need, themselves included. The two ops of a
product are one row of the multiplier: either needs both. -/
def liveRegs (p : Prog 64) (live : Array Bool) : Array Bool := Id.run do
  let ops := p.ops.toArray
  let mut live := live
  for m in [0:ops.size] do
    let n := ops.size - 1 - m
    let r := p.inputs + n
    let pair := match ops[n]!, (if n == 0 then none else ops[n - 1]?) with
      | .mulhi .., some (.mul ..) => live[r - 1]!
      | _, _ => false
    let pair' := match ops[n]!, ops[n + 1]? with
      | .mul .., some (.mulhi ..) => live[r + 1]!
      | _, _ => false
    if live[r]! || pair || pair' then
      live := live.set! r true
      match ops[n]! with
      | .add i j | .mul i j | .mulhi i j | .sub i j | .ltu i j => live := (live.set! i true).set! j true
      | .addc i _ | .copy i | .andc i _ | .sar i _ => live := live.set! i true
      | .andx i j k => live := ((live.set! i true).set! j true).set! k true
      | .lin _ ts => for t in ts do live := live.set! t.1 true
  return live

def constAt (p : Prog 64) (ops : Array AOp) (o : Nat) : Option Word :=
  if o < p.inputs then none else match ops[o - p.inputs]? with
    | some (.lin c []) => some c
    | _ => none

/-- A bound on the width of an op's value that `widthOp` accepts. -/
def widthBound (wd : Array Nat) : AOp → Nat
  | .ltu .. => 1
  | .lin c ts => min 64 (ts.foldl (fun n t => max n (shWidth t.2 (wd.getD t.1 64))) (if c == 0 then 0 else Nat.log2 c.toNat + 1))
  | .andc i c => min (wd.getD i 64) (if c == 0 then 0 else Nat.log2 c.toNat + 1)
  | _ => 64

/-- The rewriting of one program, of whose outputs `live` are read and `pinned` are pinned to `1`:
the live ops in order, each distinct one once, then one word per pack. -/
def shrink (p : Prog 64) (np : Nat) (live pinned : Array Bool) : TOpt := Id.run do
  let ops := p.ops.toArray
  let outs := p.outputs.toArray
  let nl := p.inputs - np
  let mut root := Array.replicate (p.inputs + ops.size) false
  for q in [0:outs.size] do
    let o := outs[q]!
    if pinned[q]! || (live[q]! && o ≥ p.inputs && (constAt p ops o).isNone) then root := root.set! o true
  let need := liveRegs p root
  let mut keep : Array Nat := #[]
  let mut μ : Array (Option Nat) := Array.replicate (p.inputs + ops.size) none
  for i in [0:nl] do
    if need[i]! then
      μ := μ.set! i (some keep.size)
      keep := keep.push i
  for j in [0:np] do μ := μ.set! (nl + j) (some (keep.size + j))
  let nin := keep.size + np
  let mut new : Array AOp := #[]
  let mut wd : Array Nat := Array.replicate nin 64
  let mut memo : Std.HashMap AOp Nat := {}
  for n in [0:ops.size] do
    let r := p.inputs + n
    if need[r]! then
      match ops[n]! with
      | .lin 0 [(i, .id)] => μ := μ.set! r μ[i]!
      | op =>
        if let some op' := renOp (fun i => μ.getD i none) op then
          match memo[op']? with
          | some r' => μ := μ.set! r (some r')
          | none =>
            memo := memo.insert op' (nin + new.size)
            μ := μ.set! r (some (nin + new.size))
            wd := wd.push (widthBound wd op')
            new := new.push op'
  let mut out' : Array Nat := #[]
  let mut reps : Array Rep := #[]
  let mut packs : Array (List (Nat × Nat)) := #[]
  let mut used := 64
  for q in [0:outs.size] do
    let o := outs[q]!
    let r' := (μ[o]!).getD 0
    let kept (out' : Array Nat) : Array Nat × Rep := match out'.idxOf? r' with
      | some i => (out', .kept i)
      | none => (out'.push r', .kept out'.size)
    if let some c := constAt p ops o then reps := reps.push (.konst c)
    else if o < p.inputs then reps := reps.push .input
    else if live[q]! || (pinned[q]! && wd[r']! > 32) then
      let (a, rep) := kept out'
      out' := a
      reps := reps.push rep
    else if pinned[q]! then
      let n := max 1 wd[r']!
      if used + n > 64 then
        packs := packs.push []
        used := 0
      let g := packs.size - 1
      reps := reps.push (.cond g (packs[g]!).length)
      packs := packs.modify g (· ++ [(r', n)])
      used := used + n
    else reps := reps.push .gone
  let mut named : Array (Nat × List (Nat × Nat)) := #[]
  for fs in packs do
    named := named.push (out'.size, fs)
    out' := out'.push (nin + new.size)
    new := new.push (.lin 0 (packTs 0 fs))
    wd := wd.push 64
  return ⟨⟨nin, new.toList, out'.toList⟩, np, keep, μ, reps, named, wd⟩

/-- The programs' rewritings, searched for: which outputs are read is found from the words `roots` and the
pins back through the instances' links until nothing changes, over all instances of a program together. -/
def Opt.search (ts : Array (Prog 64 × Nat)) (insts : Array (Inst Nat)) (roots : List AVal) : Array TOpt := Id.run do
  let opsOf := ts.map (·.1.ops.toArray)
  let outsOf := ts.map (·.1.outputs.toArray)
  -- a word as the one it is a copy of
  let look (links : Array (Array AVal)) : AVal → AVal
    | .const c => .const c
    | .out k q =>
      let i := insts[k]!.tmpl
      let (p, np) := ts[i]!
      let outs := outsOf[i]!
      if q < outs.size then
        let o := outs[q]!
        let nl := p.inputs - np
        if o < nl then links[k]![o]!
        else if o < p.inputs then .out k (outs.size + (o - nl))
        else match constAt p opsOf[i]! o with
          | some c => .const c
          | none => .out k q
      else .out k q
  let mut src : Array (Array AVal) := Array.emptyWithCapacity insts.size
  for x in insts do
    let ls := x.links.toArray.map (look src)
    src := src.push ls
  let mut live := ts.map fun t => Array.replicate t.1.outputs.length false
  let mut pinned := live
  for x in insts do
    for (q, v) in x.pins do
      if v == 1 then pinned := pinned.modify x.tmpl (·.set! q true)
  let mark (live : Array (Array Bool)) (v : AVal) : Array (Array Bool) := match v with
    | .out k q => live.modify insts[k]!.tmpl fun a => if q < a.size then a.set! q true else a
    | .const _ => live
  for v in roots do live := mark live (look src v)
  -- the inputs each program needs for the outputs that were live when it was last looked at
  let mut need : Array (Option (Array Bool × Array Nat)) := ts.map fun _ => none
  for _ in [0:ts.size * 64 + 64] do
    let before := live
    for m in [0:insts.size] do
      let k := insts.size - 1 - m
      let i := insts[k]!.tmpl
      unless need[i]!.any (·.1 == live[i]!) do
        let (p, np) := ts[i]!
        let mut root := Array.replicate (p.inputs + p.ops.length) false
        for (o, q) in p.outputs.zipIdx do
          if live[i]![q]! || pinned[i]![q]! then root := root.set! o true
        let l := liveRegs p root
        need := need.set! i (some (live[i]!, (Array.range (p.inputs - np)).filter (l[·]!)))
      if let some (_, is) := need[i]! then
        for q in is do live := mark live src[k]![q]!
    if before == live then break
  return (Array.range ts.size).map fun i => shrink ts[i]!.1 ts[i]!.2 live[i]! pinned[i]!

/-- The instances under the programs' rewritings `os`: one pass, each instance from those before it. -/
def Opt.fill (ts : Array (Prog 64 × Nat)) (os : Array TOpt) (insts : List (Inst Nat)) : Opt := Id.run do
  let pins := os.map fun t => (t.packs.toList.map fun g => (g.1, packOnes g.2))
  let mut O : Opt := ⟨ts, os, #[], #[]⟩
  for x in insts do
    let ls := x.links.toArray.map O.sub
    let t := os.getD x.tmpl default
    let own := x.pins.filterMap fun (q, v) => match t.outs.getD q .gone with
      | .kept q' => some (q', v)
      | _ => none
    O := { O with
      insts := O.insts.push ⟨x.tmpl, t.keep.toList.map fun i => ((ls[i]?).join).getD (.const 0), pins.getD x.tmpl [] ++ own⟩
      links := O.links.push ls }
  return O

def Opt.subAcc (O : Opt) (x : AAcc) : Option AAcc :=
  (O.sub x.key).bind fun a => (O.sub x.rd).bind fun b => (O.sub x.wr).map fun c => ⟨a, b, c⟩

/-- **The instances with fewer words**, given the programs' rewritings `os`: the programs, the instances,
and the accesses and public words named under them; `none` when `os` does not check. Nothing is searched
for, and `os` is not trusted. -/
def optimizeWith (os : Array TOpt) (ts : Array (Prog 64 × Nat)) (insts : List (Inst Nat)) (acc : List AAcc) (out : List AVal) :
    Option (Array (Prog 64 × Nat) × List (Inst Nat) × List AAcc × List AVal) :=
  let O := { Opt.fill ts os insts with ts := ts }
  if O.ok insts then
    (acc.mapM O.subAcc).bind fun acc' => (out.mapM O.sub).map fun out' => (O.new, O.insts.toList, acc', out')
  else none

theorem mapM_eval {α β γ : Type} {f : α → Option β} {g : α → γ} {g' : β → γ} (h : ∀ a b, f a = some b → g a = g' b) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → l.map g = l'.map g'
  | [], l', hm => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm; subst hm; rfl
  | a :: l, l', hm => by
    rw [List.mapM_cons] at hm
    obtain ⟨b, hb, hm⟩ := Option.bind_eq_some_iff.1 hm
    obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.1 hm
    simp only [Option.pure_def, Option.some.injEq] at hm; subst hm
    rw [List.map_cons, List.map_cons, h a b hb, mapM_eval h l bs hbs]

/-- **What the smaller instances prove, the old ones prove**, with the same accesses and public words. -/
theorem optimizeWith_sound {os : Array TOpt} {ts ts' : Array (Prog 64 × Nat)} {insts insts' : List (Inst Nat)} {acc acc' : List AAcc}
    {out out' : List AVal} (h : optimizeWith os ts insts acc out = some (ts', insts', acc', out')) {W' : Outs}
    (hok : ∀ k (hk : k < insts'.length), (insts'[k]).Ok (progAt ts') W' k) :
    ∃ W : Outs, (∀ k (hk : k < insts.length), (insts[k]).Ok (progAt ts) W k) ∧
      acc.map (AAcc.eval W) = acc'.map (AAcc.eval W') ∧ out.map (AVal.eval W) = out'.map (AVal.eval W') := by
  unfold optimizeWith at h
  dsimp only at h
  split at h
  case isFalse => cases h
  rename_i hO
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o, ho, h⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := Opt.ok_sound (W' := W') hO fun k hk => by
    have := hok k (by simpa using hk)
    rwa [Array.getElem_toList] at this
  refine ⟨_, h1, mapM_eval (fun x y hxy => ?_) _ _ ha, mapM_eval h2 _ _ ho⟩
  obtain ⟨b1, e1, hxy⟩ := Option.bind_eq_some_iff.1 hxy
  obtain ⟨b2, e2, hxy⟩ := Option.bind_eq_some_iff.1 hxy
  obtain ⟨b3, e3, rfl⟩ := Option.map_eq_some_iff.1 hxy
  simp only [AAcc.eval, h2 _ _ e1, h2 _ _ e2, h2 _ _ e3]

#assert_std_axioms TOpt.ok_vals progRel_iff Opt.ok_sound optimizeWith_sound

end RvLift.Arx
