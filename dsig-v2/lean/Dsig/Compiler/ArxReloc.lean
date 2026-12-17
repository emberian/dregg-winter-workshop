import Dsig.Compiler.Arx

/-!
# `Dsig.Compiler.ArxReloc` — composing `Arx` programs from relocated blocks

A hash compression written as an `Arx.Prog` is a few small blocks (a schedule step, a round)
repeated with their input registers renamed. `relocate ins n ops` places a block written against
registers `0 .. ins.length - 1` (its inputs) and its own outputs after `n` existing registers,
reading input `r` from register `ins[r]`. `evalOps_relocate`: the relocated block appends exactly
what the block computes on the registers it reads. `relocate_wf`, `adviceCount_relocate`: the
relocated block is well formed and takes as many advice words as the block.
-/

namespace Dsig.Compiler.Arx

set_option autoImplicit false

variable {w : Nat}

theorem evalOps_append : ∀ (a b : List (Op w)) (vs : List (BitVec w)),
    evalOps vs (a ++ b) = evalOps (evalOps vs a) b
  | [], _, _ => rfl
  | _ :: a, b, _ => evalOps_append a b _

theorem evalOps_length : ∀ (ops : List (Op w)) (vs : List (BitVec w)),
    (evalOps vs ops).length = vs.length + ops.length
  | [], _ => by simp [evalOps]
  | _ :: ops, vs => by
    simp only [evalOps, evalOps_length ops, List.length_append, List.length_cons, List.length_nil]
    omega

theorem evalOps_prefix : ∀ (ops : List (Op w)) (vs : List (BitVec w)),
    ∃ t, evalOps vs ops = vs ++ t ∧ t.length = ops.length
  | [], vs => ⟨[], by simp [evalOps]⟩
  | op :: ops, vs => by
    obtain ⟨t, ht, hl⟩ := evalOps_prefix ops (vs ++ [evalOp vs op])
    exact ⟨evalOp vs op :: t, by simp [evalOps, ht], by simp [hl]⟩

theorem getD_append_lt {vs t : List (BitVec w)} {i : Nat} (h : i < vs.length) :
    (vs ++ t).getD i 0 = vs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_len (vs t : List (BitVec w)) (i : Nat) :
    (vs ++ t).getD (vs.length + i) 0 = t.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp

theorem getD_drop (L : List (BitVec w)) (k i : Nat) : (L.drop k).getD i 0 = L.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem OpsWF.append : ∀ {n : Nat} {a b : List (Op w)}, OpsWF n a → OpsWF (n + a.length) b →
    OpsWF n (a ++ b)
  | _, [], _, _, hb => by simpa using hb
  | _, _ :: _, _, ha, hb =>
    ⟨ha.1, OpsWF.append ha.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)⟩

theorem Op.WF.mono {n m : Nat} (h : n ≤ m) : ∀ {op : Op w}, op.WF n → op.WF m
  | .add _ _, ⟨h1, h2⟩ => ⟨by omega, by omega⟩
  | .addc _ _, h1 => by simp only [Op.WF] at h1 ⊢; omega
  | .lin _ _, h1 => fun t ht => ⟨by have := (h1 t ht).1; omega, (h1 t ht).2⟩
  | .andx _ _ _, ⟨h1, h2, h3⟩ => ⟨by omega, by omega, by omega⟩
  | .mul _ _, ⟨h1, h2⟩ => ⟨by omega, by omega⟩
  | .mulhi _ _, ⟨h1, h2⟩ => ⟨by omega, by omega⟩
  | .copy _, h1 => by simp only [Op.WF] at h1 ⊢; omega
  | .sub _ _, ⟨h1, h2⟩ => ⟨by omega, by omega⟩
  | .ltu _ _, ⟨h1, h2⟩ => ⟨by omega, by omega⟩
  | .andc _ _, h1 => by simp only [Op.WF] at h1 ⊢; omega
  | .sar _ _, ⟨h1, h2⟩ => ⟨by omega, h2⟩

/-- Ops that each read only registers below `n` form a well-formed list after `n` registers. -/
theorem OpsWF.of_forall {n : Nat} : ∀ (ops : List (Op w)) (m : Nat), n ≤ m →
    (∀ op ∈ ops, op.WF n) → OpsWF m ops
  | [], _, _, _ => trivial
  | o :: os, m, hm, h =>
    ⟨Op.WF.mono hm (h o (List.mem_cons_self ..)),
      OpsWF.of_forall os (m + 1) (by omega) (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))⟩

/-! ## Relocating blocks -/

/-- Register `r` of a block placed after `n` registers with inputs `ins`. -/
def relocReg (ins : List Nat) (n r : Nat) : Nat := if r < ins.length then ins.getD r 0 else n + (r - ins.length)

def Op.reloc (f : Nat → Nat) : Op w → Op w
  | .add i j => .add (f i) (f j)
  | .addc i c => .addc (f i) c
  | .lin c ts => .lin c (ts.map fun t => (f t.1, t.2))
  | .andx i j k => .andx (f i) (f j) (f k)
  | .mul i j => .mul (f i) (f j)
  | .mulhi i j => .mulhi (f i) (f j)
  | .copy i => .copy (f i)
  | .sub i j => .sub (f i) (f j)
  | .ltu i j => .ltu (f i) (f j)
  | .andc i c => .andc (f i) c
  | .sar i k => .sar (f i) k

def relocate (ins : List Nat) (n : Nat) (ops : List (Op w)) : List (Op w) :=
  ops.map (Op.reloc (relocReg ins n))

theorem relocReg_getD {ins : List Nat} {vs out : List (BitVec w)} (hn : ∀ i ∈ ins, i < vs.length)
    {r : Nat} (_hr : r < ins.length + out.length) :
    (vs ++ out).getD (relocReg ins vs.length r) 0 = (ins.map (fun i => vs.getD i 0) ++ out).getD r 0 := by
  simp only [relocReg, List.getD_eq_getElem?_getD]
  by_cases h : r < ins.length
  · simp only [h, ↓reduceIte]
    have hlt : ins[r] < vs.length := hn _ (List.getElem_mem h)
    simp only [List.getElem?_eq_getElem h, Option.getD_some]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left (by simpa using h)]
    simp [h]
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map]
    congr 2
    omega

theorem linVal_reloc {ins : List Nat} {vs out : List (BitVec w)} (hn : ∀ i ∈ ins, i < vs.length)
    (c : BitVec w) (ts : List (Nat × Sh)) (h : ∀ t ∈ ts, t.1 < ins.length + out.length) :
    linVal (vs ++ out) c (ts.map fun t => (relocReg ins vs.length t.1, t.2)) =
      linVal (ins.map (fun i => vs.getD i 0) ++ out) c ts := by
  simp only [linVal, List.foldl_map]
  suffices ∀ (ts : List (Nat × Sh)) (acc : BitVec w), (∀ t ∈ ts, t.1 < ins.length + out.length) →
      ts.foldl (fun a t => a ^^^ t.2.eval ((vs ++ out).getD (relocReg ins vs.length t.1) 0)) acc =
        ts.foldl (fun a t => a ^^^ t.2.eval ((ins.map (fun i => vs.getD i 0) ++ out).getD t.1 0)) acc from
    this ts _ h
  intro ts
  induction ts with
  | nil => intro _ _; rfl
  | cons t ts ih =>
    intro acc h
    simp only [List.foldl_cons]
    rw [relocReg_getD hn (h t (List.mem_cons_self ..))]
    exact ih _ (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))

theorem evalOp_reloc {ins : List Nat} {vs out : List (BitVec w)} (hn : ∀ i ∈ ins, i < vs.length)
    {op : Op w} (hwf : op.WF (ins.length + out.length)) :
    evalOp (vs ++ out) (op.reloc (relocReg ins vs.length)) =
      evalOp (ins.map (fun i => vs.getD i 0) ++ out) op := by
  cases op with
  | add i j => simp only [Op.reloc, evalOp, relocReg_getD hn hwf.1, relocReg_getD hn hwf.2]
  | addc i c => simp only [Op.reloc, evalOp, relocReg_getD hn hwf]
  | lin c ts =>
    simp only [Op.reloc, evalOp]
    exact linVal_reloc hn c ts (fun t ht => (hwf t ht).1)
  | andx i j k =>
    simp only [Op.reloc, evalOp, relocReg_getD hn hwf.1, relocReg_getD hn hwf.2.1,
      relocReg_getD hn hwf.2.2]
  | mul i j => simp only [Op.reloc, evalOp, relocReg_getD hn hwf.1, relocReg_getD hn hwf.2]
  | mulhi i j => simp only [Op.reloc, evalOp, relocReg_getD hn hwf.1, relocReg_getD hn hwf.2]
  | copy i => simp only [Op.reloc, evalOp, relocReg_getD hn hwf]
  | sub i j => simp only [Op.reloc, evalOp, relocReg_getD hn hwf.1, relocReg_getD hn hwf.2]
  | ltu i j => simp only [Op.reloc, evalOp, relocReg_getD hn hwf.1, relocReg_getD hn hwf.2]
  | andc i c => simp only [Op.reloc, evalOp, relocReg_getD hn hwf]
  | sar i k => simp only [Op.reloc, evalOp, relocReg_getD hn hwf.1]

/-- **Relocation.** A block placed after `vs` appends exactly what it computes on its inputs. -/
theorem evalOps_relocate {ins : List Nat} {vs : List (BitVec w)} (hn : ∀ i ∈ ins, i < vs.length) :
    ∀ (ops : List (Op w)) (out : List (BitVec w)), OpsWF (ins.length + out.length) ops →
    evalOps (vs ++ out) (relocate ins vs.length ops) =
      vs ++ (evalOps (ins.map (fun i => vs.getD i 0) ++ out) ops).drop ins.length
  | [], out, _ => by simp [evalOps, relocate]
  | op :: ops, out, hwf => by
    simp only [relocate, List.map_cons, evalOps]
    rw [evalOp_reloc hn hwf.1]
    have := evalOps_relocate hn ops (out ++ [evalOp (ins.map (fun i => vs.getD i 0) ++ out) op])
      (by simpa [Nat.add_assoc] using hwf.2)
    simp only [relocate] at this
    rw [List.append_assoc vs out, this]
    simp only [List.append_assoc]

theorem relocate_wf {ins : List Nat} {n : Nat} (hn : ∀ i ∈ ins, i < n) :
    ∀ (ops : List (Op w)) (m : Nat), OpsWF (ins.length + m) ops → OpsWF (n + m) (relocate ins n ops)
  | [], _, _ => trivial
  | op :: ops, m, hwf => by
    refine ⟨?_, by
      simpa [relocate, Nat.add_assoc] using
        relocate_wf hn ops (m + 1) (by simpa [Nat.add_assoc] using hwf.2)⟩
    have key : ∀ r, r < ins.length + m → relocReg ins n r < n + m := by
      intro r hr
      simp only [relocReg]
      split
      · rename_i h
        have hm : ins.getD r 0 ∈ ins := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
        have := hn _ hm; omega
      · omega
    have h1 := hwf.1
    cases op with
    | add i j => exact ⟨key i h1.1, key j h1.2⟩
    | addc i c => exact key i h1
    | lin c ts =>
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      exact ⟨key _ (h1 t' ht').1, (h1 t' ht').2⟩
    | andx i j k => exact ⟨key i h1.1, key j h1.2.1, key k h1.2.2⟩
    | mul i j => exact ⟨key i h1.1, key j h1.2⟩
    | mulhi i j => exact ⟨key i h1.1, key j h1.2⟩
    | copy i => exact key i h1
    | sub i j => exact ⟨key i h1.1, key j h1.2⟩
    | ltu i j => exact ⟨key i h1.1, key j h1.2⟩
    | andc i c => exact key i h1
    | sar i k => exact ⟨key i h1.1, h1.2⟩

/-! ## Ops that read only earlier registers -/

theorem linVal_append {vs t : List (BitVec w)} (c : BitVec w) :
    ∀ (ts : List (Nat × Sh)), (∀ x ∈ ts, x.1 < vs.length) → linVal (vs ++ t) c ts = linVal vs c ts := by
  intro ts h
  simp only [linVal]
  suffices ∀ (ts : List (Nat × Sh)) (acc : BitVec w), (∀ x ∈ ts, x.1 < vs.length) →
      ts.foldl (fun a x => a ^^^ x.2.eval ((vs ++ t).getD x.1 0)) acc =
        ts.foldl (fun a x => a ^^^ x.2.eval (vs.getD x.1 0)) acc from this ts _ h
  intro ts
  induction ts with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro acc h
    simp only [List.foldl_cons]
    rw [getD_append_lt (h x (List.mem_cons_self ..))]
    exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem evalOp_append {vs t : List (BitVec w)} {op : Op w} (h : op.WF vs.length) :
    evalOp (vs ++ t) op = evalOp vs op := by
  cases op with
  | add a b => simp only [evalOp, getD_append_lt h.1, getD_append_lt h.2]
  | addc a c => simp only [evalOp, getD_append_lt h]
  | lin c ts => exact linVal_append c ts (fun x hx => (h x hx).1)
  | andx a b c =>
    simp only [evalOp, getD_append_lt h.1, getD_append_lt h.2.1, getD_append_lt h.2.2]
  | mul a b => simp only [evalOp, getD_append_lt h.1, getD_append_lt h.2]
  | mulhi a b => simp only [evalOp, getD_append_lt h.1, getD_append_lt h.2]
  | copy a => simp only [evalOp, getD_append_lt h]
  | sub a b => simp only [evalOp, getD_append_lt h.1, getD_append_lt h.2]
  | ltu a b => simp only [evalOp, getD_append_lt h.1, getD_append_lt h.2]
  | andc a c => simp only [evalOp, getD_append_lt h]
  | sar a k => simp only [evalOp, getD_append_lt h.1]

/-- Ops that only read registers below `vs.length` evaluate independently. -/
theorem evalOps_local (vs : List (BitVec w)) : ∀ (ops : List (Op w)) (t : List (BitVec w)),
    (∀ op ∈ ops, op.WF vs.length) → evalOps (vs ++ t) ops = vs ++ t ++ ops.map (evalOp vs)
  | [], t, _ => by simp [evalOps]
  | o :: os, t, h => by
    simp only [evalOps, List.map_cons]
    rw [evalOp_append (h o (List.mem_cons_self ..)), List.append_assoc,
      evalOps_local vs os (t ++ [evalOp vs o]) (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    simp

/-! ## Advice counts -/

/-- Advised ops in a list. -/
def adviceCount (ops : List (Op w)) : Nat := (ops.filter fun op => op.advised).length

theorem adviceCount_append (a b : List (Op w)) : adviceCount (a ++ b) = adviceCount a + adviceCount b := by
  simp [adviceCount, List.filter_append]

theorem Op.advised_reloc (f : Nat → Nat) (op : Op w) : (op.reloc f).advised = op.advised := by
  cases op <;> rfl

theorem adviceCount_relocate (ins : List Nat) (n : Nat) (ops : List (Op w)) :
    adviceCount (relocate ins n ops) = adviceCount ops := by
  simp only [adviceCount, relocate, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro op _
  simp [Function.comp, Op.advised_reloc]

theorem Prog.adviceWords_eq (p : Prog w) : p.adviceWords = adviceCount p.ops := rfl

end Dsig.Compiler.Arx
