import Dsig.Curves.Limbs

/-!
# `Dsig.Curves.WordProg` — straight-line 64-bit word programs, compiled to `SLBC`

The 64-bit counterpart of `FieldProg`: registers are single witness words, instructions add
modulo `2^64`, XOR shifted and rotated registers, compute `(a ∧ b) ⊕ c`, or load a constant.
`compile` lays each instruction out as one or two rows; `compile_sound` says every register holds
the value `evalProg` computes, on every trace satisfying the compiled piece. SHA-512 (`Sha512`) is
a program of this kind.
-/

namespace Dsig.Curves.WordProg

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Curves

set_option autoImplicit false

abbrev W64 := BitVec 64

inductive WOp where
  /-- `r_i + r_j mod 2^64`. -/
  | add (i j : Nat)
  /-- `r_i + c mod 2^64`. -/
  | addc (i : Nat) (c : W64)
  /-- XOR of shifted and rotated registers. -/
  | lin (ts : List (Nat × SlabShiftOp))
  /-- `(r_i ∧ r_j) ⊕ r_k`. -/
  | andx (i j k : Nat)
  deriving DecidableEq, Repr, Inhabited

def termsLin (regs : List Nat) (ts : List (Nat × SlabShiftOp)) : SlabLin :=
  ⟨0#64, ts.map fun t => (regs.getD t.1 0, t.2)⟩

def linVal (vs : List W64) (ts : List (Nat × SlabShiftOp)) : W64 :=
  ts.foldl (fun acc t => acc ^^^ t.2.eval (vs.getD t.1 0)) 0#64

def opWords : WOp → Nat
  | .add .. | .addc .. => 2
  | .lin _ | .andx .. => 1

def opOut (base : Nat) : WOp → Nat
  | .add .. | .addc .. => base + 1
  | .lin _ | .andx .. => base

def addPiece (x y : SlabLin) (base : Nat) : Piece :=
  ⟨[carryRow x y SlabLin.zero base,
    SlabAndRow.eqLin (SlabLin.word (base + 1)) (sumLin x y SlabLin.zero base)], [],
   [(base, .carry x y SlabLin.zero), (base + 1, .lin (sumLin x y SlabLin.zero base))]⟩

def opPiece (regs : List Nat) (base : Nat) : WOp → Piece
  | .add i j => addPiece (SlabLin.word (regs.getD i 0)) (SlabLin.word (regs.getD j 0)) base
  | .addc i c => addPiece (SlabLin.word (regs.getD i 0)) (SlabLin.const c) base
  | .lin ts => ⟨[SlabAndRow.eqLin (SlabLin.word base) (termsLin regs ts)], [], [(base, .lin (termsLin regs ts))]⟩
  | .andx i j k =>
    ⟨[⟨SlabLin.word (regs.getD i 0), SlabLin.word (regs.getD j 0),
        (SlabLin.word base).xor (SlabLin.word (regs.getD k 0))⟩], [],
     [(base, .andXor (SlabLin.word (regs.getD i 0)) (SlabLin.word (regs.getD j 0))
        (SlabLin.word (regs.getD k 0)))]⟩

def compile : List Nat → Nat → List WOp → Piece × List Nat × Nat
  | regs, base, [] => (Piece.empty, regs, base)
  | regs, base, op :: ops =>
    let r := compile (regs ++ [opOut base op]) (base + opWords op) ops
    (opPiece regs base op ++ r.1, r.2.1, r.2.2)

def evalOp (vs : List W64) : WOp → W64
  | .add i j => vs.getD i 0 + vs.getD j 0
  | .addc i c => vs.getD i 0 + c
  | .lin ts => linVal vs ts
  | .andx i j k => (vs.getD i 0 &&& vs.getD j 0) ^^^ vs.getD k 0

def evalProg : List W64 → List WOp → List W64
  | vs, [] => vs
  | vs, op :: ops => evalProg (vs ++ [evalOp vs op]) ops

def WOp.WF (n : Nat) : WOp → Prop
  | .add i j => i < n ∧ j < n
  | .addc i _ => i < n
  | .lin ts => ∀ t ∈ ts, t.1 < n
  | .andx i j k => i < n ∧ j < n ∧ k < n

def ProgWF : Nat → List WOp → Prop
  | _, [] => True
  | n, op :: ops => op.WF n ∧ ProgWF (n + 1) ops

instance (n : Nat) (op : WOp) : Decidable (op.WF n) := by
  cases op <;> simp only [WOp.WF] <;> infer_instance

instance : ∀ (n : Nat) (ops : List WOp), Decidable (ProgWF n ops)
  | _, [] => isTrue trivial
  | n, op :: ops =>
    have : Decidable (ProgWF (n + 1) ops) := instDecidableProgWF (n + 1) ops
    inferInstanceAs (Decidable (op.WF n ∧ ProgWF (n + 1) ops))

/-- Registers `regs` hold the values `vs`. -/
def Holds (w : Nat → BitVec 64) (regs : List Nat) (vs : List W64) : Prop :=
  regs.length = vs.length ∧ ∀ i, i < regs.length → w (regs.getD i 0) = vs.getD i 0

theorem addPiece_sound {w : Nat → BitVec 64} {x y : SlabLin} {base : Nat} (h : (addPiece x y base).Sat w) :
    w (base + 1) = x.eval w + y.eval w := by
  have r1 := h.1 _ (List.mem_cons_self ..)
  have r2 := h.1 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have e := adc_sound (cinOk_zero w) r1
  have m := (eqLin_sat_iff w _ _).1 r2
  rw [eval_word] at m
  rw [cinVal_zero] at e
  apply BitVec.eq_of_toNat_eq
  rw [m, BitVec.toNat_add]
  have := (w base >>> 63).toNat
  have hs := ((sumLin x y SlabLin.zero base).eval w).isLt
  omega

theorem linVal_eval (w : Nat → BitVec 64) (regs : List Nat) (vs : List W64) (ts : List (Nat × SlabShiftOp))
    (hv : ∀ t ∈ ts, w (regs.getD t.1 0) = vs.getD t.1 0) : (termsLin regs ts).eval w = linVal vs ts := by
  simp only [termsLin, linVal, SlabLin.eval, List.foldl_map]
  suffices ∀ (ts : List (Nat × SlabShiftOp)) (acc : W64), (∀ t ∈ ts, w (regs.getD t.1 0) = vs.getD t.1 0) →
      ts.foldl (fun a t => a ^^^ t.2.eval (w (regs.getD t.1 0))) acc =
        ts.foldl (fun a t => a ^^^ t.2.eval (vs.getD t.1 0)) acc from this ts _ hv
  intro ts
  induction ts with
  | nil => intro _ _; rfl
  | cons t ts ih =>
    intro acc h
    simp only [List.foldl_cons]
    rw [h t (List.mem_cons_self ..)]
    exact ih _ (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))

theorem opPiece_sound {w : Nat → BitVec 64} {regs : List Nat} {vs : List W64} {base : Nat} {op : WOp}
    (hh : Holds w regs vs) (hwf : op.WF regs.length) (h : (opPiece regs base op).Sat w) :
    w (opOut base op) = evalOp vs op := by
  obtain ⟨_, hr⟩ := hh
  cases op with
  | add i j =>
    have e := addPiece_sound h
    simp only [opOut, evalOp, eval_word] at e ⊢
    rw [e, hr i hwf.1, hr j hwf.2]
  | addc i c =>
    have e := addPiece_sound h
    simp only [opOut, evalOp, eval_word, eval_const] at e ⊢
    rw [e, hr i hwf]
  | lin ts =>
    have m := (eqLin_sat_iff w _ _).1 (h.1 _ (List.mem_singleton_self _))
    simp only [opOut, evalOp, eval_word] at m ⊢
    rw [m, linVal_eval w regs vs ts (fun t ht => hr _ (hwf t ht))]
  | andx i j k =>
    have r := h.1 _ (List.mem_singleton_self _)
    simp only [SlabAndRow.Sat, eval_word, eval_xor] at r
    simp only [opOut, evalOp]
    rw [← hr i hwf.1, ← hr j hwf.2.1, ← hr k hwf.2.2]
    have h2 := BitVec.xor_eq_zero_iff.1 r
    rw [h2, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem holds_snoc {w : Nat → BitVec 64} {regs : List Nat} {vs : List W64} {out : Nat} {v : W64}
    (hh : Holds w regs vs) (hv : w out = v) : Holds w (regs ++ [out]) (vs ++ [v]) := by
  obtain ⟨hlen, hr⟩ := hh
  refine ⟨by simp [hlen], fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  simp only [List.getD_eq_getElem?_getD]
  by_cases hlt : i < regs.length
  · rw [List.getElem?_append_left hlt, List.getElem?_append_left (hlen ▸ hlt)]
    have := hr i hlt
    simpa [List.getD_eq_getElem?_getD] using this
  · have hi' : i = regs.length := by omega
    subst hi'
    rw [List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (by omega)]
    simp [hlen, hv]

/-- **Compiler soundness.** -/
theorem compile_sound (w : Nat → BitVec 64) : ∀ (ops : List WOp) (regs : List Nat) (vs : List W64)
    (base : Nat), Holds w regs vs → ProgWF regs.length ops →
    (compile regs base ops).1.Sat w → Holds w (compile regs base ops).2.1 (evalProg vs ops)
  | [], _, _, _, hh, _, _ => hh
  | op :: ops, regs, vs, base, hh, hwf, h => by
    obtain ⟨h1, h2⟩ := Piece.sat_append.1 h
    have hh' := holds_snoc hh (opPiece_sound hh hwf.1 h1)
    exact compile_sound w ops _ _ _ hh' (by simpa using hwf.2) h2

theorem evalProg_append : ∀ (a b : List WOp) (vs : List W64),
    evalProg vs (a ++ b) = evalProg (evalProg vs a) b
  | [], _, _ => rfl
  | _ :: a, b, _ => evalProg_append a b _

theorem evalProg_length : ∀ (ops : List WOp) (vs : List W64), (evalProg vs ops).length = vs.length + ops.length
  | [], _ => by simp [evalProg]
  | _ :: ops, vs => by
    simp only [evalProg, evalProg_length ops, List.length_append, List.length_singleton, List.length_cons, List.length_nil]
    omega

theorem compile_regs_length : ∀ (ops : List WOp) (regs : List Nat) (base : Nat),
    (compile regs base ops).2.1.length = regs.length + ops.length
  | [], _, _ => by simp [compile]
  | _ :: ops, regs, base => by
    simp only [compile, compile_regs_length ops, List.length_append, List.length_singleton,
      List.length_cons, List.length_nil]
    omega

theorem ProgWF.append : ∀ {n : Nat} {a b : List WOp}, ProgWF n a → ProgWF (n + a.length) b →
    ProgWF n (a ++ b)
  | _, [], _, _, hb => by simpa using hb
  | _, _ :: _, _, ha, hb => ⟨ha.1, ProgWF.append ha.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)⟩

/-! ## Relocating blocks -/

def relocReg (ins : List Nat) (n r : Nat) : Nat := if r < ins.length then ins.getD r 0 else n + (r - ins.length)

def WOp.reloc (f : Nat → Nat) : WOp → WOp
  | .add i j => .add (f i) (f j)
  | .addc i c => .addc (f i) c
  | .lin ts => .lin (ts.map fun t => (f t.1, t.2))
  | .andx i j k => .andx (f i) (f j) (f k)

def relocate (ins : List Nat) (n : Nat) (ops : List WOp) : List WOp := ops.map (WOp.reloc (relocReg ins n))

theorem relocReg_getD {ins : List Nat} {vs out : List W64} (hn : ∀ i ∈ ins, i < vs.length)
    {r : Nat} (hr : r < ins.length + out.length) :
    (vs ++ out).getD (relocReg ins vs.length r) 0 = (ins.map (fun i => vs.getD i 0) ++ out).getD r 0 := by
  simp only [relocReg, List.getD_eq_getElem?_getD]
  by_cases h : r < ins.length
  · rw [if_pos h]
    have hlt : ins[r] < vs.length := hn _ (List.getElem_mem h)
    simp only [List.getElem?_eq_getElem h, Option.getD_some]
    rw [List.getElem?_append_left hlt, List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [if_neg h, List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map]
    congr 2
    omega

theorem linVal_reloc {ins : List Nat} {vs out : List W64} (hn : ∀ i ∈ ins, i < vs.length)
    (ts : List (Nat × SlabShiftOp)) (h : ∀ t ∈ ts, t.1 < ins.length + out.length) :
    linVal (vs ++ out) (ts.map fun t => (relocReg ins vs.length t.1, t.2)) =
      linVal (ins.map (fun i => vs.getD i 0) ++ out) ts := by
  simp only [linVal, List.foldl_map]
  suffices ∀ (ts : List (Nat × SlabShiftOp)) (acc : W64), (∀ t ∈ ts, t.1 < ins.length + out.length) →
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

theorem evalOp_reloc {ins : List Nat} {vs out : List W64} (hn : ∀ i ∈ ins, i < vs.length) {op : WOp}
    (hwf : op.WF (ins.length + out.length)) :
    evalOp (vs ++ out) (op.reloc (relocReg ins vs.length)) = evalOp (ins.map (fun i => vs.getD i 0) ++ out) op := by
  cases op with
  | add i j => simp only [WOp.reloc, evalOp, relocReg_getD hn hwf.1, relocReg_getD hn hwf.2]
  | addc i c => simp only [WOp.reloc, evalOp, relocReg_getD hn hwf]
  | lin ts => simp only [WOp.reloc, evalOp]; exact linVal_reloc hn ts hwf
  | andx i j k =>
    simp only [WOp.reloc, evalOp, relocReg_getD hn hwf.1, relocReg_getD hn hwf.2.1, relocReg_getD hn hwf.2.2]

/-- **Relocation.** A block placed after `vs` appends exactly what it computes on its inputs. -/
theorem evalProg_relocate {ins : List Nat} {vs : List W64} (hn : ∀ i ∈ ins, i < vs.length) :
    ∀ (ops : List WOp) (out : List W64), ProgWF (ins.length + out.length) ops →
    evalProg (vs ++ out) (ops.map (WOp.reloc (relocReg ins vs.length))) =
      vs ++ (evalProg (ins.map (fun i => vs.getD i 0) ++ out) ops).drop ins.length
  | [], out, _ => by simp [evalProg]
  | op :: ops, out, hwf => by
    simp only [List.map_cons, evalProg]
    rw [evalOp_reloc hn hwf.1]
    have := evalProg_relocate hn ops (out ++ [evalOp (ins.map (fun i => vs.getD i 0) ++ out) op])
      (by simpa [Nat.add_assoc] using hwf.2)
    rw [List.append_assoc vs out, this]
    simp only [List.append_assoc]

theorem relocate_wf {ins : List Nat} {n : Nat} (hn : ∀ i ∈ ins, i < n) :
    ∀ (ops : List WOp) (m : Nat), ProgWF (ins.length + m) ops → ProgWF (n + m) (relocate ins n ops)
  | [], _, _ => trivial
  | op :: ops, m, hwf => by
    refine ⟨?_, by simpa [relocate, Nat.add_assoc] using relocate_wf hn ops (m + 1) (by simpa [Nat.add_assoc] using hwf.2)⟩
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
    | lin ts =>
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      exact key _ (h1 t' ht')
    | andx i j k => exact ⟨key i h1.1, key j h1.2.1, key k h1.2.2⟩

theorem getD_append_lt {vs t : List W64} {i : Nat} (h : i < vs.length) : (vs ++ t).getD i 0 = vs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_len (vs t : List W64) (i : Nat) : (vs ++ t).getD (vs.length + i) 0 = t.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega)]
  simp

theorem getD_drop (L : List W64) (k i : Nat) : (L.drop k).getD i 0 = L.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD]

theorem evalProg_prefix : ∀ (ops : List WOp) (vs : List W64),
    ∃ t, evalProg vs ops = vs ++ t ∧ t.length = ops.length
  | [], vs => ⟨[], by simp [evalProg]⟩
  | op :: ops, vs => by
    obtain ⟨t, ht, hl⟩ := evalProg_prefix ops (vs ++ [evalOp vs op])
    exact ⟨evalOp vs op :: t, by simp [evalProg, ht], by simp [hl]⟩

theorem linVal_append {vs t : List W64} : ∀ (ts : List (Nat × SlabShiftOp)), (∀ x ∈ ts, x.1 < vs.length) →
    linVal (vs ++ t) ts = linVal vs ts := by
  intro ts h
  simp only [linVal]
  suffices ∀ (ts : List (Nat × SlabShiftOp)) (acc : W64), (∀ x ∈ ts, x.1 < vs.length) →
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

theorem evalOp_append {vs t : List W64} {op : WOp} (h : op.WF vs.length) : evalOp (vs ++ t) op = evalOp vs op := by
  cases op with
  | add a b => simp only [evalOp, getD_append_lt h.1, getD_append_lt h.2]
  | addc a c => simp only [evalOp, getD_append_lt h]
  | lin ts => exact linVal_append ts h
  | andx a b c => simp only [evalOp, getD_append_lt h.1, getD_append_lt h.2.1, getD_append_lt h.2.2]

/-- Instructions that only read registers below `vs.length` evaluate independently. -/
theorem evalProg_local (vs : List W64) : ∀ (ops : List WOp) (t : List W64), (∀ op ∈ ops, op.WF vs.length) →
    evalProg (vs ++ t) ops = vs ++ t ++ ops.map (evalOp vs)
  | [], t, _ => by simp [evalProg]
  | o :: os, t, h => by
    simp only [evalProg, List.map_cons]
    rw [evalOp_append (h o (List.mem_cons_self ..)), List.append_assoc,
      evalProg_local vs os (t ++ [evalOp vs o]) (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    simp

end Dsig.Curves.WordProg
