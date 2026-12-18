import SolanaLift.Path.LowerAlu32

/-!
# Lowering the symbolic executor's expressions to word circuits

`compileE ver ins e` builds, in `SlabM`, one `GF(2)`-linear form holding the 64-bit value of the
symbolic expression `e` (`Trjitt.Decompile.Sym.E`) under sBPF version `ver`. The atoms are words
the circuit already holds (`ins`): an expression found there is its word; everything else is
computed from its parts.

`compileE_sound`: for every witness under which the held words hold their expressions' values
in an environment of version `ver` (`InputsHold`), every expression `Supported` accepts compiles
to a form holding its value. An expression `Supported` rejects is lowered by no theorem, and the
path circuit (`LowerPath`) refuses to build when any of its expressions is rejected.

What is lowered (the costs are in `LowerWord`, `LowerBytes`, `LowerAlu64`, `LowerAlu32`):

* constants; held atoms (`byte j`, `var i`, or any held expression);
* input reads `rd w o` of every width, when the bytes `o, …, o + w - 1` are held (wiring only);
* byte selects `bsel i v` (`i < 8`), concatenations `cat` of every width;
* `endian` `le16`, `le32`, `le64`;
* 64-bit `add`, `sub`, `mul`, `div`, `mod`, `or`, `and`, `xor`, `neg`, `mov`, `uhmul`, `hor64`,
  and `lsh`, `rsh` by a constant (a `mul` by a constant on either side as shifts and additions,
  `LowerMul`);
* 32-bit `add`, `sub`, `mul`, `div`, `mod`, `or`, `and`, `xor`, `neg`, `mov`, and `lsh`, `rsh` by a
  constant.

Not lowered yet: `endian` `be16`, `be32`, `be64`; `lsh`, `rsh` by a register (both widths);
`arsh` (both widths); `sdiv`, `smod` (both widths); `shmul`; a `byte j` or `var i` that is not
held.

The executor's expressions are trees whose subtrees repeat when a register is read twice.
`shareE` lowers each distinct subexpression once and holds its form for later uses
(`shareE_sound`); a path threads its held forms through all its conditions and outputs.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256

set_option autoImplicit false

/-! ## ALU dispatch -/

/-- The lowering of `.alu w32 imm op a b` on the operands' forms `x`, `y`; `ak`, `bk` are the
operands' values when they are constants (a product by a constant becomes shifts and additions,
`mulOpW`). -/
def aluW (ver : Version) (w32 imm : Bool) (op : AluOp) (x y : SlabLin) (ak bk : Option UInt64) :
    SlabM SlabLin :=
  if w32 then alu32W ver imm op x y ak bk else alu64W ver imm op x y ak bk

def aluLowered (w32 : Bool) (op : AluOp) (bk : Option UInt64) : Bool :=
  if w32 then alu32Lowered op bk else alu64Lowered op bk

theorem aluW_noPub (ver : Version) (w32 imm : Bool) (op : AluOp) (x y : SlabLin)
    (ak bk : Option UInt64) : NoPub (aluW ver w32 imm op x y ak bk) := by
  unfold aluW; split
  · exact alu32W_noPub _ _ _ _ _ _ _
  · exact alu64W_noPub _ _ _ _ _ _ _

theorem aluW_sound (w : Nat → BitVec 64) (ver : Version) (w32 imm : Bool) (op : AluOp)
    (x y : SlabLin) (a b : UInt64) (ak bk : Option UInt64) (hx : x.eval w = a.toBitVec)
    (hy : y.eval w = b.toBitVec) (hak : ∀ c, ak = some c → a = c)
    (hbk : ∀ c, bk = some c → b = c) (hs : aluLowered w32 op bk = true) :
    SlabSound w (aluW ver w32 imm op x y ak bk)
      (fun r => r.eval w = ((evalAlu ver w32 imm op a b).getD 0).toBitVec) := by
  unfold aluW evalAlu
  cases w32
  · exact alu64W_sound w ver imm op x y a b ak bk hx hy hak hbk (by simpa [aluLowered] using hs)
  · exact alu32W_sound w ver imm op x y a b ak bk hx hy hak hbk (by simpa [aluLowered] using hs)

/-! ## Expressions -/

/-- `m` when `c`, else the zero form and no row. -/
def whenW (c : Prop) [Decidable c] (m : SlabM SlabLin) : SlabM SlabLin :=
  if c then m else pure SlabLin.zero

def compileE (ver : Version) (ins : Inputs) (e : E) : SlabM SlabLin :=
  match ins.find e with
  | some l => pure l
  | none => match e with
    | .k v => pure (SlabLin.const v.toBitVec)
    | .rd wd o =>
      match bytesFrom ins o wd.bytes.toNat with
      | some is => catW 0 (byteParts is)
      | none => pure SlabLin.zero
    | .bsel i v => do
      let x ← compileE ver ins v
      bselW i x
    | .cat wd b0 b1 b2 b3 b4 b5 b6 b7 => do
      let n := wd.bytes.toNat
      let x0 ← compileE ver ins b0
      let x1 ← whenW (1 < n) (compileE ver ins b1)
      let x2 ← whenW (2 < n) (compileE ver ins b2)
      let x3 ← whenW (3 < n) (compileE ver ins b3)
      let x4 ← whenW (4 < n) (compileE ver ins b4)
      let x5 ← whenW (5 < n) (compileE ver ins b5)
      let x6 ← whenW (6 < n) (compileE ver ins b6)
      let x7 ← whenW (7 < n) (compileE ver ins b7)
      catW 0 ([(x0, byteValued b0), (x1, byteValued b1), (x2, byteValued b2),
        (x3, byteValued b3), (x4, byteValued b4), (x5, byteValued b5), (x6, byteValued b6),
        (x7, byteValued b7)].take n)
    | .alu w32 imm op a b => do
      let x ← compileE ver ins a
      let y ← compileE ver ins b
      aluW ver w32 imm op x y (constOf a) (constOf b)
    | .endian k a => do
      let x ← compileE ver ins a
      endianW k x
    | _ => pure SlabLin.zero
termination_by sizeOf e

/-- The expressions `compileE` lowers when the expressions in `keys` are held. -/
def Supported (keys : List E) : E → Bool
  | .k _ => true
  | e@(.rd wd o) => decide (e ∈ keys) || bytesHeld keys o wd.bytes.toNat
  | e@(.bsel i v) => decide (e ∈ keys) || (decide (i < 8) && Supported keys v)
  | e@(.cat wd b0 b1 b2 b3 b4 b5 b6 b7) => decide (e ∈ keys) ||
      (Supported keys b0 &&
        (!decide (1 < wd.bytes.toNat) || Supported keys b1) &&
        (!decide (2 < wd.bytes.toNat) || Supported keys b2) &&
        (!decide (3 < wd.bytes.toNat) || Supported keys b3) &&
        (!decide (4 < wd.bytes.toNat) || Supported keys b4) &&
        (!decide (5 < wd.bytes.toNat) || Supported keys b5) &&
        (!decide (6 < wd.bytes.toNat) || Supported keys b6) &&
        (!decide (7 < wd.bytes.toNat) || Supported keys b7))
  | e@(.alu w32 _ op a b) => decide (e ∈ keys) ||
      (aluLowered w32 op (constOf b) && Supported keys a && Supported keys b)
  | e@(.endian k a) => decide (e ∈ keys) || (endianLowered k && Supported keys a)
  | e => decide (e ∈ keys)

/-! ## Soundness -/

theorem sound_if (w : Nat → BitVec 64) (c : Prop) [Decidable c] (m : SlabM SlabLin)
    (P : SlabLin → Prop) (h : c → SlabSound w m P) :
    SlabSound w (whenW c m) (fun x => c → P x) := by
  unfold whenW
  by_cases hc : c
  · rw [if_pos hc]; exact (h hc).weaken fun x hx _ => hx
  · rw [if_neg hc]; exact SlabSound.pure w _ fun h' => absurd h' hc

theorem noPub_if (c : Prop) [Decidable c] (m : SlabM SlabLin) (h : NoPub m) :
    NoPub (whenW c m) := by
  unfold whenW
  split
  · exact h
  · exact NoPub.pure _

/-- The parts of a concatenation, cut to its width, hold its bytes. -/
theorem parts_facts (w : Nat → BitVec 64) (ρ : Env) (n : Nat) (hn : n ≤ 8)
    (xs : List (SlabLin × Bool)) (bs : List E) (hl : xs.length = 8) (hb : bs.length = 8)
    (h : ∀ k (hk : k < n), (xs[k]'(by omega)).1.eval w = ((bs[k]'(by omega)).eval ρ).toBitVec ∧
      (xs[k]'(by omega)).2 = byteValued (bs[k]'(by omega))) :
    (xs.take n).map (·.1.eval w) = (bs.take n).map (fun b => (b.eval ρ).toBitVec) ∧
      ∀ p ∈ xs.take n, p.2 = true → (p.1.eval w).toNat < 256 := by
  refine ⟨List.ext_getElem (by simp [hl, hb]) fun k h1 h2 => ?_, fun p hp hp2 => ?_⟩
  · simp only [List.length_map, List.length_take] at h1
    simp only [List.getElem_map, List.getElem_take]
    exact (h k (by omega)).1
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    simp only [List.length_take] at hk
    simp only [List.getElem_take] at hp2 ⊢
    have hk' := h k (by omega)
    rw [hk'.1]
    rw [hk'.2] at hp2
    exact byteValued_lt ρ _ hp2

theorem compileE_cases (w : Nat → BitVec 64) (ver : Version) (ρ : Env) (ins : Inputs)
    (hins : InputsHold w ρ ins) (e : E)
    (hnode : ins.find e = none →
      SlabSound w (compileE ver ins e) (fun l => l.eval w = (e.eval ρ).toBitVec)) :
    SlabSound w (compileE ver ins e) (fun l => l.eval w = (e.eval ρ).toBitVec) := by
  cases hf : ins.find e with
  | some i =>
    unfold compileE
    rw [hf]
    exact SlabSound.pure w _ (hins.find hf)
  | none => exact hnode hf

theorem supported_node {ins : Inputs} {e : E} (hf : ins.find e = none) (b : Bool)
    (h : (decide (e ∈ ins.map Prod.fst) || b) = true) : b = true := by
  simpa [Inputs.not_mem_of_find hf] using h

/-- **Every supported expression compiles to its value.** For every witness `w` under which
each held word holds its expression's value in `ρ` (`hins`, discharged by the path circuit from
its public input words), and `ρ` of version `ver` (`hver`, the program's version). -/
theorem compileE_sound (w : Nat → BitVec 64) (ver : Version) (ρ : Env) (hver : ρ.ver = ver)
    (ins : Inputs) (hins : InputsHold w ρ ins) (e : E) (hs : Supported (ins.map Prod.fst) e = true) :
    SlabSound w (compileE ver ins e) (fun l => l.eval w = (e.eval ρ).toBitVec) := by
  match e, hs with
  | .k v, _ =>
    refine compileE_cases w ver ρ ins hins _ fun hf => ?_
    rw [compileE, hf]
    exact SlabSound.pure w _ (by rw [eval_const]; rfl)
  | .rd wd o, hs =>
    refine compileE_cases w ver ρ ins hins _ fun hf => ?_
    have hb := supported_node hf _ (by simpa only [Supported] using hs)
    obtain ⟨is, his⟩ := bytesFrom_of_held hb
    rw [compileE, hf]
    simp only [his]
    obtain ⟨hv, hbytes⟩ := readBytes_val w ρ ins hins wd o is his
    have hl := (bytesFrom_spec his).1
    have hn : wd.bytes.toNat ≤ 8 := by cases wd <;> decide
    refine (catW_sound w 0 _ (by simp [byteParts, hl]; omega) hbytes).weaken fun r hr => ?_
    rw [hr, hv]
    rfl
  | .bsel i v, hs =>
    refine compileE_cases w ver ρ ins hins _ fun hf => ?_
    have hb := supported_node hf _ (by simpa only [Supported] using hs)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    rw [compileE, hf]
    apply (compileE_sound w ver ρ hver ins hins v hb.2).step; intro x hx
    refine (bselW_sound w i hb.1 x).weaken fun r hr => ?_
    rw [hr, hx]
    exact (bsel_toBitVec _ i hb.1).symm
  | .cat wd b0 b1 b2 b3 b4 b5 b6 b7, hs =>
    refine compileE_cases w ver ρ ins hins _ fun hf => ?_
    have hb := supported_node hf _ (by simpa only [Supported] using hs)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.not_lt] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hb
    have hs' : ∀ {k : Nat} {b : E}, (wd.bytes.toNat ≤ k ∨ Supported (ins.map Prod.fst) b = true) →
        k < wd.bytes.toNat → Supported (ins.map Prod.fst) b = true := fun h hk => h.resolve_left (by omega)
    have hn : wd.bytes.toNat ≤ 8 := by cases wd <;> decide
    rw [compileE, hf]
    apply (compileE_sound w ver ρ hver ins hins b0 h0).step; intro x0 e0
    apply (sound_if w _ _ _ fun c => compileE_sound w ver ρ hver ins hins b1 (hs' h1 c)).step
    intro x1 e1
    apply (sound_if w _ _ _ fun c => compileE_sound w ver ρ hver ins hins b2 (hs' h2 c)).step
    intro x2 e2
    apply (sound_if w _ _ _ fun c => compileE_sound w ver ρ hver ins hins b3 (hs' h3 c)).step
    intro x3 e3
    apply (sound_if w _ _ _ fun c => compileE_sound w ver ρ hver ins hins b4 (hs' h4 c)).step
    intro x4 e4
    apply (sound_if w _ _ _ fun c => compileE_sound w ver ρ hver ins hins b5 (hs' h5 c)).step
    intro x5 e5
    apply (sound_if w _ _ _ fun c => compileE_sound w ver ρ hver ins hins b6 (hs' h6 c)).step
    intro x6 e6
    apply (sound_if w _ _ _ fun c => compileE_sound w ver ρ hver ins hins b7 (hs' h7 c)).step
    intro x7 e7
    have hpf := parts_facts w ρ wd.bytes.toNat hn
      [(x0, byteValued b0), (x1, byteValued b1), (x2, byteValued b2), (x3, byteValued b3),
        (x4, byteValued b4), (x5, byteValued b5), (x6, byteValued b6), (x7, byteValued b7)]
      [b0, b1, b2, b3, b4, b5, b6, b7] rfl rfl (by
        intro k hk
        match k, hk with
        | 0, _ => exact ⟨e0, rfl⟩
        | 1, hk => exact ⟨e1 hk, rfl⟩
        | 2, hk => exact ⟨e2 hk, rfl⟩
        | 3, hk => exact ⟨e3 hk, rfl⟩
        | 4, hk => exact ⟨e4 hk, rfl⟩
        | 5, hk => exact ⟨e5 hk, rfl⟩
        | 6, hk => exact ⟨e6 hk, rfl⟩
        | 7, hk => exact ⟨e7 hk, rfl⟩
        | k + 8, hk => omega)
    refine (catW_sound w 0 _ (by simp; omega) hpf.2).weaken fun r hr => ?_
    rw [hr, hpf.1, cat_val ρ wd _ rfl b0 b1 b2 b3 b4 b5 b6 b7 rfl]
  | .alu w32 imm op a b, hs =>
    refine compileE_cases w ver ρ ins hins _ fun hf => ?_
    have hb := supported_node hf _ (by simpa only [Supported] using hs)
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨hop, ha⟩, hbs⟩ := hb
    rw [compileE, hf]
    apply (compileE_sound w ver ρ hver ins hins a ha).step; intro x hx
    apply (compileE_sound w ver ρ hver ins hins b hbs).step; intro y hy
    refine (aluW_sound w ver w32 imm op x y _ _ (constOf a) (constOf b) hx hy
      (fun c hc => constOf_eval hc) (fun c hc => constOf_eval hc) hop).weaken fun r hr => ?_
    rw [hr, E.eval, hver]
  | .endian k a, hs =>
    refine compileE_cases w ver ρ ins hins _ fun hf => ?_
    have hb := supported_node hf _ (by simpa only [Supported] using hs)
    simp only [Bool.and_eq_true] at hb
    rw [compileE, hf]
    apply (compileE_sound w ver ρ hver ins hins a hb.2).step; intro x hx
    exact endianW_sound w k hb.1 x _ hx
  | .var i, hs =>
    refine compileE_cases w ver ρ ins hins _ fun hf => ?_
    simp [Supported, Inputs.not_mem_of_find hf] at hs
  | .byte j, hs =>
    refine compileE_cases w ver ρ ins hins _ fun hf => ?_
    simp [Supported, Inputs.not_mem_of_find hf] at hs
termination_by sizeOf e

theorem compileE_noPub (ver : Version) (ins : Inputs) (e : E) : NoPub (compileE ver ins e) := by
  unfold compileE
  split
  · exact NoPub.pure _
  · split
    · exact NoPub.pure _
    · split
      · exact catW_noPub _ _
      · exact NoPub.pure _
    · exact NoPub.bind (compileE_noPub ver ins _) fun _ => bselW_noPub _ _
    · exact NoPub.bind (compileE_noPub ver ins _) fun _ =>
        NoPub.bind (noPub_if _ _ (compileE_noPub ver ins _)) fun _ =>
        NoPub.bind (noPub_if _ _ (compileE_noPub ver ins _)) fun _ =>
        NoPub.bind (noPub_if _ _ (compileE_noPub ver ins _)) fun _ =>
        NoPub.bind (noPub_if _ _ (compileE_noPub ver ins _)) fun _ =>
        NoPub.bind (noPub_if _ _ (compileE_noPub ver ins _)) fun _ =>
        NoPub.bind (noPub_if _ _ (compileE_noPub ver ins _)) fun _ =>
        NoPub.bind (noPub_if _ _ (compileE_noPub ver ins _)) fun _ => catW_noPub _ _
    · exact NoPub.bind (compileE_noPub ver ins _) fun _ =>
        NoPub.bind (compileE_noPub ver ins _) fun _ => aluW_noPub _ _ _ _ _ _ _ _
    · exact NoPub.bind (compileE_noPub ver ins _) fun _ => endianW_noPub _ _
    · exact NoPub.pure _
termination_by sizeOf e

/-! ## Sharing

`shareE` lowers each distinct subexpression once: it lowers the children first, then the node,
and holds the node's form in `ins` from then on (a form, not a committed word: reusing it costs
nothing). A path threads one `ins` through all its conditions and outputs. -/

theorem bytesHeld_mono {keys keys' : List E} (hk : ∀ k ∈ keys, k ∈ keys') (o n : Nat)
    (h : bytesHeld keys o n = true) : bytesHeld keys' o n = true := by
  simp only [bytesHeld, List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact fun x hx => hk _ (h x hx)

theorem Supported_mono {keys keys' : List E} (hk : ∀ k ∈ keys, k ∈ keys') :
    ∀ e : E, Supported keys e = true → Supported keys' e = true
  | .k _, _ => rfl
  | .var _, h | .byte _, h => by
    simp only [Supported, decide_eq_true_eq] at h ⊢; exact hk _ h
  | .rd wd o, h => by
    simp only [Supported, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    exact h.imp (hk _) (bytesHeld_mono hk o _)
  | .bsel i v, h => by
    simp only [Supported, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h ⊢
    exact h.imp (hk _) fun h => ⟨h.1, Supported_mono hk v h.2⟩
  | .cat wd b0 b1 b2 b3 b4 b5 b6 b7, h => by
    simp only [Supported, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h ⊢
    refine h.imp (hk _) fun h => ?_
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact ⟨⟨⟨⟨⟨⟨⟨Supported_mono hk b0 h0, h1.imp id (Supported_mono hk b1)⟩,
      h2.imp id (Supported_mono hk b2)⟩, h3.imp id (Supported_mono hk b3)⟩,
      h4.imp id (Supported_mono hk b4)⟩, h5.imp id (Supported_mono hk b5)⟩,
      h6.imp id (Supported_mono hk b6)⟩, h7.imp id (Supported_mono hk b7)⟩
  | .alu w32 imm op a b, h => by
    simp only [Supported, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h ⊢
    exact h.imp (hk _) fun h => ⟨⟨h.1.1, Supported_mono hk a h.1.2⟩, Supported_mono hk b h.2⟩
  | .endian kd a, h => by
    simp only [Supported, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h ⊢
    exact h.imp (hk _) fun h => ⟨h.1, Supported_mono hk a h.2⟩

/-- `ins'` holds what `ins` holds, and its forms hold their values. -/
def Grows (w : Nat → BitVec 64) (ρ : Env) (ins ins' : Inputs) : Prop :=
  InputsHold w ρ ins' ∧ ∀ k ∈ ins.map Prod.fst, k ∈ ins'.map Prod.fst

theorem Grows.refl {w : Nat → BitVec 64} {ρ : Env} {ins : Inputs} (h : InputsHold w ρ ins) :
    Grows w ρ ins ins := ⟨h, fun _ h => h⟩

theorem Grows.trans {w : Nat → BitVec 64} {ρ : Env} {a b c : Inputs} (h1 : Grows w ρ a b)
    (h2 : Grows w ρ b c) : Grows w ρ a c := ⟨h2.1, fun k hk => h2.2 k (h1.2 k hk)⟩

/-- `m` when `c`, else `ins` unchanged. -/
def whenI (c : Prop) [Decidable c] (m : SlabM Inputs) (ins : Inputs) : SlabM Inputs :=
  if c then m else pure ins

mutual
def shareE (ver : Version) (ins : Inputs) (e : E) : SlabM (SlabLin × Inputs) :=
  match ins.find e with
  | some l => pure (l, ins)
  | none => shareKids ver ins e >>= fun ins' =>
      compileE ver ins' e >>= fun l => pure (l, (e, l) :: ins')
termination_by (sizeOf e, 1)

/-- The children of a node, lowered with sharing, in the order `compileE` reads them. -/
def shareKids (ver : Version) (ins : Inputs) : E → SlabM Inputs
  | .bsel _ v => shareE ver ins v >>= fun r => pure r.2
  | .alu _ _ _ a b => shareE ver ins a >>= fun r => shareE ver r.2 b >>= fun r' => pure r'.2
  | .endian _ a => shareE ver ins a >>= fun r => pure r.2
  | .cat wd b0 b1 b2 b3 b4 b5 b6 b7 =>
    shareE ver ins b0 >>= fun r =>
    whenI (1 < wd.bytes.toNat) (shareE ver r.2 b1 >>= fun r => pure r.2) r.2 >>= fun i1 =>
    whenI (2 < wd.bytes.toNat) (shareE ver i1 b2 >>= fun r => pure r.2) i1 >>= fun i2 =>
    whenI (3 < wd.bytes.toNat) (shareE ver i2 b3 >>= fun r => pure r.2) i2 >>= fun i3 =>
    whenI (4 < wd.bytes.toNat) (shareE ver i3 b4 >>= fun r => pure r.2) i3 >>= fun i4 =>
    whenI (5 < wd.bytes.toNat) (shareE ver i4 b5 >>= fun r => pure r.2) i4 >>= fun i5 =>
    whenI (6 < wd.bytes.toNat) (shareE ver i5 b6 >>= fun r => pure r.2) i5 >>= fun i6 =>
    whenI (7 < wd.bytes.toNat) (shareE ver i6 b7 >>= fun r => pure r.2) i6
  | .k _ | .var _ | .byte _ | .rd _ _ => pure ins
termination_by e => (sizeOf e, 0)
end

theorem whenI_noPub (c : Prop) [Decidable c] (m : SlabM Inputs) (ins : Inputs) (h : NoPub m) :
    NoPub (whenI c m ins) := by
  unfold whenI; split
  · exact h
  · exact NoPub.pure _

mutual
theorem shareE_noPub (ver : Version) (ins : Inputs) (e : E) : NoPub (shareE ver ins e) := by
  unfold shareE
  split
  · exact NoPub.pure _
  · exact NoPub.bind (shareKids_noPub ver ins e) fun _ =>
      NoPub.bind (compileE_noPub _ _ _) fun _ => NoPub.pure _
termination_by (sizeOf e, 1)

theorem shareKids_noPub (ver : Version) (ins : Inputs) (e : E) : NoPub (shareKids ver ins e) := by
  match e with
  | .bsel _ v =>
    rw [shareKids]
    exact NoPub.bind (shareE_noPub ver ins v) fun _ => NoPub.pure _
  | .alu _ _ _ a b =>
    rw [shareKids]
    exact NoPub.bind (shareE_noPub ver ins a) fun r =>
      NoPub.bind (shareE_noPub ver r.2 b) fun _ => NoPub.pure _
  | .endian _ a =>
    rw [shareKids]
    exact NoPub.bind (shareE_noPub ver ins a) fun _ => NoPub.pure _
  | .cat wd b0 b1 b2 b3 b4 b5 b6 b7 =>
    rw [shareKids]
    exact NoPub.bind (shareE_noPub ver ins b0) fun r =>
      NoPub.bind (whenI_noPub _ _ _ (NoPub.bind (shareE_noPub ver r.2 b1) fun _ => NoPub.pure _))
      fun i1 =>
      NoPub.bind (whenI_noPub _ _ _ (NoPub.bind (shareE_noPub ver i1 b2) fun _ => NoPub.pure _))
      fun i2 =>
      NoPub.bind (whenI_noPub _ _ _ (NoPub.bind (shareE_noPub ver i2 b3) fun _ => NoPub.pure _))
      fun i3 =>
      NoPub.bind (whenI_noPub _ _ _ (NoPub.bind (shareE_noPub ver i3 b4) fun _ => NoPub.pure _))
      fun i4 =>
      NoPub.bind (whenI_noPub _ _ _ (NoPub.bind (shareE_noPub ver i4 b5) fun _ => NoPub.pure _))
      fun i5 =>
      NoPub.bind (whenI_noPub _ _ _ (NoPub.bind (shareE_noPub ver i5 b6) fun _ => NoPub.pure _))
      fun i6 =>
      whenI_noPub _ _ _ (NoPub.bind (shareE_noPub ver i6 b7) fun _ => NoPub.pure _)
  | .k _ | .var _ | .byte _ | .rd _ _ => rw [shareKids]; exact NoPub.pure _
termination_by (sizeOf e, 0)
end

theorem whenI_grows (w : Nat → BitVec 64) (ρ : Env) (c : Prop) [Decidable c] (m : SlabM Inputs)
    (ins0 ins : Inputs) (hg : Grows w ρ ins0 ins)
    (hm : c → SlabSound w m (fun i => Grows w ρ ins0 i)) :
    SlabSound w (whenI c m ins) (fun i => Grows w ρ ins0 i) := by
  unfold whenI
  by_cases hc : c
  · rw [if_pos hc]; exact hm hc
  · rw [if_neg hc]; exact SlabSound.pure w _ hg

mutual
/-- **Sharing keeps every value.** Under the hypotheses of `compileE_sound`, the form `shareE`
returns holds the expression's value, and the inputs it returns hold what they held before and
every form they hold holds its value. -/
theorem shareE_sound (w : Nat → BitVec 64) (ver : Version) (ρ : Env) (hver : ρ.ver = ver)
    (ins : Inputs) (hins : InputsHold w ρ ins) (e : E) (hs : Supported (ins.map Prod.fst) e = true) :
    SlabSound w (shareE ver ins e)
      (fun r => r.1.eval w = (e.eval ρ).toBitVec ∧ Grows w ρ ins r.2) := by
  unfold shareE
  split
  · rename_i l hf
    exact SlabSound.pure w _ ⟨hins.find hf, Grows.refl hins⟩
  · rename_i hf
    apply (shareKids_sound w ver ρ hver ins hins e hf hs).step; intro i hi
    apply (compileE_sound w ver ρ hver i hi.1 e (Supported_mono hi.2 e hs)).step; intro l hl
    refine SlabSound.pure w _ ⟨hl, ?_, ?_⟩
    · intro e' l' hm
      rcases List.mem_cons.mp hm with he | hm
      · cases he; exact hl
      · exact hi.1 e' l' hm
    · intro k hk
      exact List.mem_cons_of_mem _ (hi.2 k hk)
termination_by (sizeOf e, 1)

/-- The children of a supported node are lowered with their values kept. -/
theorem shareKids_sound (w : Nat → BitVec 64) (ver : Version) (ρ : Env) (hver : ρ.ver = ver)
    (ins : Inputs) (hins : InputsHold w ρ ins) (e : E) (hf : ins.find e = none)
    (hs : Supported (ins.map Prod.fst) e = true) :
    SlabSound w (shareKids ver ins e) (fun i => Grows w ρ ins i) := by
  have hnd := supported_node hf
  match e, hs with
  | .bsel i v, hs =>
    have hb := hnd _ (by simpa only [Supported] using hs)
    simp only [Bool.and_eq_true] at hb
    rw [shareKids]
    apply (shareE_sound w ver ρ hver ins hins v hb.2).step; intro r hr
    exact SlabSound.pure w _ hr.2
  | .alu w32 imm op a b, hs =>
    have hb := hnd _ (by simpa only [Supported] using hs)
    simp only [Bool.and_eq_true] at hb
    rw [shareKids]
    apply (shareE_sound w ver ρ hver ins hins a hb.1.2).step; intro r hr
    apply (shareE_sound w ver ρ hver r.2 hr.2.1 b (Supported_mono hr.2.2 b hb.2)).step
    intro r' hr'
    exact SlabSound.pure w _ (hr.2.trans hr'.2)
  | .endian kd a, hs =>
    have hb := hnd _ (by simpa only [Supported] using hs)
    simp only [Bool.and_eq_true] at hb
    rw [shareKids]
    apply (shareE_sound w ver ρ hver ins hins a hb.2).step; intro r hr
    exact SlabSound.pure w _ hr.2
  | .cat wd b0 b1 b2 b3 b4 b5 b6 b7, hs =>
    have hb := hnd _ (by simpa only [Supported] using hs)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.not_lt] at hb
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hb
    have hs' : ∀ {k : Nat} {b : E}, (wd.bytes.toNat ≤ k ∨ Supported (ins.map Prod.fst) b = true) →
        k < wd.bytes.toNat → Supported (ins.map Prod.fst) b = true :=
      fun h hk => h.resolve_left (by omega)
    rw [shareKids]
    apply (shareE_sound w ver ρ hver ins hins b0 h0).step; intro r hr
    apply (whenI_grows w ρ _ _ ins r.2 hr.2 fun c =>
      (shareE_sound w ver ρ hver r.2 hr.2.1 b1 (Supported_mono hr.2.2 b1 (hs' h1 c))).step
        fun r' hr' => SlabSound.pure w _ (hr.2.trans hr'.2)).step
    intro i1 g1
    apply (whenI_grows w ρ _ _ ins i1 g1 fun c =>
      (shareE_sound w ver ρ hver i1 g1.1 b2 (Supported_mono g1.2 b2 (hs' h2 c))).step
        fun r' hr' => SlabSound.pure w _ (g1.trans hr'.2)).step
    intro i2 g2
    apply (whenI_grows w ρ _ _ ins i2 g2 fun c =>
      (shareE_sound w ver ρ hver i2 g2.1 b3 (Supported_mono g2.2 b3 (hs' h3 c))).step
        fun r' hr' => SlabSound.pure w _ (g2.trans hr'.2)).step
    intro i3 g3
    apply (whenI_grows w ρ _ _ ins i3 g3 fun c =>
      (shareE_sound w ver ρ hver i3 g3.1 b4 (Supported_mono g3.2 b4 (hs' h4 c))).step
        fun r' hr' => SlabSound.pure w _ (g3.trans hr'.2)).step
    intro i4 g4
    apply (whenI_grows w ρ _ _ ins i4 g4 fun c =>
      (shareE_sound w ver ρ hver i4 g4.1 b5 (Supported_mono g4.2 b5 (hs' h5 c))).step
        fun r' hr' => SlabSound.pure w _ (g4.trans hr'.2)).step
    intro i5 g5
    apply (whenI_grows w ρ _ _ ins i5 g5 fun c =>
      (shareE_sound w ver ρ hver i5 g5.1 b6 (Supported_mono g5.2 b6 (hs' h6 c))).step
        fun r' hr' => SlabSound.pure w _ (g5.trans hr'.2)).step
    intro i6 g6
    exact whenI_grows w ρ _ _ ins i6 g6 fun c =>
      (shareE_sound w ver ρ hver i6 g6.1 b7 (Supported_mono g6.2 b7 (hs' h7 c))).step
        fun r' hr' => SlabSound.pure w _ (g6.trans hr'.2)
  | .k _, _ => rw [shareKids]; exact SlabSound.pure w _ (Grows.refl hins)
  | .var _, _ => rw [shareKids]; exact SlabSound.pure w _ (Grows.refl hins)
  | .byte _, _ => rw [shareKids]; exact SlabSound.pure w _ (Grows.refl hins)
  | .rd _ _, _ => rw [shareKids]; exact SlabSound.pure w _ (Grows.refl hins)
termination_by (sizeOf e, 0)
end

end SolanaLift.Path
