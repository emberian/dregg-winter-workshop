import SolanaLift.Path.Complete

/-!
# A path whose conditions hold has a satisfying witness

`pathCircuit_sound` reads a satisfying witness of a path circuit back as a run of the path. This
module is the converse: for every environment in which the path's conditions hold, the circuit
the lowering built has a satisfying witness whose public words are the atoms' values followed by
the published outputs' values (`pathCircuit_complete`). With `Circuit.run_eq` that witness is
what running the circuit's definitions computes from the atom words
(`pathCircuit_run_sat`): the prover's witness is the circuit's own `SLRN` run, and it satisfies
the circuit exactly when the conditions hold.

Built on the gadget judgments of `SolanaLift.Path.Complete`. Every expression lowers to a
completable builder for every value of its held words (`compileE_comp`, `shareE_comp`), so
the only facts completeness needs are the conditions themselves (`compileCond_comp`, both
widths) and, for the values of what is lowered, the soundness lemmas the lowering already has
(`Supported`, which `pathCircuit?` checks). No restriction on the path's operations remains: a
path the lowering accepts (`PathSpec.Ok`) is complete.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile Trjitt.Decompile.Sym
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabCall (linWords rowWords mulWords upd eval_congr row_sat_congr
  mul_sat_congr carryWord carryWord_bit)
open PanZk.Zkvm.Word256

set_option autoImplicit false

variable {V : Prop}

/-! ## Expressions -/

/-- Every held form reads only words below `n`. -/
def InsLt (n : Nat) (ins : Inputs) : Prop := ∀ p ∈ ins, LinLt n p.2

theorem stable_insLt (ins : Inputs) : Stable (fun n _ => InsLt n ins) :=
  fun _ _ _ _ hn _ h p hp => (h p hp).mono hn

theorem aluW_comp (ver : Version) (w32 imm : Bool) (op : AluOp) (x y : SlabLin)
    (ak bk : Option UInt64) :
    SlabComp V (aluW ver w32 imm op x y ak bk) (fun n _ => LinLt n x ∧ LinLt n y)
      (fun n _ r => LinLt n r) := by
  unfold aluW
  split
  · exact alu32W_comp ver imm op x y ak bk
  · exact alu64W_comp ver imm op x y ak bk

/-- The input bytes `bytesFrom` finds are held forms. -/
theorem bytesFrom_mem {ins : Inputs} : ∀ {o m : Nat} {is : List SlabLin},
    bytesFrom ins o m = some is → ∀ l ∈ is, ∃ e, (e, l) ∈ ins
  | _, 0, is, h, l, hl => by
    simp only [bytesFrom, Option.some.injEq] at h; subst h; cases hl
  | o, m + 1, is, h, l, hl => by
    simp only [bytesFrom, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨i, hi, r, hr, rfl⟩ := h
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨_, Inputs.find_mem hi⟩
    · exact bytesFrom_mem hr l hl

/-- A step of a node's children: one more form, read below the next word like the ones before. -/
theorem comp_cons {m : SlabM SlabLin} {ins : Inputs}
    (hm : SlabComp V m (fun n _ => InsLt n ins) (fun n _ l => LinLt n l)) (xs : List SlabLin) :
    SlabComp V m (fun n _ => InsLt n ins ∧ ∀ l ∈ xs, LinLt n l)
      (fun n _ x => InsLt n ins ∧ ∀ l ∈ x :: xs, LinLt n l) := by
  have hs : Stable (fun n (_ : Nat → BitVec 64) => InsLt n ins ∧ ∀ l ∈ xs, LinLt n l) :=
    fun _ _ _ _ hn _ h => ⟨fun p hp => (h.1 p hp).mono hn, fun l hl => (h.2 l hl).mono hn⟩
  refine ((hm.frame hs).pre fun _ _ h => ⟨h.1, h⟩).weaken fun _ _ _ h => ⟨h.2.1, fun l hl => ?_⟩
  rcases List.mem_cons.1 hl with rfl | hl
  · exact h.1
  · exact h.2.2 l hl

/-- **Every expression lowers to a completable builder**, for every value of its held forms. -/
theorem compileE_comp (ver : Version) (ins : Inputs) (e : E) :
    SlabComp V (compileE ver ins e) (fun n _ => InsLt n ins) (fun n _ l => LinLt n l) := by
  cases hf : ins.find e with
  | some l =>
    unfold compileE
    rw [hf]
    exact SlabComp.pure' _ fun _ _ h => h _ (Inputs.find_mem hf)
  | none =>
    match e, hf with
    | .k v, hf =>
      rw [compileE, hf]
      exact SlabComp.pure' _ fun n _ _ => LinLt.const n _
    | .rd wd o, hf =>
      rw [compileE, hf]
      rcases his : bytesFrom ins o wd.bytes.toNat with _ | is
      · exact SlabComp.pure' _ fun n _ _ => LinLt.zero n
      · exact (catW_comp 0 _).pre fun n _ h p hp => by
          obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hp
          obtain ⟨e', he⟩ := bytesFrom_mem his l hl
          exact h _ he
    | .bsel i v, hf =>
      rw [compileE, hf]
      exact SlabComp.bind' (compileE_comp ver ins v) fun x => bselW_comp i x
    | .alu w32 imm op a b, hf =>
      rw [compileE, hf]
      refine SlabComp.bind' (((compileE_comp ver ins a).frame (stable_insLt ins)).pre
        fun _ _ h => ⟨h, h⟩) fun x => ?_
      refine SlabComp.bind' (((compileE_comp ver ins b).frame (stable_linLt x)).pre
        fun _ _ h => ⟨h.2, h.1⟩) fun y => ?_
      exact (aluW_comp ver w32 imm op x y _ _).pre fun _ _ h => ⟨h.2, h.1⟩
    | .endian k a, hf =>
      rw [compileE, hf]
      exact SlabComp.bind' (compileE_comp ver ins a) fun x => endianW_comp k x
    | .cat wd b0 b1 b2 b3 b4 b5 b6 b7, hf =>
      rw [compileE, hf]
      refine SlabComp.bind' ((comp_cons (compileE_comp ver ins b0) []).pre
        fun _ _ h => ⟨h, fun _ hl => by cases hl⟩) fun x0 => ?_
      refine SlabComp.bind' (comp_cons (whenW_comp _ fun _ => compileE_comp ver ins b1) _) fun x1 => ?_
      refine SlabComp.bind' (comp_cons (whenW_comp _ fun _ => compileE_comp ver ins b2) _) fun x2 => ?_
      refine SlabComp.bind' (comp_cons (whenW_comp _ fun _ => compileE_comp ver ins b3) _) fun x3 => ?_
      refine SlabComp.bind' (comp_cons (whenW_comp _ fun _ => compileE_comp ver ins b4) _) fun x4 => ?_
      refine SlabComp.bind' (comp_cons (whenW_comp _ fun _ => compileE_comp ver ins b5) _) fun x5 => ?_
      refine SlabComp.bind' (comp_cons (whenW_comp _ fun _ => compileE_comp ver ins b6) _) fun x6 => ?_
      refine SlabComp.bind' (comp_cons (whenW_comp _ fun _ => compileE_comp ver ins b7) _) fun x7 => ?_
      refine (catW_comp 0 _).pre fun n _ h p hp => h.2 p.1 ?_
      have hm := List.mem_of_mem_take hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    | .var _, hf | .byte _, hf =>
      unfold compileE
      simp only [hf]
      exact SlabComp.pure' _ fun n _ _ => LinLt.zero n
termination_by sizeOf e

theorem whenI_comp (c : Prop) [Decidable c] {m : SlabM Inputs} (ins : Inputs)
    {Pre : Nat → (Nat → BitVec 64) → Prop} {Post : Nat → (Nat → BitVec 64) → Inputs → Prop}
    (hm : c → SlabComp V m Pre Post) (hp : ∀ n w, Pre n w → Post n w ins) :
    SlabComp V (whenI c m ins) Pre Post := by
  unfold whenI
  split
  · exact hm (by assumption)
  · exact SlabComp.pure' _ hp

/-- A builder that only adds held forms, read below the next word. -/
abbrev KeyStep (V : Prop) (ins : Inputs) (m : SlabM Inputs) : Prop :=
  SlabComp V m (fun n _ => InsLt n ins)
    (fun n _ i => (∀ k ∈ ins.map Prod.fst, k ∈ i.map Prod.fst) ∧ InsLt n i)

theorem KeyStep.bind {ins : Inputs} {m : SlabM Inputs} {k : Inputs → SlabM Inputs}
    (hm : KeyStep V ins m) (hk : ∀ i, KeyStep V i (k i)) : KeyStep V ins (m >>= k) :=
  SlabComp.bindS (Q := fun i => ∀ k ∈ ins.map Prod.fst, k ∈ i.map Prod.fst)
    (Mid := fun n _ i => InsLt n i) hm fun i hi =>
      (hk i).weaken fun _ _ _ h => ⟨fun k hk => h.1 k (hi k hk), h.2⟩

theorem KeyStep.whenI (c : Prop) [Decidable c] {ins : Inputs} {m : SlabM Inputs}
    (hm : c → KeyStep V ins m) : KeyStep V ins (whenI c m ins) :=
  whenI_comp c ins hm fun _ _ h => ⟨fun _ hk => hk, h⟩

mutual
theorem shareE_comp (ver : Version) (ins : Inputs) (e : E) :
    SlabComp V (shareE ver ins e) (fun n _ => InsLt n ins)
      (fun n _ r => (∀ k ∈ ins.map Prod.fst, k ∈ r.2.map Prod.fst) ∧ LinLt n r.1 ∧ InsLt n r.2) := by
  unfold shareE
  split
  · rename_i l hf
    exact SlabComp.pure' _ fun _ _ h => ⟨fun _ hk => hk, h _ (Inputs.find_mem hf), h⟩
  · rename_i hf
    refine SlabComp.bindS (Q := fun i => ∀ k ∈ ins.map Prod.fst, k ∈ i.map Prod.fst)
      (Mid := fun n _ i => InsLt n i) (shareKids_comp ver ins e) fun i hi => ?_
    refine SlabComp.bind' (((compileE_comp ver i e).frame
      (stable_insLt i)).pre fun _ _ h => ⟨h, h⟩) fun l => ?_
    refine SlabComp.pure' _ fun _ _ h => ⟨fun k hk => List.mem_cons_of_mem _ (hi k hk), h.1,
      fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · exact h.2 p hp
termination_by (sizeOf e, 1)

/-- One child lowered with sharing, keeping only the held forms. -/
theorem shareKid_comp (ver : Version) (ins : Inputs) (e : E) :
    KeyStep V ins (shareE ver ins e >>= fun r => pure r.2) :=
  SlabComp.bind' (shareE_comp ver ins e) fun _ =>
    SlabComp.pure' _ fun _ _ h => ⟨h.1, h.2.2⟩
termination_by (sizeOf e, 2)

theorem shareKids_comp (ver : Version) (ins : Inputs) (e : E) : KeyStep V ins (shareKids ver ins e) := by
  match e with
  | .bsel _ v => rw [shareKids]; exact shareKid_comp ver ins v
  | .endian _ a => rw [shareKids]; exact shareKid_comp ver ins a
  | .alu _ _ _ a b =>
    rw [shareKids]
    refine SlabComp.bindS (Q := fun r => ∀ k ∈ ins.map Prod.fst, k ∈ r.2.map Prod.fst)
      (Mid := fun n _ r => InsLt n r.2)
      ((shareE_comp ver ins a).weaken fun _ _ _ h => ⟨h.1, h.2.2⟩) fun r hr => ?_
    exact (shareKid_comp ver r.2 b).weaken fun _ _ _ h => ⟨fun k hk => h.1 k (hr k hk), h.2⟩
  | .cat wd b0 b1 b2 b3 b4 b5 b6 b7 =>
    rw [shareKids]
    refine SlabComp.bindS (Q := fun r => ∀ k ∈ ins.map Prod.fst, k ∈ r.2.map Prod.fst)
      (Mid := fun n _ r => InsLt n r.2)
      ((shareE_comp ver ins b0).weaken fun _ _ _ h => ⟨h.1, h.2.2⟩) fun r hr => ?_
    refine (KeyStep.bind (KeyStep.whenI _ fun _ => shareKid_comp ver r.2 b1) fun i1 =>
      KeyStep.bind (KeyStep.whenI _ fun _ => shareKid_comp ver i1 b2) fun i2 =>
      KeyStep.bind (KeyStep.whenI _ fun _ => shareKid_comp ver i2 b3) fun i3 =>
      KeyStep.bind (KeyStep.whenI _ fun _ => shareKid_comp ver i3 b4) fun i4 =>
      KeyStep.bind (KeyStep.whenI _ fun _ => shareKid_comp ver i4 b5) fun i5 =>
      KeyStep.bind (KeyStep.whenI _ fun _ => shareKid_comp ver i5 b6) fun i6 =>
      KeyStep.whenI _ fun _ => shareKid_comp ver i6 b7).weaken
        fun _ _ _ h => ⟨fun k hk => h.1 k (hr k hk), h.2⟩
  | .k _ | .var _ | .byte _ | .rd _ _ =>
    rw [shareKids]; exact SlabComp.pure' _ fun _ _ h => ⟨fun _ hk => hk, h⟩
termination_by (sizeOf e, 0)
end

/-! ## Conditions and outputs -/

/-- Held forms that read only words below `n` and, if `V`, hold their values in `ρ`. -/
def InsOk (V : Prop) (ρ : Env) (ins : Inputs) (n : Nat) (w : Nat → BitVec 64) : Prop :=
  (V → InputsHold w ρ ins) ∧ InsLt n ins

theorem stable_insOk (ρ : Env) (ins : Inputs) : Stable (InsOk V ρ ins) :=
  fun _ _ _ _ hn ha h => ⟨fun hv e l hm => by rw [(h.2 _ hm).eval_eq ha]; exact h.1 hv e l hm,
    fun p hp => (h.2 p hp).mono hn⟩

theorem liftW_comp (w32 : Bool) (l : SlabLin) :
    SlabComp V (liftW w32 l) (fun n _ => LinLt n l) (fun n _ r => LinLt n r) := by
  unfold liftW
  split
  · exact shiftW_comp _ l
  · exact SlabComp.pure' _ fun _ _ h => h

/-- A condition that holds in `ρ`, if `V`, a comparison of either width or a call record (which asserts no
row): the rows `compileCond` asserts hold. -/
theorem compileCond_comp (ver : Version) (ρ : Env) (hver : ρ.ver = ver) (ins : Inputs) (c : Cond)
    (hsup : CondSupported (ins.map Prod.fst) c = true) (hc : V → c.holds ρ) :
    SlabComp V (compileCond ver ins c) (InsOk V ρ ins)
      (fun n w i => (∀ k ∈ ins.map Prod.fst, k ∈ i.map Prod.fst) ∧ InsOk V ρ i n w) := by
  cases c with
  | call => exact SlabComp.pure' _ fun _ _ h => ⟨fun k hk => hk, h⟩
  | jcc w32 jc a b t =>
  simp only [CondSupported, Bool.and_eq_true] at hsup
  let A : UInt64 := if w32 then a.eval ρ <<< 32 else a.eval ρ
  let B : UInt64 := if w32 then b.eval ρ <<< 32 else b.eval ρ
  have ht : V → evalJcc64 jc A B = t := fun hv => by
    have hc' : evalJcc w32 jc (a.eval ρ) (b.eval ρ) = t := hc hv
    cases w32
    · simpa [evalJcc, A, B] using hc'
    · simp only [evalJcc, ↓reduceIte] at hc'
      rw [jcc32_shift] at hc'
      simpa [A, B] using hc'
  have hx := (shareE_comp (V := V) ver ins a).andSound (stable_insOk (V := V) ρ ins)
    (fun hv _ w h => shareE_sound w ver ρ hver ins (h.1 hv) a hsup.1)
  unfold compileCond
  refine SlabComp.bindS (Q := fun x => ∀ k ∈ ins.map Prod.fst, k ∈ x.2.map Prod.fst)
    (Mid := fun n w x => LinLt n x.1 ∧ (V → x.1.eval w = (a.eval ρ).toBitVec) ∧ InsOk V ρ x.2 n w)
    ((hx.pre fun _ _ h => ⟨h.2, h⟩).weaken fun _ _ _ h =>
      ⟨h.1.1, h.1.2.1, fun hv => (h.2 hv).1, fun hv => (h.2 hv).2.1, h.1.2.2⟩) fun x hxk => ?_
  have hy := ((shareE_comp (V := V) ver x.2 b).andSound (stable_insOk (V := V) ρ x.2)
    (fun hv _ w h => shareE_sound w ver ρ hver x.2 (h.1 hv) b (Supported_mono hxk b hsup.2))).frame
    (stable_lin1 x.1 fun v => V → v = (a.eval ρ).toBitVec)
  refine SlabComp.bindS (Q := fun y => ∀ k ∈ x.2.map Prod.fst, k ∈ y.2.map Prod.fst)
    (Mid := fun n w y => LinLt n y.1 ∧ (V → y.1.eval w = (b.eval ρ).toBitVec) ∧ InsOk V ρ y.2 n w ∧
      LinLt n x.1 ∧ (V → x.1.eval w = (a.eval ρ).toBitVec))
    ((hy.pre fun _ _ h => ⟨⟨h.2.2.2, h.2.2⟩, h.1, h.2.1⟩).weaken fun _ _ _ h =>
      ⟨h.1.1.1, h.1.1.2.1, fun hv => (h.1.2 hv).1, ⟨fun hv => (h.1.2 hv).2.1, h.1.1.2.2⟩, h.2.1,
        h.2.2⟩) fun y hyk => ?_
  have hx' := ((liftW_comp (V := V) w32 x.1).andSound (stable_lin1 x.1 fun v => V → v = (a.eval ρ).toBitVec)
    (fun hv _ w h => liftW_sound w w32 x.1 _ (h.2 hv))).frame
    ((stable_lin1 y.1 fun v => V → v = (b.eval ρ).toBitVec).and (stable_insOk (V := V) ρ y.2))
  refine SlabComp.bind' (hx'.pre fun _ _ h => ⟨⟨h.2.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    ⟨h.1, h.2.1⟩, h.2.2.1⟩) fun x' => ?_
  have hy' := ((liftW_comp (V := V) w32 y.1).andSound (stable_lin1 y.1 fun v => V → v = (b.eval ρ).toBitVec)
    (fun hv _ w h => liftW_sound w w32 y.1 _ (h.2 hv))).frame
    ((stable_lin1 x' fun v => V → v = A.toBitVec).and (stable_insOk (V := V) ρ y.2))
  refine SlabComp.bind' (hy'.pre fun _ _ h => ⟨⟨h.2.1.1, h.2.1.1, h.2.1.2⟩,
    ⟨h.1.1, h.1.2⟩, h.2.2⟩) fun y' => ?_
  refine SlabComp.bind' (((jcc64W_comp jc x' y' A B t ht).frame (stable_insOk (V := V) ρ y.2)).pre
    fun _ _ h => ⟨⟨h.2.1.1, h.1.1, h.2.1.2, h.1.2⟩, h.2.2⟩) fun _ => ?_
  exact SlabComp.pure' _ fun _ _ h => ⟨fun k hk => hyk k (hxk k hk), h.2⟩

theorem checkConds_comp (ver : Version) (ρ : Env) (hver : ρ.ver = ver) (K : List E) :
    ∀ (ins : Inputs) (cs : List Cond), (∀ k ∈ K, k ∈ ins.map Prod.fst) →
    (∀ c ∈ cs, CondSupported K c = true ∧ (V → c.holds ρ)) →
    SlabComp V (checkConds ver ins cs) (InsOk V ρ ins)
      (fun n w i => (∀ k ∈ K, k ∈ i.map Prod.fst) ∧ InsOk V ρ i n w)
  | ins, [], hK, _ => SlabComp.pure' _ fun _ _ h => ⟨hK, h⟩
  | ins, c :: rest, hK, hs => by
    unfold checkConds
    obtain ⟨h1, h3⟩ := hs c List.mem_cons_self
    refine SlabComp.bindS (Q := fun i => ∀ k ∈ ins.map Prod.fst, k ∈ i.map Prod.fst)
      (Mid := fun n w i => InsOk V ρ i n w) (compileCond_comp ver ρ hver ins c
        (CondSupported_mono hK c h1) h3) fun i hi => ?_
    exact checkConds_comp ver ρ hver K i rest (fun k hk => hi k (hK k hk))
      fun c hc => hs c (List.mem_cons_of_mem _ hc)

/-- Each output word is below `n` and, if `V`, holds its expression's value. -/
def OutsOk (V : Prop) (ρ : Env) (os : List (E × Nat)) (n : Nat) (w : Nat → BitVec 64) : Prop :=
  ∀ p ∈ os, p.2 < n ∧ (V → w p.2 = (p.1.eval ρ).toBitVec)

theorem stable_outsOk (ρ : Env) (os : List (E × Nat)) : Stable (OutsOk V ρ os) :=
  fun _ _ _ _ hn ha h p hp => ⟨Nat.lt_of_lt_of_le (h p hp).1 hn, by
    rw [ha _ (h p hp).1]; exact (h p hp).2⟩

theorem checkOuts_comp (ver : Version) (ρ : Env) (hver : ρ.ver = ver) (K : List E) :
    ∀ (ins : Inputs) (os : List (E × Nat)), (∀ k ∈ K, k ∈ ins.map Prod.fst) →
    (∀ p ∈ os, Supported K p.1 = true) →
    SlabComp V (checkOuts ver ins os) (fun n w => InsOk V ρ ins n w ∧ OutsOk V ρ os n w)
      (fun _ _ _ => True)
  | _, [], _, _ => SlabComp.pure' _ fun _ _ _ => trivial
  | ins, (e, i) :: rest, hK, hs => by
    unfold checkOuts
    have h1 := hs _ List.mem_cons_self
    have hr := ((shareE_comp (V := V) ver ins e).andSound (stable_insOk (V := V) ρ ins)
      (fun hv _ w h => shareE_sound w ver ρ hver ins (h.1 hv) e (Supported_mono hK e h1))).frame
      (stable_outsOk (V := V) ρ ((e, i) :: rest))
    refine SlabComp.bindS (Q := fun r => ∀ k ∈ ins.map Prod.fst, k ∈ r.2.map Prod.fst)
      (Mid := fun n w r => (LinLt n r.1 ∧ (V → r.1.eval w = (e.eval ρ).toBitVec)) ∧
        InsOk V ρ r.2 n w ∧ OutsOk V ρ ((e, i) :: rest) n w)
      ((hr.pre fun _ _ h => ⟨⟨h.1.2, h.1⟩, h.2⟩).weaken fun _ _ _ h =>
        ⟨h.1.1.1, ⟨h.1.1.2.1, fun hv => (h.1.2 hv).1⟩, ⟨fun hv => (h.1.2 hv).2.1, h.1.1.2.2⟩, h.2⟩) fun r hrk => ?_
    refine SlabComp.bind' (((SlabComp.row (SlabAndRow.eqLin r.1 (SlabLin.word i))
      (Pre := fun n w => (LinLt n r.1 ∧ (V → r.1.eval w = (e.eval ρ).toBitVec)) ∧
        OutsOk V ρ ((e, i) :: rest) n w) (Post := fun _ _ _ => True)
      (fun _ _ h => eqLin_words h.1.1 (LinLt.word (h.2 _ List.mem_cons_self).1))
      (fun _ w h hv => (eqLin_sat_iff w _ _).2 (by
        rw [eval_word, h.1.2 hv, (h.2 _ List.mem_cons_self).2 hv]))
      fun _ _ _ => trivial).frame ((stable_insOk (V := V) ρ r.2).and (stable_outsOk (V := V) ρ rest))).pre
      fun _ _ h => ⟨⟨h.1, h.2.2⟩, h.2.1, fun p hp => h.2.2 p (List.mem_cons_of_mem _ hp)⟩)
      fun _ => ?_
    exact (checkOuts_comp ver ρ hver K r.2 rest (fun k hk => hrk k (hK k hk))
      fun p hp => hs p (List.mem_cons_of_mem _ hp)).pre fun _ _ h => h.2

/-! ## The built circuit -/

/-- Every public word and every row of `c` reads only words below its word count, and it has no
uniform blocks and no table reads. -/
def CircScoped (c : SlabCircuit) : Prop :=
  (∀ i ∈ c.pubIoWords, i < c.numWords) ∧ (∀ r ∈ c.andRows, ∀ i ∈ rowWords r, i < c.numWords) ∧
    (∀ r ∈ c.mulRows, ∀ i ∈ mulWords r, i < c.numWords) ∧ c.blocks = [] ∧ c.shoutReads = []

theorem allocRange_idx : ∀ (base n : Nat),
    (allocRangeWords base n).map (·.idx) = List.range' base n
  | _, 0 => rfl
  | base, n + 1 => by
    rw [allocRangeWords, List.map_cons, allocRange_idx (base + 1) n, List.range'_succ]

/-- **A circuit that publishes `N` words first and then only constrains reads only its own words**,
whatever its body is given, and publishes words `0, …, N - 1`; and if `V`, for public values `vals`
satisfying its body's precondition, it has a satisfying witness. -/
theorem build_pub_comp {α : Type} (N : Nat) (body : WVec N → SlabM α)
    (hnp : ∀ v, NoPub (body v)) (Pre : Nat → (Nat → BitVec 64) → Prop)
    (hb : ∀ v : WVec N, v.words.map (·.idx) = List.range N →
      SlabComp V (body v) Pre (fun _ _ _ => True))
    (vals : List (BitVec 64)) (hlen : vals.length = N) (hpre : Pre N fun i => vals.getD i 0#64) :
    StScoped ((allocPubVec N >>= body).run SlabSt.empty).2 ∧
      (∃ w, V → (SlabM.build (allocPubVec N >>= body)).Sat vals w) ∧
      CircScoped (SlabM.build (allocPubVec N >>= body)) ∧
      (SlabM.build (allocPubVec N >>= body)).pubIoWords = List.range N := by
  have hv : ((allocPubVec N).run SlabSt.empty).1.words.map (·.idx) = List.range N := by
    show (allocRangeWords 0 N).map (·.idx) = _
    rw [allocRange_idx, List.range_eq_range']
  have hs1 : StScoped ((allocPubVec N).run SlabSt.empty).2 :=
    ⟨fun r hr => by simp [allocPubVec, SlabSt.empty] at hr,
     fun r hr => by simp [allocPubVec, SlabSt.empty] at hr⟩
  have hr1 : ((allocPubVec N).run SlabSt.empty).2.RowsSat fun i => vals.getD i 0#64 :=
    ⟨fun r hr => by simp [allocPubVec, SlabSt.empty] at hr,
     fun r hr => by simp [allocPubVec, SlabSt.empty] at hr⟩
  have hn1 : ((allocPubVec N).run SlabSt.empty).2.nextWord = N := by
    simp [allocPubVec, SlabSt.empty]
  have hp1 : ((allocPubVec N).run SlabSt.empty).2.pubIoRev.reverse = List.range N := by
    simpa [allocPubVec, SlabSt.empty, WVec.indices] using hv
  obtain ⟨hsc, w', ha, hrows, -⟩ := hb _ hv _ _ hs1 (fun _ => hr1) (by rw [hn1]; exact hpre)
  have hpub := hnp ((allocPubVec N).run SlabSt.empty).1 ((allocPubVec N).run SlabSt.empty).2
  have hnext := ((body ((allocPubVec N).run SlabSt.empty).1).lawful
    ((allocPubVec N).run SlabSt.empty).2).next_le
  rw [hn1] at ha hnext
  refine ⟨by rw [SlabM.run_bind]; exact hsc, ?_⟩
  simp only [SlabM.build, SlabM.run_bind, SlabSt.toCircuit]
  rw [hpub, hp1]
  refine ⟨⟨w', fun hV => ⟨by simp [hlen], fun k hk hkw => ?_, fun r hr => ?_, fun r hr => ?_,
    fun rd hrd => ?_⟩⟩, ⟨fun i hi => ?_, fun r hr i hi => ?_, fun r hr i hi => ?_, rfl, rfl⟩, rfl⟩
  · simp only [List.getElem_range]
    rw [ha k (by simpa using hkw)]
    show vals.getD k 0#64 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  · simp only [SlabCircuit.allAndRows, List.flatMap_nil, List.nil_append, List.mem_reverse] at hr
    exact (hrows hV).1 r hr
  · exact (hrows hV).2 r (List.mem_reverse.1 hr)
  · simp [SlabCircuit.allShoutReads] at hrd
  · exact Nat.lt_of_lt_of_le (List.mem_range.1 hi) hnext
  · exact hsc.1 r (List.mem_reverse.1 hr) i hi
  · exact hsc.2 r (List.mem_reverse.1 hr) i hi

/-- The public words of a path's circuit in `ρ`: the atoms' values, then the published outputs',
then the call records' request words'. -/
def pathPub (P : PathSpec) (ρ : Env) : List (BitVec 64) :=
  (P.atoms ++ published P.outs ++ P.reqs).map fun e => (e.eval ρ).toBitVec

theorem pathPub_length (P : PathSpec) (ρ : Env) : (pathPub P ρ).length = P.size := by
  simp [pathPub, PathSpec.size, Nat.add_assoc]

/-- For a path the lowering accepts (`hok`, a computation) and an environment of its version: the state
that `lowerPath` builds reads only words that it committed, so its circuit reads only its own words, and
it publishes words `0, …, P.size - 1`; and if `V`, the path's conditions holding then, a witness satisfies
the circuit with public words `pathPub P ρ`. -/
theorem lowerPath_comp (P : PathSpec) (hok : P.Ok = true) (ρ : Env)
    (hver : ρ.ver = P.ver) (hconds : V → ∀ c ∈ P.conds, c.holds ρ) :
    StScoped ((lowerPath P).run SlabSt.empty).2 ∧
      (∃ w, V → (SlabM.build (lowerPath P)).Sat (pathPub P ρ) w) ∧
      CircScoped (SlabM.build (lowerPath P)) ∧
      (SlabM.build (lowerPath P)).pubIoWords = List.range P.size := by
  simp only [PathSpec.Ok, Bool.and_eq_true, List.all_eq_true] at hok
  have hA : P.atoms.length + (published P.outs).length + P.reqs.length = P.size := rfl
  let os : List (E × Nat) := (published P.outs).zip ((List.range P.size).drop P.atoms.length)
  let rs : List (E × Nat) :=
    P.reqs.zip ((List.range P.size).drop (P.atoms.length + (published P.outs).length))
  have hpub : ∀ k (hk : k < P.size), (pathPub P ρ).getD k 0#64 =
      (((P.atoms ++ published P.outs ++ P.reqs)[k]'(by simp; omega)).eval ρ).toBitVec := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [pathPub_length]; omega)]
    simp only [pathPub, List.getElem_map, Option.getD_some]
  refine build_pub_comp P.size _ (fun _ => NoPub.bind (checkConds_noPub _ _ _) fun _ =>
      NoPub.bind (checkOuts_noPub _ _ _) fun _ => NoPub.bind (checkOuts_noPub _ _ _) fun _ =>
        NoPub.pure _)
    (fun n w => InsOk V ρ (atomIns P.atoms (List.range P.size)) n w ∧ OutsOk V ρ os n w ∧
      OutsOk V ρ rs n w)
    (fun v hv => ?_) _ (pathPub_length P ρ) ?_
  · rw [hv]
    have hkeys : ∀ k ∈ P.atoms, k ∈ (atomIns P.atoms (List.range P.size)).map Prod.fst := by
      rw [atomIns, List.map_fst_zip (by simp; omega)]
      exact fun k hk => hk
    refine SlabComp.bindS (Q := fun i => ∀ k ∈ P.atoms, k ∈ i.map Prod.fst)
      (Mid := fun n w i => InsOk V ρ i n w ∧ OutsOk V ρ os n w ∧ OutsOk V ρ rs n w)
      (((checkConds_comp P.ver ρ hver P.atoms _ P.conds hkeys fun c hc =>
        ⟨hok.1 c hc, fun hv => hconds hv c hc⟩).frame ((stable_outsOk (V := V) ρ os).and (stable_outsOk (V := V) ρ rs))).weaken
        fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩) fun ins hins => ?_
    refine SlabComp.bind' (((checkOuts_comp P.ver ρ hver P.atoms ins os hins fun p hp =>
        hok.2 _ (List.mem_filter.1 (List.of_mem_zip hp).1).1).frame
      ((stable_insOk (V := V) ρ ins).and (stable_outsOk (V := V) ρ rs))).pre
        fun n w (h : InsOk V ρ ins n w ∧ OutsOk V ρ os n w ∧ OutsOk V ρ rs n w) => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩)
      fun _ => ?_
    refine SlabComp.bind' ((checkOuts_comp P.ver ρ hver P.atoms ins rs hins fun p hp =>
      reqs_supported hok.1 p.1 (List.of_mem_zip hp).1).pre
        fun n w (h : True ∧ InsOk V ρ ins n w ∧ OutsOk V ρ rs n w) => h.2)
      fun _ => SlabComp.pure' _ fun _ _ _ => trivial
  · refine ⟨⟨fun _ e l hm => ?_, fun p hp => ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hm
      simp only [atomIns, List.length_zip, List.length_map, List.length_range] at hk
      simp only [atomIns, List.getElem_zip, List.getElem_map, List.getElem_range,
        Prod.mk.injEq] at hke
      obtain ⟨rfl, rfl⟩ := hke
      rw [eval_word, hpub k (by omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_left (show k < P.atoms.length by omega)]
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      simp only [atomIns, List.length_zip, List.length_map, List.length_range] at hk
      simp only [atomIns, List.getElem_zip, List.getElem_map, List.getElem_range]
      exact LinLt.word (by omega)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      simp only [os, List.length_zip, List.length_drop, List.length_range] at hj
      simp only [os, List.getElem_zip, List.getElem_drop, List.getElem_range]
      refine ⟨by omega, fun _ => ?_⟩
      rw [hpub _ (by omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (show P.atoms.length ≤ P.atoms.length + j by omega)]
      simp
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      simp only [rs, List.length_zip, List.length_drop, List.length_range] at hj
      simp only [rs, List.getElem_zip, List.getElem_drop, List.getElem_range]
      refine ⟨by omega, fun _ => ?_⟩
      rw [hpub _ (by omega), List.getElem_append_right (by simp)]
      simp

/-- **Whatever path the compiler is given, it builds a state that reads only words it committed**: also
of a path whose conditions no environment has. -/
theorem lowerPath_scoped (P : PathSpec) (hok : P.Ok = true) :
    StScoped ((lowerPath P).run SlabSt.empty).2 :=
  (lowerPath_comp (V := False) P hok ⟨P.ver, ByteArray.empty, [], {}⟩ rfl fun h => h.elim).1

/-- A circuit that `pathCircuit?` built reads only its own words and publishes its first ones. -/
theorem pathCircuit_scoped {P : PathSpec} {c : SlabCircuit} (hc : pathCircuit? P = some c) :
    CircScoped c ∧ c.pubIoWords = List.range P.size := by
  unfold pathCircuit? at hc
  split at hc
  · rename_i hok
    cases hc
    exact (lowerPath_comp (V := False) P hok ⟨P.ver, ByteArray.empty, [], {}⟩ rfl fun h => h.elim).2.2
  · cases hc

/-- **Completeness of the lowering.** For a path the lowering accepts (`hok`, a computation), and every
environment of the path's version (`hver`) in which every condition of the path holds (`hconds`), the circuit
`lowerPath` builds has a satisfying witness whose public words are the atoms' values followed by
the published outputs' values. -/
theorem lowerPath_complete (P : PathSpec) (hok : P.Ok = true) (ρ : Env)
    (hver : ρ.ver = P.ver) (hconds : ∀ c ∈ P.conds, c.holds ρ) :
    ∃ w, (SlabM.build (lowerPath P)).Sat (pathPub P ρ) w :=
  let ⟨w, h⟩ := (lowerPath_comp (V := True) P hok ρ hver fun _ => hconds).2.1
  ⟨w, h trivial⟩

/-- **The built path circuit has a witness whenever the path's conditions hold.** For the circuit
`pathCircuit?` built (`hc`, a computation `solana-lift-mixed` evaluates) and every environment of its version (`hver`) in which its conditions hold
(`hconds`): a witness satisfies it with public words `pathPub P ρ`. -/
theorem pathCircuit_complete {P : PathSpec} {c : SlabCircuit} (hc : pathCircuit? P = some c)
    (ρ : Env) (hver : ρ.ver = P.ver) (hconds : ∀ cd ∈ P.conds, cd.holds ρ) :
    ∃ w, c.Sat (pathPub P ρ) w := by
  unfold pathCircuit? at hc
  split at hc
  · rename_i hok
    cases hc
    exact lowerPath_complete P hok ρ hver hconds
  · cases hc

/-- A scoped circuit's satisfaction reads only its own words. -/
theorem sat_congr_scoped {c : SlabCircuit} (hc : CircScoped c) {pubIo : List (BitVec 64)}
    {w w' : Nat → BitVec 64} (hs : c.Sat pubIo w) (hw : ∀ k, k < c.numWords → w' k = w k) :
    c.Sat pubIo w' := by
  obtain ⟨hpub, hrd, hmul, hbl, hsr⟩ := hc
  obtain ⟨hlen, hio, hand, hm, _⟩ := hs
  refine ⟨hlen, fun k hk hkw => ?_, fun r hr => ?_, fun r hr => ?_, fun rd hrd' => ?_⟩
  · rw [hw _ (hpub _ (List.getElem_mem hkw))]; exact hio k hk hkw
  · have hr' : r ∈ c.andRows := by simpa [SlabCircuit.allAndRows, hbl] using hr
    exact (row_sat_congr fun i hi => (hw i (hrd r hr' i hi)).symm).1 (hand r hr)
  · exact (mul_sat_congr fun i hi => (hw i (hmul r hr i hi)).symm).1 (hm r hr)
  · simp [SlabCircuit.allShoutReads, hbl, hsr] at hrd'

/-- **The circuit's definitions compute a satisfying witness.** For the circuit `pathCircuit?`
built of a path, definitions `ds` that `runOk` accepts from the atom words
`0, …, P.atoms.length - 1` (`hok`, a computation: `solana-lift-path` checks the order
`Circuit.schedule` finds), any environment of the path's version in which its conditions hold,
and any starting words whose atom words are the atoms' values in that environment (`hw0`):
running the definitions (`Circuit.run`, what `LoadedSlabCircuit::run` does with the `SLRN`
bytes) gives a witness that satisfies the circuit with public words `pathPub P ρ`. -/
theorem pathCircuit_run_sat {P : PathSpec} {c : SlabCircuit} (hc : pathCircuit? P = some c)
    (ds : List Dsig.Compiler.SlabCall.Def)
    (hok : (Dsig.Compiler.SlabCall.Circuit.mk c []).runOk (fun _ => none)
      (List.range P.atoms.length) ds = true)
    (ρ : Env) (hver : ρ.ver = P.ver) (hconds : ∀ cd ∈ P.conds, cd.holds ρ)
    (w0 : Nat → BitVec 64)
    (hw0 : ∀ k, k < P.atoms.length → w0 k = ((P.atoms.getD k (.k 0)).eval ρ).toBitVec) :
    c.Sat (pathPub P ρ) ((Dsig.Compiler.SlabCall.Circuit.mk c []).run (fun _ => none) ds w0) := by
  obtain ⟨w, hsat⟩ := pathCircuit_complete hc ρ hver hconds
  obtain ⟨hsc, hpw⟩ := pathCircuit_scoped hc
  have hfn : Dsig.Compiler.SlabCall.FnOk (Dsig.Compiler.SlabCall.Circuit.mk c []) (fun _ => none) :=
    fun _ _ _ _ h => by cases h
  have hA : P.atoms.length ≤ P.size := by simp [PathSpec.size]; omega
  refine sat_congr_scoped hsc hsat fun k hk =>
    Dsig.Compiler.SlabCall.Circuit.run_eq _ _ hfn _ ds hok (pathPub P ρ) w w0
      ((Dsig.Compiler.SlabCall.Circuit.sat_base c _ w).2 hsat) (fun i hi => ?_) k hk
  have hi' := List.mem_range.1 hi
  have hkw : i < c.pubIoWords.length := by rw [hpw, List.length_range]; omega
  have := hsat.2.1 i (by rw [pathPub_length]; omega) hkw
  simp only [hpw, List.getElem_range] at this
  rw [this, hw0 i hi']
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  show _ = ((P.atoms ++ published P.outs ++ P.reqs).map fun e => (e.eval ρ).toBitVec)[i]'(by simp; omega)
  rw [List.getElem_map, List.getElem_append_left (by simp; omega), List.getElem_append_left hi']

end SolanaLift.Path
