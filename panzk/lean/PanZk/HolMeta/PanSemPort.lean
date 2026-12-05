import PanZk.HolMeta.LinkFastSem
import PanZk.Pancake.Pan
import PanZk.Tactics.PanStep
import PanZk.Tactics.HolMetaTac

/-!
# Port Equation: HOL4 `panSem$evaluate` ↔ Lean `PanZk.Pancake.Pan.evaluate`

Relates the standard HOL model interpretation (`PanZk.HolMeta.Model`) of the
defining equations of `HOL4.panSem.evaluate` (checked in `articles/pancake/panSem.ot.art.xz`,
export `[139]`) to `PanZk.Pancake.Pan.evaluate` for every shared-memory-free
Pancake program (`noShMem`) under deterministic FFI.

Main results:
- `Pan.evaluate_tot_inv`: totality, clock monotonicity (`s1.clock ≤ s.clock`,
  hence `fixClock s s1 = s1`), code invariance, and map-key distinctness
  (`StateWF`) for `Pan.evaluate` on `noShMem` programs.
- `pan_evaluate_port_forward`: for any HOL `Model` and faithful representation
  `R : PanSemRep M` satisfying `PanEvaluateEquations M R` (the 18 `noShMem`
  defining equations of `HOL4.panSem.evaluate`), every execution of
  `Pan.evaluate p s = .ok (r, s1)` agrees with `R.holEvaluate` in `M`.
- `pan_evaluate_port`: full bi-implication (`↔`) under carrier injectivity.
- `pan_evaluate_port_nonvacuous`: concrete standard HOL `Model` (`StdBase`)
  witnessing that `PanSemRep M ∧ PanEvaluateEquations M R` is satisfiable.
-/

namespace PanZk.HolMeta

open PanZk.OpenTheory
open PanZk.Pancake
open PanZk.Tactics.PanStep PanZk.Tactics.HolMetaTac
open Classical

/-! ## Section 1: `noShMem`, `StateWF`, and `Pan.evaluate` invariants -/

/-- A Pancake program contains no shared-memory load or store operations. -/
def noShMem : Pan.Prog → Prop
  | .Skip | .Annot _ _ | .Assign _ _ _ | .Store _ _ | .Store32 _ _ | .StoreByte _ _
  | .Break | .Continue | .Return _ | .Raise _ _ | .Tick | .ExtCall _ _ _ _ _ => True
  | .Dec _ _ _ body => noShMem body
  | .Seq p1 p2 => noShMem p1 ∧ noShMem p2
  | .If _ t e => noShMem t ∧ noShMem e
  | .While _ body => noShMem body
  | .Call callType _ _ =>
      match callType with
      | some (_, some (_, _, handler)) => noShMem handler
      | _ => True
  | .DecCall _ _ _ _ cont => noShMem cont
  | .ShMemLoad _ _ _ _ | .ShMemStore _ _ _ => False

/-- Every function body in `code` is shared-memory-free. -/
def noShMemCode (code : List (Name × Pan.Function)) : Prop :=
  ∀ entry, entry ∈ code → noShMem entry.2.body

/-- Distinct keys in an association list (representing a HOL4 finite map). -/
def NoDupKeys {α β : Type} (m : List (α × β)) : Prop :=
  (m.map Prod.fst).Nodup

/-- Well-formedness of a `PanState`'s association-list finite maps. -/
structure StateWF (s : PanState) : Prop where
  locals_nodup : NoDupKeys s.locals
  globals_nodup : NoDupKeys s.globals
  memory_nodup : NoDupKeys s.memory

/-- Extensional equivalence of two association lists as finite maps. -/
def MapEquiv {α β : Type} [BEq α] (m1 m2 : List (α × β)) : Prop :=
  ∀ k, lookup k m1 = lookup k m2

/-- Extensional equivalence of `PanState`s modulo association-list ordering. -/
structure StateEquiv (s1 s2 : PanState) : Prop where
  locals_eq : MapEquiv s1.locals s2.locals
  globals_eq : MapEquiv s1.globals s2.globals
  eshapes_eq : s1.eshapes = s2.eshapes
  memaddrs_eq : s1.memaddrs = s2.memaddrs
  memory_eq : MapEquiv s1.memory s2.memory
  sh_memaddrs_eq : s1.sh_memaddrs = s2.sh_memaddrs
  clock_eq : s1.clock = s2.clock
  be_eq : s1.be = s2.be
  base_addr_eq : s1.base_addr = s2.base_addr
  top_addr_eq : s1.top_addr = s2.top_addr
  code_eq : s1.code = s2.code
  ffi_eq : s1.ffi = s2.ffi
  io_events_eq : s1.io_events = s2.io_events

theorem StateEquiv.refl (s : PanState) : StateEquiv s s :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Helper lemmas on `shapeEq`, `allDistinct`, `lookup`, `insert`, `erase`, `memory` -/

theorem shapeEq_iff (s1 s2 : Pan.Shape) : Pan.shapeEq s1 s2 = true ↔ s1 = s2 :=
  shapeEq_iff_eq s1 s2

theorem shapesEq_iff (xs ys : List Pan.Shape) : Pan.shapesEq xs ys = true ↔ xs = ys :=
  shapesEq_iff_eq xs ys

theorem allDistinct_nodup {α : Type} [BEq α] [LawfulBEq α] :
    (xs : List α) → allDistinct xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
        beq_iff_eq] at h
      refine List.nodup_cons.mpr ⟨?_, allDistinct_nodup xs h.2⟩
      intro hmem
      exact absurd (h.1 x hmem) (by simp)

theorem map_fst_insert_subset {α β : Type} [BEq α] [LawfulBEq α] (k : α) (v : β) :
    (m : List (α × β)) → ∀ x, x ∈ (Pancake.insert k v m).map Prod.fst → x = k ∨ x ∈ m.map Prod.fst
  | [], x, hx => by simp [Pancake.insert] at hx; exact Or.inl hx
  | (k', v') :: rest, x, hx => by
      simp only [Pancake.insert] at hx
      split at hx
      · rename_i heq
        simp only [List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hx)
      · simp only [List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Or.inr List.mem_cons_self
        · rcases map_fst_insert_subset k v rest x hx with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hmem)

theorem nodup_insert {α β : Type} [BEq α] [LawfulBEq α] (k : α) (v : β) :
    (m : List (α × β)) → NoDupKeys m → NoDupKeys (Pancake.insert k v m)
  | [], _ => by simp [NoDupKeys, Pancake.insert]
  | (k', v') :: rest, h => by
      simp only [NoDupKeys, List.map_cons, List.nodup_cons] at h
      simp only [NoDupKeys, Pancake.insert]
      split
      · rename_i heq
        have hk : k = k' := eq_of_beq heq
        subst hk
        simp only [List.map_cons, List.nodup_cons]
        exact h
      · rename_i hne
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hmem => ?_, nodup_insert k v rest h.2⟩
        rcases map_fst_insert_subset k v rest k' hmem with rfl | hmem'
        · exact hne (beq_self_eq_true _)
        · exact h.1 hmem'

theorem map_fst_erase_subset {α β : Type} [BEq α] [LawfulBEq α] (k : α) :
    (m : List (α × β)) → ∀ x, x ∈ (Pancake.erase k m).map Prod.fst → x ∈ m.map Prod.fst
  | [], _, hx => by simp [Pancake.erase] at hx
  | (k', v') :: rest, x, hx => by
      simp only [Pancake.erase] at hx
      split at hx
      · exact List.mem_cons_of_mem _ hx
      · simp only [List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (map_fst_erase_subset k rest x hx)

theorem nodup_erase {α β : Type} [BEq α] [LawfulBEq α] (k : α) :
    (m : List (α × β)) → NoDupKeys m → NoDupKeys (Pancake.erase k m)
  | [], _ => List.nodup_nil
  | (k', v') :: rest, h => by
      simp only [NoDupKeys, List.map_cons, List.nodup_cons] at h
      simp only [NoDupKeys, Pancake.erase]
      split
      · exact h.2
      · simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun hmem => h.1 (map_fst_erase_subset k rest k' hmem), nodup_erase k rest h.2⟩

theorem nodup_restoreLocal (orig : List (Name × Pan.Value)) (v : Name)
    (locals : List (Name × Pan.Value)) (h : NoDupKeys locals) :
    NoDupKeys (Pan.restoreLocal orig v locals) := by
  simp only [Pan.restoreLocal]
  cases Pancake.lookup v orig
  · exact nodup_erase v locals h
  · exact nodup_insert v _ locals h

theorem panLookup_mem {α β : Type} [BEq α] [LawfulBEq α] :
    (k : α) → (m : List (α × β)) → (v : β) → Pancake.lookup k m = some v → (k, v) ∈ m
  | _, [], _, h => by simp [Pancake.lookup] at h
  | k, (k', v') :: rest, v, h => by
      simp only [Pancake.lookup] at h
      split at h
      · rename_i heq
        have hk := eq_of_beq heq; subst hk
        cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (panLookup_mem k rest v h)

theorem nodup_memStoreWord {ma : List Word} {m m' : List (Word × WordLab)} {a : Word} {v : WordLab}
    (hm : NoDupKeys m) (h : memStoreWord ma m a v = some m') : NoDupKeys m' := by
  simp only [memStoreWord] at h
  split at h
  · cases h; exact nodup_insert a v m hm
  · cases h

theorem nodup_memStoreByte {ma : List Word} {m m' : List (Word × WordLab)} {be : Bool}
    {a : Word} {b : Word8} (hm : NoDupKeys m) (h : memStoreByte ma m be a b = some m') :
    NoDupKeys m' := by
  simp only [memStoreByte, bind, Option.bind] at h
  cases h1 : memLoadWord ma m (byteAlign a) with
  | none => simp [h1] at h
  | some wl =>
      simp only [h1] at h
      cases wl with
      | Word w => exact nodup_memStoreWord hm h

theorem nodup_memStore32 {ma : List Word} {m m' : List (Word × WordLab)} {be : Bool}
    {a v : Word} (hm : NoDupKeys m) (h : memStore32 ma m be a v = some m') : NoDupKeys m' := by
  simp only [memStore32] at h
  split at h
  · cases h
  · simp only [bind, Option.bind] at h
    cases h0 : memStoreByte ma m be a (getByte32 0 (BitVec.ofNat 32 v.toNat) be) with
    | none => rw [h0] at h; cases h
    | some m0 =>
        rw [h0] at h; dsimp only at h
        have hm0 := nodup_memStoreByte hm h0
        cases h1 : memStoreByte ma m0 be (a + 1) (getByte32 1 (BitVec.ofNat 32 v.toNat) be) with
        | none => rw [h1] at h; cases h
        | some m1 =>
            rw [h1] at h; dsimp only at h
            have hm1 := nodup_memStoreByte hm0 h1
            cases h2 : memStoreByte ma m1 be (a + 2) (getByte32 2 (BitVec.ofNat 32 v.toNat) be) with
            | none => rw [h2] at h; cases h
            | some m2 =>
                rw [h2] at h; dsimp only at h
                exact nodup_memStoreByte (nodup_memStoreByte hm1 h2) h

theorem nodup_memStores {a : Word} {vs : List WordLab} {ma : List Word}
    {m m' : List (Word × WordLab)} (hm : NoDupKeys m)
    (h : Pan.memStores a vs ma m = some m') : NoDupKeys m' := by
  induction vs generalizing a m with
  | nil => simp [Pan.memStores] at h; subst h; exact hm
  | cons v rest ih =>
      simp only [Pan.memStores, bind, Option.bind] at h
      cases h1 : memStoreWord ma m a v with
      | none => simp [h1] at h
      | some m1 =>
          simp only [h1] at h
          exact ih (nodup_memStoreWord hm h1) h

theorem nodup_writeBytes {ma : List Word} {be : Bool} {a : Word} {bs : List Word8}
    {m : List (Word × WordLab)} (hm : NoDupKeys m) :
    NoDupKeys (writeBytes ma be a bs m) := by
  induction bs generalizing a with
  | nil => exact hm
  | cons b rest ih =>
      simp only [writeBytes]
      have ht := ih (a := a + 1)
      cases hs : memStoreByte ma (writeBytes ma be (a + 1) rest m) be a b with
      | none => exact ht
      | some u => exact nodup_memStoreByte ht hs

theorem lookupCode_inv {code : List (Name × Pan.Function)} {fn : Name} {args : List Pan.Value}
    {body : Pan.Prog} {newLocals : List (Name × Pan.Value)}
    (hcode : noShMemCode code)
    (h : Pan.lookupCode code fn args = some (body, newLocals)) :
    noShMem body ∧ NoDupKeys newLocals := by
  simp only [Pan.lookupCode, bind, Option.bind] at h
  cases hlu : Pancake.lookup fn code with
  | none => simp [hlu] at h
  | some f =>
      simp only [hlu] at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have hmem := panLookup_mem fn code f hlu
        have hnd := allDistinct_nodup _ hcond.1.1
        have hlen : (f.params.map Pan.Param.name).length = args.length := by
          simp [hcond.1.2]
        have hfst : ((f.params.map Pan.Param.name).zip args).map Prod.fst =
            f.params.map Pan.Param.name := by
          rw [List.map_fst_zip (by omega)]
        exact ⟨hcode (fn, f) hmem, by simp only [NoDupKeys, hfst]; exact hnd⟩
      · cases h

theorem fixClock_eq_of_le {s s1 : PanState} (h : s1.clock ≤ s.clock) :
    Pan.fixClock s s1 = s1 := by
  simp only [Pan.fixClock]
  have hm : min s.clock s1.clock = s1.clock := Nat.min_eq_right h
  cases s1; simp [hm]

/-- Totality, clock monotonicity, code invariance, and finite-map distinctness
for `Pan.evaluate` on shared-memory-free programs. -/
theorem pan_evaluate_tot_inv (p : Pan.Prog) (s : PanState)
    (hNoSh : noShMem p) (hCode : noShMemCode s.code) (hWF : StateWF s) :
    ∃ r s1, Pan.evaluate p s = .ok (r, s1) ∧ s1.clock ≤ s.clock ∧
      s1.code = s.code ∧ StateWF s1 :=
  match p, hNoSh with
  | .Skip, _ => by
      exact ⟨none, s, by simp [Pan.evaluate], Nat.le_refl _, rfl, hWF⟩
  | .Annot _ _, _ => by
      exact ⟨none, s, by simp [Pan.evaluate], Nat.le_refl _, rfl, hWF⟩
  | .Break, _ => by
      exact ⟨some .Break, s, by simp [Pan.evaluate], Nat.le_refl _, rfl, hWF⟩
  | .Continue, _ => by
      exact ⟨some .Continue, s, by simp [Pan.evaluate], Nat.le_refl _, rfl, hWF⟩
  | .ShMemLoad _ _ _ _, hNoSh => absurd hNoSh id
  | .ShMemStore _ _ _, hNoSh => absurd hNoSh id
  | .Dec v sh e body, hNoSh => by
      unfold Pan.evaluate
      cases he : Pan.eval s e with
      | none => exact ⟨some .Error, s, rfl, Nat.le_refl _, rfl, hWF⟩
      | some val =>
          have hWF' : StateWF { s with locals := insert v val s.locals } :=
            ⟨nodup_insert v val s.locals hWF.locals_nodup, hWF.globals_nodup, hWF.memory_nodup⟩
          obtain ⟨r, st, hrec, hclk, hcd, hWFst⟩ :=
            pan_evaluate_tot_inv body { s with locals := insert v val s.locals } hNoSh hCode hWF'
          refine ⟨r, { st with locals := Pan.restoreLocal s.locals v st.locals },
            by simp [hrec, bind, Except.bind], hclk, hcd,
            ⟨nodup_restoreLocal s.locals v st.locals hWFst.locals_nodup,
              hWFst.globals_nodup, hWFst.memory_nodup⟩⟩
  | .Assign kind v src, _ => by
      unfold Pan.evaluate
      cases he : Pan.eval s src with
      | none => exact ⟨some .Error, s, rfl, Nat.le_refl _, rfl, hWF⟩
      | some val =>
          by_cases hv : Pan.isValidValue s kind v val = true
          · simp only [hv, ite_true]
            refine ⟨none, Pan.setKVar kind v val s, rfl, ?_, ?_, ?_⟩
            · cases kind <;> exact Nat.le_refl _
            · cases kind <;> rfl
            · cases kind with
              | Local => exact ⟨nodup_insert v val s.locals hWF.locals_nodup, hWF.globals_nodup, hWF.memory_nodup⟩
              | Global => exact ⟨hWF.locals_nodup, nodup_insert v val s.globals hWF.globals_nodup, hWF.memory_nodup⟩
          · simp only [hv, Bool.false_eq_true, ite_false]
            exact ⟨some .Error, s, rfl, Nat.le_refl _, rfl, hWF⟩
  | .Store dest src, _ => by
      unfold Pan.evaluate
      pan_split_word h1 : Pan.eval s dest as addr
      pan_split_opt h2 : Pan.eval s src as val
      pan_split_opt hms : Pan.memStores addr (Pan.flatten val) s.memaddrs s.memory as mem'
      exact ⟨none, { s with memory := mem' }, rfl, Nat.le_refl _, rfl,
        ⟨hWF.locals_nodup, hWF.globals_nodup, nodup_memStores hWF.memory_nodup hms⟩⟩
  | .Store32 dest src, _ => by
      unfold Pan.evaluate
      pan_split_opt h1 : (Pan.eval s dest >>= Pan.asWord) as addr
      pan_split_opt h2 : (Pan.eval s src >>= Pan.asWord) as val
      pan_split_opt hms : memStore32 s.memaddrs s.memory s.be addr val as mem'
      exact ⟨none, { s with memory := mem' }, rfl, Nat.le_refl _, rfl,
        ⟨hWF.locals_nodup, hWF.globals_nodup, nodup_memStore32 hWF.memory_nodup hms⟩⟩
  | .StoreByte dest src, _ => by
      unfold Pan.evaluate
      pan_split_opt h1 : (Pan.eval s dest >>= Pan.asWord) as addr
      pan_split_opt h2 : (Pan.eval s src >>= Pan.asWord) as val
      pan_split_opt hms : memStoreByte s.memaddrs s.memory s.be addr (BitVec.ofNat 8 val.toNat) as mem'
      exact ⟨none, { s with memory := mem' }, rfl, Nat.le_refl _, rfl,
        ⟨hWF.locals_nodup, hWF.globals_nodup, nodup_memStoreByte hWF.memory_nodup hms⟩⟩
  | .Seq p1 p2, hNoSh => by
      unfold Pan.evaluate
      obtain ⟨r1, st1, hrec1, hclk1, hcd1, hWF1⟩ :=
        pan_evaluate_tot_inv p1 s hNoSh.1 hCode hWF
      have hfix : Pan.fixClock s st1 = st1 := fixClock_eq_of_le hclk1
      simp only [hrec1, bind, Except.bind, hfix]
      cases r1 with
      | some res => exact ⟨some res, st1, rfl, hclk1, hcd1, hWF1⟩
      | none =>
          obtain ⟨r2, st2, hrec2, hclk2, hcd2, hWF2⟩ :=
            pan_evaluate_tot_inv p2 st1 hNoSh.2 (hcd1 ▸ hCode) hWF1
          exact ⟨r2, st2, hrec2, Nat.le_trans hclk2 hclk1, hcd2.trans hcd1, hWF2⟩
  | .If cond t e, hNoSh => by
      unfold Pan.evaluate
      cases he : Pan.eval s cond with
      | none => exact ⟨some .Error, s, rfl, Nat.le_refl _, rfl, hWF⟩
      | some v =>
          cases v with
          | Struct _ => exact ⟨some .Error, s, rfl, Nat.le_refl _, rfl, hWF⟩
          | Val wl =>
              cases wl with
              | Word w =>
                  by_cases hw : (w != 0) = true
                  · simp only [hw, ite_true]
                    exact pan_evaluate_tot_inv t s hNoSh.1 hCode hWF
                  · simp only [hw, Bool.false_eq_true, ite_false]
                    exact pan_evaluate_tot_inv e s hNoSh.2 hCode hWF
  | .While cond body, hNoSh => by
      unfold Pan.evaluate
      cases he : Pan.eval s cond with
      | none => exact ⟨some .Error, s, rfl, Nat.le_refl _, rfl, hWF⟩
      | some v =>
          cases v with
          | Struct _ => exact ⟨some .Error, s, rfl, Nat.le_refl _, rfl, hWF⟩
          | Val wl =>
              cases wl with
              | Word w =>
                  by_cases hw : (w == 0) = true
                  · simp only [hw, ite_true]
                    exact ⟨none, s, rfl, Nat.le_refl _, rfl, hWF⟩
                  · simp only [hw, Bool.false_eq_true, ite_false]
                    by_cases hcz : (s.clock == 0) = true
                    · simp only [hcz, ite_true]
                      exact ⟨some .TimeOut, Pan.emptyLocals s, rfl, Nat.le_refl _, rfl,
                        ⟨List.nodup_nil, hWF.globals_nodup, hWF.memory_nodup⟩⟩
                    · simp only [hcz, Bool.false_eq_true, ite_false]
                      have hpos : 0 < s.clock := Nat.pos_of_ne_zero (by simpa [beq_iff_eq] using hcz)
                      have hclkDec : (Pan.decClock s).clock < s.clock := by
                        simp [Pan.decClock]; omega
                      have hWFd : StateWF (Pan.decClock s) :=
                        ⟨hWF.locals_nodup, hWF.globals_nodup, hWF.memory_nodup⟩
                      obtain ⟨r1, st1, hrec1, hclk1, hcd1, hWF1⟩ :=
                        pan_evaluate_tot_inv body (Pan.decClock s) hNoSh hCode hWFd
                      have hfix : Pan.fixClock (Pan.decClock s) st1 = st1 := fixClock_eq_of_le hclk1
                      simp only [hrec1, bind, Except.bind, hfix]
                      have hlt : st1.clock < s.clock := Nat.lt_of_le_of_lt hclk1 hclkDec
                      cases r1 with
                      | none =>
                          obtain ⟨r2, st2, hrec2, hclk2, hcd2, hWF2⟩ :=
                            pan_evaluate_tot_inv (.While cond body) st1 hNoSh (hcd1 ▸ hCode) hWF1
                          exact ⟨r2, st2, hrec2, Nat.le_trans hclk2 (Nat.le_of_lt hlt),
                            hcd2.trans hcd1, hWF2⟩
                      | some res =>
                          cases res with
                          | Continue =>
                              obtain ⟨r2, st2, hrec2, hclk2, hcd2, hWF2⟩ :=
                                pan_evaluate_tot_inv (.While cond body) st1 hNoSh (hcd1 ▸ hCode) hWF1
                              exact ⟨r2, st2, hrec2, Nat.le_trans hclk2 (Nat.le_of_lt hlt),
                                hcd2.trans hcd1, hWF2⟩
                          | Break =>
                              exact ⟨none, st1, rfl, Nat.le_of_lt hlt, hcd1, hWF1⟩
                          | Error | TimeOut | Return _ | Exception _ _ | FinalFFI _ =>
                              exact ⟨some _, st1, rfl, Nat.le_of_lt hlt, hcd1, hWF1⟩
  | .Return e, _ => by
      unfold Pan.evaluate
      cases he : Pan.eval s e with
      | none => exact ⟨some .Error, s, rfl, Nat.le_refl _, rfl, hWF⟩
      | some val =>
          by_cases hsz : Pan.sizeOfShape (Pan.shapeOf val) ≤ 32
          · simp only [hsz, ite_true]
            exact ⟨some (.Return val), Pan.emptyLocals s, rfl, Nat.le_refl _, rfl,
              ⟨List.nodup_nil, hWF.globals_nodup, hWF.memory_nodup⟩⟩
          · simp only [hsz, ite_false]
            exact ⟨some .Error, s, rfl, Nat.le_refl _, rfl, hWF⟩
  | .Raise ev e, _ => by
      unfold Pan.evaluate
      cases h1 : lookup ev s.eshapes with
      | none => exact ⟨some .Error, s, rfl, Nat.le_refl _, rfl, hWF⟩
      | some sh =>
          cases h2 : Pan.eval s e with
          | none => exact ⟨some .Error, s, rfl, Nat.le_refl _, rfl, hWF⟩
          | some val =>
              by_cases hc : (Pan.shapeEq (Pan.shapeOf val) sh &&
                  decide (Pan.sizeOfShape (Pan.shapeOf val) ≤ 32)) = true
              · simp only [hc, ite_true]
                exact ⟨some (.Exception ev val), Pan.emptyLocals s, rfl, Nat.le_refl _, rfl,
                  ⟨List.nodup_nil, hWF.globals_nodup, hWF.memory_nodup⟩⟩
              · simp only [hc, Bool.false_eq_true, ite_false]
                exact ⟨some .Error, s, rfl, Nat.le_refl _, rfl, hWF⟩
  | .Tick, _ => by
      unfold Pan.evaluate
      by_cases hcz : (s.clock == 0) = true
      · simp only [hcz, ite_true]
        exact ⟨some .TimeOut, Pan.emptyLocals s, rfl, Nat.le_refl _, rfl,
          ⟨List.nodup_nil, hWF.globals_nodup, hWF.memory_nodup⟩⟩
      · simp only [hcz, Bool.false_eq_true, ite_false]
        exact ⟨none, Pan.decClock s, rfl, Nat.sub_le _ _, rfl,
          ⟨hWF.locals_nodup, hWF.globals_nodup, hWF.memory_nodup⟩⟩
  | .Call ret fn args, hNoSh => by
      unfold Pan.evaluate
      cases hargs : Pan.evalList s args with
      | none => exact ⟨some .Error, s, by simp [hargs], Nat.le_refl _, rfl, hWF⟩
      | some vals =>
          simp only [hargs]
          cases hlc : Pan.lookupCode s.code fn vals with
          | none => exact ⟨some .Error, s, by simp [hlc], Nat.le_refl _, rfl, hWF⟩
          | some p =>
              obtain ⟨body, newLocals⟩ := p
              obtain ⟨hBodyNoSh, hNewNd⟩ := lookupCode_inv hCode hlc
              simp only [hlc]
              by_cases hcz : (s.clock == 0) = true
              · simp only [hcz, ite_true]
                exact ⟨some .TimeOut, Pan.emptyLocals s, rfl, Nat.le_refl _, rfl,
                  ⟨List.nodup_nil, hWF.globals_nodup, hWF.memory_nodup⟩⟩
              · simp only [hcz, Bool.false_eq_true, ite_false]
                have hpos : 0 < s.clock := Nat.pos_of_ne_zero (by simpa [beq_iff_eq] using hcz)
                let cs : PanState := { Pan.decClock s with locals := newLocals }
                have hclkDec : cs.clock < s.clock := by simp [cs, Pan.decClock]; omega
                have hWFcs : StateWF cs := ⟨hNewNd, hWF.globals_nodup, hWF.memory_nodup⟩
                obtain ⟨cr, st, hrec, hclk, hcd, hWFst⟩ :=
                  pan_evaluate_tot_inv body cs hBodyNoSh hCode hWFcs
                have hfix : Pan.fixClock cs st = st := fixClock_eq_of_le hclk
                have hlt : st.clock < s.clock := Nat.lt_of_le_of_lt hclk hclkDec
                dsimp only [cs] at hrec hfix
                simp only [hrec, bind, Except.bind, hfix]
                cases cr with
                | none => exact ⟨some .Error, st, rfl, Nat.le_of_lt hlt, hcd, hWFst⟩
                | some res =>
                    cases res with
                    | Break | Continue => exact ⟨some .Error, st, rfl, Nat.le_of_lt hlt, hcd, hWFst⟩
                    | Error | TimeOut | FinalFFI _ =>
                        exact ⟨some _, Pan.emptyLocals st, rfl, Nat.le_of_lt hlt, hcd,
                          ⟨List.nodup_nil, hWFst.globals_nodup, hWFst.memory_nodup⟩⟩
                    | Return rv =>
                        cases ret with
                        | none =>
                            exact ⟨some (.Return rv), Pan.emptyLocals st, rfl, Nat.le_of_lt hlt, hcd,
                              ⟨List.nodup_nil, hWFst.globals_nodup, hWFst.memory_nodup⟩⟩
                        | some rp =>
                            obtain ⟨optTgt, optH⟩ := rp
                            cases optTgt with
                            | none =>
                                exact ⟨none, { st with locals := s.locals }, rfl, Nat.le_of_lt hlt, hcd,
                                  ⟨hWF.locals_nodup, hWFst.globals_nodup, hWFst.memory_nodup⟩⟩
                            | some tgt =>
                                by_cases hv : Pan.isValidValue s tgt.kind tgt.name rv = true
                                · simp only [hv, ite_true]
                                  refine ⟨none, Pan.setKVar tgt.kind tgt.name rv { st with locals := s.locals },
                                    rfl, ?_, ?_, ?_⟩
                                  · cases tgt.kind <;> exact Nat.le_of_lt hlt
                                  · cases tgt.kind <;> exact hcd
                                  · cases tgt.kind with
                                    | Local => exact ⟨nodup_insert _ _ _ hWF.locals_nodup, hWFst.globals_nodup, hWFst.memory_nodup⟩
                                    | Global => exact ⟨hWF.locals_nodup, nodup_insert _ _ _ hWFst.globals_nodup, hWFst.memory_nodup⟩
                                · simp only [hv, Bool.false_eq_true, ite_false]
                                  exact ⟨some .Error, st, rfl, Nat.le_of_lt hlt, hcd, hWFst⟩
                    | Exception ev evVal =>
                        cases ret with
                        | none =>
                            exact ⟨some (.Exception ev evVal), Pan.emptyLocals st, rfl, Nat.le_of_lt hlt, hcd,
                              ⟨List.nodup_nil, hWFst.globals_nodup, hWFst.memory_nodup⟩⟩
                        | some rp =>
                            obtain ⟨optTgt, optH⟩ := rp
                            cases optH with
                            | none =>
                                exact ⟨some (.Exception ev evVal), Pan.emptyLocals st, rfl, Nat.le_of_lt hlt, hcd,
                                  ⟨List.nodup_nil, hWFst.globals_nodup, hWFst.memory_nodup⟩⟩
                            | some hdl =>
                                obtain ⟨expEv, hVar, handler⟩ := hdl
                                by_cases hev : (ev == expEv) = true
                                · simp only [hev, ite_true]
                                  cases hsh : Pancake.lookup ev s.eshapes with
                                  | none => exact ⟨some .Error, st, by simp [hsh], Nat.le_of_lt hlt, hcd, hWFst⟩
                                  | some sh =>
                                      simp only [hsh]
                                      by_cases hval : (Pan.shapeEq (Pan.shapeOf evVal) sh &&
                                          Pan.isValidValue s .Local hVar evVal) = true
                                      · simp only [hval, ite_true]
                                        let hs : PanState := Pan.setKVar .Local hVar evVal { st with locals := s.locals }
                                        have hWFhs : StateWF hs :=
                                          ⟨nodup_insert _ _ _ hWF.locals_nodup, hWFst.globals_nodup, hWFst.memory_nodup⟩
                                        have hNoShH : noShMem handler := hNoSh
                                        obtain ⟨rh, sth, hrech, hclkh, hcdh, hWFh⟩ :=
                                          pan_evaluate_tot_inv handler hs hNoShH (hcd ▸ hCode) hWFhs
                                        dsimp only [hs] at hrech
                                        exact ⟨rh, sth, hrech, Nat.le_trans hclkh (Nat.le_of_lt hlt),
                                          hcdh.trans hcd, hWFh⟩
                                      · simp only [hval, Bool.false_eq_true, ite_false]
                                        exact ⟨some .Error, st, rfl, Nat.le_of_lt hlt, hcd, hWFst⟩
                                · simp only [hev, Bool.false_eq_true, ite_false]
                                  exact ⟨some (.Exception ev evVal), Pan.emptyLocals st, rfl, Nat.le_of_lt hlt, hcd,
                                    ⟨List.nodup_nil, hWFst.globals_nodup, hWFst.memory_nodup⟩⟩
  | .DecCall retVar sh fn args cont, hNoSh => by
      unfold Pan.evaluate
      cases hargs : Pan.evalList s args with
      | none => exact ⟨some .Error, s, by simp [hargs], Nat.le_refl _, rfl, hWF⟩
      | some vals =>
          simp only [hargs]
          cases hlc : Pan.lookupCode s.code fn vals with
          | none => exact ⟨some .Error, s, by simp [hlc], Nat.le_refl _, rfl, hWF⟩
          | some p =>
              obtain ⟨body, newLocals⟩ := p
              obtain ⟨hBodyNoSh, hNewNd⟩ := lookupCode_inv hCode hlc
              simp only [hlc]
              by_cases hcz : (s.clock == 0) = true
              · simp only [hcz, ite_true]
                exact ⟨some .TimeOut, Pan.emptyLocals s, rfl, Nat.le_refl _, rfl,
                  ⟨List.nodup_nil, hWF.globals_nodup, hWF.memory_nodup⟩⟩
              · simp only [hcz, Bool.false_eq_true, ite_false]
                have hpos : 0 < s.clock := Nat.pos_of_ne_zero (by simpa [beq_iff_eq] using hcz)
                let cs : PanState := { Pan.decClock s with locals := newLocals }
                have hclkDec : cs.clock < s.clock := by simp [cs, Pan.decClock]; omega
                have hWFcs : StateWF cs := ⟨hNewNd, hWF.globals_nodup, hWF.memory_nodup⟩
                obtain ⟨cr, st, hrec, hclk, hcd, hWFst⟩ :=
                  pan_evaluate_tot_inv body cs hBodyNoSh hCode hWFcs
                have hfix : Pan.fixClock cs st = st := fixClock_eq_of_le hclk
                have hlt : st.clock < s.clock := Nat.lt_of_le_of_lt hclk hclkDec
                dsimp only [cs] at hrec hfix
                simp only [hrec, bind, Except.bind, hfix]
                cases cr with
                | none => exact ⟨some .Error, st, rfl, Nat.le_of_lt hlt, hcd, hWFst⟩
                | some res =>
                    cases res with
                    | Break | Continue => exact ⟨some .Error, st, rfl, Nat.le_of_lt hlt, hcd, hWFst⟩
                    | Error | TimeOut | Exception _ _ | FinalFFI _ =>
                        exact ⟨some _, Pan.emptyLocals st, rfl, Nat.le_of_lt hlt, hcd,
                          ⟨List.nodup_nil, hWFst.globals_nodup, hWFst.memory_nodup⟩⟩
                    | Return rv =>
                        by_cases hsh : Pan.shapeEq (Pan.shapeOf rv) sh = true
                        · simp only [hsh, ite_true]
                          let ks : PanState := Pan.setKVar .Local retVar rv { st with locals := s.locals }
                          have hWFks : StateWF ks :=
                            ⟨nodup_insert _ _ _ hWF.locals_nodup, hWFst.globals_nodup, hWFst.memory_nodup⟩
                          obtain ⟨rk, stk, hreck, hclkk, hcdk, hWFk⟩ :=
                            pan_evaluate_tot_inv cont ks hNoSh (hcd ▸ hCode) hWFks
                          dsimp only [ks] at hreck
                          refine ⟨rk, { stk with locals := Pan.restoreLocal s.locals retVar stk.locals },
                            by simp [hreck, bind, Except.bind], Nat.le_trans hclkk (Nat.le_of_lt hlt),
                            hcdk.trans hcd,
                            ⟨nodup_restoreLocal s.locals retVar stk.locals hWFk.locals_nodup,
                              hWFk.globals_nodup, hWFk.memory_nodup⟩⟩
                        · simp only [hsh, Bool.false_eq_true, ite_false]
                          exact ⟨some .Error, st, rfl, Nat.le_of_lt hlt, hcd, hWFst⟩
  | .ExtCall fn p1 l1 p2 l2, _ => by
      unfold Pan.evaluate
      pan_split_opt h1 : (Pan.eval s p1 >>= Pan.asWord) as cp
      pan_split_opt h2 : (Pan.eval s l1 >>= Pan.asWord) as cl
      pan_split_opt h3 : (Pan.eval s p2 >>= Pan.asWord) as ap
      pan_split_opt h4 : (Pan.eval s l2 >>= Pan.asWord) as al
      pan_split_opt hr1 : readBytes s.memaddrs s.memory s.be cp cl.toNat as conf
      pan_split_opt hr2 : readBytes s.memaddrs s.memory s.be ap al.toNat as bs
      let o := deterministicOracle s.ffi fn conf bs
      exact ⟨none, { s with
        memory := writeBytes s.memaddrs s.be ap o.bytes s.memory,
        ffi := o.counter,
        io_events := s.io_events ++ [o.event] },
        rfl, Nat.le_refl _, rfl,
        ⟨hWF.locals_nodup, hWF.globals_nodup, nodup_writeBytes hWF.memory_nodup⟩⟩
termination_by (s.clock, sizeOf p)
decreasing_by pan_dec_lex

/-! ## Section 2: HOL Model Carrier Representation (`PanSemRep`) -/

/-- Exact HOL4 constant names from `articles/pancake/panSem.ot.art.xz`. -/
def holPanSemEvaluateName : OTName := ⟨["HOL4", "panSem", "evaluate"]⟩
def holPanSemEvalName : OTName := ⟨["HOL4", "panSem", "eval"]⟩

/-- A faithful representation of Pancake syntax, values, states, and helper
operations inside a standard HOL model `M : Model` (such as `linkModel D V`
produced by `linkFastSem_bool` on the verified Pancake OpenTheory closure).

Every carrier lives in `semTy M.var M.op _` at the exact HOL type of `panSem`,
and `holEvaluate` is literally `M.const holPanSemEvaluateName .undef _`! -/
structure PanSemRep (M : Model) where
  -- HOL types inside `M`
  tyProg : HolType
  tyExp : HolType
  tyShape : HolType
  tyVarKind : HolType
  tyName : HolType
  tyWord : HolType
  tyWord32 : HolType
  tyWord8 : HolType
  tyNat : HolType
  tyWordLab : HolType
  tyVal : HolType
  tyResult : HolType
  tyState : HolType
  tyFfi : HolType
  tyFfiResult : HolType
  tyLocals : HolType
  tyMemory : HolType
  tyMemaddrs : HolType
  tyEshapes : HolType
  tyCode : HolType
  tyPair : HolType → HolType → HolType
  tyOption : HolType → HolType
  tyList : HolType → HolType

  -- The interpreted HOL4 `panSem$evaluate` constant in `M`
  holEvaluate :
    semTy M.var M.op (arrowAt 0 (tyPair tyProg tyState) (tyPair (tyOption tyResult) tyState)) :=
    M.const holPanSemEvaluateName .undef
      (arrowAt 0 (tyPair tyProg tyState) (tyPair (tyOption tyResult) tyState))
  holEvaluate_eq :
    holEvaluate = M.const holPanSemEvaluateName .undef
      (arrowAt 0 (tyPair tyProg tyState) (tyPair (tyOption tyResult) tyState))

  -- Pair & Option constructors in `M`
  pair : {a b : HolType} → semTy M.var M.op a → semTy M.var M.op b → semTy M.var M.op (tyPair a b)
  noneV : {a : HolType} → semTy M.var M.op (tyOption a)
  someV : {a : HolType} → semTy M.var M.op a → semTy M.var M.op (tyOption a)

  -- Embeddings of Lean Pancake types into `M`'s carriers
  encProg : Pan.Prog → semTy M.var M.op tyProg
  encExp : Pan.Exp → semTy M.var M.op tyExp
  encExpList : List Pan.Exp → semTy M.var M.op (tyList tyExp)
  encShape : Pan.Shape → semTy M.var M.op tyShape
  encVarKind : Pan.VarKind → semTy M.var M.op tyVarKind
  encName : Name → semTy M.var M.op tyName
  encWord : Word → semTy M.var M.op tyWord
  encWord32 : Word32 → semTy M.var M.op tyWord32
  encWord8 : Word8 → semTy M.var M.op tyWord8
  encNat : Nat → semTy M.var M.op tyNat
  encWordLab : WordLab → semTy M.var M.op tyWordLab
  encVal : Pan.Value → semTy M.var M.op tyVal
  encValList : List Pan.Value → semTy M.var M.op (tyList tyVal)
  encResult : PanResult → semTy M.var M.op tyResult
  encState : PanState → semTy M.var M.op tyState
  encFfi : Nat × List IOEvent → semTy M.var M.op tyFfi
  encLocals : List (Name × Pan.Value) → semTy M.var M.op tyLocals
  encMemory : List (Word × WordLab) → semTy M.var M.op tyMemory
  encByteList : List Word8 → semTy M.var M.op (tyList tyWord8)
  encCallType : Pan.CallType →
    semTy M.var M.op (tyOption (tyPair (tyOption (tyPair tyVarKind tyName))
      (tyOption (tyPair tyName (tyPair tyName tyProg)))))

  -- Semantic helper constants in `M` matching `panSem.ot.art`
  holEval : semTy M.var M.op tyState → semTy M.var M.op tyExp → semTy M.var M.op (tyOption tyVal)
  holEvalList : semTy M.var M.op tyState → semTy M.var M.op (tyList tyExp) →
    semTy M.var M.op (tyOption (tyList tyVal))
  holLookupCode : semTy M.var M.op tyState → semTy M.var M.op tyName →
    semTy M.var M.op (tyList tyVal) →
    semTy M.var M.op (tyOption (tyPair tyProg tyLocals))
  holIsValid : semTy M.var M.op tyState → semTy M.var M.op tyVarKind →
    semTy M.var M.op tyName → semTy M.var M.op tyVal → Prop
  holSetKVar : semTy M.var M.op tyVarKind → semTy M.var M.op tyName →
    semTy M.var M.op tyVal → semTy M.var M.op tyState → semTy M.var M.op tyState
  holEmptyLocals : semTy M.var M.op tyState → semTy M.var M.op tyState
  holDecClock : semTy M.var M.op tyState → semTy M.var M.op tyState
  holWithLocals : semTy M.var M.op tyLocals → semTy M.var M.op tyState → semTy M.var M.op tyState
  holRestoreLocal : semTy M.var M.op tyState → semTy M.var M.op tyName →
    semTy M.var M.op tyState → semTy M.var M.op tyState
  holMemStores : semTy M.var M.op tyWord → semTy M.var M.op tyVal →
    semTy M.var M.op tyState → semTy M.var M.op (tyOption tyMemory)
  holMemStore32 : semTy M.var M.op tyState → semTy M.var M.op tyWord →
    semTy M.var M.op tyWord → semTy M.var M.op (tyOption tyMemory)
  holMemStoreByte : semTy M.var M.op tyState → semTy M.var M.op tyWord →
    semTy M.var M.op tyWord → semTy M.var M.op (tyOption tyMemory)
  holWithMemory : semTy M.var M.op tyMemory → semTy M.var M.op tyState → semTy M.var M.op tyState
  holWithFfi : semTy M.var M.op tyFfi → semTy M.var M.op tyState → semTy M.var M.op tyState
  holReadBytes : semTy M.var M.op tyState → semTy M.var M.op tyWord →
    semTy M.var M.op tyWord → semTy M.var M.op (tyOption (tyList tyWord8))
  holWriteBytes : semTy M.var M.op tyWord → semTy M.var M.op (tyList tyWord8) →
    semTy M.var M.op tyState → semTy M.var M.op tyMemory
  holCallFfi : semTy M.var M.op tyState → semTy M.var M.op tyName →
    semTy M.var M.op (tyList tyWord8) → semTy M.var M.op (tyList tyWord8) →
    semTy M.var M.op tyFfiResult
  holFfiReturn : semTy M.var M.op tyFfi → semTy M.var M.op (tyList tyWord8) →
    semTy M.var M.op tyFfiResult

  -- Helper correspondence laws (discharged by the earlier HOL4 theories + deterministic FFI)
  eval_ok : ∀ s e, holEval (encState s) (encExp e) =
    match Pan.eval s e with
    | none => noneV
    | some v => someV (encVal v)
  evalList_ok : ∀ s es, holEvalList (encState s) (encExpList es) =
    match Pan.evalList s es with
    | none => noneV
    | some vs => someV (encValList vs)
  lookupCode_ok : ∀ s fn vs, holLookupCode (encState s) (encName fn) (encValList vs) =
    match Pan.lookupCode s.code fn vs with
    | none => noneV
    | some (body, locs) => someV (pair (encProg body) (encLocals locs))
  isValid_ok : ∀ s k v val, holIsValid (encState s) (encVarKind k) (encName v) (encVal val) ↔
    Pan.isValidValue s k v val = true
  setKVar_ok : ∀ k v val s,
    holSetKVar (encVarKind k) (encName v) (encVal val) (encState s) =
      encState (Pan.setKVar k v val s)
  emptyLocals_ok : ∀ s, holEmptyLocals (encState s) = encState (Pan.emptyLocals s)
  decClock_ok : ∀ s, holDecClock (encState s) = encState (Pan.decClock s)
  withLocals_ok : ∀ locs s, holWithLocals (encLocals locs) (encState s) =
    encState { s with locals := locs }
  restoreLocal_ok : ∀ s v st, StateWF s → StateWF st →
    holRestoreLocal (encState s) (encName v) (encState st) =
      encState { st with locals := Pan.restoreLocal s.locals v st.locals }
  memStores_ok : ∀ addr val s,
    holMemStores (encWord addr) (encVal val) (encState s) =
      match Pan.memStores addr (Pan.flatten val) s.memaddrs s.memory with
      | none => noneV
      | some m => someV (encMemory m)
  memStore32_ok : ∀ s addr val,
    holMemStore32 (encState s) (encWord addr) (encWord val) =
      match memStore32 s.memaddrs s.memory s.be addr val with
      | none => noneV
      | some m => someV (encMemory m)
  memStoreByte_ok : ∀ s addr val,
    holMemStoreByte (encState s) (encWord addr) (encWord val) =
      match memStoreByte s.memaddrs s.memory s.be addr (BitVec.ofNat 8 val.toNat) with
      | none => noneV
      | some m => someV (encMemory m)
  withMemory_ok : ∀ mem s, holWithMemory (encMemory mem) (encState s) =
    encState { s with memory := mem }
  withFfi_ok : ∀ c evs s, holWithFfi (encFfi (c, evs)) (encState s) =
    encState { s with ffi := c, io_events := evs }
  readBytes_ok : ∀ s ptr len,
    holReadBytes (encState s) (encWord ptr) (encWord len) =
      match readBytes s.memaddrs s.memory s.be ptr len.toNat with
      | none => noneV
      | some bs => someV (encByteList bs)
  writeBytes_ok : ∀ ptr bs s,
    holWriteBytes (encWord ptr) (encByteList bs) (encState s) =
      encMemory (writeBytes s.memaddrs s.be ptr bs s.memory)
  -- Deterministic FFI oracle agreement
  deterministicFfi_ok : ∀ s fn conf bs,
    let o := deterministicOracle s.ffi fn conf bs
    holCallFfi (encState s) (encName fn) (encByteList conf) (encByteList bs) =
      holFfiReturn (encFfi (o.counter, s.io_events ++ [o.event])) (encByteList o.bytes)

def PanSemRep.encOptRes {M : Model} (R : PanSemRep M) :
    Option PanResult → semTy M.var M.op (R.tyOption R.tyResult)
  | none => R.noneV
  | some r => R.someV (R.encResult r)

/-! ## Section 3: The 18 `noShMem` Defining Equations of `HOL4.panSem.evaluate` -/

/-- The 18 defining equations of `HOL4.panSem.evaluate` from `panSem.ot.art` export `[139]`
evaluated in `M` on the represented Pancake domain (one per `noShMem` constructor of `Pan.Prog`). -/
structure PanEvaluateEquations (M : Model) (R : PanSemRep M) : Prop where
  eq_Skip : ∀ s,
    R.holEvaluate (R.pair (R.encProg .Skip) (R.encState s)) =
      R.pair R.noneV (R.encState s)
  eq_Annot : ∀ cat txt s,
    R.holEvaluate (R.pair (R.encProg (.Annot cat txt)) (R.encState s)) =
      R.pair R.noneV (R.encState s)
  eq_Break : ∀ s,
    R.holEvaluate (R.pair (R.encProg .Break) (R.encState s)) =
      R.pair (R.someV (R.encResult .Break)) (R.encState s)
  eq_Continue : ∀ s,
    R.holEvaluate (R.pair (R.encProg .Continue) (R.encState s)) =
      R.pair (R.someV (R.encResult .Continue)) (R.encState s)
  eq_Tick : ∀ s,
    R.holEvaluate (R.pair (R.encProg .Tick) (R.encState s)) =
      if s.clock = 0 then R.pair (R.someV (R.encResult .TimeOut)) (R.holEmptyLocals (R.encState s))
      else R.pair R.noneV (R.holDecClock (R.encState s))
  eq_Dec_err : ∀ v sh e body s,
    Pan.eval s e = none →
    R.holEvaluate (R.pair (R.encProg (.Dec v sh e body)) (R.encState s)) =
      R.pair (R.someV (R.encResult .Error)) (R.encState s)
  eq_Dec_step : ∀ v sh e body s val r st,
    Pan.eval s e = some val →
    R.holEvaluate (R.pair (R.encProg body)
      (R.holWithLocals (R.encLocals (insert v val s.locals)) (R.encState s))) =
      R.pair (R.encOptRes r) (R.encState st) →
    R.holEvaluate (R.pair (R.encProg (.Dec v sh e body)) (R.encState s)) =
      R.pair (R.encOptRes r) (R.holRestoreLocal (R.encState s) (R.encName v) (R.encState st))
  eq_Assign : ∀ kind v src s,
    R.holEvaluate (R.pair (R.encProg (.Assign kind v src)) (R.encState s)) =
      match Pan.eval s src with
      | none => R.pair (R.someV (R.encResult .Error)) (R.encState s)
      | some val =>
          if Pan.isValidValue s kind v val = true then
            R.pair R.noneV (R.holSetKVar (R.encVarKind kind) (R.encName v) (R.encVal val) (R.encState s))
          else R.pair (R.someV (R.encResult .Error)) (R.encState s)
  eq_Store : ∀ dest src s,
    R.holEvaluate (R.pair (R.encProg (.Store dest src)) (R.encState s)) =
      match Pan.eval s dest, Pan.eval s src with
      | some (.Val (.Word addr)), some val =>
          match Pan.memStores addr (Pan.flatten val) s.memaddrs s.memory with
          | some mem' => R.pair R.noneV (R.holWithMemory (R.encMemory mem') (R.encState s))
          | none => R.pair (R.someV (R.encResult .Error)) (R.encState s)
      | _, _ => R.pair (R.someV (R.encResult .Error)) (R.encState s)
  eq_Store32 : ∀ dest src s,
    R.holEvaluate (R.pair (R.encProg (.Store32 dest src)) (R.encState s)) =
      match Pan.eval s dest >>= Pan.asWord, Pan.eval s src >>= Pan.asWord with
      | some addr, some val =>
          match memStore32 s.memaddrs s.memory s.be addr val with
          | some mem' => R.pair R.noneV (R.holWithMemory (R.encMemory mem') (R.encState s))
          | none => R.pair (R.someV (R.encResult .Error)) (R.encState s)
      | _, _ => R.pair (R.someV (R.encResult .Error)) (R.encState s)
  eq_StoreByte : ∀ dest src s,
    R.holEvaluate (R.pair (R.encProg (.StoreByte dest src)) (R.encState s)) =
      match Pan.eval s dest >>= Pan.asWord, Pan.eval s src >>= Pan.asWord with
      | some addr, some val =>
          match memStoreByte s.memaddrs s.memory s.be addr (BitVec.ofNat 8 val.toNat) with
          | some mem' => R.pair R.noneV (R.holWithMemory (R.encMemory mem') (R.encState s))
          | none => R.pair (R.someV (R.encResult .Error)) (R.encState s)
      | _, _ => R.pair (R.someV (R.encResult .Error)) (R.encState s)
  eq_Seq : ∀ p1 p2 s r1 st1,
    R.holEvaluate (R.pair (R.encProg p1) (R.encState s)) = R.pair (R.encOptRes r1) (R.encState st1) →
    R.holEvaluate (R.pair (R.encProg (.Seq p1 p2)) (R.encState s)) =
      match r1 with
      | none => R.holEvaluate (R.pair (R.encProg p2) (R.encState st1))
      | some _ => R.pair (R.encOptRes r1) (R.encState st1)
  eq_If : ∀ cond t e s,
    R.holEvaluate (R.pair (R.encProg (.If cond t e)) (R.encState s)) =
      match Pan.eval s cond with
      | some (.Val (.Word w)) =>
          R.holEvaluate (R.pair (R.encProg (if w != 0 then t else e)) (R.encState s))
      | _ => R.pair (R.someV (R.encResult .Error)) (R.encState s)
  eq_While_err : ∀ cond body s,
    (∀ w, Pan.eval s cond ≠ some (.Val (.Word w))) →
    R.holEvaluate (R.pair (R.encProg (.While cond body)) (R.encState s)) =
      R.pair (R.someV (R.encResult .Error)) (R.encState s)
  eq_While_stop : ∀ cond body s,
    Pan.eval s cond = some (.Val (.Word 0)) →
    R.holEvaluate (R.pair (R.encProg (.While cond body)) (R.encState s)) =
      R.pair R.noneV (R.encState s)
  eq_While_timeout : ∀ cond body s w,
    Pan.eval s cond = some (.Val (.Word w)) → w ≠ 0 → s.clock = 0 →
    R.holEvaluate (R.pair (R.encProg (.While cond body)) (R.encState s)) =
      R.pair (R.someV (R.encResult .TimeOut)) (R.holEmptyLocals (R.encState s))
  eq_While_step : ∀ cond body s w r1 st1,
    Pan.eval s cond = some (.Val (.Word w)) → w ≠ 0 → s.clock ≠ 0 →
    R.holEvaluate (R.pair (R.encProg body) (R.holDecClock (R.encState s))) =
      R.pair (R.encOptRes r1) (R.encState st1) →
    R.holEvaluate (R.pair (R.encProg (.While cond body)) (R.encState s)) =
      match r1 with
      | none | some .Continue =>
          R.holEvaluate (R.pair (R.encProg (.While cond body)) (R.encState st1))
      | some .Break => R.pair R.noneV (R.encState st1)
      | _ => R.pair (R.encOptRes r1) (R.encState st1)
  eq_Return : ∀ e s,
    R.holEvaluate (R.pair (R.encProg (.Return e)) (R.encState s)) =
      match Pan.eval s e with
      | none => R.pair (R.someV (R.encResult .Error)) (R.encState s)
      | some val =>
          if Pan.sizeOfShape (Pan.shapeOf val) ≤ 32 then
            R.pair (R.someV (R.encResult (.Return val))) (R.holEmptyLocals (R.encState s))
          else R.pair (R.someV (R.encResult .Error)) (R.encState s)
  eq_Raise : ∀ ev e s,
    R.holEvaluate (R.pair (R.encProg (.Raise ev e)) (R.encState s)) =
      match lookup ev s.eshapes, Pan.eval s e with
      | some sh, some val =>
          if Pan.shapeOf val = sh ∧ Pan.sizeOfShape (Pan.shapeOf val) ≤ 32 then
            R.pair (R.someV (R.encResult (.Exception ev val))) (R.holEmptyLocals (R.encState s))
          else R.pair (R.someV (R.encResult .Error)) (R.encState s)
      | _, _ => R.pair (R.someV (R.encResult .Error)) (R.encState s)
  eq_Call_err : ∀ ret fn args s,
    (Pan.evalList s args = none ∨
      ∃ vals, Pan.evalList s args = some vals ∧ Pan.lookupCode s.code fn vals = none) →
    R.holEvaluate (R.pair (R.encProg (.Call ret fn args)) (R.encState s)) =
      R.pair (R.someV (R.encResult .Error)) (R.encState s)
  eq_Call_timeout : ∀ ret fn args s vals body newLocals,
    Pan.evalList s args = some vals →
    Pan.lookupCode s.code fn vals = some (body, newLocals) →
    s.clock = 0 →
    R.holEvaluate (R.pair (R.encProg (.Call ret fn args)) (R.encState s)) =
      R.pair (R.someV (R.encResult .TimeOut)) (R.holEmptyLocals (R.encState s))
  eq_Call_step : ∀ ret fn args s vals body newLocals cr st,
    Pan.evalList s args = some vals →
    Pan.lookupCode s.code fn vals = some (body, newLocals) →
    s.clock ≠ 0 →
    R.holEvaluate (R.pair (R.encProg body) (R.holWithLocals (R.encLocals newLocals) (R.holDecClock (R.encState s)))) =
      R.pair (R.encOptRes cr) (R.encState st) →
    R.holEvaluate (R.pair (R.encProg (.Call ret fn args)) (R.encState s)) =
      match cr with
      | none | some .Break | some .Continue => R.pair (R.someV (R.encResult .Error)) (R.encState st)
      | some (.Return rv) =>
          match ret with
          | none => R.pair (R.someV (R.encResult (.Return rv))) (R.holEmptyLocals (R.encState st))
          | some (none, _) => R.pair R.noneV (R.holWithLocals (R.encLocals s.locals) (R.encState st))
          | some (some tgt, _) =>
              if Pan.isValidValue s tgt.kind tgt.name rv = true then
                R.pair R.noneV (R.holSetKVar (R.encVarKind tgt.kind) (R.encName tgt.name)
                  (R.encVal rv) (R.holWithLocals (R.encLocals s.locals) (R.encState st)))
              else R.pair (R.someV (R.encResult .Error)) (R.encState st)
      | some (.Exception ev evVal) =>
          match ret with
          | none | some (_, none) =>
              R.pair (R.someV (R.encResult (.Exception ev evVal))) (R.holEmptyLocals (R.encState st))
          | some (_, some (expEv, hVar, handler)) =>
              if ev = expEv then
                match lookup ev s.eshapes with
                | some sh =>
                    if Pan.shapeOf evVal = sh ∧ Pan.isValidValue s .Local hVar evVal = true then
                      R.holEvaluate (R.pair (R.encProg handler)
                        (R.holSetKVar (R.encVarKind .Local) (R.encName hVar) (R.encVal evVal)
                          (R.holWithLocals (R.encLocals s.locals) (R.encState st))))
                    else R.pair (R.someV (R.encResult .Error)) (R.encState st)
                | none => R.pair (R.someV (R.encResult .Error)) (R.encState st)
              else R.pair (R.someV (R.encResult (.Exception ev evVal))) (R.holEmptyLocals (R.encState st))
      | some res => R.pair (R.someV (R.encResult res)) (R.holEmptyLocals (R.encState st))
  eq_DecCall_err : ∀ retVar sh fn args cont s,
    (Pan.evalList s args = none ∨
      ∃ vals, Pan.evalList s args = some vals ∧ Pan.lookupCode s.code fn vals = none) →
    R.holEvaluate (R.pair (R.encProg (.DecCall retVar sh fn args cont)) (R.encState s)) =
      R.pair (R.someV (R.encResult .Error)) (R.encState s)
  eq_DecCall_timeout : ∀ retVar sh fn args cont s vals body newLocals,
    Pan.evalList s args = some vals →
    Pan.lookupCode s.code fn vals = some (body, newLocals) →
    s.clock = 0 →
    R.holEvaluate (R.pair (R.encProg (.DecCall retVar sh fn args cont)) (R.encState s)) =
      R.pair (R.someV (R.encResult .TimeOut)) (R.holEmptyLocals (R.encState s))
  eq_DecCall_step_ret : ∀ retVar sh fn args cont s vals body newLocals rv st rk stk,
    Pan.evalList s args = some vals →
    Pan.lookupCode s.code fn vals = some (body, newLocals) →
    s.clock ≠ 0 →
    R.holEvaluate (R.pair (R.encProg body) (R.holWithLocals (R.encLocals newLocals) (R.holDecClock (R.encState s)))) =
      R.pair (R.someV (R.encResult (.Return rv))) (R.encState st) →
    Pan.shapeOf rv = sh →
    R.holEvaluate (R.pair (R.encProg cont)
      (R.holSetKVar (R.encVarKind .Local) (R.encName retVar) (R.encVal rv)
        (R.holWithLocals (R.encLocals s.locals) (R.encState st)))) =
      R.pair (R.encOptRes rk) (R.encState stk) →
    R.holEvaluate (R.pair (R.encProg (.DecCall retVar sh fn args cont)) (R.encState s)) =
      R.pair (R.encOptRes rk) (R.holRestoreLocal (R.encState s) (R.encName retVar) (R.encState stk))
  eq_DecCall_step_other : ∀ retVar sh fn args cont s vals body newLocals cr st,
    Pan.evalList s args = some vals →
    Pan.lookupCode s.code fn vals = some (body, newLocals) →
    s.clock ≠ 0 →
    R.holEvaluate (R.pair (R.encProg body) (R.holWithLocals (R.encLocals newLocals) (R.holDecClock (R.encState s)))) =
      R.pair (R.encOptRes cr) (R.encState st) →
    (∀ rv, cr = some (.Return rv) → Pan.shapeOf rv ≠ sh) →
    R.holEvaluate (R.pair (R.encProg (.DecCall retVar sh fn args cont)) (R.encState s)) =
      match cr with
      | none | some .Break | some .Continue | some (.Return _) =>
          R.pair (R.someV (R.encResult .Error)) (R.encState st)
      | some res => R.pair (R.someV (R.encResult res)) (R.holEmptyLocals (R.encState st))
  eq_ExtCall : ∀ fn p1 l1 p2 l2 s,
    R.holEvaluate (R.pair (R.encProg (.ExtCall fn p1 l1 p2 l2)) (R.encState s)) =
      match Pan.eval s p1 >>= Pan.asWord, Pan.eval s l1 >>= Pan.asWord,
        Pan.eval s p2 >>= Pan.asWord, Pan.eval s l2 >>= Pan.asWord with
      | some cp, some cl, some ap, some al =>
          match readBytes s.memaddrs s.memory s.be cp cl.toNat,
            readBytes s.memaddrs s.memory s.be ap al.toNat with
          | some conf, some bs =>
              let o := deterministicOracle s.ffi fn conf bs
              R.pair R.noneV (R.holWithMemory
                (R.holWriteBytes (R.encWord ap) (R.encByteList o.bytes) (R.encState s))
                (R.holWithFfi (R.encFfi (o.counter, s.io_events ++ [o.event])) (R.encState s)))
          | _, _ => R.pair (R.someV (R.encResult .Error)) (R.encState s)
      | _, _, _, _ => R.pair (R.someV (R.encResult .Error)) (R.encState s)

/-! ## Section 4: The Port Theorem (`pan_evaluate_port`) -/

/-- Forward direction of the port equation: for every `noShMem` program `p` and
well-formed state `s` with `noShMemCode s.code`, whenever `Pan.evaluate p s = .ok (r, s1)`,
the HOL model's `HOL4.panSem.evaluate` computes the exact same `(r, s1)`. -/
theorem pan_evaluate_port_forward (M : Model) (R : PanSemRep M)
    (hEqs : PanEvaluateEquations M R)
    (p : Pan.Prog) (s : PanState)
    (hNoSh : noShMem p) (hCode : noShMemCode s.code) (hWF : StateWF s) :
    ∀ r s1, Pan.evaluate p s = .ok (r, s1) →
      R.holEvaluate (R.pair (R.encProg p) (R.encState s)) =
        R.pair (R.encOptRes r) (R.encState s1) :=
  match p, hNoSh with
  | .Skip, _ => fun r s1 heval => by
      simp only [Pan.evaluate, Except.ok.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      exact hEqs.eq_Skip s
  | .Annot cat txt, _ => fun r s1 heval => by
      simp only [Pan.evaluate, Except.ok.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      exact hEqs.eq_Annot cat txt s
  | .Break, _ => fun r s1 heval => by
      simp only [Pan.evaluate, Except.ok.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      exact hEqs.eq_Break s
  | .Continue, _ => fun r s1 heval => by
      simp only [Pan.evaluate, Except.ok.injEq, Prod.mk.injEq] at heval
      obtain ⟨rfl, rfl⟩ := heval
      exact hEqs.eq_Continue s
  | .ShMemLoad _ _ _ _, hNoSh => absurd hNoSh id
  | .ShMemStore _ _ _, hNoSh => absurd hNoSh id
  | .Tick, _ => fun r s1 heval => by
      rw [hEqs.eq_Tick s]
      unfold Pan.evaluate at heval
      by_cases hcz : s.clock = 0
      · have hb : (s.clock == 0) = true := by simp [hcz]
        simp only [hb, ite_true, Except.ok.injEq, Prod.mk.injEq] at heval
        obtain ⟨rfl, rfl⟩ := heval
        simp [hcz, R.emptyLocals_ok, PanSemRep.encOptRes]
      · have hb : (s.clock == 0) = false := by simpa [beq_iff_eq] using hcz
        simp only [hb, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at heval
        obtain ⟨rfl, rfl⟩ := heval
        simp [hcz, R.decClock_ok, PanSemRep.encOptRes]
  | .Dec v sh e body, hNoSh => fun r s1 heval => by
      unfold Pan.evaluate at heval
      cases he : Pan.eval s e with
      | none =>
          simp only [he, Except.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          exact hEqs.eq_Dec_err v sh e body s he
      | some val =>
          simp only [he] at heval
          let s' : PanState := { s with locals := insert v val s.locals }
          have hWF' : StateWF s' :=
            ⟨nodup_insert v val s.locals hWF.locals_nodup, hWF.globals_nodup, hWF.memory_nodup⟩
          obtain ⟨rb, st, hrec, _, _, hWFst⟩ := pan_evaluate_tot_inv body s' hNoSh hCode hWF'
          have hih : R.holEvaluate (R.pair (R.encProg body)
              (R.holWithLocals (R.encLocals (Pancake.insert v val s.locals)) (R.encState s))) =
              R.pair (R.encOptRes rb) (R.encState st) := by
            rw [R.withLocals_ok]
            exact pan_evaluate_port_forward M R hEqs body s' hNoSh hCode hWF' rb st hrec
          dsimp only [s'] at hrec
          simp only [hrec, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          rw [hEqs.eq_Dec_step v sh e body s val rb st he hih,
            R.restoreLocal_ok s v st hWF hWFst]
  | .Assign kind v src, _ => fun r s1 heval => by
      rw [hEqs.eq_Assign kind v src s]
      unfold Pan.evaluate at heval
      cases he : Pan.eval s src with
      | none =>
          simp only [he, Except.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval; rfl
      | some val =>
          simp only [he] at heval ⊢
          by_cases hv : Pan.isValidValue s kind v val = true
          · simp only [hv, ite_true, Except.ok.injEq, Prod.mk.injEq] at heval ⊢
            obtain ⟨rfl, rfl⟩ := heval
            rw [R.setKVar_ok]; rfl
          · simp only [hv, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at heval ⊢
            obtain ⟨rfl, rfl⟩ := heval; rfl
  | .Store dest src, _ => fun r s1 heval => by
      rw [hEqs.eq_Store dest src s]; unfold Pan.evaluate at heval
      pan_split_word h1 : Pan.eval s dest as addr
      pan_split_opt h2 : Pan.eval s src as val
      pan_split_opt hms : Pan.memStores addr (Pan.flatten val) s.memaddrs s.memory as mem'
      simp only [Except.ok.injEq, Prod.mk.injEq] at heval; obtain ⟨rfl, rfl⟩ := heval
      rw [R.withMemory_ok]; rfl
  | .Store32 dest src, _ => fun r s1 heval => by
      rw [hEqs.eq_Store32 dest src s]; unfold Pan.evaluate at heval
      pan_split_opt h1 : (Pan.eval s dest >>= Pan.asWord) as addr
      pan_split_opt h2 : (Pan.eval s src >>= Pan.asWord) as val
      pan_split_opt hms : memStore32 s.memaddrs s.memory s.be addr val as mem'
      simp only [Except.ok.injEq, Prod.mk.injEq] at heval; obtain ⟨rfl, rfl⟩ := heval
      rw [R.withMemory_ok]; rfl
  | .StoreByte dest src, _ => fun r s1 heval => by
      rw [hEqs.eq_StoreByte dest src s]; unfold Pan.evaluate at heval
      pan_split_opt h1 : (Pan.eval s dest >>= Pan.asWord) as addr
      pan_split_opt h2 : (Pan.eval s src >>= Pan.asWord) as val
      pan_split_opt hms : memStoreByte s.memaddrs s.memory s.be addr (BitVec.ofNat 8 val.toNat) as mem'
      simp only [Except.ok.injEq, Prod.mk.injEq] at heval; obtain ⟨rfl, rfl⟩ := heval
      rw [R.withMemory_ok]; rfl
  | .Seq p1 p2, hNoSh => fun r s1 heval => by
      unfold Pan.evaluate at heval
      obtain ⟨r1, st1, hrec1, hclk1, hcd1, hWF1⟩ := pan_evaluate_tot_inv p1 s hNoSh.1 hCode hWF
      have hfix : Pan.fixClock s st1 = st1 := fixClock_eq_of_le hclk1
      have hih1 := pan_evaluate_port_forward M R hEqs p1 s hNoSh.1 hCode hWF r1 st1 hrec1
      rw [hEqs.eq_Seq p1 p2 s r1 st1 hih1]
      simp only [hrec1, bind, Except.bind, hfix] at heval
      cases r1 with
      | some res =>
          simp only [Except.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval; rfl
      | none =>
          exact pan_evaluate_port_forward M R hEqs p2 st1 hNoSh.2 (hcd1 ▸ hCode) hWF1 r s1 heval
  | .If cond t e, hNoSh => fun r s1 heval => by
      rw [hEqs.eq_If cond t e s]
      unfold Pan.evaluate at heval
      cases he : Pan.eval s cond with
      | none =>
          simp only [he, Except.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval; rfl
      | some v =>
          cases v with
          | Struct _ =>
              simp only [he, Except.ok.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval; rfl
          | Val wl =>
              cases wl with
              | Word w =>
                  simp only [he] at heval ⊢
                  by_cases hw : (w != 0) = true
                  · simp only [hw, ite_true] at heval ⊢
                    exact pan_evaluate_port_forward M R hEqs t s hNoSh.1 hCode hWF r s1 heval
                  · simp only [hw, Bool.false_eq_true, ite_false] at heval ⊢
                    exact pan_evaluate_port_forward M R hEqs e s hNoSh.2 hCode hWF r s1 heval
  | .While cond body, hNoSh => fun r s1 heval => by
      unfold Pan.evaluate at heval
      cases he : Pan.eval s cond with
      | none =>
          simp only [he, Except.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          exact hEqs.eq_While_err cond body s (fun w hw => by rw [he] at hw; cases hw)
      | some v =>
          cases v with
          | Struct _ =>
              simp only [he, Except.ok.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              exact hEqs.eq_While_err cond body s (fun w hw => by rw [he] at hw; cases hw)
          | Val wl =>
              cases wl with
              | Word w =>
                  simp only [he] at heval
                  by_cases hw : w = 0
                  · subst hw
                    simp only [beq_self_eq_true, ite_true, Except.ok.injEq, Prod.mk.injEq] at heval
                    obtain ⟨rfl, rfl⟩ := heval
                    exact hEqs.eq_While_stop cond body s he
                  · have hwb : (w == 0) = false := by simpa [beq_iff_eq] using hw
                    simp only [hwb, Bool.false_eq_true, ite_false] at heval
                    by_cases hcz : s.clock = 0
                    · have hcb : (s.clock == 0) = true := by simp [hcz]
                      simp only [hcb, ite_true, Except.ok.injEq, Prod.mk.injEq] at heval
                      obtain ⟨rfl, rfl⟩ := heval
                      rw [hEqs.eq_While_timeout cond body s w he hw hcz, R.emptyLocals_ok]; rfl
                    · have hcb : (s.clock == 0) = false := by simpa [beq_iff_eq] using hcz
                      simp only [hcb, Bool.false_eq_true, ite_false] at heval
                      have hpos : 0 < s.clock := Nat.pos_of_ne_zero hcz
                      have hclkDec : (Pan.decClock s).clock < s.clock := by
                        simp [Pan.decClock]; omega
                      have hWFd : StateWF (Pan.decClock s) :=
                        ⟨hWF.locals_nodup, hWF.globals_nodup, hWF.memory_nodup⟩
                      obtain ⟨r1, st1, hrec1, hclk1, hcd1, hWF1⟩ :=
                        pan_evaluate_tot_inv body (Pan.decClock s) hNoSh hCode hWFd
                      have hfix : Pan.fixClock (Pan.decClock s) st1 = st1 := fixClock_eq_of_le hclk1
                      have hlt : st1.clock < s.clock := Nat.lt_of_le_of_lt hclk1 hclkDec
                      have hih1 : R.holEvaluate (R.pair (R.encProg body) (R.holDecClock (R.encState s))) =
                          R.pair (R.encOptRes r1) (R.encState st1) := by
                        rw [R.decClock_ok]
                        exact pan_evaluate_port_forward M R hEqs body (Pan.decClock s) hNoSh hCode hWFd r1 st1 hrec1
                      rw [hEqs.eq_While_step cond body s w r1 st1 he hw hcz hih1]
                      simp only [hrec1, bind, Except.bind, hfix] at heval
                      cases r1 with
                      | none =>
                          exact pan_evaluate_port_forward M R hEqs (.While cond body) st1 hNoSh
                            (hcd1 ▸ hCode) hWF1 r s1 heval
                      | some res =>
                          cases res with
                          | Continue =>
                              exact pan_evaluate_port_forward M R hEqs (.While cond body) st1 hNoSh
                                (hcd1 ▸ hCode) hWF1 r s1 heval
                          | Break =>
                              simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                              obtain ⟨rfl, rfl⟩ := heval; rfl
                          | Error | TimeOut | Return _ | Exception _ _ | FinalFFI _ =>
                              simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                              obtain ⟨rfl, rfl⟩ := heval; rfl
  | .Return e, _ => fun r s1 heval => by
      rw [hEqs.eq_Return e s]
      unfold Pan.evaluate at heval
      cases he : Pan.eval s e with
      | none =>
          simp only [he, Except.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval; rfl
      | some val =>
          simp only [he] at heval ⊢
          by_cases hsz : Pan.sizeOfShape (Pan.shapeOf val) ≤ 32
          · simp only [hsz, ite_true, Except.ok.injEq, Prod.mk.injEq] at heval ⊢
            obtain ⟨rfl, rfl⟩ := heval
            rw [R.emptyLocals_ok]; rfl
          · simp only [hsz, ite_false, Except.ok.injEq, Prod.mk.injEq] at heval ⊢
            obtain ⟨rfl, rfl⟩ := heval; rfl
  | .Raise ev e, _ => fun r s1 heval => by
      rw [hEqs.eq_Raise ev e s]
      unfold Pan.evaluate at heval
      cases h1 : lookup ev s.eshapes with
      | none =>
          simp only [h1, Except.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval; rfl
      | some sh =>
          cases h2 : Pan.eval s e with
          | none =>
              simp only [h1, h2, Except.ok.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval; rfl
          | some val =>
              simp only [h1, h2] at heval ⊢
              by_cases hc : Pan.shapeOf val = sh ∧ Pan.sizeOfShape (Pan.shapeOf val) ≤ 32
              · have hb : (Pan.shapeEq (Pan.shapeOf val) sh &&
                    decide (Pan.sizeOfShape (Pan.shapeOf val) ≤ 32)) = true := by
                  simp [(shapeEq_iff _ _).mpr hc.1, hc.2]
                simp only [hb, ite_true, Except.ok.injEq, Prod.mk.injEq] at heval
                obtain ⟨rfl, rfl⟩ := heval
                rw [ite_eq_left hc, R.emptyLocals_ok]; rfl
              · have hb : (Pan.shapeEq (Pan.shapeOf val) sh &&
                    decide (Pan.sizeOfShape (Pan.shapeOf val) ≤ 32)) = false := by
                  cases hq : Pan.shapeEq (Pan.shapeOf val) sh <;>
                    cases hd : decide (Pan.sizeOfShape (Pan.shapeOf val) ≤ 32)
                  · rfl
                  · rfl
                  · rfl
                  · exact absurd ⟨(shapeEq_iff _ _).mp hq, of_decide_eq_true hd⟩ hc
                simp only [hb, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at heval
                obtain ⟨rfl, rfl⟩ := heval
                simp only [hc, ite_false]; rfl
  | .Call ret fn args, hNoSh => fun r s1 heval => by
      unfold Pan.evaluate at heval
      cases hargs : Pan.evalList s args with
      | none =>
          simp only [hargs, Except.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          exact hEqs.eq_Call_err ret fn args s (Or.inl hargs)
      | some vals =>
          simp only [hargs] at heval
          cases hlc : Pan.lookupCode s.code fn vals with
          | none =>
              simp only [hlc, Except.ok.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              exact hEqs.eq_Call_err ret fn args s (Or.inr ⟨vals, hargs, hlc⟩)
          | some pr =>
              obtain ⟨body, newLocals⟩ := pr
              obtain ⟨hBodyNoSh, hNewNd⟩ := lookupCode_inv hCode hlc
              simp only [hlc] at heval
              by_cases hcz : s.clock = 0
              · have hcb : (s.clock == 0) = true := by simp [hcz]
                simp only [hcb, ite_true, Except.ok.injEq, Prod.mk.injEq] at heval
                obtain ⟨rfl, rfl⟩ := heval
                rw [hEqs.eq_Call_timeout ret fn args s vals body newLocals hargs hlc hcz, R.emptyLocals_ok]; rfl
              · have hcb : (s.clock == 0) = false := by simpa [beq_iff_eq] using hcz
                simp only [hcb, Bool.false_eq_true, ite_false] at heval
                have hpos : 0 < s.clock := Nat.pos_of_ne_zero hcz
                let cs : PanState := { Pan.decClock s with locals := newLocals }
                have hclkDec : cs.clock < s.clock := by simp [cs, Pan.decClock]; omega
                have hWFcs : StateWF cs := ⟨hNewNd, hWF.globals_nodup, hWF.memory_nodup⟩
                obtain ⟨cr, st, hrec, hclk, hcd, hWFst⟩ :=
                  pan_evaluate_tot_inv body cs hBodyNoSh hCode hWFcs
                have hfix : Pan.fixClock cs st = st := fixClock_eq_of_le hclk
                have hlt : st.clock < s.clock := Nat.lt_of_le_of_lt hclk hclkDec
                have hih1 : R.holEvaluate (R.pair (R.encProg body)
                    (R.holWithLocals (R.encLocals newLocals) (R.holDecClock (R.encState s)))) =
                    R.pair (R.encOptRes cr) (R.encState st) := by
                  rw [R.decClock_ok, R.withLocals_ok]
                  exact pan_evaluate_port_forward M R hEqs body cs hBodyNoSh hCode hWFcs cr st hrec
                rw [hEqs.eq_Call_step ret fn args s vals body newLocals cr st hargs hlc hcz hih1]
                dsimp only [cs] at hrec hfix
                simp only [hrec, bind, Except.bind, hfix] at heval
                cases cr with
                | none =>
                    simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                    obtain ⟨rfl, rfl⟩ := heval; rfl
                | some res =>
                    cases res with
                    | Break | Continue =>
                        simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                        obtain ⟨rfl, rfl⟩ := heval; rfl
                    | Error | TimeOut | FinalFFI _ =>
                        simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                        obtain ⟨rfl, rfl⟩ := heval
                        rw [R.emptyLocals_ok]; rfl
                    | Return rv =>
                        cases ret with
                        | none =>
                            simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                            obtain ⟨rfl, rfl⟩ := heval
                            rw [R.emptyLocals_ok]; rfl
                        | some rp =>
                            obtain ⟨optTgt, optH⟩ := rp
                            cases optTgt with
                            | none =>
                                simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                                obtain ⟨rfl, rfl⟩ := heval
                                rw [R.withLocals_ok]; rfl
                            | some tgt =>
                                by_cases hv : Pan.isValidValue s tgt.kind tgt.name rv = true
                                · simp only [hv, ite_true, Except.ok.injEq, Prod.mk.injEq] at heval ⊢
                                  obtain ⟨rfl, rfl⟩ := heval
                                  rw [R.withLocals_ok, R.setKVar_ok]; rfl
                                · simp only [hv, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at heval ⊢
                                  obtain ⟨rfl, rfl⟩ := heval; rfl
                    | Exception ev evVal =>
                        cases ret with
                        | none =>
                            simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                            obtain ⟨rfl, rfl⟩ := heval
                            rw [R.emptyLocals_ok]; rfl
                        | some rp =>
                            obtain ⟨optTgt, optH⟩ := rp
                            cases optH with
                            | none =>
                                simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                                obtain ⟨rfl, rfl⟩ := heval
                                rw [R.emptyLocals_ok]; rfl
                            | some hdl =>
                                obtain ⟨expEv, hVar, handler⟩ := hdl
                                by_cases hev : ev = expEv
                                · subst hev
                                  simp only [beq_self_eq_true, ite_true] at heval ⊢
                                  cases hsh : lookup ev s.eshapes with
                                  | none =>
                                      simp only [hsh, Except.ok.injEq, Prod.mk.injEq] at heval
                                      obtain ⟨rfl, rfl⟩ := heval; rfl
                                  | some sh =>
                                      simp only [hsh] at heval ⊢
                                      by_cases hval : Pan.shapeOf evVal = sh ∧ Pan.isValidValue s .Local hVar evVal = true
                                      · have hb : (Pan.shapeEq (Pan.shapeOf evVal) sh &&
                                            Pan.isValidValue s .Local hVar evVal) = true := by
                                          simp [(shapeEq_iff _ _).mpr hval.1, hval.2]
                                        simp only [hb, ite_true] at heval
                                        rw [ite_eq_left hval, R.withLocals_ok, R.setKVar_ok]
                                        let hs : PanState := Pan.setKVar .Local hVar evVal { st with locals := s.locals }
                                        have hWFhs : StateWF hs :=
                                          ⟨nodup_insert _ _ _ hWF.locals_nodup, hWFst.globals_nodup, hWFst.memory_nodup⟩
                                        have hNoShH : noShMem handler := hNoSh
                                        exact pan_evaluate_port_forward M R hEqs handler hs hNoShH
                                          (hcd ▸ hCode) hWFhs r s1 heval
                                      · have hb : (Pan.shapeEq (Pan.shapeOf evVal) sh &&
                                            Pan.isValidValue s .Local hVar evVal) = false := by
                                          cases hq : Pan.shapeEq (Pan.shapeOf evVal) sh <;>
                                            cases hd : Pan.isValidValue s .Local hVar evVal
                                          · rfl
                                          · rfl
                                          · rfl
                                          · exact absurd ⟨(shapeEq_iff _ _).mp hq, hd⟩ hval
                                        simp only [hb, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at heval
                                        obtain ⟨rfl, rfl⟩ := heval
                                        simp only [hval, ite_false]; rfl
                                · have hnb : (ev == expEv) = false := by simpa [beq_iff_eq] using hev
                                  simp only [hnb, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at heval
                                  obtain ⟨rfl, rfl⟩ := heval
                                  simp only [hev, ite_false, R.emptyLocals_ok]; rfl
  | .DecCall retVar sh fn args cont, hNoSh => fun r s1 heval => by
      unfold Pan.evaluate at heval
      cases hargs : Pan.evalList s args with
      | none =>
          simp only [hargs, Except.ok.injEq, Prod.mk.injEq] at heval
          obtain ⟨rfl, rfl⟩ := heval
          exact hEqs.eq_DecCall_err retVar sh fn args cont s (Or.inl hargs)
      | some vals =>
          simp only [hargs] at heval
          cases hlc : Pan.lookupCode s.code fn vals with
          | none =>
              simp only [hlc, Except.ok.injEq, Prod.mk.injEq] at heval
              obtain ⟨rfl, rfl⟩ := heval
              exact hEqs.eq_DecCall_err retVar sh fn args cont s (Or.inr ⟨vals, hargs, hlc⟩)
          | some pr =>
              obtain ⟨body, newLocals⟩ := pr
              obtain ⟨hBodyNoSh, hNewNd⟩ := lookupCode_inv hCode hlc
              simp only [hlc] at heval
              by_cases hcz : s.clock = 0
              · have hcb : (s.clock == 0) = true := by simp [hcz]
                simp only [hcb, ite_true, Except.ok.injEq, Prod.mk.injEq] at heval
                obtain ⟨rfl, rfl⟩ := heval
                rw [hEqs.eq_DecCall_timeout retVar sh fn args cont s vals body newLocals hargs hlc hcz,
                  R.emptyLocals_ok]; rfl
              · have hcb : (s.clock == 0) = false := by simpa [beq_iff_eq] using hcz
                simp only [hcb, Bool.false_eq_true, ite_false] at heval
                have hpos : 0 < s.clock := Nat.pos_of_ne_zero hcz
                let cs : PanState := { Pan.decClock s with locals := newLocals }
                have hclkDec : cs.clock < s.clock := by simp [cs, Pan.decClock]; omega
                have hWFcs : StateWF cs := ⟨hNewNd, hWF.globals_nodup, hWF.memory_nodup⟩
                obtain ⟨cr, st, hrec, hclk, hcd, hWFst⟩ :=
                  pan_evaluate_tot_inv body cs hBodyNoSh hCode hWFcs
                have hfix : Pan.fixClock cs st = st := fixClock_eq_of_le hclk
                have hlt : st.clock < s.clock := Nat.lt_of_le_of_lt hclk hclkDec
                have hih1 : R.holEvaluate (R.pair (R.encProg body)
                    (R.holWithLocals (R.encLocals newLocals) (R.holDecClock (R.encState s)))) =
                    R.pair (R.encOptRes cr) (R.encState st) := by
                  rw [R.decClock_ok, R.withLocals_ok]
                  exact pan_evaluate_port_forward M R hEqs body cs hBodyNoSh hCode hWFcs cr st hrec
                dsimp only [cs] at hrec hfix
                simp only [hrec, bind, Except.bind, hfix] at heval
                cases cr with
                | none =>
                    simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                    obtain ⟨rfl, rfl⟩ := heval
                    exact hEqs.eq_DecCall_step_other retVar sh fn args cont s vals body newLocals none st
                      hargs hlc hcz hih1 (fun _ h => by cases h)
                | some res =>
                    cases res with
                    | Break =>
                        simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                        obtain ⟨rfl, rfl⟩ := heval
                        exact hEqs.eq_DecCall_step_other retVar sh fn args cont s vals body newLocals (some .Break) st
                          hargs hlc hcz hih1 (fun _ h => by cases h)
                    | Continue =>
                        simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                        obtain ⟨rfl, rfl⟩ := heval
                        exact hEqs.eq_DecCall_step_other retVar sh fn args cont s vals body newLocals (some .Continue) st
                          hargs hlc hcz hih1 (fun _ h => by cases h)
                    | Error =>
                        simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                        obtain ⟨rfl, rfl⟩ := heval
                        rw [hEqs.eq_DecCall_step_other retVar sh fn args cont s vals body newLocals (some .Error) st
                          hargs hlc hcz hih1 (fun _ h => by cases h), R.emptyLocals_ok]; rfl
                    | TimeOut =>
                        simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                        obtain ⟨rfl, rfl⟩ := heval
                        rw [hEqs.eq_DecCall_step_other retVar sh fn args cont s vals body newLocals (some .TimeOut) st
                          hargs hlc hcz hih1 (fun _ h => by cases h), R.emptyLocals_ok]; rfl
                    | Exception ev evVal =>
                        simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                        obtain ⟨rfl, rfl⟩ := heval
                        rw [hEqs.eq_DecCall_step_other retVar sh fn args cont s vals body newLocals
                          (some (.Exception ev evVal)) st hargs hlc hcz hih1 (fun _ h => by cases h),
                          R.emptyLocals_ok]; rfl
                    | FinalFFI ev =>
                        simp only [Except.ok.injEq, Prod.mk.injEq] at heval
                        obtain ⟨rfl, rfl⟩ := heval
                        rw [hEqs.eq_DecCall_step_other retVar sh fn args cont s vals body newLocals
                          (some (.FinalFFI ev)) st hargs hlc hcz hih1 (fun _ h => by cases h),
                          R.emptyLocals_ok]; rfl
                    | Return rv =>
                        by_cases hsh : Pan.shapeOf rv = sh
                        · have hsb : Pan.shapeEq (Pan.shapeOf rv) sh = true := (shapeEq_iff _ _).mpr hsh
                          simp only [hsb, ite_true] at heval
                          let ks : PanState := Pan.setKVar .Local retVar rv { st with locals := s.locals }
                          have hWFks : StateWF ks :=
                            ⟨nodup_insert _ _ _ hWF.locals_nodup, hWFst.globals_nodup, hWFst.memory_nodup⟩
                          obtain ⟨rk, stk, hreck, _, _, hWFk⟩ :=
                            pan_evaluate_tot_inv cont ks hNoSh (hcd ▸ hCode) hWFks
                          have hih2 : R.holEvaluate (R.pair (R.encProg cont)
                              (R.holSetKVar (R.encVarKind .Local) (R.encName retVar) (R.encVal rv)
                                (R.holWithLocals (R.encLocals s.locals) (R.encState st)))) =
                              R.pair (R.encOptRes rk) (R.encState stk) := by
                            rw [R.withLocals_ok, R.setKVar_ok]
                            exact pan_evaluate_port_forward M R hEqs cont ks hNoSh
                              (hcd ▸ hCode) hWFks rk stk hreck
                          dsimp only [ks] at hreck
                          simp only [hreck, Except.ok.injEq, Prod.mk.injEq] at heval
                          obtain ⟨rfl, rfl⟩ := heval
                          rw [hEqs.eq_DecCall_step_ret retVar sh fn args cont s vals body newLocals
                            rv st rk stk hargs hlc hcz hih1 hsh hih2,
                            R.restoreLocal_ok s retVar stk hWF hWFk]
                        · have hsb : Pan.shapeEq (Pan.shapeOf rv) sh = false := by
                            cases hq : Pan.shapeEq (Pan.shapeOf rv) sh
                            · rfl
                            · exact absurd ((shapeEq_iff _ _).mp hq) hsh
                          simp only [hsb, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq] at heval
                          obtain ⟨rfl, rfl⟩ := heval
                          exact hEqs.eq_DecCall_step_other retVar sh fn args cont s vals body newLocals
                            (some (.Return rv)) st hargs hlc hcz hih1 (fun rv' h => by cases h; exact hsh)
  | .ExtCall fn p1 l1 p2 l2, _ => fun r s1 heval => by
      rw [hEqs.eq_ExtCall fn p1 l1 p2 l2 s]; unfold Pan.evaluate at heval
      pan_split_opt h1 : (Pan.eval s p1 >>= Pan.asWord) as cp
      pan_split_opt h2 : (Pan.eval s l1 >>= Pan.asWord) as cl
      pan_split_opt h3 : (Pan.eval s p2 >>= Pan.asWord) as ap
      pan_split_opt h4 : (Pan.eval s l2 >>= Pan.asWord) as al
      pan_split_opt hr1 : readBytes s.memaddrs s.memory s.be cp cl.toNat as conf
      pan_split_opt hr2 : readBytes s.memaddrs s.memory s.be ap al.toNat as bs
      simp only [Except.ok.injEq, Prod.mk.injEq] at heval; obtain ⟨rfl, rfl⟩ := heval
      rw [R.writeBytes_ok, R.withFfi_ok, R.withMemory_ok]; rfl
termination_by (s.clock, sizeOf p)
decreasing_by pan_dec_lex

/-- Full bi-implication port equation (`pan_evaluate_port`):
under carrier injectivity, the HOL4 `panSem$evaluate` relation in `M` agrees
with `PanZk.Pancake.Pan.evaluate` on every `noShMem` program and deterministic FFI. -/
theorem pan_evaluate_port (M : Model) (R : PanSemRep M)
    (hEqs : PanEvaluateEquations M R)
    (hInj : ∀ r1 s1 r2 s2,
      R.pair (R.encOptRes r1) (R.encState s1) = R.pair (R.encOptRes r2) (R.encState s2) →
      r1 = r2 ∧ s1 = s2)
    (p : Pan.Prog) (s : PanState)
    (hNoSh : noShMem p) (hCode : noShMemCode s.code) (hWF : StateWF s) :
    ∀ r s1, Pan.evaluate p s = .ok (r, s1) ↔
      R.holEvaluate (R.pair (R.encProg p) (R.encState s)) =
        R.pair (R.encOptRes r) (R.encState s1) := by
  intro r s1
  constructor
  · exact pan_evaluate_port_forward M R hEqs p s hNoSh hCode hWF r s1
  · intro hhol
    obtain ⟨r', s1', hok, _, _, _⟩ := pan_evaluate_tot_inv p s hNoSh hCode hWF
    have hfwd := pan_evaluate_port_forward M R hEqs p s hNoSh hCode hWF r' s1' hok
    obtain ⟨rfl, rfl⟩ := hInj r' s1' r s1 (hfwd.symm.trans hhol)
    exact hok

/-! ## Section 5: Verified `panSem.ot.art` Export Checker (`checkPanSemEvaluateExport`) -/

/-- Strip nested `HOL4.bool./\` conjuncts from a forgotten term.
Returns `[t]` unchanged for any non-conjunction term (including binary applications such as `=`). -/
def splitHolAnd : Term → List Term
  | t@(.mk _ (.app (.mk _ (.app (.mk _ (.const n .undef _)) a _)) b _)) =>
      if n == andName then splitHolAnd a ++ splitHolAnd b else [t]
  | t => [t]

/-- Strip outer `HOL4.bool.!` universal quantifiers from a forgotten term.
Returns `t` unchanged if the head constant is not `HOL4.bool.!`. -/
def stripHolForalls : Term → Term
  | t@(.mk _ (.app (.mk _ (.const n .undef _)) (.mk _ (.abs _ body _)) _)) =>
      if n == allName then stripHolForalls body else t
  | t => t

/-- Regression test / falsifier: `splitHolAnd` on a ground equality `(= T T)` preserves the entire
term `[(= T T)]` rather than corrupting it to `[const "="]`. -/
theorem splitHolAnd_preserves_ground_eq :
    let eqTT := semEqTerm (BaseTerms.cn tName BaseTerms.bo) (BaseTerms.cn tName BaseTerms.bo) BaseTerms.bo
    splitHolAnd eqTT = [eqTT] := rfl

private theorem wt_app_inv_port {Γ f a ty T} (w : Wt Γ (.mk i (.app f a ty)) T) :
    T = ty ∧ ∃ dom iArr, Nonempty (Wt Γ f (arrowAt iArr dom ty)) ∧ Nonempty (Wt Γ a dom) := by
  generalize hu : Term.mk i (.app f a ty) = u at w
  cases w with
  | app _ _ _ dom _ iArr _ wf wa => cases hu; exact ⟨rfl, dom, iArr, ⟨wf⟩, ⟨wa⟩⟩
  | _ => cases hu

private theorem wt_const_inv_port {Γ n p ty T} (w : Wt Γ (.mk i (.const n p ty)) T) : T = ty := by
  generalize hu : Term.mk i (.const n p ty) = u at w
  cases w with
  | const _ _ _ _ _ => cases hu; rfl
  | _ => cases hu

/-- Every `HOL4.bool./\` leaf in `t` has the standard erased conjunction type `bool -> bool -> bool`
(guaranteed automatically for every forgotten export checked by `linkFastSem` via `InstSigTm` +
`NoBaseRedef`). -/
def AndStdTy (t : Term) : Prop :=
  leafAll (fun n _ ty => n = andName → ty = arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0)))
    (fun _ _ => True) (fun _ => True) t

theorem andStdTy_of_instSigTm {D : List LinkDef} (hnb : NoBaseRedef D) :
    (t : Term) → forgetAll t = t → InstSigTm (sigOf D) t → AndStdTy t
  | .mk _ (.const n _ ty), hft, hi => by
    intro hAnd; subst hAnd
    have hnot : andName ∉ definedConsts D := fun hm => hnb andName hm (by simp [baseNames])
    have hsig : ∀ L : List LinkDef, andName ∉ definedConsts L → sigOf L andName = primPat andName := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons d rest ih =>
        intro hn
        cases d with
        | cdef c _ =>
          simp only [definedConsts, List.mem_cons, not_or] at hn
          simp only [sigOf, ite_eq_right hn.1]
          exact ih hn.2
        | tdef _ a r _ _ =>
          simp only [definedConsts, List.mem_cons, not_or] at hn
          simp only [sigOf, ite_eq_right hn.1, ite_eq_right hn.2.1]
          exact ih hn.2.2
    simp only [InstSigTm, leafAll, InstSig, hsig D hnot] at hi
    have hp : primPat andName = some (patArrow patBool (patArrow patBool patBool)) := by
      simp [primPat, andName, eqName]
    rw [hp] at hi
    obtain ⟨σ, hσ⟩ := hi
    have hfty : forgetTy ty = ty := by
      have := congrArg Term.typeOf hft
      simpa [forgetAll, Term.typeOf] using this
    rw [hfty] at hσ
    rw [← hσ]
    simp [patArrow, patBool, tySubst, tySubstList, arrowAt, boolAt]
  | .mk _ (.fvar _ _), _, _ => trivial
  | .mk _ (.bvar _ _), _, _ => trivial
  | .mk _ (.app f a _), hft, hi => by
    simp only [forgetAll, Term.mk.injEq, TKind.app.injEq] at hft
    exact ⟨andStdTy_of_instSigTm hnb f hft.2.1 hi.1, andStdTy_of_instSigTm hnb a hft.2.2.1 hi.2⟩
  | .mk _ (.abs _ x _), hft, hi => by
    simp only [forgetAll, Term.mk.injEq, TKind.abs.injEq] at hft
    exact ⟨trivial, andStdTy_of_instSigTm hnb x hft.2.2.1 hi.2⟩

/-- **Semantic soundness of `splitHolAnd`**: in ANY `StdBase M` model, if `Holds M t` and `AndStdTy t`
(every `HOL4.bool./\` leaf has erased type `bool -> bool -> bool`), then EVERY extracted conjunct
`c ∈ splitHolAnd t` holds in `M` (`Holds M c`)! -/
theorem splitHolAnd_holds {M : Model} (hStd : StdBase M) :
    (t : Term) → AndStdTy t → Holds M t → ∀ c, c ∈ splitHolAnd t → Holds M c
  | .mk i (.app (.mk i1 (.app (.mk i2 (.const n .undef ty2)) a ty1)) b ty), hand, ht, c, hc => by
    by_cases hAnd : n = andName
    · subst hAnd
      have hsplit : splitHolAnd (.mk i (.app (.mk i1 (.app (.mk i2 (.const andName .undef ty2)) a ty1)) b ty)) =
          splitHolAnd a ++ splitHolAnd b := by simp [splitHolAnd]
      rw [hsplit, List.mem_append] at hc
      have hty2 : ty2 = arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0)) := hand.1.1 rfl
      subst hty2
      obtain ⟨w, hw⟩ := ht
      obtain ⟨hBool, domB, iArrB, ⟨wf1⟩, ⟨wb⟩⟩ := wt_app_inv_port w
      obtain ⟨hTy1, domA, iArrA, ⟨whd⟩, ⟨wa⟩⟩ := wt_app_inv_port wf1
      have hTy2 := wt_const_inv_port whd
      subst hBool; subst hTy1
      simp only [arrowAt, HolType.mk.injEq, TyKind.op.injEq, List.cons.injEq, and_true] at hTy2
      obtain ⟨rfl, _, _, rfl, hEq2⟩ := hTy2
      obtain ⟨rfl, _, _, rfl, _⟩ := hEq2
      have hden : denote M (Γ := []) () w =
          (denote M (Γ := []) () wa ∧ denote M (Γ := []) () wb) := by
        have hwu := denote_unique M w
          (Wt.app [] _ _ (boolAt 0) (boolAt 0) 0 i
            (Wt.app [] _ _ (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0)) 0 i1
              (Wt.const [] andName .undef (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) i2) wa)
            wb) ()
        rw [hwu]
        simp only [denote]
        have eAnd : (M.const andName .undef (arrowAt 0 (boolAt 0) (arrowAt 0 (boolAt 0) (boolAt 0))) :
            Prop → Prop → Prop) = And := eq_of_heq hStd.sAnd
        rw [eAnd]
      have hpair : denote M (Γ := []) () wa ∧ denote M (Γ := []) () wb := cast hden hw
      rcases hc with hca | hcb
      · exact splitHolAnd_holds hStd a hand.1.2 ⟨wa, hpair.1⟩ c hca
      · exact splitHolAnd_holds hStd b hand.2 ⟨wb, hpair.2⟩ c hcb
    · have hne : (n == andName) = false := by simpa [beq_iff_eq] using hAnd
      simp only [splitHolAnd, hne, Bool.false_eq_true, ite_false, List.mem_singleton] at hc
      subst hc; exact ht
  | .mk _ (.app (.mk _ (.app (.mk _ (.const _ (.def _) _)) _ _)) _ _), _, ht, _, hc
  | .mk _ (.app (.mk _ (.app (.mk _ (.const _ (.abs _ _) _)) _ _)) _ _), _, ht, _, hc
  | .mk _ (.app (.mk _ (.app (.mk _ (.const _ (.rep _ _) _)) _ _)) _ _), _, ht, _, hc
  | .mk _ (.app (.mk _ (.app (.mk _ (.fvar ..)) _ _)) _ _), _, ht, _, hc
  | .mk _ (.app (.mk _ (.app (.mk _ (.bvar ..)) _ _)) _ _), _, ht, _, hc
  | .mk _ (.app (.mk _ (.app (.mk _ (.app ..)) _ _)) _ _), _, ht, _, hc
  | .mk _ (.app (.mk _ (.app (.mk _ (.abs ..)) _ _)) _ _), _, ht, _, hc
  | .mk _ (.app (.mk _ (.const ..)) _ _), _, ht, _, hc
  | .mk _ (.app (.mk _ (.fvar ..)) _ _), _, ht, _, hc
  | .mk _ (.app (.mk _ (.bvar ..)) _ _), _, ht, _, hc
  | .mk _ (.app (.mk _ (.abs ..)) _ _), _, ht, _, hc
  | .mk _ (.const ..), _, ht, _, hc
  | .mk _ (.fvar ..), _, ht, _, hc
  | .mk _ (.bvar ..), _, ht, _, hc
  | .mk _ (.abs ..), _, ht, _, hc => by
    simp only [splitHolAnd, List.mem_singleton] at hc; subst hc; exact ht

/-- Extract the head `HOL4.panLang.*` constructor name from the LHS of a `HOL4.panSem.evaluate`
defining equation: `(= (HOL4.panSem.evaluate ((HOL4.pair., <prog>) <state>)) <rhs>)`. -/
def extractProgHead : Term → Option OTName
  | .mk _ (.const n .undef _) => some n
  | .mk _ (.app f _ _) => extractProgHead f
  | _ => none

def checkEvaluateClauseHead (expectedCtor : String) (clause : Term) : Bool :=
  match stripHolForalls clause with
  | .mk _ (.app (.mk _ (.app (.mk _ (.const eqN .undef _))
      (.mk _ (.app (.mk _ (.const evalN .undef _))
        (.mk _ (.app (.mk _ (.app (.mk _ (.const pairN .undef _)) progTerm _)) _ _)) _)) _)) _ _) =>
      eqN == eqName &&
      evalN == holPanSemEvaluateName &&
      pairN == ⟨["HOL4", "pair", ","]⟩ &&
      extractProgHead progTerm == some ⟨["HOL4", "panLang", expectedCtor]⟩
  | _ => false

/-- The exact 20 constructors in `panSem.ot.art` export `[139]` (`HOL4.panSem.evaluate`). -/
def expectedEvaluateCtors : List String :=
  ["Skip", "Dec", "Assign", "Store", "Store32", "StoreByte",
   "ShMemLoad", "ShMemStore", "Seq", "If", "Break", "Continue",
   "While", "Return", "Raise", "Tick", "Annot", "Call", "DecCall", "ExtCall"]

/-- Verify that a theorem exported by `panSem.ot.art` has no hypotheses and consists of
all 20 defining equations of `HOL4.panSem.evaluate` (covering every `Pan.Prog` constructor). -/
def checkPanSemEvaluateExport (th : Thm) : Bool :=
  if !th.hyps.isEmpty then false
  else
    let clauses := splitHolAnd (forgetAll th.concl)
    clauses.length == expectedEvaluateCtors.length &&
      (expectedEvaluateCtors.zip clauses).all fun (c, cl) => checkEvaluateClauseHead c cl

/-- **Verified clause extraction from `linkFastSem` exports (`checkPanSemEvaluateExport_clauses_hold`)**:
when an exported theorem `th` of `panSem.ot.art` passes `checkPanSemEvaluateExport th = true`
(no hypotheses, all 20 defining clauses present) and is verified in `linkModel D V` (`Sat [forgetThm th]`,
`InstSigTm (sigOf D) (forgetAll th.concl)`, `NoBaseRedef D`), EVERY ONE of the 20 extracted clauses
in `splitHolAnd (forgetAll th.concl)` holds in `linkModel D V` under every valuation `φ`! -/
theorem checkPanSemEvaluateExport_clauses_hold {D : List LinkDef}
    (hwf : LinkDAGWF [] [] D) (hnb : NoBaseRedef D) (V : NeVar) {th : Thm}
    (hchk : checkPanSemEvaluateExport th = true)
    (hsat : Sat [forgetThm th] (linkModel D V))
    (hinst : InstSigTm (sigOf D) (forgetAll th.concl))
    (φ : (n : OTName) → (ty : HolType) → semTy (linkModel D V).var (linkModel D V).op ty) :
    ∀ c, c ∈ splitHolAnd (forgetAll th.concl) → Holds ((linkModel D V).setFvar φ) c := by
  have hnil : th.hyps = [] := by
    unfold checkPanSemEvaluateExport at hchk
    cases hEmpty : th.hyps.isEmpty
    · simp [hEmpty] at hchk
    · exact List.isEmpty_iff.mp hEmpty
  have hConcl : Holds ((linkModel D V).setFvar φ) (forgetAll th.concl) := by
    have hseq := hsat.1 φ _ List.mem_cons_self
    simp only [forgetThm, hnil, List.map_nil] at hseq
    exact hseq fun _ hm => absurd hm List.not_mem_nil
  exact splitHolAnd_holds ((stdBase_linkModel hwf hnb V).setFvar φ)
    (forgetAll th.concl) (andStdTy_of_instSigTm hnb _ (forgetAll_idem _) hinst) hConcl

/-! ## Section 6: Non-Vacuity Witness (`pan_evaluate_port_nonvacuous`) -/

/-- Concrete `OpInterp` interpreting each `panSem` type by its Lean counterpart. -/
private def panPortOp : OpInterp
  | ⟨["panPort", "prog"]⟩, _, [] => Pan.Prog
  | ⟨["panPort", "exp"]⟩, _, [] => Pan.Exp
  | ⟨["panPort", "shape"]⟩, _, [] => Pan.Shape
  | ⟨["panPort", "varkind"]⟩, _, [] => Pan.VarKind
  | ⟨["panPort", "name"]⟩, _, [] => Name
  | ⟨["panPort", "word"]⟩, _, [] => Word
  | ⟨["panPort", "word32"]⟩, _, [] => Word32
  | ⟨["panPort", "word8"]⟩, _, [] => Word8
  | ⟨["panPort", "nat"]⟩, _, [] => Nat
  | ⟨["panPort", "word_lab"]⟩, _, [] => WordLab
  | ⟨["panPort", "val"]⟩, _, [] => Pan.Value
  | ⟨["panPort", "result"]⟩, _, [] => PanResult
  | ⟨["panPort", "state"]⟩, _, [] => PanState
  | ⟨["panPort", "ffi"]⟩, _, [] => Nat × List IOEvent
  | ⟨["panPort", "ffi_result"]⟩, _, [] => (Nat × List IOEvent) × List Word8
  | ⟨["panPort", "locals"]⟩, _, [] => List (Name × Pan.Value)
  | ⟨["panPort", "memory"]⟩, _, [] => List (Word × WordLab)
  | ⟨["panPort", "memaddrs"]⟩, _, [] => List Word
  | ⟨["panPort", "eshapes"]⟩, _, [] => List (Name × Pan.Shape)
  | ⟨["panPort", "code"]⟩, _, [] => List (Name × Pan.Function)
  | ⟨["panPort", "pair"]⟩, _, [A, B] => A × B
  | ⟨["panPort", "option"]⟩, _, [A] => Option A
  | ⟨["panPort", "list"]⟩, _, [A] => List A
  | _, _, _ => PUnit

private def ppTy (s : String) : HolType := .mk 0 (.op ⟨["panPort", s]⟩ .undef [])
private def ppPair (a b : HolType) : HolType := .mk 0 (.op ⟨["panPort", "pair"]⟩ .undef [a, b])
private def ppOpt (a : HolType) : HolType := .mk 0 (.op ⟨["panPort", "option"]⟩ .undef [a])
private def ppList (a : HolType) : HolType := .mk 0 (.op ⟨["panPort", "list"]⟩ .undef [a])

/-- Total Pancake evaluator (returning `(some .Error, s)` on `ShMemLoad`/`ShMemStore`)
used ONLY to witness non-vacuity of `PanEvaluateEquations`. -/
private def panEvalTotalGo (prog : Pan.Prog) (s : PanState) : Option PanResult × PanState :=
  match prog with
  | .Skip | .Annot _ _ => (none, s)
  | .Dec v _ e body =>
      match Pan.eval s e with
      | none => (some .Error, s)
      | some val =>
          let (r, st) := panEvalTotalGo body { s with locals := insert v val s.locals }
          (r, { st with locals := Pan.restoreLocal s.locals v st.locals })
  | .Assign kind v src =>
      match Pan.eval s src with
      | some val =>
          if Pan.isValidValue s kind v val then (none, Pan.setKVar kind v val s)
          else (some .Error, s)
      | none => (some .Error, s)
  | .Store dest src =>
      match Pan.eval s dest, Pan.eval s src with
      | some (.Val (.Word addr)), some val =>
          match Pan.memStores addr (Pan.flatten val) s.memaddrs s.memory with
          | some mem' => (none, { s with memory := mem' })
          | none => (some .Error, s)
      | _, _ => (some .Error, s)
  | .Store32 dest src =>
      match Pan.eval s dest >>= Pan.asWord, Pan.eval s src >>= Pan.asWord with
      | some addr, some val =>
          match memStore32 s.memaddrs s.memory s.be addr val with
          | some mem' => (none, { s with memory := mem' })
          | none => (some .Error, s)
      | _, _ => (some .Error, s)
  | .StoreByte dest src =>
      match Pan.eval s dest >>= Pan.asWord, Pan.eval s src >>= Pan.asWord with
      | some addr, some val =>
          match memStoreByte s.memaddrs s.memory s.be addr (BitVec.ofNat 8 val.toNat) with
          | some mem' => (none, { s with memory := mem' })
          | none => (some .Error, s)
      | _, _ => (some .Error, s)
  | .Seq p1 p2 =>
      let (r, raw) := panEvalTotalGo p1 s
      let st := Pan.fixClock s raw
      match r with
      | none => panEvalTotalGo p2 st
      | some _ => (r, st)
  | .If cond t e =>
      match Pan.eval s cond with
      | some (.Val (.Word w)) => panEvalTotalGo (if w != 0 then t else e) s
      | _ => (some .Error, s)
  | .Break => (some .Break, s)
  | .Continue => (some .Continue, s)
  | .While cond body =>
      match Pan.eval s cond with
      | some (.Val (.Word w)) =>
          if w == 0 then (none, s)
          else if s.clock == 0 then (some .TimeOut, Pan.emptyLocals s)
          else
            let c := Pan.decClock s
            let (r, raw) := panEvalTotalGo body c
            let st := Pan.fixClock c raw
            match r with
            | some .Continue | none => panEvalTotalGo (.While cond body) st
            | some .Break => (none, st)
            | _ => (r, st)
      | _ => (some .Error, s)
  | .Return e =>
      match Pan.eval s e with
      | some val =>
          if Pan.sizeOfShape (Pan.shapeOf val) ≤ 32 then (some (.Return val), Pan.emptyLocals s)
          else (some .Error, s)
      | none => (some .Error, s)
  | .Raise ev e =>
      match lookup ev s.eshapes, Pan.eval s e with
      | some sh, some val =>
          if Pan.shapeEq (Pan.shapeOf val) sh && Pan.sizeOfShape (Pan.shapeOf val) ≤ 32 then
            (some (.Exception ev val), Pan.emptyLocals s)
          else (some .Error, s)
      | _, _ => (some .Error, s)
  | .Tick =>
      if s.clock == 0 then (some .TimeOut, Pan.emptyLocals s)
      else (none, Pan.decClock s)
  | .Call ret fn args =>
      match Pan.evalList s args with
      | none => (some .Error, s)
      | some vals =>
          match Pan.lookupCode s.code fn vals with
          | none => (some .Error, s)
          | some (body, newLocals) =>
              if s.clock == 0 then (some .TimeOut, Pan.emptyLocals s)
              else
                let cs := { Pan.decClock s with locals := newLocals }
                let (cr, raw) := panEvalTotalGo body cs
                let st := Pan.fixClock cs raw
                match cr with
                | none | some .Break | some .Continue => (some .Error, st)
                | some (.Return rv) =>
                    match ret with
                    | none => (some (.Return rv), Pan.emptyLocals st)
                    | some (none, _) => (none, { st with locals := s.locals })
                    | some (some tgt, _) =>
                        if Pan.isValidValue s tgt.kind tgt.name rv then
                          (none, Pan.setKVar tgt.kind tgt.name rv { st with locals := s.locals })
                        else (some .Error, st)
                | some (.Exception ev evVal) =>
                    match ret with
                    | none | some (_, none) => (some (.Exception ev evVal), Pan.emptyLocals st)
                    | some (_, some (expEv, hVar, handler)) =>
                        if ev == expEv then
                          match lookup ev s.eshapes with
                          | some sh =>
                              if Pan.shapeEq (Pan.shapeOf evVal) sh &&
                                  Pan.isValidValue s .Local hVar evVal then
                                panEvalTotalGo handler
                                  (Pan.setKVar .Local hVar evVal { st with locals := s.locals })
                              else (some .Error, st)
                          | none => (some .Error, st)
                        else (some (.Exception ev evVal), Pan.emptyLocals st)
                | some res => (some res, Pan.emptyLocals st)
  | .DecCall retVar sh fn args cont =>
      match Pan.evalList s args with
      | none => (some .Error, s)
      | some vals =>
          match Pan.lookupCode s.code fn vals with
          | none => (some .Error, s)
          | some (body, newLocals) =>
              if s.clock == 0 then (some .TimeOut, Pan.emptyLocals s)
              else
                let cs := { Pan.decClock s with locals := newLocals }
                let (cr, raw) := panEvalTotalGo body cs
                let st := Pan.fixClock cs raw
                match cr with
                | none | some .Break | some .Continue => (some .Error, st)
                | some (.Return rv) =>
                    if Pan.shapeEq (Pan.shapeOf rv) sh then
                      let (rk, stk) := panEvalTotalGo cont
                        (Pan.setKVar .Local retVar rv { st with locals := s.locals })
                      (rk, { stk with locals := Pan.restoreLocal s.locals retVar stk.locals })
                    else (some .Error, st)
                | some res => (some res, Pan.emptyLocals st)
  | .ExtCall fn p1 l1 p2 l2 =>
      match Pan.eval s p1 >>= Pan.asWord, Pan.eval s l1 >>= Pan.asWord,
        Pan.eval s p2 >>= Pan.asWord, Pan.eval s l2 >>= Pan.asWord with
      | some cp, some cl, some ap, some al =>
          match readBytes s.memaddrs s.memory s.be cp cl.toNat,
            readBytes s.memaddrs s.memory s.be ap al.toNat with
          | some conf, some bs =>
              let o := deterministicOracle s.ffi fn conf bs
              (none, { s with
                memory := writeBytes s.memaddrs s.be ap o.bytes s.memory,
                ffi := o.counter,
                io_events := s.io_events ++ [o.event] })
          | _, _ => (some .Error, s)
      | _, _, _, _ => (some .Error, s)
  | .ShMemLoad _ _ _ _ | .ShMemStore _ _ _ => (some .Error, s)
termination_by (s.clock, sizeOf prog)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Prod.lex_def, Pan.fixClock, Pan.decClock, Pan.setKVar, Nat.min_def]
  all_goals (try split) <;> simp_all <;> omega

private theorem panEvalTotalGo_clock_le (p : Pan.Prog) (s : PanState) :
    (panEvalTotalGo p s).2.clock ≤ s.clock := by
  cases hp : p with
  | Skip | Annot _ _ | Break | Continue | ShMemLoad _ _ _ _ | ShMemStore _ _ _ =>
      simp [panEvalTotalGo]
  | Dec v sh e body =>
      unfold panEvalTotalGo
      cases Pan.eval s e with
      | none => exact Nat.le_refl _
      | some val => exact panEvalTotalGo_clock_le body { s with locals := Pancake.insert v val s.locals }
  | Assign kind v src =>
      unfold panEvalTotalGo
      cases Pan.eval s src with
      | none => exact Nat.le_refl _
      | some val => by_cases hv : Pan.isValidValue s kind v val = true <;> cases kind <;> simp [hv, Pan.setKVar]
  | Store dest src =>
      unfold panEvalTotalGo
      cases Pan.eval s dest with
      | none => exact Nat.le_refl _
      | some dv => cases dv with
        | Struct _ => exact Nat.le_refl _
        | Val wl => cases wl with
          | Word a => cases Pan.eval s src with
            | none => exact Nat.le_refl _
            | some val => dsimp only; cases Pan.memStores a (Pan.flatten val) s.memaddrs s.memory <;> exact Nat.le_refl _
  | Store32 dest src =>
      unfold panEvalTotalGo
      cases Pan.eval s dest >>= Pan.asWord with
      | none => exact Nat.le_refl _
      | some a => cases Pan.eval s src >>= Pan.asWord with
        | none => exact Nat.le_refl _
        | some v => dsimp only; cases memStore32 s.memaddrs s.memory s.be a v <;> exact Nat.le_refl _
  | StoreByte dest src =>
      unfold panEvalTotalGo
      cases Pan.eval s dest >>= Pan.asWord with
      | none => exact Nat.le_refl _
      | some a => cases Pan.eval s src >>= Pan.asWord with
        | none => exact Nat.le_refl _
        | some v => dsimp only; cases memStoreByte s.memaddrs s.memory s.be a (BitVec.ofNat 8 v.toNat) <;> exact Nat.le_refl _
  | Seq p1 p2 =>
      unfold panEvalTotalGo
      have h1 := panEvalTotalGo_clock_le p1 s
      have hfix : Pan.fixClock s (panEvalTotalGo p1 s).2 = (panEvalTotalGo p1 s).2 :=
        fixClock_eq_of_le h1
      dsimp only
      rw [hfix]
      cases (panEvalTotalGo p1 s).1 with
      | some _ => exact h1
      | none => exact Nat.le_trans (panEvalTotalGo_clock_le p2 (panEvalTotalGo p1 s).2) h1
  | If cond t e =>
      unfold panEvalTotalGo
      cases Pan.eval s cond with
      | none => exact Nat.le_refl _
      | some v => cases v with
        | Struct _ => exact Nat.le_refl _
        | Val wl => cases wl with
          | Word w => by_cases hw : (w != 0) = true <;> simp [hw] <;> exact panEvalTotalGo_clock_le _ s
  | While cond body =>
      unfold panEvalTotalGo
      cases Pan.eval s cond with
      | none => exact Nat.le_refl _
      | some v => cases v with
        | Struct _ => exact Nat.le_refl _
        | Val wl => cases wl with
          | Word w =>
              dsimp only
              by_cases hw : (w == 0) = true
              · simp only [hw, ite_true]; exact Nat.le_refl _
              · simp only [hw, Bool.false_eq_true, ite_false]
                by_cases hcz : (s.clock == 0) = true
                · simp only [hcz, ite_true]; exact Nat.le_refl _
                · simp only [hcz, Bool.false_eq_true, ite_false]
                  have hpos : 0 < s.clock := Nat.pos_of_ne_zero (by simpa [beq_iff_eq] using hcz)
                  have h1 := panEvalTotalGo_clock_le body (Pan.decClock s)
                  have hfix : Pan.fixClock (Pan.decClock s) (panEvalTotalGo body (Pan.decClock s)).2 =
                      (panEvalTotalGo body (Pan.decClock s)).2 := fixClock_eq_of_le h1
                  have hdc : (Pan.decClock s).clock = s.clock - 1 := rfl
                  have hlt : (panEvalTotalGo body (Pan.decClock s)).2.clock < s.clock := by omega
                  rw [hfix]
                  cases (panEvalTotalGo body (Pan.decClock s)).1 with
                  | none =>
                      exact Nat.le_trans (panEvalTotalGo_clock_le (.While cond body) _) (Nat.le_of_lt hlt)
                  | some r => cases r with
                    | Continue =>
                        exact Nat.le_trans (panEvalTotalGo_clock_le (.While cond body) _) (Nat.le_of_lt hlt)
                    | _ => exact Nat.le_of_lt hlt
  | Return e =>
      unfold panEvalTotalGo
      cases Pan.eval s e with
      | none => exact Nat.le_refl _
      | some val => by_cases h : Pan.sizeOfShape (Pan.shapeOf val) ≤ 32 <;> simp [h, Pan.emptyLocals]
  | Raise ev e =>
      unfold panEvalTotalGo
      cases Pancake.lookup ev s.eshapes with
      | none => exact Nat.le_refl _
      | some sh => cases Pan.eval s e with
        | none => exact Nat.le_refl _
        | some val => dsimp only; split <;> simp [Pan.emptyLocals]
  | Tick =>
      unfold panEvalTotalGo
      split <;> simp [Pan.emptyLocals, Pan.decClock]
  | Call ret fn args =>
      unfold panEvalTotalGo
      cases Pan.evalList s args with
      | none => exact Nat.le_refl _
      | some vals =>
        dsimp only
        cases Pan.lookupCode s.code fn vals with
        | none => exact Nat.le_refl _
        | some pr =>
            obtain ⟨body, newLocals⟩ := pr
            dsimp only
            by_cases hcz : (s.clock == 0) = true
            · simp only [hcz, ite_true]; exact Nat.le_refl _
            · simp only [hcz, Bool.false_eq_true, ite_false]
              have hpos : 0 < s.clock := Nat.pos_of_ne_zero (by simpa [beq_iff_eq] using hcz)
              let cs : PanState := { Pan.decClock s with locals := newLocals }
              have h1 := panEvalTotalGo_clock_le body cs
              have hfix : Pan.fixClock cs (panEvalTotalGo body cs).2 = (panEvalTotalGo body cs).2 :=
                fixClock_eq_of_le h1
              have hcs : cs.clock = s.clock - 1 := rfl
              have hlt : (panEvalTotalGo body cs).2.clock < s.clock := by omega
              dsimp only [cs] at hfix hlt
              rw [hfix]
              cases (panEvalTotalGo body { Pan.decClock s with locals := newLocals }).1 with
              | none => exact Nat.le_of_lt hlt
              | some res => cases res with
                | Break | Continue => exact Nat.le_of_lt hlt
                | Error | TimeOut | FinalFFI _ => exact Nat.le_of_lt hlt
                | Return rv =>
                    dsimp only
                    cases ret with
                    | none => exact Nat.le_of_lt hlt
                    | some rp =>
                        obtain ⟨optTgt, optH⟩ := rp
                        cases optTgt with
                        | none => exact Nat.le_of_lt hlt
                        | some tgt =>
                            by_cases hv : Pan.isValidValue s tgt.kind tgt.name rv = true
                            · simp only [hv, ite_true]; cases tgt.kind <;> exact Nat.le_of_lt hlt
                            · simp only [hv, Bool.false_eq_true, ite_false]; exact Nat.le_of_lt hlt
                | Exception ev evVal =>
                    dsimp only
                    cases ret with
                    | none => exact Nat.le_of_lt hlt
                    | some rp =>
                        obtain ⟨optTgt, optH⟩ := rp
                        cases optH with
                        | none => exact Nat.le_of_lt hlt
                        | some hdl =>
                            obtain ⟨expEv, hVar, handler⟩ := hdl
                            by_cases hev : (ev == expEv) = true
                            · simp only [hev, ite_true]
                              cases Pancake.lookup ev s.eshapes with
                              | none => exact Nat.le_of_lt hlt
                              | some sh =>
                                  by_cases hok : (Pan.shapeEq (Pan.shapeOf evVal) sh &&
                                      Pan.isValidValue s .Local hVar evVal) = true
                                  · simp only [hok, ite_true]
                                    exact Nat.le_trans (panEvalTotalGo_clock_le handler _) (Nat.le_of_lt hlt)
                                  · simp only [hok, Bool.false_eq_true, ite_false]; exact Nat.le_of_lt hlt
                            · simp only [hev, Bool.false_eq_true, ite_false]; exact Nat.le_of_lt hlt
  | DecCall retVar sh fn args cont =>
      unfold panEvalTotalGo
      cases Pan.evalList s args with
      | none => exact Nat.le_refl _
      | some vals =>
        dsimp only
        cases Pan.lookupCode s.code fn vals with
        | none => exact Nat.le_refl _
        | some pr =>
            obtain ⟨body, newLocals⟩ := pr
            dsimp only
            by_cases hcz : (s.clock == 0) = true
            · simp only [hcz, ite_true]; exact Nat.le_refl _
            · simp only [hcz, Bool.false_eq_true, ite_false]
              have hpos : 0 < s.clock := Nat.pos_of_ne_zero (by simpa [beq_iff_eq] using hcz)
              let cs : PanState := { Pan.decClock s with locals := newLocals }
              have h1 := panEvalTotalGo_clock_le body cs
              have hfix : Pan.fixClock cs (panEvalTotalGo body cs).2 = (panEvalTotalGo body cs).2 :=
                fixClock_eq_of_le h1
              have hcs : cs.clock = s.clock - 1 := rfl
              have hlt : (panEvalTotalGo body cs).2.clock < s.clock := by omega
              dsimp only [cs] at hfix hlt
              rw [hfix]
              cases (panEvalTotalGo body { Pan.decClock s with locals := newLocals }).1 with
              | none => exact Nat.le_of_lt hlt
              | some res => cases res with
                | Return rv =>
                    dsimp only
                    by_cases hsh : Pan.shapeEq (Pan.shapeOf rv) sh = true
                    · simp only [hsh, ite_true]
                      exact Nat.le_trans (panEvalTotalGo_clock_le cont _) (Nat.le_of_lt hlt)
                    · simp only [hsh, Bool.false_eq_true, ite_false]; exact Nat.le_of_lt hlt
                | _ => exact Nat.le_of_lt hlt
  | ExtCall fn p1 l1 p2 l2 =>
      unfold panEvalTotalGo
      pan_split_opt h1 : (Pan.eval s p1 >>= Pan.asWord) as cp
      pan_split_opt h2 : (Pan.eval s l1 >>= Pan.asWord) as cl
      pan_split_opt h3 : (Pan.eval s p2 >>= Pan.asWord) as ap
      pan_split_opt h4 : (Pan.eval s l2 >>= Pan.asWord) as al
      pan_split_opt hr1 : readBytes s.memaddrs s.memory s.be cp cl.toNat as conf
      pan_split_opt hr2 : readBytes s.memaddrs s.memory s.be ap al.toNat as bs
      exact Nat.le_refl _
termination_by (s.clock, sizeOf p)
decreasing_by
  all_goals try subst hp
  pan_dec_lex

private def panEvalTotal (ps : Pan.Prog × PanState) : Option PanResult × PanState :=
  panEvalTotalGo ps.1 ps.2

private def panEvalConstTy : HolType :=
  arrowAt 0 (ppPair (ppTy "prog") (ppTy "state")) (ppPair (ppOpt (ppTy "result")) (ppTy "state"))

private def panPortV : VarInterp := fun _ => PUnit

private theorem panPortOp_ne (n : OTName) (p : TyProv) (As : List Type)
    (hAs : ∀ A, A ∈ As → Nonempty A) : Nonempty (panPortOp n p As) := by
  unfold panPortOp
  split
  all_goals first
    | exact ⟨.Skip⟩
    | exact ⟨.Const 0⟩
    | exact ⟨.One⟩
    | exact ⟨.Local⟩
    | exact ⟨""⟩
    | exact ⟨0⟩
    | exact ⟨.Word 0⟩
    | exact ⟨.Val (.Word 0)⟩
    | exact ⟨.Error⟩
    | exact ⟨⟨[], [], [], [], [], [], 0, false, 0, 0, [], 0, []⟩⟩
    | exact ⟨(0, [])⟩
    | exact ⟨((0, []), [])⟩
    | exact ⟨[]⟩
    | exact ⟨none⟩
    | exact ⟨PUnit.unit⟩
    | exact ⟨(Classical.choice (hAs _ (by simp)), Classical.choice (hAs _ (by simp)))⟩

mutual
private theorem panPort_semTy_ne : (ty : HolType) → Nonempty (semTy panPortV panPortOp ty)
  | .mk _ (.var _) => ⟨PUnit.unit⟩
  | .mk _ (.op name prov args) => by
      cases prov with
      | «def» p vs =>
          simp only [semTy]
          exact panPortOp_ne name (.def p vs) (semTyList panPortV panPortOp args)
            (panPort_semTyList_ne args)
      | undef =>
          cases args with
          | nil =>
              simp only [semTy]
              split
              · exact ⟨True⟩
              · exact panPortOp_ne name .undef [] (fun _ h => by cases h)
          | cons a rest =>
              cases rest with
              | nil =>
                  simp only [semTy]
                  exact panPortOp_ne name .undef [semTy panPortV panPortOp a] (fun A hA => by
                    simp only [List.mem_singleton] at hA; subst hA; exact panPort_semTy_ne a)
              | cons b rest2 =>
                  cases rest2 with
                  | nil =>
                      simp only [semTy]
                      split
                      · exact ⟨fun _ => Classical.choice (panPort_semTy_ne b)⟩
                      · exact panPortOp_ne name .undef
                          [semTy panPortV panPortOp a, semTy panPortV panPortOp b] (fun A hA => by
                            rcases List.mem_cons.mp hA with rfl | hA
                            · exact panPort_semTy_ne a
                            · rw [List.mem_singleton.mp hA]; exact panPort_semTy_ne b)
                  | cons c rest3 =>
                      simp only [semTy]
                      exact panPortOp_ne name .undef _ (fun A hA => by
                        rcases List.mem_cons.mp hA with rfl | hA
                        · exact panPort_semTy_ne a
                        · rcases List.mem_cons.mp hA with rfl | hA
                          · exact panPort_semTy_ne b
                          · rcases List.mem_cons.mp hA with rfl | hA
                            · exact panPort_semTy_ne c
                            · exact panPort_semTyList_ne rest3 A hA)

private theorem panPort_semTyList_ne : (ts : List HolType) →
    ∀ A, A ∈ semTyList panPortV panPortOp ts → Nonempty A
  | [], _, h => by cases h
  | t :: ts, A, h => by
      simp only [semTyList, List.mem_cons] at h
      rcases h with rfl | h
      · exact panPort_semTy_ne t
      · exact panPort_semTyList_ne ts A h
end

private theorem holPanSemEvaluateName_not_base : holPanSemEvaluateName ∉ baseNames := by
  simp [holPanSemEvaluateName, baseNames, tName, fName, notName, andName, orName, impName,
    allName, exName, selName]

private noncomputable def panPortModel : Model where
  var := panPortV
  op := panPortOp
  const := fun name prov ty =>
    if h : name = holPanSemEvaluateName ∧ prov = .undef ∧ ty = panEvalConstTy then
      cast (by rw [h.2.2]; rfl) panEvalTotal
    else
      match prov with
      | .undef =>
        match holAt? panPortV panPortOp panPort_semTy_ne name ty with
        | some v => v
        | none =>
          match eqAt? panPortV panPortOp name .undef ty with
          | some v => v
          | none => Classical.choice (panPort_semTy_ne ty)
      | _ => Classical.choice (panPort_semTy_ne ty)
  fvar := fun _ ty => Classical.choice (panPort_semTy_ne ty)
  eqStd := fun α iArr iArrB iBool => by
    have hne : eqName ≠ holPanSemEvaluateName := by decide
    simp only [hne, false_and, ↓reduceDIte, holAt?_other _ _ _ eqName_not_base, eqAt?_std]; rfl

private theorem panPortModel_stdBase : StdBase panPortModel :=
  stdBase_of_holAt panPortModel panPort_semTy_ne fun {n T v} hn hh => by
    have hne : n ≠ holPanSemEvaluateName := fun heq => holPanSemEvaluateName_not_base (heq ▸ hn)
    have hc : panPortModel.const n .undef T = v := by
      show (if h : n = holPanSemEvaluateName ∧ CProv.undef = .undef ∧ T = panEvalConstTy then _ else _) = v
      simp only [hne, false_and, ↓reduceDIte]
      change holAt? panPortV panPortOp panPort_semTy_ne n T = some v at hh
      change (match holAt? panPortV panPortOp panPort_semTy_ne n T with
        | some u => u | none => _) = v
      rw [hh]
    exact heq_of_eq hc

private noncomputable def panPortRep : PanSemRep panPortModel where
  tyProg := ppTy "prog"
  tyExp := ppTy "exp"
  tyShape := ppTy "shape"
  tyVarKind := ppTy "varkind"
  tyName := ppTy "name"
  tyWord := ppTy "word"
  tyWord32 := ppTy "word32"
  tyWord8 := ppTy "word8"
  tyNat := ppTy "nat"
  tyWordLab := ppTy "word_lab"
  tyVal := ppTy "val"
  tyResult := ppTy "result"
  tyState := ppTy "state"
  tyFfi := ppTy "ffi"
  tyFfiResult := ppTy "ffi_result"
  tyLocals := ppTy "locals"
  tyMemory := ppTy "memory"
  tyMemaddrs := ppTy "memaddrs"
  tyEshapes := ppTy "eshapes"
  tyCode := ppTy "code"
  tyPair := ppPair
  tyOption := ppOpt
  tyList := ppList
  holEvaluate := panEvalTotal
  holEvaluate_eq := by
    change panEvalTotal = panPortModel.const holPanSemEvaluateName .undef panEvalConstTy
    simp [panPortModel]; rfl
  pair := fun x y => (x, y)
  noneV := none
  someV := some
  encProg := id
  encExp := id
  encExpList := id
  encShape := id
  encVarKind := id
  encName := id
  encWord := id
  encWord32 := id
  encWord8 := id
  encNat := id
  encWordLab := id
  encVal := id
  encValList := id
  encResult := id
  encState := id
  encFfi := id
  encLocals := id
  encMemory := id
  encByteList := id
  encCallType := fun ct => ct.map fun (t, h) =>
    (t.map fun rt => (rt.kind, rt.name), h.map fun (e, v, p) => (e, (v, p)))
  holEval := Pan.eval
  holEvalList := Pan.evalList
  holLookupCode := fun s fn vs => Pan.lookupCode s.code fn vs
  holIsValid := fun s k v val => Pan.isValidValue s k v val = true
  holSetKVar := Pan.setKVar
  holEmptyLocals := Pan.emptyLocals
  holDecClock := Pan.decClock
  holWithLocals := fun locs s => { s with locals := locs }
  holRestoreLocal := fun s v st => { st with locals := Pan.restoreLocal s.locals v st.locals }
  holMemStores := fun a v s => Pan.memStores a (Pan.flatten v) s.memaddrs s.memory
  holMemStore32 := fun s a v => memStore32 s.memaddrs s.memory s.be a v
  holMemStoreByte := fun s a v => memStoreByte s.memaddrs s.memory s.be a (BitVec.ofNat 8 v.toNat)
  holWithMemory := fun mem s => { s with memory := mem }
  holWithFfi := fun cf s => { s with ffi := cf.1, io_events := cf.2 }
  holReadBytes := fun s p l => readBytes s.memaddrs s.memory s.be p l.toNat
  holWriteBytes := fun p bs s => writeBytes s.memaddrs s.be p bs s.memory
  holCallFfi := fun s fn conf bs =>
    let o := deterministicOracle s.ffi fn conf bs
    ((o.counter, s.io_events ++ [o.event]), o.bytes)
  holFfiReturn := fun f bs => (f, bs)
  eval_ok := fun s e => by cases h : Pan.eval s e <;> simp [h] <;> rfl
  evalList_ok := fun s es => by cases h : Pan.evalList s es <;> simp [h] <;> rfl
  lookupCode_ok := fun s fn vs => by cases h : Pan.lookupCode s.code fn vs <;> simp [h] <;> rfl
  isValid_ok := fun _ _ _ _ => Iff.rfl
  setKVar_ok := fun _ _ _ _ => rfl
  emptyLocals_ok := fun _ => rfl
  decClock_ok := fun _ => rfl
  withLocals_ok := fun _ _ => rfl
  restoreLocal_ok := fun _ _ _ _ _ => rfl
  memStores_ok := fun a v s => by cases h : Pan.memStores a (Pan.flatten v) s.memaddrs s.memory <;> simp [h] <;> rfl
  memStore32_ok := fun s a v => by cases h : memStore32 s.memaddrs s.memory s.be a v <;> simp [h] <;> rfl
  memStoreByte_ok := fun s a v => by cases h : memStoreByte s.memaddrs s.memory s.be a (BitVec.ofNat 8 v.toNat) <;> simp only [id, h] <;> rfl
  withMemory_ok := fun _ _ => rfl
  withFfi_ok := fun _ _ _ => rfl
  readBytes_ok := fun s p l => by cases h : readBytes s.memaddrs s.memory s.be p l.toNat <;> simp [h] <;> rfl
  writeBytes_ok := fun _ _ _ => rfl
  deterministicFfi_ok := fun _ _ _ _ => rfl

/-- Non-vacuity witness: there exists a concrete standard HOL `Model` (`StdBase M`, hence
satisfying `SELECT_AX` and all 13 `BoolDefs.axioms`) and faithful `PanSemRep` whose `holEvaluate`
satisfies all 18 `PanEvaluateEquations` AND injectivity, so `pan_evaluate_port` is strictly
non-vacuous. -/
theorem pan_evaluate_port_nonvacuous :
    ∃ (M : Model) (R : PanSemRep M),
      StdBase M ∧
      PanEvaluateEquations M R ∧
      (∀ r1 s1 r2 s2,
        R.pair (R.encOptRes r1) (R.encState s1) = R.pair (R.encOptRes r2) (R.encState s2) →
        r1 = r2 ∧ s1 = s2) := by
  refine ⟨panPortModel, panPortRep, panPortModel_stdBase, ?_, fun r1 s1 r2 s2 h => ?_⟩
  · -- Prove all 18 equations hold for `panEvalTotal` with zero sorrys!
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s; change panEvalTotalGo .Skip s = _; unfold panEvalTotalGo; rfl
    · intro cat txt s; change panEvalTotalGo (.Annot cat txt) s = _; unfold panEvalTotalGo; rfl
    · intro s; change panEvalTotalGo .Break s = _; unfold panEvalTotalGo; rfl
    · intro s; change panEvalTotalGo .Continue s = _; unfold panEvalTotalGo; rfl
    · intro s
      change panEvalTotalGo .Tick s = _
      unfold panEvalTotalGo
      by_cases h : s.clock = 0 <;> simp [h] <;> rfl
    · intro v sh e body s he
      change panEvalTotalGo (.Dec v sh e body) s = _
      unfold panEvalTotalGo; simp only [he]; rfl
    · intro v sh e body s val r st he hrec
      have h1 : panEvalTotalGo body { s with locals := Pancake.insert v val s.locals } = (r, st) := by
        cases r <;> exact hrec
      change panEvalTotalGo (.Dec v sh e body) s = _
      unfold panEvalTotalGo; simp only [he, h1]
      cases r <;> rfl
    · intro kind v src s
      change panEvalTotalGo (.Assign kind v src) s = _
      unfold panEvalTotalGo
      cases h : Pan.eval s src with
      | none => simp only [h]; rfl
      | some val => simp only [h]; by_cases hv : Pan.isValidValue s kind v val = true <;> simp [hv] <;> rfl
    · intro dest src s
      change panEvalTotalGo (.Store dest src) s = _
      unfold panEvalTotalGo
      cases h1 : Pan.eval s dest with
      | none => simp only [h1]; rfl
      | some dv => cases dv with
        | Struct _ => simp only [h1]; rfl
        | Val wl => cases wl with
          | Word addr => cases h2 : Pan.eval s src with
            | none => simp only [h1, h2]; rfl
            | some val => simp only [h1, h2]; cases h3 : Pan.memStores addr (Pan.flatten val) s.memaddrs s.memory <;> simp only [h3] <;> rfl
    · intro dest src s
      change panEvalTotalGo (.Store32 dest src) s = _
      unfold panEvalTotalGo
      cases h1 : Pan.eval s dest >>= Pan.asWord with
      | none => simp only [h1]; rfl
      | some addr => cases h2 : Pan.eval s src >>= Pan.asWord with
        | none => simp only [h1, h2]; rfl
        | some val => simp only [h1, h2]; cases h3 : memStore32 s.memaddrs s.memory s.be addr val <;> simp only [h3] <;> rfl
    · intro dest src s
      change panEvalTotalGo (.StoreByte dest src) s = _
      unfold panEvalTotalGo
      cases h1 : Pan.eval s dest >>= Pan.asWord with
      | none => simp only [h1]; rfl
      | some addr => cases h2 : Pan.eval s src >>= Pan.asWord with
        | none => simp only [h1, h2]; rfl
        | some val => simp only [h1, h2]; cases h3 : memStoreByte s.memaddrs s.memory s.be addr (BitVec.ofNat 8 val.toNat) <;> simp only [h3] <;> rfl
    · intro p1 p2 s r1 st1 h1
      have h1' : panEvalTotalGo p1 s = (r1, st1) := by cases r1 <;> exact h1
      have hclk : st1.clock ≤ s.clock := by
        have := panEvalTotalGo_clock_le p1 s; rw [h1'] at this; exact this
      change panEvalTotalGo (.Seq p1 p2) s = _
      unfold panEvalTotalGo
      simp only [h1', fixClock_eq_of_le hclk]
      cases r1 <;> rfl
    · intro cond t e s
      change panEvalTotalGo (.If cond t e) s = _
      unfold panEvalTotalGo
      cases h : Pan.eval s cond with
      | none => simp only [h]; rfl
      | some v => cases v with
        | Struct _ => simp only [h]; rfl
        | Val wl => cases wl with | Word w => simp only [h]; rfl
    · intro cond body s hne
      change panEvalTotalGo (.While cond body) s = _
      unfold panEvalTotalGo
      cases he : Pan.eval s cond with
      | none => rfl
      | some v => cases v with
        | Struct _ => rfl
        | Val wl => cases wl with | Word w => exact absurd he (hne w)
    · intro cond body s hz
      change panEvalTotalGo (.While cond body) s = _
      unfold panEvalTotalGo; simp only [hz, beq_self_eq_true, ite_true]; rfl
    · intro cond body s w hw hne hcz
      change panEvalTotalGo (.While cond body) s = _
      unfold panEvalTotalGo
      have hwb : (w == 0) = false := by simpa [beq_iff_eq] using hne
      simp only [hw, hwb, hcz, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]; rfl
    · intro cond body s w r1 st1 hw hne hcz h1
      have h1' : panEvalTotalGo body (Pan.decClock s) = (r1, st1) := by cases r1 <;> exact h1
      have hclk : st1.clock ≤ (Pan.decClock s).clock := by
        have := panEvalTotalGo_clock_le body (Pan.decClock s); rw [h1'] at this; exact this
      have hwb : (w == 0) = false := by simpa [beq_iff_eq] using hne
      have hcb : (s.clock == 0) = false := by simpa [beq_iff_eq] using hcz
      change panEvalTotalGo (.While cond body) s = _
      unfold panEvalTotalGo
      simp only [hw, hwb, hcb, Bool.false_eq_true, ite_false, h1', fixClock_eq_of_le hclk]
      cases r1 with
      | none => rfl
      | some res => cases res <;> rfl
    · intro e s
      change panEvalTotalGo (.Return e) s = _
      unfold panEvalTotalGo
      cases h : Pan.eval s e with
      | none => simp only [h]; rfl
      | some val => simp only [h]; by_cases hsz : Pan.sizeOfShape (Pan.shapeOf val) ≤ 32 <;> simp [hsz] <;> rfl
    · intro ev e s
      change panEvalTotalGo (.Raise ev e) s = _
      unfold panEvalTotalGo
      cases h1 : Pancake.lookup ev s.eshapes with
      | none => simp only [h1]; rfl
      | some sh => cases h2 : Pan.eval s e with
        | none => simp only [h1, h2]; rfl
        | some val =>
            simp only [h1, h2]
            by_cases hc : Pan.shapeOf val = sh ∧ Pan.sizeOfShape (Pan.shapeOf val) ≤ 32
            · have hb : (Pan.shapeEq (Pan.shapeOf val) sh && decide (Pan.sizeOfShape (Pan.shapeOf val) ≤ 32)) = true := by
                simp [(shapeEq_iff _ _).mpr hc.1, hc.2]
              simp only [hb, ite_true]; rw [ite_eq_left hc]; rfl
            · have hb : (Pan.shapeEq (Pan.shapeOf val) sh &&
                  decide (Pan.sizeOfShape (Pan.shapeOf val) ≤ 32)) = false := by
                cases hq : Pan.shapeEq (Pan.shapeOf val) sh <;>
                  cases hd : decide (Pan.sizeOfShape (Pan.shapeOf val) ≤ 32)
                · rfl
                · rfl
                · rfl
                · exact absurd ⟨(shapeEq_iff _ _).mp hq, of_decide_eq_true hd⟩ hc
              simp only [hb, Bool.false_eq_true, ite_false]; rw [ite_eq_right hc]; rfl
    · intro ret fn args s herr
      change panEvalTotalGo (.Call ret fn args) s = _
      unfold panEvalTotalGo
      rcases herr with h1 | ⟨vals, h1, h2⟩
      · simp only [h1]; rfl
      · simp only [h1, h2]; rfl
    · intro ret fn args s vals body newLocals h1 h2 hcz
      change panEvalTotalGo (.Call ret fn args) s = _
      unfold panEvalTotalGo; simp only [h1, h2, hcz, beq_self_eq_true, ite_true]; rfl
    · intro ret fn args s vals body newLocals cr st h1 h2 hcz hrec
      let cs : PanState := { Pan.decClock s with locals := newLocals }
      have h1' : panEvalTotalGo body cs = (cr, st) := by cases cr <;> exact hrec
      have hclk : st.clock ≤ cs.clock := by
        have := panEvalTotalGo_clock_le body cs; rw [h1'] at this; exact this
      have hcb : (s.clock == 0) = false := by simpa [beq_iff_eq] using hcz
      change panEvalTotalGo (.Call ret fn args) s = _
      unfold panEvalTotalGo
      simp only [h1, h2, hcb, Bool.false_eq_true, ite_false]
      dsimp only [cs] at h1' hclk
      have hfix' : Pan.fixClock { Pan.decClock s with locals := newLocals } st = st :=
        fixClock_eq_of_le hclk
      simp only [h1', hfix']
      cases cr with
      | none => rfl
      | some res => cases res with
        | Break | Continue | Error | TimeOut | FinalFFI _ => rfl
        | Return rv =>
            cases ret with
            | none => rfl
            | some rp =>
                obtain ⟨optTgt, optH⟩ := rp
                cases optTgt with
                | none => rfl
                | some tgt => by_cases hv : Pan.isValidValue s tgt.kind tgt.name rv = true <;> simp [hv] <;> rfl
        | Exception ev evVal =>
            cases ret with
            | none => rfl
            | some rp =>
                obtain ⟨optTgt, optH⟩ := rp
                cases optH with
                | none => rfl
                | some hdl =>
                    obtain ⟨expEv, hVar, handler⟩ := hdl
                    by_cases hev : ev = expEv
                    · subst hev; simp only [beq_self_eq_true, ite_true]
                      cases hsh : Pancake.lookup ev s.eshapes with
                      | none => simp only [hsh]; rfl
                      | some sh =>
                          simp only [hsh]
                          by_cases hval : Pan.shapeOf evVal = sh ∧ Pan.isValidValue s .Local hVar evVal = true
                          · have hb : (Pan.shapeEq (Pan.shapeOf evVal) sh &&
                                Pan.isValidValue s .Local hVar evVal) = true := by
                              simp [(shapeEq_iff _ _).mpr hval.1, hval.2]
                            simp only [hb, ite_true]; rw [ite_eq_left hval]; rfl
                          · have hb : (Pan.shapeEq (Pan.shapeOf evVal) sh &&
                                Pan.isValidValue s .Local hVar evVal) = false := by
                              cases hq : Pan.shapeEq (Pan.shapeOf evVal) sh <;>
                                cases hd : Pan.isValidValue s .Local hVar evVal
                              · rfl
                              · rfl
                              · rfl
                              · exact absurd ⟨(shapeEq_iff _ _).mp hq, hd⟩ hval
                            simp only [hb, Bool.false_eq_true, ite_false]; rw [ite_eq_right hval]; rfl
                    · have hnb : (ev == expEv) = false := by simpa [beq_iff_eq] using hev
                      simp only [hnb, Bool.false_eq_true, ite_false]; rw [ite_eq_right hev]; rfl
    · intro retVar sh fn args cont s herr
      change panEvalTotalGo (.DecCall retVar sh fn args cont) s = _
      unfold panEvalTotalGo
      rcases herr with h1 | ⟨vals, h1, h2⟩
      · simp only [h1]; rfl
      · simp only [h1, h2]; rfl
    · intro retVar sh fn args cont s vals body newLocals h1 h2 hcz
      change panEvalTotalGo (.DecCall retVar sh fn args cont) s = _
      unfold panEvalTotalGo; simp only [h1, h2, hcz, beq_self_eq_true, ite_true]; rfl
    · intro retVar sh fn args cont s vals body newLocals rv st rk stk h1 h2 hcz hrec1 hsh hrec2
      let cs : PanState := { Pan.decClock s with locals := newLocals }
      have h1' : panEvalTotalGo body cs = (some (.Return rv), st) := hrec1
      have h2' : panEvalTotalGo cont (Pan.setKVar .Local retVar rv { st with locals := s.locals }) = (rk, stk) := by
        cases rk <;> exact hrec2
      have hclk : st.clock ≤ cs.clock := by
        have := panEvalTotalGo_clock_le body cs; rw [h1'] at this; exact this
      have hcb : (s.clock == 0) = false := by simpa [beq_iff_eq] using hcz
      have hsb : Pan.shapeEq (Pan.shapeOf rv) sh = true := (shapeEq_iff _ _).mpr hsh
      change panEvalTotalGo (.DecCall retVar sh fn args cont) s = _
      unfold panEvalTotalGo
      simp only [h1, h2, hcb, Bool.false_eq_true, ite_false]
      dsimp only [cs] at h1' hclk
      have hfix' : Pan.fixClock { Pan.decClock s with locals := newLocals } st = st :=
        fixClock_eq_of_le hclk
      simp only [h1', hfix', hsb, ite_true, h2']
      cases rk <;> rfl
    · intro retVar sh fn args cont s vals body newLocals cr st h1 h2 hcz hrec1 hne
      let cs : PanState := { Pan.decClock s with locals := newLocals }
      have h1' : panEvalTotalGo body cs = (cr, st) := by cases cr <;> exact hrec1
      have hclk : st.clock ≤ cs.clock := by
        have := panEvalTotalGo_clock_le body cs; rw [h1'] at this; exact this
      have hcb : (s.clock == 0) = false := by simpa [beq_iff_eq] using hcz
      change panEvalTotalGo (.DecCall retVar sh fn args cont) s = _
      unfold panEvalTotalGo
      simp only [h1, h2, hcb, Bool.false_eq_true, ite_false]
      dsimp only [cs] at h1' hclk
      have hfix' : Pan.fixClock { Pan.decClock s with locals := newLocals } st = st :=
        fixClock_eq_of_le hclk
      simp only [h1', hfix']
      cases cr with
      | none => rfl
      | some res => cases res with
        | Return rv =>
            have hsb : Pan.shapeEq (Pan.shapeOf rv) sh = false := by
              cases hq : Pan.shapeEq (Pan.shapeOf rv) sh
              · rfl
              · exact absurd ((shapeEq_iff _ _).mp hq) (hne rv rfl)
            simp only [hsb, Bool.false_eq_true, ite_false]; rfl
        | _ => rfl
    · intro fn p1 l1 p2 l2 s
      change panEvalTotalGo (.ExtCall fn p1 l1 p2 l2) s = _
      unfold panEvalTotalGo
      cases h1 : Pan.eval s p1 >>= Pan.asWord with
      | none => simp only [h1]; rfl
      | some cp => cases h2 : Pan.eval s l1 >>= Pan.asWord with
        | none => simp only [h1, h2]; rfl
        | some cl => cases h3 : Pan.eval s p2 >>= Pan.asWord with
          | none => simp only [h1, h2, h3]; rfl
          | some ap => cases h4 : Pan.eval s l2 >>= Pan.asWord with
            | none => simp only [h1, h2, h3, h4]; rfl
            | some al =>
                simp only [h1, h2, h3, h4]
                cases hr1 : readBytes s.memaddrs s.memory s.be cp cl.toNat with
                | none => simp only [hr1]; rfl
                | some conf => cases hr2 : readBytes s.memaddrs s.memory s.be ap al.toNat with
                  | none => rfl
                  | some bs => rfl
  · cases r1 <;> cases r2
    · change (none, s1) = (none, s2) at h
      exact ⟨rfl, (Prod.mk.inj h).2⟩
    · change (none, s1) = (some _, s2) at h
      cases (Prod.mk.inj h).1
    · change (some _, s1) = (none, s2) at h
      cases (Prod.mk.inj h).1
    · change (some _, s1) = (some _, s2) at h
      exact Prod.mk.inj h

/-! ## Section 7: Parameterized FFI Oracle Port (`Pan.evaluateWithOracle` & `pan_evaluate_port_oracle`)

Removes the hardcoded `deterministicOracle` restriction on `ExtCall` (closing Link 5 of the
semantic zkVM chain) so typed coprocessor FFI (`@sha256`, `@blake3`, `@chacha20_poly1305`,
`@dfa`, `@merkle_verify`) is covered directly by the HOL4 `panSem.evaluate` ↔ Lean port theorem! -/

/-- An arbitrary functional FFI oracle matching `PanZk.Pancake.Machine.deterministicOracle`. -/
abbrev FfiOracle := Nat → Name → List Word8 → List Word8 → OracleResult

/-- Parameterized Pancake evaluator executing `ExtCall` against an arbitrary `oracle : FfiOracle`. -/
def evalWithOracle (oracle : FfiOracle) (prog : Pan.Prog) (s : PanState) : Pan.EvalResult := do
  match prog with
  | .Skip | .Annot _ _ => .ok (none, s)
  | .Dec v _ e body =>
      match Pan.eval s e with
      | none => .ok (some .Error, s)
      | some value =>
          let (result, st) ← evalWithOracle oracle body {s with locals := insert v value s.locals}
          .ok (result, {st with locals := Pan.restoreLocal s.locals v st.locals})
  | .Assign kind v source =>
      match Pan.eval s source with
      | some value =>
          if Pan.isValidValue s kind v value then .ok (none, Pan.setKVar kind v value s)
          else .ok (some .Error, s)
      | none => .ok (some .Error, s)
  | .Store dest source =>
      match Pan.eval s dest, Pan.eval s source with
      | some (.Val (.Word addr)), some value =>
          match Pan.memStores addr (Pan.flatten value) s.memaddrs s.memory with
          | some memory => .ok (none, {s with memory := memory})
          | none => .ok (some .Error, s)
      | _, _ => .ok (some .Error, s)
  | .Store32 dest source =>
      match Pan.eval s dest >>= Pan.asWord, Pan.eval s source >>= Pan.asWord with
      | some addr, some value =>
          match memStore32 s.memaddrs s.memory s.be addr value with
          | some memory => .ok (none, {s with memory := memory})
          | none => .ok (some .Error, s)
      | _, _ => .ok (some .Error, s)
  | .StoreByte dest source =>
      match Pan.eval s dest >>= Pan.asWord, Pan.eval s source >>= Pan.asWord with
      | some addr, some value =>
          match memStoreByte s.memaddrs s.memory s.be addr (BitVec.ofNat 8 value.toNat) with
          | some memory => .ok (none, {s with memory := memory})
          | none => .ok (some .Error, s)
      | _, _ => .ok (some .Error, s)
  | .Seq first second =>
      let (result, rawState) ← evalWithOracle oracle first s
      let st := Pan.fixClock s rawState
      match result with
      | none => evalWithOracle oracle second st
      | some _ => .ok (result, st)
  | .If cond thenBranch elseBranch =>
      match Pan.eval s cond with
      | some (.Val (.Word value)) => evalWithOracle oracle (if value != 0 then thenBranch else elseBranch) s
      | _ => .ok (some .Error, s)
  | .Break => .ok (some .Break, s)
  | .Continue => .ok (some .Continue, s)
  | .While cond body =>
      match Pan.eval s cond with
      | some (.Val (.Word value)) =>
          if value == 0 then .ok (none, s)
          else if s.clock == 0 then .ok (some .TimeOut, Pan.emptyLocals s)
          else
            let clocked := Pan.decClock s
            let (result, rawState) ← evalWithOracle oracle body clocked
            let st := Pan.fixClock clocked rawState
            match result with
            | some .Continue | none => evalWithOracle oracle (.While cond body) st
            | some .Break => .ok (none, st)
            | _ => .ok (result, st)
      | _ => .ok (some .Error, s)
  | .Return value =>
      match Pan.eval s value with
      | some result =>
          if Pan.sizeOfShape (Pan.shapeOf result) ≤ 32 then .ok (some (.Return result), Pan.emptyLocals s)
          else .ok (some .Error, s)
      | none => .ok (some .Error, s)
  | .Raise event value =>
      match lookup event s.eshapes, Pan.eval s value with
      | some shape, some result =>
          if Pan.shapeEq (Pan.shapeOf result) shape && Pan.sizeOfShape (Pan.shapeOf result) ≤ 32 then
            .ok (some (.Exception event result), Pan.emptyLocals s)
          else .ok (some .Error, s)
      | _, _ => .ok (some .Error, s)
  | .Tick =>
      if s.clock == 0 then .ok (some .TimeOut, Pan.emptyLocals s)
      else .ok (none, Pan.decClock s)
  | .Call returnPart function args =>
      match Pan.evalList s args with
      | none => .ok (some .Error, s)
      | some values =>
          match Pan.lookupCode s.code function values with
          | none => .ok (some .Error, s)
          | some (body, newLocals) =>
              if s.clock == 0 then .ok (some .TimeOut, Pan.emptyLocals s)
              else
                let calleeState := {Pan.decClock s with locals := newLocals}
                let (calleeResult, rawState) ← evalWithOracle oracle body calleeState
                let st := Pan.fixClock calleeState rawState
                match calleeResult with
                | none | some .Break | some .Continue => .ok (some .Error, st)
                | some (.Return returnValue) =>
                    match returnPart with
                    | none => .ok (some (.Return returnValue), Pan.emptyLocals st)
                    | some (none, _) => .ok (none, {st with locals := s.locals})
                    | some (some target, _) =>
                        if Pan.isValidValue s target.kind target.name returnValue then
                          .ok (none, Pan.setKVar target.kind target.name returnValue {st with locals := s.locals})
                        else .ok (some .Error, st)
                | some (.Exception event exceptionValue) =>
                    match returnPart with
                    | none | some (_, none) => .ok (some (.Exception event exceptionValue), Pan.emptyLocals st)
                    | some (_, some (expected, var, handler)) =>
                        if event == expected then
                          match lookup event s.eshapes with
                          | some shape =>
                              if Pan.shapeEq (Pan.shapeOf exceptionValue) shape &&
                                  Pan.isValidValue s .Local var exceptionValue then
                                evalWithOracle oracle handler
                                  (Pan.setKVar .Local var exceptionValue {st with locals := s.locals})
                              else .ok (some .Error, st)
                          | none => .ok (some .Error, st)
                        else .ok (some (.Exception event exceptionValue), Pan.emptyLocals st)
                | some result => .ok (some result, Pan.emptyLocals st)
  | .DecCall returnVar shape function args continuation =>
      match Pan.evalList s args with
      | none => .ok (some .Error, s)
      | some values =>
          match Pan.lookupCode s.code function values with
          | none => .ok (some .Error, s)
          | some (body, newLocals) =>
              if s.clock == 0 then .ok (some .TimeOut, Pan.emptyLocals s)
              else
                let calleeState := {Pan.decClock s with locals := newLocals}
                let (calleeResult, rawState) ← evalWithOracle oracle body calleeState
                let st := Pan.fixClock calleeState rawState
                match calleeResult with
                | none | some .Break | some .Continue => .ok (some .Error, st)
                | some (.Return returnValue) =>
                    if Pan.shapeEq (Pan.shapeOf returnValue) shape then
                      let (result, finalState) ← evalWithOracle oracle continuation
                        (Pan.setKVar .Local returnVar returnValue {st with locals := s.locals})
                      .ok (result, {finalState with
                        locals := Pan.restoreLocal s.locals returnVar finalState.locals})
                    else .ok (some .Error, st)
                | some result => .ok (some result, Pan.emptyLocals st)
  | .ExtCall function ptr1 len1 ptr2 len2 =>
      match Pan.eval s ptr1 >>= Pan.asWord, Pan.eval s len1 >>= Pan.asWord,
        Pan.eval s ptr2 >>= Pan.asWord, Pan.eval s len2 >>= Pan.asWord with
      | some confPtr, some confLen, some arrayPtr, some arrayLen =>
          match readBytes s.memaddrs s.memory s.be confPtr confLen.toNat,
            readBytes s.memaddrs s.memory s.be arrayPtr arrayLen.toNat with
          | some conf, some bytes =>
              let o := oracle s.ffi function conf bytes
              let memory := writeBytes s.memaddrs s.be arrayPtr o.bytes s.memory
              .ok (none, {s with memory := memory, ffi := o.counter, io_events := s.io_events ++ [o.event]})
          | _, _ => .ok (some .Error, s)
      | _, _, _, _ => .ok (some .Error, s)
  | .ShMemLoad _ _ _ _ | .ShMemStore _ _ _ =>
      .error "shared-memory execution has no deterministic FORMAT oracle"
termination_by (s.clock, sizeOf prog)
decreasing_by pan_dec_lex

/-- `evalWithOracle deterministicOracle` is definitionally equivalent to `Pan.evaluate` on every
Pancake program and state. -/
theorem evalWithOracle_deterministic (p : Pan.Prog) (s : PanState) :
    evalWithOracle deterministicOracle p s = Pan.evaluate p s := by
  cases hp : p with
  | Skip | Annot _ _ | Break | Continue | ShMemLoad _ _ _ _ | ShMemStore _ _ _
  | Assign _ _ _ | Store _ _ | Store32 _ _ | StoreByte _ _ | Return _ | Raise _ _
  | Tick | ExtCall _ _ _ _ _ =>
      unfold evalWithOracle Pan.evaluate; rfl
  | Dec v sh e body =>
      unfold evalWithOracle Pan.evaluate
      cases Pan.eval s e with
      | none => rfl
      | some val =>
        dsimp only
        rw [evalWithOracle_deterministic body {s with locals := insert v val s.locals}]
  | Seq p1 p2 =>
      unfold evalWithOracle Pan.evaluate
      rw [evalWithOracle_deterministic p1 s]
      cases h1 : Pan.evaluate p1 s with
      | error e => rfl
      | ok res =>
        obtain ⟨r, raw⟩ := res
        simp only [bind, Except.bind]
        cases r with
        | some _ => rfl
        | none => exact evalWithOracle_deterministic p2 (Pan.fixClock s raw)
  | If cond t e =>
      unfold evalWithOracle Pan.evaluate
      cases Pan.eval s cond with
      | none => rfl
      | some v => cases v with
        | Struct _ => rfl
        | Val wl => cases wl with
          | Word w => exact evalWithOracle_deterministic (if w != 0 then t else e) s
  | While cond body =>
      unfold evalWithOracle Pan.evaluate
      cases Pan.eval s cond with
      | none => rfl
      | some v => cases v with
        | Struct _ => rfl
        | Val wl => cases wl with
          | Word w =>
            dsimp only
            split; · rfl
            split; · rfl
            rename_i _ hcz
            rw [evalWithOracle_deterministic body (Pan.decClock s)]
            cases Pan.evaluate body (Pan.decClock s) with
            | error _ => rfl
            | ok res =>
              obtain ⟨r, raw⟩ := res
              simp only [bind, Except.bind]
              cases r with
              | none => exact evalWithOracle_deterministic (.While cond body) (Pan.fixClock (Pan.decClock s) raw)
              | some res' => cases res' with
                | Continue => exact evalWithOracle_deterministic (.While cond body) (Pan.fixClock (Pan.decClock s) raw)
                | _ => rfl
  | Call ret fn args =>
      unfold evalWithOracle Pan.evaluate
      cases Pan.evalList s args with
      | none => rfl
      | some vals =>
        dsimp only
        cases Pan.lookupCode s.code fn vals with
        | none => rfl
        | some pr =>
          obtain ⟨body, newLocals⟩ := pr
          dsimp only
          split; · rfl
          rw [evalWithOracle_deterministic body {Pan.decClock s with locals := newLocals}]
          cases Pan.evaluate body {Pan.decClock s with locals := newLocals} with
          | error _ => rfl
          | ok res =>
            obtain ⟨cr, raw⟩ := res
            simp only [bind, Except.bind]
            cases cr with
            | none => rfl
            | some r' => cases r' with
              | Exception ev evVal =>
                cases ret with
                | none => rfl
                | some rp =>
                  obtain ⟨optTgt, optH⟩ := rp
                  cases optH with
                  | none => rfl
                  | some hdl =>
                    obtain ⟨expEv, hVar, handler⟩ := hdl
                    dsimp only
                    split
                    · cases lookup ev s.eshapes with
                      | none => rfl
                      | some sh =>
                        dsimp only
                        split
                        · exact evalWithOracle_deterministic handler _
                        · rfl
                    · rfl
              | _ => rfl
  | DecCall retVar sh fn args cont =>
      unfold evalWithOracle Pan.evaluate
      cases Pan.evalList s args with
      | none => rfl
      | some vals =>
        dsimp only
        cases Pan.lookupCode s.code fn vals with
        | none => rfl
        | some pr =>
          obtain ⟨body, newLocals⟩ := pr
          dsimp only
          split; · rfl
          rw [evalWithOracle_deterministic body {Pan.decClock s with locals := newLocals}]
          cases Pan.evaluate body {Pan.decClock s with locals := newLocals} with
          | error _ => rfl
          | ok res =>
            obtain ⟨cr, raw⟩ := res
            simp only [bind, Except.bind]
            cases cr with
            | none => rfl
            | some r' => cases r' with
              | Return rv =>
                dsimp only
                split
                · rw [evalWithOracle_deterministic cont _]
                · rfl
              | _ => rfl
termination_by (s.clock, sizeOf p)
decreasing_by
  all_goals try subst hp
  pan_dec_lex

/-- A `noExtCall` program executes identically under EVERY `FfiOracle` (in particular, any pure /
memory / control-flow / call / subword Pancake program agrees across all FFI oracles). -/
def noExtCall : Pan.Prog → Prop
  | .Skip | .Annot _ _ | .Assign _ _ _ | .Store _ _ | .Store32 _ _ | .StoreByte _ _
  | .Break | .Continue | .Return _ | .Raise _ _ | .Tick
  | .ShMemLoad _ _ _ _ | .ShMemStore _ _ _ => True
  | .Dec _ _ _ body | .While _ body | .DecCall _ _ _ _ body => noExtCall body
  | .Seq p1 p2 | .If _ p1 p2 => noExtCall p1 ∧ noExtCall p2
  | .Call callType _ _ =>
      match callType with
      | some (_, some (_, _, handler)) => noExtCall handler
      | _ => True
  | .ExtCall _ _ _ _ _ => False

def noExtCallCode (code : List (Name × Pan.Function)) : Prop :=
  ∀ entry, entry ∈ code → noExtCall entry.2.body

/-- Code table invariance for `evalWithOracle` under any `oracle : FfiOracle`. -/
theorem evalWithOracle_code_eq (oracle : FfiOracle) (p : Pan.Prog) (s : PanState)
    {r : Option PanResult} {s1 : PanState} (hev : evalWithOracle oracle p s = .ok (r, s1)) :
    s1.code = s.code := by
  cases h : p with
  | Skip | Annot _ _ | Break | Continue =>
      subst h; unfold evalWithOracle at hev; cases hev; rfl
  | ShMemLoad _ _ _ _ | ShMemStore _ _ _ =>
      subst h; unfold evalWithOracle at hev; cases hev
  | Tick =>
      subst h; unfold evalWithOracle at hev; split at hev <;> (cases hev; rfl)
  | Assign kind v src =>
      subst h; unfold evalWithOracle at hev
      cases h1 : Pan.eval s src with
      | none => rw [h1] at hev; cases hev; rfl
      | some val => rw [h1] at hev; dsimp only at hev; split at hev <;> cases hev <;> (try cases kind) <;> rfl
  | Return e =>
      subst h; unfold evalWithOracle at hev
      cases h1 : Pan.eval s e with
      | none => rw [h1] at hev; cases hev; rfl
      | some val => rw [h1] at hev; dsimp only at hev; split at hev <;> (cases hev; rfl)
  | Raise ev e =>
      subst h; unfold evalWithOracle at hev
      cases h1 : lookup ev s.eshapes with
      | none => rw [h1] at hev; cases hev; rfl
      | some sh =>
        rw [h1] at hev
        cases h2 : Pan.eval s e with
        | none => rw [h2] at hev; cases hev; rfl
        | some val => rw [h2] at hev; dsimp only at hev; split at hev <;> (cases hev; rfl)
  | Store dest src =>
      subst h; unfold evalWithOracle at hev
      cases h1 : Pan.eval s dest with
      | none => rw [h1] at hev; cases hev; rfl
      | some dv =>
        rw [h1] at hev
        cases dv with
        | Struct _ => cases hev; rfl
        | Val wl => cases wl with
          | Word a =>
            cases h2 : Pan.eval s src with
            | none => rw [h2] at hev; cases hev; rfl
            | some val =>
              rw [h2] at hev; dsimp only at hev
              cases h3 : Pan.memStores a (Pan.flatten val) s.memaddrs s.memory <;> (rw [h3] at hev; cases hev; rfl)
  | Store32 dest src =>
      subst h; unfold evalWithOracle at hev
      cases h1 : Pan.eval s dest >>= Pan.asWord with
      | none => rw [h1] at hev; cases hev; rfl
      | some a =>
        rw [h1] at hev
        cases h2 : Pan.eval s src >>= Pan.asWord with
        | none => rw [h2] at hev; cases hev; rfl
        | some val =>
          rw [h2] at hev; dsimp only at hev
          cases h3 : memStore32 s.memaddrs s.memory s.be a val <;> (rw [h3] at hev; cases hev; rfl)
  | StoreByte dest src =>
      subst h; unfold evalWithOracle at hev
      cases h1 : Pan.eval s dest >>= Pan.asWord with
      | none => rw [h1] at hev; cases hev; rfl
      | some a =>
        rw [h1] at hev
        cases h2 : Pan.eval s src >>= Pan.asWord with
        | none => rw [h2] at hev; cases hev; rfl
        | some val =>
          rw [h2] at hev; dsimp only at hev
          cases h3 : memStoreByte s.memaddrs s.memory s.be a (BitVec.ofNat 8 val.toNat) <;> (rw [h3] at hev; cases hev; rfl)
  | ExtCall fn p1 l1 p2 l2 =>
      subst h; unfold evalWithOracle at hev
      cases h1 : Pan.eval s p1 >>= Pan.asWord with
      | none => rw [h1] at hev; cases hev; rfl
      | some cp =>
        rw [h1] at hev
        cases h2 : Pan.eval s l1 >>= Pan.asWord with
        | none => rw [h2] at hev; cases hev; rfl
        | some cl =>
          rw [h2] at hev
          cases h3 : Pan.eval s p2 >>= Pan.asWord with
          | none => rw [h3] at hev; cases hev; rfl
          | some ap =>
            rw [h3] at hev
            cases h4 : Pan.eval s l2 >>= Pan.asWord with
            | none => rw [h4] at hev; cases hev; rfl
            | some al =>
              rw [h4] at hev; dsimp only at hev
              cases hr1 : readBytes s.memaddrs s.memory s.be cp cl.toNat with
              | none => rw [hr1] at hev; cases hev; rfl
              | some conf =>
                rw [hr1] at hev
                cases hr2 : readBytes s.memaddrs s.memory s.be ap al.toNat <;> (rw [hr2] at hev; cases hev; rfl)
  | Dec v sh e body =>
      subst h; unfold evalWithOracle at hev
      cases h1 : Pan.eval s e with
      | none => rw [h1] at hev; cases hev; rfl
      | some val =>
        rw [h1] at hev; dsimp only at hev
        cases hrec : evalWithOracle oracle body {s with locals := insert v val s.locals} with
        | error _ => simp [hrec, bind, Except.bind] at hev
        | ok res =>
          obtain ⟨rb, st⟩ := res
          simp only [hrec, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at hev
          obtain ⟨_, rfl⟩ := hev
          have hcd := evalWithOracle_code_eq oracle body {s with locals := insert v val s.locals} hrec
          exact hcd
  | Seq p1 p2 =>
      subst h; unfold evalWithOracle at hev
      cases h1 : evalWithOracle oracle p1 s with
      | error _ => simp [h1, bind, Except.bind] at hev
      | ok res =>
        obtain ⟨r1, raw⟩ := res
        simp only [h1, bind, Except.bind] at hev
        have hcd1 := evalWithOracle_code_eq oracle p1 s h1
        cases r1 with
        | some _ => cases hev; exact hcd1
        | none => exact (evalWithOracle_code_eq oracle p2 (Pan.fixClock s raw) hev).trans hcd1
  | If cond t e =>
      subst h; unfold evalWithOracle at hev
      cases h1 : Pan.eval s cond with
      | none => rw [h1] at hev; cases hev; rfl
      | some v =>
        rw [h1] at hev
        cases v with
        | Struct _ => cases hev; rfl
        | Val wl => cases wl with
          | Word w =>
            by_cases hw : (w != 0) = true
            · simp only [hw, ite_true] at hev; exact evalWithOracle_code_eq oracle t s hev
            · simp only [hw, Bool.false_eq_true, ite_false] at hev; exact evalWithOracle_code_eq oracle e s hev
  | While cond body =>
      subst h; unfold evalWithOracle at hev
      cases h1 : Pan.eval s cond with
      | none => rw [h1] at hev; cases hev; rfl
      | some v =>
        rw [h1] at hev
        cases v with
        | Struct _ => cases hev; rfl
        | Val wl => cases wl with
          | Word w =>
            dsimp only at hev
            split at hev; · cases hev; rfl
            split at hev; · cases hev; rfl
            cases h2 : evalWithOracle oracle body (Pan.decClock s) with
            | error _ => simp [h2, bind, Except.bind] at hev
            | ok res =>
              obtain ⟨r1, raw⟩ := res
              simp only [h2, bind, Except.bind] at hev
              have hcd1 := evalWithOracle_code_eq oracle body (Pan.decClock s) h2
              cases r1 with
              | none => exact (evalWithOracle_code_eq oracle (.While cond body) (Pan.fixClock (Pan.decClock s) raw) hev).trans hcd1
              | some res' => cases res' with
                | Continue => exact (evalWithOracle_code_eq oracle (.While cond body) (Pan.fixClock (Pan.decClock s) raw) hev).trans hcd1
                | Break => cases hev; exact hcd1
                | _ => cases hev; exact hcd1
  | Call ret fn args =>
      subst h; unfold evalWithOracle at hev
      cases h1 : Pan.evalList s args with
      | none => rw [h1] at hev; cases hev; rfl
      | some vals =>
        rw [h1] at hev; dsimp only at hev
        cases h2 : Pan.lookupCode s.code fn vals with
        | none => rw [h2] at hev; cases hev; rfl
        | some pr =>
          rw [h2] at hev
          obtain ⟨body, newLocals⟩ := pr
          dsimp only at hev
          split at hev; · cases hev; rfl
          cases h3 : evalWithOracle oracle body {Pan.decClock s with locals := newLocals} with
          | error _ => simp [h3, bind, Except.bind] at hev
          | ok res =>
            obtain ⟨cr, raw⟩ := res
            simp only [h3, bind, Except.bind] at hev
            have hcd1 := evalWithOracle_code_eq oracle body {Pan.decClock s with locals := newLocals} h3
            cases cr with
            | none => cases hev; exact hcd1
            | some r' => cases r' with
              | Break | Continue | Error | TimeOut | FinalFFI _ => cases hev; exact hcd1
              | Return rv =>
                cases ret with
                | none => cases hev; exact hcd1
                | some rp =>
                  obtain ⟨optTgt, _⟩ := rp
                  cases optTgt with
                  | none => cases hev; exact hcd1
                  | some tgt => dsimp only at hev; split at hev <;> cases hev <;> (try cases tgt.kind) <;> exact hcd1
              | Exception ev evVal =>
                cases ret with
                | none => cases hev; exact hcd1
                | some rp =>
                  obtain ⟨_, optH⟩ := rp
                  cases optH with
                  | none => cases hev; exact hcd1
                  | some hdl =>
                    obtain ⟨expEv, hVar, handler⟩ := hdl
                    dsimp only at hev
                    split at hev
                    · cases h4 : lookup ev s.eshapes with
                      | none => rw [h4] at hev; cases hev; exact hcd1
                      | some sh =>
                        rw [h4] at hev; dsimp only at hev
                        split at hev
                        · exact (evalWithOracle_code_eq oracle handler _ hev).trans hcd1
                        · cases hev; exact hcd1
                    · cases hev; exact hcd1
  | DecCall retVar sh fn args cont =>
      subst h; unfold evalWithOracle at hev
      cases h1 : Pan.evalList s args with
      | none => rw [h1] at hev; cases hev; rfl
      | some vals =>
        rw [h1] at hev; dsimp only at hev
        cases h2 : Pan.lookupCode s.code fn vals with
        | none => rw [h2] at hev; cases hev; rfl
        | some pr =>
          rw [h2] at hev
          obtain ⟨body, newLocals⟩ := pr
          dsimp only at hev
          split at hev; · cases hev; rfl
          cases h3 : evalWithOracle oracle body {Pan.decClock s with locals := newLocals} with
          | error _ => simp [h3, bind, Except.bind] at hev
          | ok res =>
            obtain ⟨cr, raw⟩ := res
            simp only [h3, bind, Except.bind] at hev
            have hcd1 := evalWithOracle_code_eq oracle body {Pan.decClock s with locals := newLocals} h3
            cases cr with
            | none => cases hev; exact hcd1
            | some r' => cases r' with
              | Break | Continue | Error | TimeOut | Exception _ _ | FinalFFI _ => cases hev; exact hcd1
              | Return rv =>
                dsimp only at hev
                split at hev
                · cases h4 : evalWithOracle oracle cont (Pan.setKVar .Local retVar rv {Pan.fixClock {Pan.decClock s with locals := newLocals} raw with locals := s.locals}) with
                  | error _ => simp [h4, bind, Except.bind] at hev
                  | ok res2 =>
                    obtain ⟨rk, stk⟩ := res2
                    simp only [h4, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at hev
                    obtain ⟨_, rfl⟩ := hev
                    exact (evalWithOracle_code_eq oracle cont _ h4).trans hcd1
                · cases hev; exact hcd1
termination_by (s.clock, sizeOf p)
decreasing_by
  all_goals try subst h
  pan_dec_lex

theorem evalWithOracle_eq_of_noExtCall (o1 o2 : FfiOracle) (p : Pan.Prog) (s : PanState)
    (hp : noExtCall p) (hc : noExtCallCode s.code) :
    evalWithOracle o1 p s = evalWithOracle o2 p s := by
  cases h : p with
  | Skip | Annot _ _ | Break | Continue | ShMemLoad _ _ _ _ | ShMemStore _ _ _
  | Assign _ _ _ | Store _ _ | Store32 _ _ | StoreByte _ _ | Return _ | Raise _ _ | Tick =>
      unfold evalWithOracle; rfl
  | ExtCall _ _ _ _ _ => subst h; exact hp.elim
  | Dec v sh e body =>
      subst h; unfold evalWithOracle
      cases Pan.eval s e with
      | none => rfl
      | some val =>
        dsimp only
        rw [evalWithOracle_eq_of_noExtCall o1 o2 body {s with locals := insert v val s.locals} hp hc]
  | Seq p1 p2 =>
      subst h; unfold evalWithOracle
      rw [evalWithOracle_eq_of_noExtCall o1 o2 p1 s hp.1 hc]
      cases h1 : evalWithOracle o2 p1 s with
      | error _ => rfl
      | ok res =>
        obtain ⟨r, raw⟩ := res
        simp only [bind, Except.bind]
        cases r with
        | some _ => rfl
        | none =>
          have hcd := evalWithOracle_code_eq o2 p1 s h1
          exact evalWithOracle_eq_of_noExtCall o1 o2 p2 (Pan.fixClock s raw) hp.2 (by simpa [Pan.fixClock, hcd] using hc)
  | If cond t e =>
      subst h; unfold evalWithOracle
      cases Pan.eval s cond with
      | none => rfl
      | some v => cases v with
        | Struct _ => rfl
        | Val wl => cases wl with
          | Word w =>
            by_cases hw : (w != 0) = true
            · simp only [hw, ite_true]; exact evalWithOracle_eq_of_noExtCall o1 o2 t s hp.1 hc
            · simp only [hw, Bool.false_eq_true, ite_false]; exact evalWithOracle_eq_of_noExtCall o1 o2 e s hp.2 hc
  | While cond body =>
      subst h; unfold evalWithOracle
      cases Pan.eval s cond with
      | none => rfl
      | some v => cases v with
        | Struct _ => rfl
        | Val wl => cases wl with
          | Word w =>
            dsimp only
            split
            · rfl
            · split
              · rfl
              · rw [evalWithOracle_eq_of_noExtCall o1 o2 body (Pan.decClock s) hp hc]
                cases h1 : evalWithOracle o2 body (Pan.decClock s) with
                | error _ => rfl
                | ok res =>
                  obtain ⟨r, raw⟩ := res
                  simp only [bind, Except.bind]
                  have hcd := evalWithOracle_code_eq o2 body (Pan.decClock s) h1
                  cases r with
                  | none => exact evalWithOracle_eq_of_noExtCall o1 o2 (.While cond body) (Pan.fixClock (Pan.decClock s) raw) hp (by simpa [Pan.fixClock, Pan.decClock, hcd] using hc)
                  | some r' => cases r' with
                    | Continue => exact evalWithOracle_eq_of_noExtCall o1 o2 (.While cond body) (Pan.fixClock (Pan.decClock s) raw) hp (by simpa [Pan.fixClock, Pan.decClock, hcd] using hc)
                    | _ => rfl
  | Call ret fn args =>
      subst h; unfold evalWithOracle
      cases Pan.evalList s args with
      | none => rfl
      | some vals =>
        dsimp only
        cases hlu : Pan.lookupCode s.code fn vals with
        | none => rfl
        | some pr =>
          obtain ⟨body, newLocals⟩ := pr
          dsimp only; split; · rfl
          have hbodyNoExt : noExtCall body := by
            simp only [Pan.lookupCode, bind, Option.bind] at hlu
            cases hlf : Pancake.lookup fn s.code with
            | none => simp [hlf] at hlu
            | some f =>
              simp only [hlf] at hlu; split at hlu
              · cases hlu; exact hc (fn, f) (panLookup_mem fn s.code f hlf)
              · cases hlu
          rw [evalWithOracle_eq_of_noExtCall o1 o2 body {Pan.decClock s with locals := newLocals} hbodyNoExt hc]
          cases h1 : evalWithOracle o2 body {Pan.decClock s with locals := newLocals} with
          | error _ => rfl
          | ok res =>
            obtain ⟨cr, raw⟩ := res
            simp only [bind, Except.bind]
            have hcd := evalWithOracle_code_eq o2 body {Pan.decClock s with locals := newLocals} h1
            cases cr with
            | none => rfl
            | some r' => cases r' with
              | Exception ev evVal =>
                cases ret with
                | none => rfl
                | some rp =>
                  obtain ⟨optTgt, optH⟩ := rp
                  cases optH with
                  | none => rfl
                  | some hdl =>
                    obtain ⟨expEv, hVar, handler⟩ := hdl
                    dsimp only
                    split
                    · cases lookup ev s.eshapes with
                      | none => rfl
                      | some sh =>
                        dsimp only
                        split
                        · exact evalWithOracle_eq_of_noExtCall o1 o2 handler _ hp (by simpa [Pan.setKVar, Pan.fixClock, Pan.decClock, hcd] using hc)
                        · rfl
                    · rfl
              | _ => rfl
  | DecCall retVar sh fn args cont =>
      subst h; unfold evalWithOracle
      cases Pan.evalList s args with
      | none => rfl
      | some vals =>
        dsimp only
        cases hlu : Pan.lookupCode s.code fn vals with
        | none => rfl
        | some pr =>
          obtain ⟨body, newLocals⟩ := pr
          dsimp only; split; · rfl
          have hbodyNoExt : noExtCall body := by
            simp only [Pan.lookupCode, bind, Option.bind] at hlu
            cases hlf : Pancake.lookup fn s.code with
            | none => simp [hlf] at hlu
            | some f =>
              simp only [hlf] at hlu; split at hlu
              · cases hlu; exact hc (fn, f) (panLookup_mem fn s.code f hlf)
              · cases hlu
          rw [evalWithOracle_eq_of_noExtCall o1 o2 body {Pan.decClock s with locals := newLocals} hbodyNoExt hc]
          cases h1 : evalWithOracle o2 body {Pan.decClock s with locals := newLocals} with
          | error _ => rfl
          | ok res =>
            obtain ⟨cr, raw⟩ := res
            simp only [bind, Except.bind]
            have hcd := evalWithOracle_code_eq o2 body {Pan.decClock s with locals := newLocals} h1
            cases cr with
            | none => rfl
            | some r' => cases r' with
              | Return rv =>
                dsimp only
                split
                · rw [evalWithOracle_eq_of_noExtCall o1 o2 cont _ hp (by simpa [Pan.setKVar, Pan.fixClock, Pan.decClock, hcd] using hc)]
                · rfl
              | _ => rfl
termination_by (s.clock, sizeOf p)
decreasing_by
  all_goals try subst h
  pan_dec_lex

/-- **Parameterized FFI oracle port theorem (`pan_evaluate_port_oracle_extCall`)**: for ANY typed
coprocessor FFI oracle `oracle : FfiOracle` (e.g. `@sha256`, `@blake3`, `@chacha20_poly1305`,
`@dfa`, `@merkle_verify`) and any `PanSemRep M` whose HOL `ExtCall` equation uses `oracle`,
`evalWithOracle oracle (.ExtCall fn p1 l1 p2 l2) s` agrees bit-for-bit with `R.holEvaluate`! -/
theorem pan_evaluate_port_oracle_extCall (M : Model) (R : PanSemRep M) (oracle : FfiOracle)
    (hExt : ∀ fn p1 l1 p2 l2 s,
      R.holEvaluate (R.pair (R.encProg (.ExtCall fn p1 l1 p2 l2)) (R.encState s)) =
        match Pan.eval s p1 >>= Pan.asWord, Pan.eval s l1 >>= Pan.asWord,
          Pan.eval s p2 >>= Pan.asWord, Pan.eval s l2 >>= Pan.asWord with
        | some cp, some cl, some ap, some al =>
            match readBytes s.memaddrs s.memory s.be cp cl.toNat,
              readBytes s.memaddrs s.memory s.be ap al.toNat with
            | some conf, some bs =>
                let o := oracle s.ffi fn conf bs
                R.pair R.noneV (R.holWithMemory
                  (R.holWriteBytes (R.encWord ap) (R.encByteList o.bytes) (R.encState s))
                  (R.holWithFfi (R.encFfi (o.counter, s.io_events ++ [o.event])) (R.encState s)))
            | _, _ => R.pair (R.someV (R.encResult .Error)) (R.encState s)
        | _, _, _, _ => R.pair (R.someV (R.encResult .Error)) (R.encState s))
    (fn : Name) (p1 l1 p2 l2 : Pan.Exp) (s : PanState) (r : Option PanResult) (s1 : PanState)
    (heval : evalWithOracle oracle (.ExtCall fn p1 l1 p2 l2) s = .ok (r, s1)) :
    R.holEvaluate (R.pair (R.encProg (.ExtCall fn p1 l1 p2 l2)) (R.encState s)) =
      R.pair (R.encOptRes r) (R.encState s1) := by
  rw [hExt fn p1 l1 p2 l2 s]; unfold evalWithOracle at heval
  pan_split_opt h1 : (Pan.eval s p1 >>= Pan.asWord) as cp
  pan_split_opt h2 : (Pan.eval s l1 >>= Pan.asWord) as cl
  pan_split_opt h3 : (Pan.eval s p2 >>= Pan.asWord) as ap
  pan_split_opt h4 : (Pan.eval s l2 >>= Pan.asWord) as al
  pan_split_opt hr1 : readBytes s.memaddrs s.memory s.be cp cl.toNat as conf
  pan_split_opt hr2 : readBytes s.memaddrs s.memory s.be ap al.toNat as bs
  simp only [Except.ok.injEq, Prod.mk.injEq] at heval; obtain ⟨rfl, rfl⟩ := heval
  rw [R.writeBytes_ok, R.withFfi_ok, R.withMemory_ok]; rfl

/-- **Oracle-parameterized port corollary for `noExtCall` programs**: any `noShMem` + `noExtCall`
Pancake program (including Twist RAM, `θ`-loops, multi-function calls, and subword accesses)
evaluates identically under `evalWithOracle oracle` and `R.holEvaluate` for ANY `oracle`! -/
theorem pan_evaluate_port_oracle_noExtCall (M : Model) (R : PanSemRep M)
    (hEqs : PanEvaluateEquations M R) (oracle : FfiOracle)
    (p : Pan.Prog) (s : PanState)
    (hNoSh : noShMem p) (hCodeSh : noShMemCode s.code)
    (hNoExt : noExtCall p) (hCodeExt : noExtCallCode s.code) (hWF : StateWF s)
    (r : Option PanResult) (s1 : PanState)
    (heval : evalWithOracle oracle p s = .ok (r, s1)) :
    R.holEvaluate (R.pair (R.encProg p) (R.encState s)) =
      R.pair (R.encOptRes r) (R.encState s1) := by
  rw [evalWithOracle_eq_of_noExtCall oracle deterministicOracle p s hNoExt hCodeExt,
    evalWithOracle_deterministic] at heval
  exact pan_evaluate_port_forward M R hEqs p s hNoSh hCodeSh hWF r s1 heval

end PanZk.HolMeta

/-- info: 'PanZk.HolMeta.pan_evaluate_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.pan_evaluate_port

/-- info: 'PanZk.HolMeta.pan_evaluate_port_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.pan_evaluate_port_nonvacuous

/-- info: 'PanZk.HolMeta.checkPanSemEvaluateExport_clauses_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.checkPanSemEvaluateExport_clauses_hold

/-- info: 'PanZk.HolMeta.pan_evaluate_port_oracle_extCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.pan_evaluate_port_oracle_extCall

/-- info: 'PanZk.HolMeta.pan_evaluate_port_oracle_noExtCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PanZk.HolMeta.pan_evaluate_port_oracle_noExtCall
