import PanZk.Pancake.CompileProof.Assoc

/-! The relations of the panLang to crepLang correctness proof, ported from upstream
`pan_to_crepProof`: `state_rel`, `locals_rel`, `code_rel`, `excp_rel`, `globals_lookup`, the
predicate `localised_prog` of `panProps`, and the statement proved for each program. -/

namespace PanZk.Pancake.Compile

mutual
def localisedExp : Pan.Exp → Bool
  | .Const _ | .BaseAddr | .TopAddr | .BytesInWord => true
  | .Var .Local _ => true
  | .Var .Global _ => false
  | .Struct es | .Op _ es | .PanopMul es => localisedExps es
  | .Field _ e | .Load _ e | .Load32 e | .LoadByte e | .Shift _ e _ => localisedExp e
  | .Cmp _ l r => localisedExp l && localisedExp r

def localisedExps : List Pan.Exp → Bool
  | [] => true
  | e :: es => localisedExp e && localisedExps es
end

def retLocal : Option Pan.RetTarget → Bool
  | some ⟨.Global, _⟩ => false
  | _ => true

def localisedProg : Pan.Prog → Bool
  | .Raise _ e => localisedExp e
  | .Dec _ _ e p => localisedExp e && localisedProg p
  | .Seq p q => localisedProg p && localisedProg q
  | .If e p q => localisedExp e && localisedProg p && localisedProg q
  | .While e p => localisedExp e && localisedProg p
  | .Store e1 e2 | .Store32 e1 e2 | .StoreByte e1 e2 => localisedExp e1 && localisedExp e2
  | .ExtCall _ e1 e2 e3 e4 =>
      localisedExp e1 && localisedExp e2 && localisedExp e3 && localisedExp e4
  | .Return e => localisedExp e
  | .ShMemStore _ e1 e2 => localisedExp e1 && localisedExp e2
  | .ShMemLoad _ .Local _ e => localisedExp e
  | .ShMemLoad _ .Global _ _ => false
  | .Call none _ args => localisedExps args
  | .Call (some (rt, none)) _ args => localisedExps args && retLocal rt
  | .Call (some (rt, some (_, _, p))) _ args =>
      localisedExps args && localisedProg p && retLocal rt
  | .DecCall _ _ _ args p => localisedExps args && localisedProg p
  | .Assign .Local _ e => localisedExp e
  | .Assign .Global _ _ => false
  | .Skip | .Break | .Continue | .Tick | .Annot _ _ => true

def excp_rel (ceids : List (Name × Word)) (seids : List (Name × Pan.Shape)) : Prop :=
  (∀ e, (lookup e seids).isSome ↔ (lookup e ceids).isSome) ∧
  (∀ e e' n, lookup e ceids = some n → lookup e' ceids = some n → e = e')

def code_rel (ctxt : Context) (s_code : List (Name × Pan.Function))
    (t_code : List (Name × Crep.Function)) : Prop :=
  ∀ f fn, lookup f s_code = some fn →
    localisedProg fn.body = true ∧
    lookup f ctxt.funcs = some fn.params ∧
    lookup f t_code = some (compileFunction ctxt.funcs ctxt.eids (f, fn)).2

def state_rel (s : PanState) (t : CrepState) : Prop :=
  s.memory = t.memory ∧
  s.memaddrs = t.memaddrs ∧
  s.sh_memaddrs = t.sh_memaddrs ∧
  s.clock = t.clock ∧
  s.be = t.be ∧
  s.ffi = t.ffi ∧
  s.io_events = t.io_events ∧
  s.base_addr = t.base_addr ∧
  s.top_addr = t.top_addr

def no_overlap (fm : List (Name × (Pan.Shape × List Nat))) : Prop :=
  (∀ x a xs, lookup x fm = some (a, xs) → xs.Nodup) ∧
  (∀ x y a b xs ys, lookup x fm = some (a, xs) → lookup y fm = some (b, ys) →
    (∃ n, n ∈ xs ∧ n ∈ ys) → x = y)

def ctxt_max (n : Nat) (fm : List (Name × (Pan.Shape × List Nat))) : Prop :=
  ∀ v a xs, lookup v fm = some (a, xs) → ∀ x ∈ xs, x ≤ n

theorem ctxt_max_nil (n : Nat) : ctxt_max n [] := fun _ _ _ h => by simp [lookup] at h

/-- A declaration over variables at most `m` raises the bound to `m`. -/
theorem ctxt_max_insert {n m : Nat} {fm : List (Name × (Pan.Shape × List Nat))} (h : ctxt_max n fm) (hnm : n ≤ m)
    (v : Name) (sh : Pan.Shape) {names : List Nat} (hnames : ∀ x ∈ names, x ≤ m) :
    ctxt_max m (insert v (sh, names) fm) := by
  intro x a xs hx y hy
  by_cases hxv : x = v
  · subst hxv
    rw [lookup_insert_self] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    exact hnames y (hx.2 ▸ hy)
  · rw [lookup_insert_ne hxv] at hx
    exact Nat.le_trans (h x a xs hx y hy) hnm

def locals_rel (ctxt : Context) (s_locals : List (Name × Pan.Value))
    (t_locals : List (Nat × WordLab)) : Prop :=
  no_overlap ctxt.vars ∧ ctxt_max ctxt.vmax ctxt.vars ∧ KeysDistinct s_locals ∧
  ∀ vname v, lookup vname s_locals = some v →
    ∃ ns, lookup vname ctxt.vars = some (Pan.shapeOf v, ns) ∧
      ns.map (fun n => lookup n t_locals) = (Pan.flatten v).map some

/-- The crepLang globals at addresses `0, 1, …` below the size of `v`. -/
def globals_lookup (t : CrepState) (v : Pan.Value) : List (Option WordLab) :=
  (List.range (Pan.sizeOfShape (Pan.shapeOf v))).map
    (fun i => lookup (BitVec.ofNat 5 i) t.globals)

/-- A crepLang variable at most `ctxt.vmax` that belongs to no panLang variable keeps a value
it has. -/
def locals_frame (ctxt : Context) (t_locals t1_locals : List (Nat × WordLab)) : Prop :=
  ∀ n x, n ≤ ctxt.vmax → (∀ v a xs, lookup v ctxt.vars = some (a, xs) → n ∉ xs) →
    lookup n t_locals = some x → lookup n t1_locals = some x

def locals_out (ctxt : Context) (s1 : PanState) (t t1 : CrepState) : Prop :=
  locals_rel ctxt s1.locals t1.locals ∧ locals_frame ctxt t.locals t1.locals

/-- How the crepLang result corresponds to the panLang result (the `case res of` of upstream
`pc_compile_correct`). -/
def res_rel (ctxt : Context) (t : CrepState) (s1 : PanState) (t1 : CrepState) :
    Option PanResult → Option CrepResult → Prop
  | none, res1 => res1 = none ∧ locals_out ctxt s1 t t1
  | some .Error, _ => False
  | some .TimeOut, res1 => res1 = some .TimeOut
  | some .Break, res1 => res1 = some .Break ∧ locals_out ctxt s1 t t1
  | some .Continue, res1 => res1 = some .Continue ∧ locals_out ctxt s1 t t1
  | some (.Return v), res1 =>
      (Pan.sizeOfShape (Pan.shapeOf v) = 0 → res1 = some (.Return (.Word 0))) ∧
      (Pan.sizeOfShape (Pan.shapeOf v) = 1 →
        res1 = (Pan.flatten v).head?.map CrepResult.Return) ∧
      (1 < Pan.sizeOfShape (Pan.shapeOf v) →
        res1 = some (.Return (.Word 0)) ∧
        globals_lookup t1 v = (Pan.flatten v).map some ∧
        Pan.sizeOfShape (Pan.shapeOf v) ≤ 32)
  | some (.Exception eid v), res1 =>
      match lookup eid ctxt.eids with
      | none => False
      | some n =>
          res1 = some (.Exception n) ∧
          (1 ≤ Pan.sizeOfShape (Pan.shapeOf v) →
            globals_lookup t1 v = (Pan.flatten v).map some ∧
            Pan.sizeOfShape (Pan.shapeOf v) ≤ 32)
  | some (.FinalFFI f), res1 => res1 = some (.FinalFFI f)

/-- The correctness statement at one program and one initial panLang state. -/
def CorrectAt (p : Pan.Prog) (s : PanState) : Prop :=
  ∀ (ctxt : Context) (t : CrepState) (res : Option PanResult) (s1 : PanState),
    Pan.evaluate p s = .ok (res, s1) → res ≠ some .Error →
    state_rel s t → code_rel ctxt s.code t.code → excp_rel ctxt.eids s.eshapes →
    locals_rel ctxt s.locals t.locals → localisedProg p = true →
    ∃ res1 t1, Crep.evaluate (compile ctxt p) t = .ok (res1, t1) ∧
      state_rel s1 t1 ∧ code_rel ctxt s1.code t1.code ∧ excp_rel ctxt.eids s1.eshapes ∧
      res_rel ctxt t s1 t1 res res1

theorem locals_frame_refl (ctxt : Context) (l : List (Nat × WordLab)) :
    locals_frame ctxt l l := fun _ _ _ _ h => h

theorem locals_frame_trans {ctxt : Context} {l1 l2 l3 : List (Nat × WordLab)}
    (h12 : locals_frame ctxt l1 l2) (h23 : locals_frame ctxt l2 l3) : locals_frame ctxt l1 l3 :=
  fun n x hn hv h => h23 n x hn hv (h12 n x hn hv h)

/-- `locals_rel` reads the crepLang locals only at variables that are at most `ctxt.vmax`. -/
theorem locals_rel_congr {ctxt : Context} {sl : List (Name × Pan.Value)}
    {tl tl' : List (Nat × WordLab)} (h : locals_rel ctxt sl tl)
    (heq : ∀ n, n ≤ ctxt.vmax → (lookup n tl).isSome → lookup n tl' = lookup n tl) :
    locals_rel ctxt sl tl' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  intro vname v hv
  obtain ⟨ns, hns, hmap⟩ := h4 vname v hv
  refine ⟨ns, hns, ?_⟩
  rw [← hmap]
  apply List.map_congr_left
  intro n hn
  apply heq n (h2 _ _ _ hns n hn)
  have : (lookup n tl) ∈ ns.map (fun n => lookup n tl) := List.mem_map.mpr ⟨n, hn, rfl⟩
  rw [hmap] at this
  obtain ⟨w, _, hw⟩ := List.mem_map.mp this
  rw [← hw]; rfl

end PanZk.Pancake.Compile
