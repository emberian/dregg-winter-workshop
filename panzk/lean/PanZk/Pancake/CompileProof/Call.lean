import PanZk.Pancake.CompileProof.CallSetup

/-! The `Call` case. -/

namespace PanZk.Pancake.Compile

/-- The exception handler of a call type. -/
def rtHdl : Pan.CallType → Option (Name × Name × Pan.Prog)
  | none => none
  | some (_, h) => h

/-- The compiled handler: present when the handled exception has an identifier. -/
def hdlPart (ctxt : Context) : Option (Name × Name × Pan.Prog) → Option (Word × Crep.Prog)
  | none => none
  | some (event, var, body) =>
      match lookup event ctxt.eids with
      | none => none
      | some w => some (w, .Seq (expHdl ctxt.vars var) (compile ctxt body))

/-- The return part of a compiled call. -/
def callRP (ctxt : Context) : Pan.CallType → Option Crep.ReturnPart
  | none => none
  | some (none, hdl) => some (none, .Skip, hdlPart ctxt hdl)
  | some (some target, hdl) =>
      match wrapRt (lookup target.name ctxt.vars) with
      | none =>
          match hdlPart ctxt hdl with
          | none => none
          | some hp => some (none, .Skip, some hp)
      | some (shape, names) => some (retVar shape names, retHdl shape names, hdlPart ctxt hdl)

theorem callWithHandler_eq (ctxt : Context) (rv : Option Nat) (rb : Crep.Prog)
    (hdl : Option (Name × Name × Pan.Prog)) (f : Name) (cargs : List Crep.Exp) :
    callWithHandler ctxt rv rb hdl f cargs = .Call (some (rv, rb, hdlPart ctxt hdl)) f cargs := by
  cases hdl with
  | none => rw [callWithHandler]; rfl
  | some h =>
    obtain ⟨event, var, body⟩ := h
    rw [callWithHandler]
    simp only [hdlPart]
    cases lookup event ctxt.eids <;> rfl

theorem compile_call (ctxt : Context) (rt : Pan.CallType) (f : Name) (args : List Pan.Exp) :
    compile ctxt (.Call rt f args) =
      .Call (callRP ctxt rt) f
        ((args.map (compileExp ctxt)).foldr (fun item rest => item.1 ++ rest) []) := by
  cases rt with
  | none => rw [compile]; rfl
  | some p =>
    obtain ⟨tgt, hdl⟩ := p
    cases tgt with
    | none =>
      cases hdl with
      | none => rw [compile]; rfl
      | some h => rw [compile, callWithHandler_eq]; rfl
    | some target =>
      cases hdl with
      | none =>
        rw [compile]
        simp only [callRP]
        cases wrapRt (lookup target.name ctxt.vars) with
        | none => rfl
        | some q =>
          obtain ⟨shape, names⟩ := q
          simp only [callWithHandler_eq]
      | some h =>
        obtain ⟨event, var, body⟩ := h
        rw [compile]
        simp only [callRP]
        cases wrapRt (lookup target.name ctxt.vars) with
        | none =>
          simp only [hdlPart]
          cases hlk : lookup event ctxt.eids with
          | none => rfl
          | some w => simp only [callWithHandler_eq, hdlPart, hlk]
        | some q =>
          obtain ⟨shape, names⟩ := q
          simp only [callWithHandler_eq]

theorem res_rel_return {c : Context} {t : CrepState} {s1 : PanState} {t1 : CrepState}
    {rv : Pan.Value} {r1 : Option CrepResult}
    (h : res_rel c t s1 t1 (some (.Return rv)) r1) :
    ∃ w, r1 = some (.Return w) ∧
      (Pan.sizeOfShape (Pan.shapeOf rv) = 1 → Pan.flatten rv = [w]) ∧
      (1 < Pan.sizeOfShape (Pan.shapeOf rv) →
        globals_lookup t1 rv = (Pan.flatten rv).map some) := by
  simp only [res_rel] at h
  obtain ⟨h0, h1, h2⟩ := h
  have hlen := Pan.length_flatten rv
  by_cases c0 : Pan.sizeOfShape (Pan.shapeOf rv) = 0
  · exact ⟨_, h0 c0, fun h => by omega, fun h => by omega⟩
  · by_cases c1 : Pan.sizeOfShape (Pan.shapeOf rv) = 1
    · cases hf : Pan.flatten rv with
      | nil => rw [hf] at hlen; simp at hlen; omega
      | cons w ws =>
        cases ws with
        | cons _ _ => rw [hf] at hlen; simp at hlen; omega
        | nil =>
          refine ⟨w, ?_, fun _ => rfl, fun h => by omega⟩
          rw [h1 c1, hf]; rfl
    · exact ⟨_, (h2 (by omega)).1, fun h => absurd h c1, fun h => (h2 h).2.1⟩

theorem eval_loadGlobals_of {T : CrepState} {v : Pan.Value}
    (hg : 1 ≤ Pan.sizeOfShape (Pan.shapeOf v) →
      globals_lookup T v = (Pan.flatten v).map some) :
    (loadGlobals 0 (Pan.sizeOfShape (Pan.shapeOf v))).map (Crep.eval T) =
      (Pan.flatten v).map some := by
  by_cases h : 1 ≤ Pan.sizeOfShape (Pan.shapeOf v)
  · exact eval_loadGlobals_of_lookup (hg h)
  · have h0 : Pan.sizeOfShape (Pan.shapeOf v) = 0 := by omega
    have hl := Pan.length_flatten v
    rw [h0] at hl
    rw [h0]
    cases hf : Pan.flatten v with
    | nil => simp [loadGlobals]
    | cons _ _ => rw [hf] at hl; simp at hl

/-- Assigning the variables of a panLang variable from the globals. -/
theorem evaluate_assignGlobals {T : CrepState} {v : Pan.Value} {ns : List Nat}
    (hlen : ns.length = Pan.sizeOfShape (Pan.shapeOf v))
    (hg : 1 ≤ Pan.sizeOfShape (Pan.shapeOf v) →
      globals_lookup T v = (Pan.flatten v).map some)
    (hsome : ∀ n ∈ ns, (lookup n T.locals).isSome) :
    Crep.evaluate (nestedSeq ((ns.zip (loadGlobals 0 ns.length)).map
        (fun item => Crep.Prog.Assign item.1 item.2))) T =
      .ok (none, { T with locals := insertMany ns (Pan.flatten v) T.locals }) :=
  evaluate_nestedAssign ns _ _ T (by rw [hlen]; exact eval_loadGlobals_of hg)
    (by rw [length_loadGlobals]) hsome
    (fun n _ e he => by rw [varExp_loadGlobals _ _ e he]; simp)

theorem wrapRt_some {sh : Pan.Shape} {ns : List Nat} (h : ns.length = Pan.sizeOfShape sh) :
    wrapRt (some (sh, ns)) = some (sh, ns) := by
  cases sh with
  | Comb _ => rfl
  | One =>
    rw [Pan.sizeOfShape_one] at h
    cases ns with
    | nil => simp at h
    | cons _ _ => rfl

theorem ret_one {sh : Pan.Shape} (ns : List Nat) (h : Pan.sizeOfShape sh = 1) :
    retVar sh ns = ns.head? ∧ retHdl sh ns = .Skip := by
  cases sh with
  | One => exact ⟨rfl, rfl⟩
  | Comb shs => simp [retVar, retHdl, h]

theorem ret_zero {sh : Pan.Shape} (ns : List Nat) (h : Pan.sizeOfShape sh = 0) :
    retVar sh ns = none ∧ retHdl sh ns = .Skip := by
  cases sh with
  | One => rw [Pan.sizeOfShape_one] at h; cases h
  | Comb shs => simp [retVar, retHdl, h]

theorem ret_big {sh : Pan.Shape} (ns : List Nat) (h : 1 < Pan.sizeOfShape sh) :
    retVar sh ns = none ∧ retHdl sh ns = assignRet ns := by
  cases sh with
  | One => rw [Pan.sizeOfShape_one] at h; omega
  | Comb shs =>
    have h1 : ¬ Pan.sizeOfShape (.Comb shs) = 1 := by omega
    simp [retVar, retHdl, h, h1]

theorem localisedProg_call {rt : Pan.CallType} {f : Name} {args : List Pan.Exp}
    (h : localisedProg (.Call rt f args) = true) :
    localisedExps args = true ∧
      (∀ e v p, rtHdl rt = some (e, v, p) → localisedProg p = true) ∧
      (∀ tgt hd, rt = some (some tgt, hd) → tgt.kind = .Local) := by
  have hk : ∀ tgt : Pan.RetTarget, retLocal (some tgt) = true → tgt.kind = .Local := by
    intro tgt h
    obtain ⟨k, n⟩ := tgt
    cases k with
    | Local => rfl
    | Global => simp [retLocal] at h
  cases rt with
  | none =>
    simp only [localisedProg] at h
    exact ⟨h, fun _ _ _ h' => by simp [rtHdl] at h', fun _ _ h' => by cases h'⟩
  | some p =>
    obtain ⟨tgt, hdl⟩ := p
    cases hdl with
    | none =>
      simp only [localisedProg, Bool.and_eq_true] at h
      refine ⟨h.1, fun _ _ _ h' => by simp [rtHdl] at h', ?_⟩
      intro tgt' hd h'
      cases h'
      exact hk _ h.2
    | some hd =>
      obtain ⟨e, v, p⟩ := hd
      simp only [localisedProg, Bool.and_eq_true] at h
      refine ⟨h.1.1, ?_, ?_⟩
      · intro e' v' p' h'
        simp only [rtHdl, Option.some.injEq, Prod.mk.injEq] at h'
        rw [← h'.2.2]; exact h.1.2
      · intro tgt' hd' h'
        cases h'
        exact hk _ h.2

theorem panCallRet_exception (rt : Pan.CallType) (s st : PanState) (event : Name)
    (ev : Pan.Value) :
    panCallRet rt s st (some (.Exception event ev)) =
      match rtHdl rt with
      | none => .ok (some (.Exception event ev), Pan.emptyLocals st)
      | some (expected, var, handler) =>
          if event == expected then
            match lookup event s.eshapes with
            | some shape =>
                if Pan.shapeEq (Pan.shapeOf ev) shape &&
                    Pan.isValidValue s .Local var ev then
                  Pan.evaluate handler
                    (Pan.setKVar .Local var ev { st with locals := s.locals })
                else .ok (some .Error, st)
            | none => .ok (some .Error, st)
          else .ok (some (.Exception event ev), Pan.emptyLocals st) := by
  cases rt with
  | none => rfl
  | some p =>
    obtain ⟨tgt, hdl⟩ := p
    cases hdl with
    | none => rfl
    | some h => obtain ⟨a, b, c⟩ := h; rfl

theorem crepCallRet_exception (ctxt : Context) (rt : Pan.CallType) (t st : CrepState)
    (n : Word) :
    crepCallRet (callRP ctxt rt) t st (some (.Exception n)) =
      match hdlPart ctxt (rtHdl rt) with
      | none => .ok (some (.Exception n), Crep.emptyLocals st)
      | some (expected, handler) =>
          if n == expected then Crep.evaluate handler { st with locals := t.locals }
          else .ok (some (.Exception n), Crep.emptyLocals st) := by
  have key : ∀ (a : Option Nat) (b : Crep.Prog) (hp : Option (Word × Crep.Prog)),
      crepCallRet (some (a, b, hp)) t st (some (.Exception n)) =
        match hp with
        | none => .ok (some (.Exception n), Crep.emptyLocals st)
        | some (expected, handler) =>
            if n == expected then Crep.evaluate handler { st with locals := t.locals }
            else .ok (some (.Exception n), Crep.emptyLocals st) := by
    intro a b hp
    cases hp with
    | none => rfl
    | some q => obtain ⟨x, y⟩ := q; rfl
  cases rt with
  | none => rfl
  | some p =>
    obtain ⟨tgt, hdl⟩ := p
    cases tgt with
    | none => exact key _ _ _
    | some target =>
      simp only [callRP, rtHdl]
      cases wrapRt (lookup target.name ctxt.vars) with
      | none =>
        cases hdlPart ctxt hdl with
        | none => rfl
        | some hp => exact key _ _ _
      | some q => exact key _ _ _

/-- The part of the `Call` case after the callee has returned. -/
theorem call_ret (rt : Pan.CallType) (f : Name) (args : List Pan.Exp) (s : PanState)
    (ihhdl : ∀ p' s', s'.clock ≤ s.clock →
      sizeOf p' < sizeOf (Pan.Prog.Call rt f args) → CorrectAt p' s')
    {ctxt nctxt : Context} {t tc st' : CrepState} {st : PanState} {r : Option PanResult}
    {r1 : Option CrepResult} {res : Option PanResult} {s1 : PanState}
    (heids : nctxt.eids = ctxt.eids)
    (hss : state_rel st st') (hclk : st.clock ≤ s.clock)
    (hcs : code_rel ctxt st.code st'.code) (hes : excp_rel ctxt.eids st.eshapes)
    (he : excp_rel ctxt.eids s.eshapes) (hl : locals_rel ctxt s.locals t.locals)
    (hrr : res_rel nctxt tc st st' r r1)
    (hpan : panCallRet rt s st r = .ok (res, s1)) (hres : res ≠ some .Error)
    (hloc : localisedProg (.Call rt f args) = true) :
    ∃ res1 t2, crepCallRet (callRP ctxt rt) t st' r1 = .ok (res1, t2) ∧
      state_rel s1 t2 ∧ code_rel ctxt s1.code t2.code ∧ excp_rel ctxt.eids s1.eshapes ∧
      res_rel ctxt t s1 t2 res res1 := by
  obtain ⟨_, hlochdl, hloctgt⟩ := localisedProg_call hloc
  cases r with
  | none => cases hpan; exact absurd rfl hres
  | some r' =>
    cases r' with
    | Error => exact hrr.elim
    | Break => cases hpan; exact absurd rfl hres
    | Continue => cases hpan; exact absurd rfl hres
    | TimeOut =>
      simp only [res_rel] at hrr
      subst hrr
      cases hpan
      exact ⟨some .TimeOut, Crep.emptyLocals st', rfl, hss, hcs, hes, rfl⟩
    | FinalFFI fe =>
      simp only [res_rel] at hrr
      subst hrr
      cases hpan
      exact ⟨some (.FinalFFI fe), Crep.emptyLocals st', rfl, hss, hcs, hes, rfl⟩
    | Return rv =>
      obtain ⟨w, rfl, hw1, hwg⟩ := res_rel_return hrr
      cases rt with
      | none =>
        cases hpan
        refine ⟨some (.Return w), Crep.emptyLocals st', rfl, hss, hcs, hes, ?_⟩
        simp only [res_rel] at hrr ⊢
        exact hrr
      | some p =>
        obtain ⟨tgt, hdl⟩ := p
        cases tgt with
        | none =>
          cases hpan
          exact ⟨none, { st' with locals := t.locals }, by
            simp only [callRP, crepCallRet]; rw [evaluate_skip], hss, hcs, hes, rfl, hl,
            locals_frame_refl _ _⟩
        | some target =>
          obtain ⟨kind, name⟩ := target
          have hk := hloctgt ⟨kind, name⟩ hdl rfl
          simp only at hk
          subst hk
          simp only [panCallRet] at hpan
          by_cases hval : Pan.isValidValue s .Local name rv = true
          · simp only [hval, ite_true] at hpan
            cases hpan
            obtain ⟨old, hold, hsh⟩ := isValidValue_local hval
            obtain ⟨ns, hns, hmap⟩ := hl.2.2.2 name old hold
            have hnslen : ns.length = Pan.sizeOfShape (Pan.shapeOf rv) := by
              have := congrArg List.length hmap
              simp only [List.length_map] at this
              rw [this, Pan.length_flatten, hsh]
            have hsome : ∀ n ∈ ns, (lookup n t.locals).isSome := by
              intro n hn
              obtain ⟨x, hx⟩ := map_eq_map_some_mem hmap hn
              rw [hx]; rfl
            have hrp : callRP ctxt (some (some ⟨.Local, name⟩, hdl)) =
                some (retVar (Pan.shapeOf rv) ns, retHdl (Pan.shapeOf rv) ns,
                  hdlPart ctxt hdl) := by
              simp only [callRP]
              rw [hns, ← hsh, wrapRt_some hnslen]
            rw [hrp]
            have fin : ∀ (T : List (Nat × WordLab)),
                (∀ m, m ≤ ctxt.vmax →
                  lookup m T = lookup m (insertMany ns (Pan.flatten rv) t.locals)) →
                state_rel { st with locals := insert name rv s.locals }
                    { st' with locals := T } ∧
                  code_rel ctxt st.code st'.code ∧ excp_rel ctxt.eids st.eshapes ∧
                  res_rel ctxt t { st with locals := insert name rv s.locals }
                    { st' with locals := T } none none := by
              intro T hT
              exact ⟨hss, hcs, hes, rfl,
                locals_out_assign hl hsh hns (by rw [hnslen, Pan.length_flatten]) hT⟩
            by_cases c0 : Pan.sizeOfShape (Pan.shapeOf rv) = 0
            · obtain ⟨e1, e2⟩ := ret_zero ns c0
              rw [e1, e2]
              have hns0 : ns = [] := by
                cases ns with
                | nil => rfl
                | cons _ _ => rw [c0] at hnslen; simp at hnslen
              refine ⟨none, { st' with locals := t.locals }, by
                simp only [crepCallRet]; rw [evaluate_skip], fin _ ?_⟩
              intro m _
              rw [hns0]; rfl
            · by_cases c1 : Pan.sizeOfShape (Pan.shapeOf rv) = 1
              · obtain ⟨e1, e2⟩ := ret_one ns c1
                rw [e1, e2]
                cases ns with
                | nil => rw [c1] at hnslen; simp at hnslen
                | cons n ns' =>
                  cases ns' with
                  | cons _ _ => rw [c1] at hnslen; simp at hnslen
                  | nil =>
                    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hsome n (by simp))
                    refine ⟨none, { st' with locals := insert n w t.locals }, by
                      simp only [crepCallRet, List.head?_cons, hx]; rw [evaluate_skip],
                      fin _ ?_⟩
                    intro m _
                    rw [hw1 c1]; rfl
              · obtain ⟨e1, e2⟩ := ret_big ns (show 1 < Pan.sizeOfShape (Pan.shapeOf rv) by omega)
                rw [e1, e2]
                have hasg := evaluate_assignGlobals (T := { st' with locals := t.locals })
                  (v := rv) hnslen (fun _ => hwg (by omega)) hsome
                refine ⟨none, { st' with locals :=
                    (insertMany ns (Pan.flatten rv) t.locals) }, by
                  simp only [crepCallRet, assignRet]; exact hasg, fin _ (fun _ _ => rfl)⟩
          · simp only [hval] at hpan
            cases hpan
            exact absurd rfl hres
    | Exception eid ev =>
      simp only [res_rel] at hrr
      rw [heids] at hrr
      cases hlk : lookup eid ctxt.eids with
      | none => rw [hlk] at hrr; exact hrr.elim
      | some n =>
        rw [hlk] at hrr
        obtain ⟨rfl, hg⟩ := hrr
        rw [panCallRet_exception] at hpan
        rw [crepCallRet_exception]
        have pass : (res, s1) = (some (.Exception eid ev), Pan.emptyLocals st) →
            ∃ res1 t2, (Except.ok (some (CrepResult.Exception n), Crep.emptyLocals st') :
                Crep.EvalResult) = .ok (res1, t2) ∧
              state_rel s1 t2 ∧ code_rel ctxt s1.code t2.code ∧
              excp_rel ctxt.eids s1.eshapes ∧ res_rel ctxt t s1 t2 res res1 := by
          intro h
          cases h
          refine ⟨_, _, rfl, hss, hcs, hes, ?_⟩
          simp only [res_rel, hlk]
          exact ⟨by first | rfl | trivial, hg⟩
        cases hh : rtHdl rt with
        | none =>
          rw [hh] at hpan
          simp only [hdlPart]
          exact pass (by cases hpan; rfl)
        | some hd =>
          obtain ⟨expected, var, hprog⟩ := hd
          rw [hh] at hpan
          simp only at hpan
          by_cases hexp : eid = expected
          · subst hexp
            simp only [beq_self_eq_true, ite_true] at hpan
            simp only [hdlPart, hlk, beq_self_eq_true, ite_true]
            cases hsh : lookup eid s.eshapes with
            | none => rw [hsh] at hpan; cases hpan; exact absurd rfl hres
            | some shape =>
              rw [hsh] at hpan
              simp only at hpan
              by_cases hcond : (Pan.shapeEq (Pan.shapeOf ev) shape &&
                  Pan.isValidValue s .Local var ev) = true
              · simp only [hcond, ite_true] at hpan
                simp only [Bool.and_eq_true] at hcond
                obtain ⟨old, hold, hshv⟩ := isValidValue_local hcond.2
                obtain ⟨ns, hns, hmap⟩ := hl.2.2.2 var old hold
                have hnslen : ns.length = Pan.sizeOfShape (Pan.shapeOf ev) := by
                  have := congrArg List.length hmap
                  simp only [List.length_map] at this
                  rw [this, Pan.length_flatten, hshv]
                have hsome : ∀ n ∈ ns, (lookup n t.locals).isSome := by
                  intro n hn
                  obtain ⟨x, hx⟩ := map_eq_map_some_mem hmap hn
                  rw [hx]; rfl
                have hasg := evaluate_assignGlobals (T := { st' with locals := t.locals })
                  (v := ev) hnslen (fun h => (hg h).1) hsome
                have hexpHdl : expHdl ctxt.vars var =
                    nestedSeq ((ns.zip (loadGlobals 0 ns.length)).map
                      (fun item => Crep.Prog.Assign item.1 item.2)) := by
                  simp only [expHdl, hns]
                have hlo := locals_out_assign (T := insertMany ns (Pan.flatten ev) t.locals)
                  hl hshv hns (by rw [hnslen, Pan.length_flatten]) (fun _ _ => rfl)
                have hsz : sizeOf hprog < sizeOf (Pan.Prog.Call rt f args) := by
                  cases rt with
                  | none => simp [rtHdl] at hh
                  | some p =>
                    obtain ⟨tgt, hdl⟩ := p
                    simp only [rtHdl] at hh
                    subst hh
                    simp
                    omega
                obtain ⟨r2, t2, hc2, hs2, hcr2, he2, hr2⟩ :=
                  ihhdl hprog (Pan.setKVar .Local var ev { st with locals := s.locals }) hclk hsz
                    ctxt { st' with locals := (insertMany ns (Pan.flatten ev) t.locals) }
                    res s1 hpan hres hss hcs hes hlo.1 (hlochdl _ _ _ hh)
                refine ⟨r2, t2, ?_, hs2, hcr2, he2,
                  res_rel_frame (t' := { st' with locals :=
                    (insertMany ns (Pan.flatten ev) t.locals) }) hlo.2 hr2⟩
                rw [evaluate_seq, hexpHdl, hasg]
                simp only
                rw [fixClock_of_le (old := { st' with locals := t.locals })
                  (new := { st' with locals := (insertMany ns (Pan.flatten ev) t.locals) })
                  (Nat.le_refl _)]
                exact hc2
              · simp only [hcond] at hpan
                cases hpan
                exact absurd rfl hres
          · have hb : (eid == expected) = false := by simpa using hexp
            simp only [hb] at hpan
            have hpass := pass (by cases hpan; rfl)
            simp only [hdlPart]
            cases hle : lookup expected ctxt.eids with
            | none => exact hpass
            | some neid =>
              simp only
              have hne : (n == neid) = false := by
                have : n ≠ neid := fun h => hexp (he.2 eid expected n hlk (h ▸ hle))
                simpa using this
              simp only [hne]
              exact hpass

theorem correct_call (rt : Pan.CallType) (f : Name) (args : List Pan.Exp) (s : PanState)
    (ihbody : ∀ p' s', s'.clock < s.clock → CorrectAt p' s')
    (ihhdl : ∀ p' s', s'.clock ≤ s.clock →
      sizeOf p' < sizeOf (Pan.Prog.Call rt f args) → CorrectAt p' s') :
    CorrectAt (.Call rt f args) s := by
  intro ctxt t res s1 hev hres hs hc he hl hloc
  rw [pan_evaluate_call] at hev
  have hlocargs := (localisedProg_call hloc).1
  cases hvs : Pan.evalList s args with
  | none => rw [hvs] at hev; cases hev; exact absurd rfl hres
  | some vs =>
    rw [hvs] at hev
    simp only at hev
    cases hlc : Pan.lookupCode s.code f vs with
    | none => rw [hlc] at hev; cases hev; exact absurd rfl hres
    | some pr =>
      obtain ⟨body, nl⟩ := pr
      rw [hlc] at hev
      simp only at hev
      obtain ⟨nctxt, tl', hfun, heids, hlpb, hcev, hclc, hlr⟩ :=
        call_setup hs hc hl hvs hlocargs hlc
      have hclk : s.clock = t.clock := hs.2.2.2.1
      rw [compile_call, evaluate_call, hcev]
      simp only
      rw [hclc]
      simp only
      by_cases h0 : s.clock = 0
      · have h0' : t.clock = 0 := by rw [← hclk]; exact h0
        simp only [h0, h0', beq_self_eq_true, ite_true] at hev ⊢
        cases hev
        exact ⟨some .TimeOut, Crep.emptyLocals t, rfl, hs, hc, he, rfl⟩
      · have h0' : ¬ t.clock = 0 := by rw [← hclk]; exact h0
        have hb0 : (s.clock == 0) = false := by simpa using h0
        have hb0' : (t.clock == 0) = false := by simpa using h0'
        simp only [hb0, hb0', Bool.false_eq_true, ite_false] at hev ⊢
        cases hb : Pan.evaluate body { Pan.decClock s with locals := nl } with
        | error m => rw [hb] at hev; cases hev
        | ok pr =>
          obtain ⟨r, raw⟩ := pr
          rw [hb] at hev
          simp only at hev
          have hne : r ≠ some .Error := by
            rintro rfl
            cases hev
            exact hres rfl
          have hdec : (Pan.decClock s).clock < s.clock := by
            show s.clock - 1 < s.clock
            omega
          obtain ⟨r1, t1, hcb, hs1, hc1, he1, hr1⟩ :=
            ihbody body { Pan.decClock s with locals := nl } hdec nctxt
              { Crep.decClock t with locals := tl' } r raw hb hne
              (state_rel_locals (state_rel_decClock hs) _ _)
              (code_rel_ctxt hfun heids hc) (by rw [heids]; exact he) hlr hlpb
          rw [hcb]
          simp only
          rw [heids] at he1
          refine call_ret rt f args s ihhdl (nctxt := nctxt)
            (tc := { Crep.decClock t with locals := tl' }) heids
            (state_rel_fixClock (state_rel_locals (state_rel_decClock hs) _ _) hs1)
            ?_ (code_rel_ctxt hfun.symm heids.symm hc1) he1 he hl ?_ hev hres hloc
          · show min (s.clock - 1) raw.clock ≤ s.clock
            omega
          · simp only [Pan.fixClock, Crep.fixClock]
            exact res_rel_congr rfl rfl rfl hr1

end PanZk.Pancake.Compile
