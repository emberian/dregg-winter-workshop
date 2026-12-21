-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Path.TxnOk

/-!
# The words a plan's instances hand to each other

A plan (`Path.Plan`) is a list of instances, each proved by its own path circuit
(`pathCircuit?`). Instance `k`'s environment holds, after the sysvar words, the values instance
`k - 1` stopped with (`nextEnv`, `linkValsC`), so an atom `.var i` of its circuit is a value some
earlier instance computed. This file says which one, as positions of public words, and that the
receiver's comparison of those words is all that is left between the circuits and
`Svm.bpfExecute`.

* `srcOf`: where the value of an expression of an instance comes from. The link word `i` is the
  expression `(linkExprsC t)[i - b]` of the state `t` the instance before stopped in (`b` sysvar
  words). When that is again a link word (a register or a stored value the instance only carried)
  `srcOf` follows it to the instance that computed it, so a carried word costs nothing in between.
* `planSpecs`: each instance's circuit. Its outputs are the expressions a later instance's
  circuit, or the run's result (`finalExprs`: register 0 and the values stored into the input
  regions), takes from it, and nothing else.
* `planLinks`: for every atom of every instance, and every value of the run's result, a `Link`: a
  value the receiver reads in the input or among the sysvar words, public word `p` of an earlier
  instance `k`, or a call record's own word. `solana-lift-segments plan-lanes` writes it.
* `planLinks_sound`: **when every instance's circuit is satisfied on its public words and those
  words agree as `planLinks` lists, every instance's conditions hold in the environment `planOf`
  gives it**, and the listed result words are the run's result. `chain_plan` makes consecutive
  instances of the same `planOf` `Sym.Linked`; `plan_linked` states both of one plan.
* `bpfExecute_of_planLanes`: with `PlanExecutes` of the plan's descriptions (`plan_bpfExecute` of a
  generated plan), `Svm.bpfExecute` returns the register 0, region bytes and units read from the
  public words.
-/

namespace SolanaLift.Path
open Trjitt Trjitt.Sbpf Trjitt.Decompile.Sym SolanaLift.Refine Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## Lists -/

/-- `f` of every element, when it is defined on all of them. -/
def allSome {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: l => match f a, allSome f l with
    | some b, some r => some (b :: r)
    | _, _ => none

theorem allSome_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, allSome f l = some r →
    r.length = l.length ∧ ∀ (i : Nat) (a : α), l[i]? = some a → ∃ b, r[i]? = some b ∧ f a = some b
  | [], r, h => by cases h; simp
  | a :: l, r, h => by
    unfold allSome at h
    split at h
    · rename_i b r' hb hr
      cases h
      obtain ⟨h1, h2⟩ := allSome_get hr
      refine ⟨by simp [h1], fun i x hx => ?_⟩
      cases i with
      | zero => simp at hx; subst hx; exact ⟨b, by simp, hb⟩
      | succ i => simpa using h2 i x (by simpa using hx)
    · cases h

/-! ## Where a value comes from -/

/-- The expressions whose values are a state's link words, in the order of `linkVals`. -/
def linkExprs (σ : St) : List E :=
  (List.range 11).map (fun i => σ.regs[i]!) ++
  σ.frames.toList.flatMap (fun f => [f.r6, f.r7, f.r8, f.r9, f.r10]) ++
  σ.stack.map (·.2.2) ++ σ.heap.map (·.2.2) ++ σ.input.map (·.2.2) ++ σ.ext.map (·.2.2.2)

/-- The link expressions of the compacted state: `linkValsC` is their values. -/
def linkExprsC (σ : St) : List E := linkExprs (compactSt σ)

theorem linkValsC_eq (ρ : Env) (σ : St) : linkValsC ρ σ = (linkExprsC σ).map (·.eval ρ) := by
  simp [linkValsC, linkVals, linkExprsC, linkExprs, compactSt_eq, logVals, extVals, List.map_flatMap,
    Function.comp_def]

/-- Where a value of a plan comes from: an expression the receiver evaluates on the input
(`keepE`: a constant, an input byte or read), a sysvar word, or the value of `e` in instance `k`. -/
inductive Src where
  | inp (e : E)
  | pre (i : Nat)
  | out (k : Nat) (e : E)

def varOf : E → Option Nat
  | .var i => some i
  | _ => none

theorem varOf_some {e : E} {i : Nat} (h : varOf e = some i) : e = .var i := by
  cases e <;> simp [varOf] at h; rw [h]

/-- Where the value of `e`, an expression of the instance after the instances whose link
expressions are `h` (nearest first), comes from. `b`: the sysvar words. -/
def srcOf (b : Nat) : List (List E) → E → Src
  | [], e =>
    if keepE e then .inp e else
    match varOf e with
    | some i => if i < b then .pre i else .out 0 e
    | none => .out 0 e
  | L :: h, e =>
    if keepE e then .inp e else
    match varOf e with
    | some i => if i < b then .pre i else
      match L[i - b]? with
      | some e' => srcOf b h e'
      | none => .out (h.length + 1) e
    | none => .out (h.length + 1) e

/-- `ρ` is the environment of the instance after `h` (nearest first: each instance's environment
and the state it stopped in): the sysvar words, the link words, the instance's own words. -/
def Hist (pre : List UInt64) : List (Env × St) → Env → Prop
  | [], ρ => ∃ x, ρ.vars = pre ++ x
  | (ρ', t) :: h, ρ => (∃ x, ρ = { ρ' with vars := pre ++ linkValsC ρ' t ++ x }) ∧ Hist pre h ρ'

theorem Hist.vars {pre : List UInt64} : ∀ {h : List (Env × St)} {ρ : Env}, Hist pre h ρ →
    ∃ x, ρ.vars = pre ++ x
  | [], _, h => h
  | (ρ', t) :: _, _, ⟨⟨x, hx⟩, _⟩ => ⟨linkValsC ρ' t ++ x, by simp [hx]⟩

theorem getD_pre {pre x : List UInt64} {i : Nat} (h : i < pre.length) :
    (pre ++ x).getD i 0 = pre.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- The source holds the value. `envs`: the environments of the instances, nearest first. -/
def SrcSpec (pre : List UInt64) (envs : List Env) (v : UInt64) (ρ : Env) : Src → Prop
  | .inp e => keepE e = true ∧ e.eval ρ = v
  | .pre i => pre.getD i 0 = v
  | .out k e => ∃ ρ', envs.reverse[k]? = some ρ' ∧ e.eval ρ' = v

theorem reverse_head {α : Type} (a : α) (l : List α) : (a :: l).reverse[l.length]? = some a := by
  simp

theorem reverse_mono {α : Type} (a : α) (l : List α) {k : Nat} {x : α} (h : l.reverse[k]? = some x) :
    (a :: l).reverse[k]? = some x := by
  have hk : k < l.reverse.length := by
    rcases Nat.lt_or_ge k l.reverse.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h
  rw [List.reverse_cons, List.getElem?_append_left hk, h]

/-- **`srcOf` names the instance that computed a value**: under the environments a plan gives its
instances (`Hist`), the expression it returns has, where it says, the value of `e`. -/
theorem srcOf_spec (pre : List UInt64) : ∀ (h : List (Env × St)) (ρ : Env) (e : E), Hist pre h ρ →
    SrcSpec pre (ρ :: h.map (·.1)) (e.eval ρ) ρ (srcOf pre.length (h.map fun x => linkExprsC x.2) e)
  | [], ρ, e, hh => by
    simp only [List.map_nil, srcOf]
    split
    · exact ⟨by assumption, rfl⟩
    · split
      · rename_i i hv
        cases varOf_some hv
        split
        · obtain ⟨x, hx⟩ := hh
          simp only [SrcSpec, E.eval, hx]
          exact (getD_pre (by assumption)).symm
        · exact ⟨ρ, by simp, rfl⟩
      · exact ⟨ρ, by simp, rfl⟩
  | (ρ', t) :: h, ρ, e, hh => by
    have hself : (ρ :: ((ρ', t) :: h).map (·.1)).reverse[(h.map fun x => linkExprsC x.2).length + 1]? = some ρ := by
      simp
    simp only [List.map_cons, srcOf]
    split
    · exact ⟨by assumption, rfl⟩
    · split
      · rename_i i hv
        cases varOf_some hv
        split
        · obtain ⟨x, hx⟩ := hh.vars
          simp only [SrcSpec, E.eval, hx]
          exact (getD_pre (by assumption)).symm
        · rename_i hb
          split
          · rename_i e' he
            obtain ⟨⟨x, hx⟩, hh'⟩ := hh
            have ih := srcOf_spec pre h ρ' e' hh'
            have hval : e'.eval ρ' = (E.var i).eval ρ := by
              have hl : i - pre.length < (linkValsC ρ' t).length := by
                rw [linkValsC_eq, List.length_map]
                exact (List.getElem?_eq_some_iff.1 he).1
              simp only [hx, E.eval]
              rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega),
                List.getElem?_append_left hl, linkValsC_eq, List.getElem?_map, he]
              rfl
            rw [← hval]
            have hin : ρ.input = ρ'.input := by rw [hx]
            revert ih
            cases srcOf pre.length (h.map fun x => linkExprsC x.2) e' with
            | inp e1 => exact fun ⟨h1, h2⟩ => ⟨h1, by rw [keepE_eval hin h1, h2]⟩
            | pre i => exact fun h1 => h1
            | out k e1 => exact fun ⟨r, h1, h2⟩ => ⟨r, reverse_mono _ _ h1, h2⟩
          · exact ⟨ρ, hself, rfl⟩
      · exact ⟨ρ, hself, rfl⟩

/-- The variables of the instance after `h` that are its own call records' words start here. -/
def ownBase (b : Nat) : List (List E) → Nat
  | [] => b
  | L :: _ => b + L.length

theorem srcOf_le (b : Nat) : ∀ (h : List (List E)) (e : E) {k : Nat} {e' : E},
    srcOf b h e = .out k e' → k ≤ h.length
  | [], e, k, e', hs => by
    unfold srcOf at hs
    split at hs
    · cases hs
    · split at hs
      · split at hs <;> cases hs; simp
      · cases hs; simp
  | L :: h, e, k, e', hs => by
    unfold srcOf at hs
    split at hs
    · cases hs
    · split at hs
      · split at hs
        · cases hs
        · split at hs
          · have := srcOf_le b h _ hs; simp; omega
          · cases hs; simp
      · cases hs; simp

/-- A variable whose source is its own instance is a call record's word. -/
theorem srcOf_own (b : Nat) : ∀ (h : List (List E)) {i : Nat} {e' : E},
    srcOf b h (.var i) = .out h.length e' → ownBase b h ≤ i
  | [], i, e', hs => by
    simp only [srcOf, keepE, varOf, Bool.false_eq_true, ite_false] at hs
    split at hs
    · cases hs
    · simp only [ownBase]; omega
  | L :: h, i, e', hs => by
    simp only [srcOf, keepE, varOf, Bool.false_eq_true, ite_false] at hs
    split at hs
    · cases hs
    · split at hs
      · have := srcOf_le b h _ hs; simp at this; omega
      · rename_i hn
        have := List.getElem?_eq_none_iff.1 hn
        simp only [ownBase]; omega

/-! ## The instances' circuits and their links -/

/-- What a run leaves, as expressions of its last instance's final state: register 0, then the
value of each store into the first input region and each store into a further one, the logs
compacted. -/
def finalExprs (t : St) : List E :=
  t.regs[0]! :: ((compactSt t).input.map (·.2.2) ++ (compactSt t).ext.map (·.2.2.2))

def needOf : Src → Option (Nat × E)
  | .out k e => some (k, e)
  | _ => none

/-- The specs of the instances `(segment, link expressions)`, last first, given what later
instances and the run's result need of them (`needs`: an instance and an expression of it). -/
def planSpecsRev (b : Nat) (ver : Version) : List (Seg × List E) → List (Nat × E) → List PathSpec
  | [], _ => []
  | (s, _) :: r, needs =>
    let outs := (needs.filterMap fun (k, e) => if k = r.length then some e else none).foldl addU []
    let P : PathSpec := { ver, conds := pruneConds s.conds, outs }
    P :: planSpecsRev b ver r (needs ++ P.atoms.filterMap fun a => needOf (srcOf b (r.map (·.2)) a))

/-- **Each instance's circuit**: its conditions (`pruneConds`) and, as outputs, exactly the
expressions the later instances' circuits and the run's result take from it. -/
def planSpecs (b : Nat) (ver : Version) (segs : List Seg) : List PathSpec :=
  let rs := (segs.map fun s => (s, linkExprsC s.out.st)).reverse
  let needs := match rs with
    | [] => []
    | (s, _) :: r => (finalExprs s.out.st).filterMap fun e => needOf (srcOf b (r.map (·.2)) e)
  (planSpecsRev b ver rs needs).reverse

/-- What a public word of an instance must equal: the value of `e` on the input, sysvar word `i`,
public word `p` of instance `k`, or the instance's own word for its variable `i` (a call record's
word: only the instance's own uses of it agree). -/
inductive Link where
  | input (e : E)
  | sysvar (i : Nat)
  | out (k p : Nat)
  | own (i : Nat)
  deriving DecidableEq, Repr

/-- The public word holding the published output `e` of `P`'s circuit: the outputs follow the
atoms. -/
def outPos (P : PathSpec) (e : E) : Option Nat :=
  ((published P.outs).idxOf? e).map (P.atoms.length + ·)

/-- The link to a source, `Ps` the specs of the instances so far, nearest first. -/
def linkOut (Ps : List PathSpec) : Src → Option Link
  | .inp e => some (.input e)
  | .pre i => some (.sysvar i)
  | .out k e => match Ps.reverse[k]? with
    | some P => (outPos P e).map (.out k)
    | none => none

/-- The link of an atom `e` of the instance after `h`. -/
def atomLink (b : Nat) (h : List (List E)) (Ps : List PathSpec) (e : E) : Option Link :=
  match srcOf b h e with
  | .out k e' => if k = h.length then (varOf e).map .own else linkOut Ps (.out k e')
  | s => linkOut Ps s

/-- **The link file**: for the instances of a plan with their specs, per instance the link of
each atom (its first public words, in order), then the link of each value of the run's result
(`finalExprs`). Defined when the specs assert the instances' conditions and publish every word a
later one takes. -/
def planLinks (b : Nat) (ver : Version) : List (List E) → List PathSpec → List (Seg × PathSpec) →
    Option (List (List Link) × List Link)
  | _, _, [] => none
  | h, Ps, (s, P) :: r =>
    if P.conds = pruneConds s.conds ∧ P.ver = ver then
      match allSome (atomLink b h Ps) P.atoms with
      | none => none
      | some L => match r with
        | [] => (allSome (fun e => linkOut (P :: Ps) (srcOf b h e)) (finalExprs s.out.st)).map fun F => ([L], F)
        | q :: r' => (planLinks b ver (linkExprsC s.out.st :: h) (P :: Ps) (q :: r')).map fun (R, F) => (L :: R, F)
    else none

/-! ## What the receiver compares -/

/-- The word an own-word link `i` of an instance with links `L` names: the public word of the first
atom that is variable `i`. -/
def ownWord (L : List Link) (pub : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  pub.getD (L.idxOf (.own i)) 0#64

/-- The value a link names. `ρ0` holds the input, `pre` the sysvar words, `pub k` instance `k`'s
public words, `own` the instance's own words. -/
def Link.val (pre : List UInt64) (ρ0 : Env) (pub : Nat → List (BitVec 64)) (own : Nat → BitVec 64) :
    Link → BitVec 64
  | .input e => (e.eval ρ0).toBitVec
  | .sysvar i => (pre.getD i 0).toBitVec
  | .out k p => (pub k).getD p 0#64
  | .own i => own i

/-- **The receiver's comparison**: every atom word of every instance is the word its link names. -/
def LinksHold (pre : List UInt64) (ρ0 : Env) (pub : Nat → List (BitVec 64)) (links : List (List Link)) :
    Prop :=
  ∀ (k : Nat) (L : List Link), links[k]? = some L → ∀ (p : Nat) (l : Link), L[p]? = some l →
    (pub k).getD p 0#64 = l.val pre ρ0 pub (ownWord L (pub k))

/-- Instance `P`'s circuit is satisfied on the public words `pub`. -/
def Proved (P : PathSpec) (pub : List (BitVec 64)) : Prop :=
  ∃ c w, pathCircuit? P = some c ∧ c.Sat pub w

/-- A satisfied lane of the circuit's lane form (`laneForm`, what the emitter writes) whose port
forms evaluate to `pub` and the held word proves the instance (`laneForm_sound`). -/
theorem Proved.of_lane {P : PathSpec} {c : SlabCircuit} (hc : pathCircuit? P = some c)
    {c3 : Dsig.Compiler.SlabCall.Circuit} {forms : List Dsig.Compiler.SlabLinElim.PortForm}
    {kept : Array Nat} (hL : laneForm c = some (c3, forms, kept)) {w f : Nat → BitVec 64}
    (hs : c3.Sat [] w) {pub : List (BitVec 64)} (hp : forms.map (·.eval w f) = pub ++ [1#64]) :
    Proved P pub := by
  obtain ⟨w', hw'⟩ := laneForm_sound hL hs hp
  exact ⟨c, w', hc, hw'⟩

/-! ## The call records' words -/

def ownBound (L : List Link) : Nat :=
  L.foldr (fun l m => match l with | .own i => max (i + 1) m | _ => m) 0

theorem ownBound_lt : ∀ {L : List Link} {i : Nat}, Link.own i ∈ L → i < ownBound L
  | [], _, h => by cases h
  | l :: L, i, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp only [ownBound, List.foldr_cons]; omega
    · have := ownBound_lt h
      cases l <;> simp only [ownBound, List.foldr_cons] at this ⊢ <;> omega

/-- The words of an instance's call records, read from its public words. -/
def ownWords (base : Nat) (L : List Link) (pub : List (BitVec 64)) : List UInt64 :=
  (List.range (ownBound L - base)).map fun q => UInt64.ofBitVec (ownWord L pub (base + q))

/-- Each instance's call-record words (`planOf`'s `xs`), read from the public words. -/
def planWords (b : Nat) (pub : Nat → List (BitVec 64)) : Nat → Nat → List Seg → List (List Link) →
    List (List UInt64)
  | base, k, s :: segs, L :: R =>
    ownWords base L (pub k) :: planWords b pub (b + (linkExprsC s.out.st).length) (k + 1) segs R
  | _, _, _, _ => []

/-! ## Soundness -/

/-- A published output read from the public words, from `OutsHold`. -/
theorem published_hold (ρ : Env) : ∀ (outs : List E) (vs : List (BitVec 64)),
    (∀ k, k < outs.length → (outVals outs vs).getD k 0#64 = ((outs.getD k (.k 0)).eval ρ).toBitVec) →
    ∀ j e, (published outs)[j]? = some e → vs.getD j 0#64 = (e.eval ρ).toBitVec
  | [], _, _, j, e, hj => by simp [published] at hj
  | e0 :: es, vs, h, j, e, hj => by
    cases hc : constOf e0 with
    | some c =>
      have hp : published (e0 :: es) = published es := by simp [published, hc]
      rw [hp] at hj
      refine published_hold ρ es vs (fun k hk => ?_) j e hj
      simpa [outVals, hc] using h (k + 1) (by simpa using hk)
    | none =>
      have hp : published (e0 :: es) = e0 :: published es := by simp [published, hc]
      rw [hp] at hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        have := h 0 (by simp)
        simp only [outVals, hc, List.getD_cons_zero] at this
        cases vs <;> simpa using this
      | succ j =>
        have := published_hold ρ es vs.tail (fun k hk => by
          simpa [outVals, hc] using h (k + 1) (by simpa using hk)) j e (by simpa using hj)
        cases vs <;> simpa using this

/-- Every published word of the instances so far is its expression's value in the instance's
environment (`envs`, `Ps` nearest first). -/
def WordsOk (pub : Nat → List (BitVec 64)) (envs : List Env) (Ps : List PathSpec) : Prop :=
  ∀ k ρ P, envs.reverse[k]? = some ρ → Ps.reverse[k]? = some P → ∀ e p, outPos P e = some p →
    (pub k).getD p 0#64 = (e.eval ρ).toBitVec

theorem WordsOk.cons {pub : Nat → List (BitVec 64)} {envs : List Env} {Ps : List PathSpec} {ρ : Env}
    {P : PathSpec} (h : WordsOk pub envs Ps) (hlen : Ps.length = envs.length)
    (hP : OutsHold (pub envs.length) ρ P) : WordsOk pub (ρ :: envs) (P :: Ps) := by
  intro k ρ' P' hρ' hP' e p hp
  simp only [List.reverse_cons] at hρ' hP'
  rcases Nat.lt_or_ge k envs.length with hk | hk
  · rw [List.getElem?_append_left (by simpa using hk)] at hρ'
    rw [List.getElem?_append_left (by simpa [hlen] using hk)] at hP'
    exact h k ρ' P' hρ' hP' e p hp
  · have hk' : k = envs.length := by
      have := (List.getElem?_eq_some_iff.1 hρ').1
      simp at this; omega
    subst hk'
    rw [List.getElem?_append_right (by simp)] at hρ'
    rw [List.getElem?_append_right (by simp [hlen])] at hP'
    simp only [List.length_reverse, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hρ'
    simp only [List.length_reverse, hlen, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hP'
    subst hρ'; subst hP'
    unfold outPos at hp
    cases hi : (published P.outs).idxOf? e with
    | none => rw [hi] at hp; cases hp
    | some j =>
      rw [hi] at hp
      cases hp
      have hj : (published P.outs)[j]? = some e := by
        rw [List.idxOf?_eq_some_iff] at hi
        obtain ⟨h1, h2, -⟩ := hi
        rw [List.getElem?_eq_getElem h1, h2]
      have := published_hold ρ P.outs ((pub envs.length).drop P.atoms.length) hP j e hj
      rw [← this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A link to a source holds the value. -/
theorem linkOut_val {pre : List UInt64} {ρ0 ρ : Env} {pub : Nat → List (BitVec 64)} {envs : List Env}
    {Ps : List PathSpec} (hin : ρ.input = ρ0.input) (hO : WordsOk pub envs Ps) (own : Nat → BitVec 64)
    {v : UInt64} {s : Src} (hs : SrcSpec pre envs v ρ s) {l : Link} (hl : linkOut Ps s = some l) :
    l.val pre ρ0 pub own = v.toBitVec := by
  cases s with
  | inp e =>
    cases hl
    obtain ⟨h1, h2⟩ := hs
    simp only [Link.val]
    rw [← h2, keepE_eval hin h1]
  | pre i => cases hl; simp only [Link.val]; rw [show pre.getD i 0 = v from hs]
  | out k e =>
    obtain ⟨ρ', h1, h2⟩ := hs
    simp only [linkOut] at hl
    split at hl
    · rename_i P hP
      cases hp : outPos P e with
      | none => rw [hp] at hl; cases hl
      | some p =>
        rw [hp] at hl
        cases hl
        simp only [Link.val]
        rw [hO k ρ' P h1 hP e p hp, h2]
    · cases hl

/-- **What the comparison and the circuits give, instance by instance**: the induction behind
`planLinks_sound`, for the instances after `h`, whose entry environment before its own words is
`ρ`. -/
theorem planLinks_run {pre : List UInt64} {ρ0 : Env} {pub : Nat → List (BitVec 64)} {ver : Version} :
    ∀ (todo : List (Seg × PathSpec)) (h : List (Env × St)) (Ps : List PathSpec) (ρ : Env)
      (R : List (List Link)) (F : List Link),
      Ps.length = h.length → (∀ x, Hist pre h (withWords ρ x)) →
      ρ.vars.length = ownBase pre.length (h.map fun x => linkExprsC x.2) →
      ρ.input = ρ0.input → ρ.crypto = ρ0.crypto → ρ.ver = ver → WordsOk pub (h.map (·.1)) Ps →
      planLinks pre.length ver (h.map fun x => linkExprsC x.2) Ps todo = some (R, F) →
      (∀ j P, (todo.map (·.2))[j]? = some P →
        Proved P (pub (h.length + j)) ∧ ReqsHold ρ0.crypto (pub (h.length + j)) P) →
      (∀ j L, R[j]? = some L → ∀ p l, L[p]? = some l →
        (pub (h.length + j)).getD p 0#64 = l.val pre ρ0 pub (ownWord L (pub (h.length + j)))) →
      ∃ insts, insts = planOf pre ρ (todo.map (·.1))
          (planWords pre.length pub ρ.vars.length h.length (todo.map (·.1)) R) ∧
        (∀ J ∈ insts, ∀ c ∈ J.conds, c.holds J.ρ) ∧
        ∃ J, insts.getLast? = some J ∧
          (∃ z, (todo.map (·.1)).getLast? = some z ∧ J.out = z.out) ∧ J.ρ.input = ρ0.input ∧
          (finalExprs J.out.st).map (fun e => (e.eval J.ρ).toBitVec) =
            F.map (Link.val pre ρ0 pub fun _ => 0#64)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, hl, _, _ => by cases hl
  | (s, P) :: r, h, Ps, ρ, R, F, hlen, hH, hbase, hin, hcr, hver, hO, hl, hsat, hR => by
    unfold planLinks at hl
    split at hl
    · rename_i hcv
      obtain ⟨hPc, hPv⟩ := hcv
      cases hA : allSome (atomLink pre.length (h.map fun x => linkExprsC x.2) Ps) P.atoms with
      | none => rw [hA] at hl; cases hl
      | some L =>
        rw [hA] at hl
        dsimp only at hl
        obtain ⟨hLlen, hLget⟩ := allSome_get hA
        obtain ⟨R', hR'⟩ : ∃ R', R = L :: R' := by
          split at hl
          · obtain ⟨_, _, h2⟩ := Option.map_eq_some_iff.1 hl
            cases h2; exact ⟨_, rfl⟩
          · obtain ⟨_, _, h2⟩ := Option.map_eq_some_iff.1 hl
            cases h2; exact ⟨_, rfl⟩
        subst hR'
        let k := h.length
        let ρk := withWords ρ (ownWords ρ.vars.length L (pub k))
        have hHk : Hist pre h ρk := hH _
        have hOk : WordsOk pub (ρk :: h.map (·.1)) Ps := by
          intro k' ρ' P' hρ' hP' e p hp
          have hk' : k' < (h.map (·.1)).length := by
            have := (List.getElem?_eq_some_iff.1 hP').1
            simpa [hlen] using this
          rw [List.reverse_cons, List.getElem?_append_left (by simpa using hk')] at hρ'
          exact hO k' ρ' P' hρ' hP' e p hp
        -- every atom word is its atom's value
        have hatoms : AtomsHold (pub k) ρk P.atoms := by
          intro p hp
          have he : P.atoms[p]? = some P.atoms[p] := List.getElem?_eq_getElem hp
          obtain ⟨l, hlp, hal⟩ := hLget p _ he
          have hw := hR 0 L rfl p l hlp
          rw [Nat.add_zero] at hw
          rw [show (pub k).getD p 0#64 = _ from hw, List.getD_eq_getElem?_getD, he, Option.getD_some]
          have hs := srcOf_spec pre h ρk P.atoms[p] hHk
          unfold atomLink at hal
          cases hsrc : srcOf pre.length (h.map fun x => linkExprsC x.2) P.atoms[p] with
          | inp e' => rw [hsrc] at hal hs; exact linkOut_val (ρ := ρk) hin hOk _ hs hal
          | pre i => rw [hsrc] at hal hs; exact linkOut_val (ρ := ρk) hin hOk _ hs hal
          | out k' e' =>
            rw [hsrc] at hal hs
            dsimp only at hal
            split at hal
            · rename_i hk'
              cases hv : varOf P.atoms[p] with
              | none => rw [hv] at hal; cases hal
              | some i =>
                rw [hv] at hal
                cases hal
                have hvar := varOf_some hv
                rw [hvar, hk'] at hsrc
                have hge := srcOf_own _ _ hsrc
                rw [← hbase] at hge
                have hlt := ownBound_lt (List.mem_of_getElem? hlp)
                rw [hvar]
                simp only [Link.val, E.eval, ρk, withWords]
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, ownWords,
                  List.getElem?_map, List.getElem?_range (by omega)]
                simp only [Option.map_some, Option.getD_some]
                rw [show ρ.vars.length + (i - ρ.vars.length) = i by omega]
            · exact linkOut_val (ρ := ρk) hin hOk _ hs hal
        obtain ⟨⟨c, w, hc, hsatw⟩, hreq⟩ := hsat 0 P rfl
        rw [Nat.add_zero] at hsatw hreq
        obtain ⟨hconds, houts⟩ := pathCircuit_sound hc hsatw ρk (by rw [hPv]; exact hver) hatoms
          (by rw [show ρk.crypto = ρ0.crypto from hcr]; exact hreq)
        have hholds : ∀ c ∈ s.conds, c.holds ρk := by
          rw [hPc] at hconds
          exact pruneConds_holds hconds
        have hO' : WordsOk pub (ρk :: h.map (·.1)) (P :: Ps) :=
          hO.cons (by simpa using hlen) (by simpa using houts)
        cases r with
        | nil =>
          obtain ⟨F', hF, h2⟩ := Option.map_eq_some_iff.1 hl
          cases h2
          refine ⟨_, rfl, fun J hJ => ?_, ?_⟩
          · simp only [List.map_cons, List.map_nil, planWords, planOf, List.mem_singleton] at hJ
            subst hJ
            exact hholds
          · refine ⟨⟨s.σ, ρk, s.d.stop, s.d.n, s.d.hints, s.out, s.conds⟩, rfl, ⟨s, rfl, rfl⟩, hin, ?_⟩
            obtain ⟨hFlen, hFget⟩ := allSome_get hF
            apply List.ext_getElem?
            intro i
            simp only [List.getElem?_map]
            cases hi : (finalExprs s.out.st)[i]? with
            | none =>
              rw [show F[i]? = none by
                rw [List.getElem?_eq_none_iff, hFlen]; exact List.getElem?_eq_none_iff.1 hi]
              rfl
            | some e =>
              obtain ⟨l, h1, h2⟩ := hFget i e hi
              rw [h1]
              simp only [Option.map_some, Option.some.injEq]
              exact (linkOut_val (ρ := ρk) hin hO' _ (srcOf_spec pre h ρk e hHk) h2).symm
        | cons q r' =>
          obtain ⟨⟨R1, F1⟩, hrec, h2⟩ := Option.map_eq_some_iff.1 hl
          cases h2
          have hvars : (nextEnv pre ρk s.out.st).vars.length =
              ownBase pre.length (((ρk, s.out.st) :: h).map fun x => linkExprsC x.2) := by
            simp [nextEnv, linkValsC_eq, ownBase]
          obtain ⟨insts, hi, h1, J, hJ, ⟨z, hz, hJz⟩, h3⟩ := planLinks_run (pre := pre) (ρ0 := ρ0) (pub := pub) (ver := ver)
            (q :: r') ((ρk, s.out.st) :: h) (P :: Ps) (nextEnv pre ρk s.out.st) R1 _
            (by simp [hlen]) (fun x => ⟨⟨x, rfl⟩, hHk⟩) hvars hin hcr hver hO' hrec
            (fun j P' hj => by
              have := hsat (j + 1) P' (by simpa using hj)
              rwa [show h.length + (j + 1) = ((ρk, s.out.st) :: h).length + j by simp; omega] at this)
            (fun j L' hj p l hp => by
              have := hR (j + 1) L' (by simpa using hj) p l hp
              rwa [show h.length + (j + 1) = ((ρk, s.out.st) :: h).length + j by simp; omega] at this)
          have hplan : planOf pre ρ (((s, P) :: q :: r').map (·.1))
              (planWords pre.length pub ρ.vars.length h.length (((s, P) :: q :: r').map (·.1)) (L :: R1)) =
              ⟨s.σ, ρk, s.d.stop, s.d.n, s.d.hints, s.out, s.conds⟩ :: insts := by
            rw [hi, hvars]
            rfl
          refine ⟨_, hplan.symm, fun J' hJ' => ?_, J, ?_, ⟨z, ?_, hJz⟩, h3⟩
          · rcases List.mem_cons.1 hJ' with rfl | hJ'
            · exact hholds
            · exact h1 J' hJ'
          · rw [List.getLast?_cons, hJ]; rfl
          · rw [List.map_cons, List.getLast?_cons, hz]; rfl
    · cases hl

/-- **The comparison of the listed words is the plan's wiring.** For the segments `segs` of a
plan (`chain`), circuits `specs` and the link file `(links, finals)` that `planLinks` computed for
them (`hlinks`), and per instance public words `pub k` on which its circuit is satisfied (`hproved`;
`Proved.of_lane` from a lane of its lane form) and its call records' requests are met: when every
atom word is the word its link names (`hwords`), every instance's conditions hold in the environment
`planOf` gives it, its call records' words read from the public words (`planWords`), and the values
`finals` names are the run's result (`finalExprs` of the state the last instance ends in, in the
last instance's environment). -/
theorem planLinks_sound {pre : List UInt64} {ρ0 : Env} {ver : Version} {segs : List Seg}
    {specs : List PathSpec} {links : List (List Link)} {finals : List Link}
    {pub : Nat → List (BitVec 64)} (h0 : ρ0.vars = pre) (hver : ρ0.ver = ver)
    (hlen : specs.length = segs.length)
    (hlinks : planLinks pre.length ver [] [] (segs.zip specs) = some (links, finals))
    (hproved : ∀ (k : Nat) (P : PathSpec), specs[k]? = some P →
      Proved P (pub k) ∧ ReqsHold ρ0.crypto (pub k) P)
    (hwords : LinksHold pre ρ0 pub links) :
    let insts := planOf pre ρ0 segs (planWords pre.length pub pre.length 0 segs links)
    (∀ J ∈ insts, ∀ c ∈ J.conds, c.holds J.ρ) ∧
      ∃ J, insts.getLast? = some J ∧ (∃ z, segs.getLast? = some z ∧ J.out = z.out) ∧
        J.ρ.input = ρ0.input ∧
        (finalExprs J.out.st).map (fun e => (e.eval J.ρ).toBitVec) =
          finals.map (Link.val pre ρ0 pub fun _ => 0#64) := by
  have h1 : (segs.zip specs).map (·.1) = segs := List.map_fst_zip (by omega)
  have h2 : (segs.zip specs).map (·.2) = specs := List.map_snd_zip (by omega)
  obtain ⟨insts, hi, h⟩ := planLinks_run (pre := pre) (ρ0 := ρ0) (pub := pub) (ver := ver) (segs.zip specs)
    [] [] ρ0 links finals rfl (fun x => ⟨x, by simp [withWords, h0]⟩) (by simp [ownBase, h0]) rfl rfl hver
    (fun k ρ P h => by simp at h) hlinks
    (fun j P hj => by rw [h2] at hj; simpa using hproved j P hj)
    (fun j L hj p l hp => by simpa using hwords j L hj p l hp)
  rw [h1, h0] at hi
  rw [h1] at h
  subst hi
  exact h

/-- **The words of the link file agree exactly when the instances are linked and run**: for a
chain that computes (`hchain`), under `planLinks_sound`'s hypotheses, the plan's instances are
`Sym.Linked`, each ran, and its conditions hold: the hypotheses of `Sym.plan_sound` about them. -/
theorem plan_linked {cx : Ctx} {budget : Nat} {ds : List Desc} {σ : St} {pre : List UInt64} {ρ0 : Env}
    {ver : Version} {segs : List Seg} (hchain : chain cx budget pre.length σ ds = .ok segs)
    {specs : List PathSpec} {links : List (List Link)} {finals : List Link}
    {pub : Nat → List (BitVec 64)} (h0 : ρ0.vars = pre) (hver : ρ0.ver = ver)
    (hlen : specs.length = segs.length)
    (hlinks : planLinks pre.length ver [] [] (segs.zip specs) = some (links, finals))
    (hproved : ∀ (k : Nat) (P : PathSpec), specs[k]? = some P →
      Proved P (pub k) ∧ ReqsHold ρ0.crypto (pub k) P)
    (hwords : LinksHold pre ρ0 pub links) :
    let insts := planOf pre ρ0 segs (planWords pre.length pub pre.length 0 segs links)
    Linked cx insts ∧ ∀ J ∈ insts, J.Ok cx budget := by
  obtain ⟨hl, hj⟩ := chain_plan (pre := pre) ds σ ρ0 segs
    (planWords pre.length pub pre.length 0 segs links) hchain
  have hc := (planLinks_sound h0 hver hlen hlinks hproved hwords).1
  exact ⟨hl, fun J hJ => ⟨hj J hJ, hc J hJ⟩⟩

/-! ## The run's result, from the public words -/

/-- The state a run ends in, its unknown values the variables of `finalEnv` in the order of
`finalExprs`. The receiver computes it from the template. -/
def finalSt (t : St) : St :=
  { compactSt t with
    input := absLog 1 (compactSt t).input
    ext := absExt (1 + (compactSt t).input.length) (compactSt t).ext }

/-- The input, and the result words. -/
def finalEnv (ρ0 : Env) (vals : List (BitVec 64)) : Env :=
  { ρ0 with vars := vals.map UInt64.ofBitVec }

/-- **The region bytes a run leaves are functions of the input and the result words.** -/
theorem finalBytes_final (cx : Ctx) (t : St) {ρ ρ0 : Env} (hin : ρ.input = ρ0.input)
    {vals : List (BitVec 64)} (hv : (finalExprs t).map (fun e => (e.eval ρ).toBitVec) = vals) (n i : Nat) :
    finalBytes cx t ρ n i = finalBytes cx (finalSt t) (finalEnv ρ0 vals) n i := by
  have hvars : (finalEnv ρ0 vals).vars = (t.regs[0]!).eval ρ ::
      (logVals ρ (compactSt t).input ++ extVals ρ (compactSt t).ext) := by
    subst hv
    simp [finalEnv, finalExprs, logVals, extVals, Function.comp_def]
  have hin' : (finalEnv ρ0 vals).input = ρ.input := hin.symm
  have hI : ∀ m, m < (compactSt t).input.length →
      (finalEnv ρ0 vals).vars.getD (1 + m) 0 = (logVals ρ (compactSt t).input).getD m 0 := by
    intro m hm
    rw [hvars, Nat.add_comm, List.getD_cons_succ, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa [logVals] using hm), ← List.getD_eq_getElem?_getD]
  have hX : ∀ m, m < (compactSt t).ext.length →
      (finalEnv ρ0 vals).vars.getD (1 + (compactSt t).input.length + m) 0 =
        (extVals ρ (compactSt t).ext).getD m 0 := by
    intro m hm
    rw [hvars, show 1 + (compactSt t).input.length + m = ((compactSt t).input.length + m) + 1 by omega,
      List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [logVals]),
      ← List.getD_eq_getElem?_getD]
    simp [logVals]
  have ge : ∀ {x y : Option E} {d : E}, keepE d = true →
      x.map (·.eval (finalEnv ρ0 vals)) = y.map (·.eval ρ) →
      ((x.getD d).eval (finalEnv ρ0 vals)).toUInt8 = ((y.getD d).eval ρ).toUInt8 := by
    intro x y d hd h
    cases x <;> cases y <;> simp_all [keepE_eval hin' hd]
  have inp : ∀ (τ : St) j, τ.cell cx .input j = (Log.byteAt τ.input j).getD (inputByte cx j) := by
    intro τ j
    simp only [St.cell, inputByte]
    cases Log.byteAt τ.input j <;> rfl
  have kin : ∀ j, keepE (inputByte cx j) = true := by
    intro j; unfold inputByte; split <;> rfl
  have hc : ∀ r j, t.cell cx r j = (compactSt t).cell cx r j := by
    intro r j; rw [compactSt_eq, St.compact_cell]
  unfold finalBytes
  congr 2
  funext j
  rw [hc]
  unfold rgnAt
  split
  · rw [inp, inp]
    exact (ge (kin j) (absLog_byteAt hin' j (compactSt t).input 1 hI)).symm
  · exact (ge (kin _) (absExt_byteAt hin' (i - 1) j (compactSt t).ext _ hX)).symm

set_option maxHeartbeats 1000000 in
/-- **A plan proved instance by instance is `Svm.bpfExecute` of the instruction.** For descriptions
whose plan is `Svm.bpfExecute` (`hexec`, a generated plan's `plan_bpfExecute`), circuits and link
file of its chain (`hlinks`), public words on which every instance's circuit is satisfied
(`hproved`), and the receiver's comparison of those words with each other, the instruction's
aligned buffer and the bank's sysvar words (`hwords`): `Svm.bpfExecute` returns register 0, the
region bytes and the units that the template and the result words give.

Who discharges the hypotheses: `hchain`, `hlinks`, `hlen`, the receiver, once per template (they read
no value); `hproved`, the instances' proofs (`Proved.of_lane`); `hwords`, the receiver on the published
words, or a wiring of the proofs' tables; the rest as in `bpfExecute_of_mappedChain`. -/
theorem bpfExecute_of_planLanes {ds : List Desc} {budget : Nat} (hexec : PlanExecutes ds budget)
    (invoke : Svm.Invoker) (env : Svm.ExecEnv) {elf : ByteArray}
    (rc : RuntimeCertificate env.features elf) (slots : rc.prog.insns.size = rc.prog.numSlots)
    {sh : RunShape} {known : List (Nat × UInt8)} {segs : List Seg}
    (hchain : chain (liftCtx rc.image rc.prog sh known) budget (slotWords (tableOf env.sysvars)).length
      (runSt rc.prog sh []) ds = .ok segs)
    {S : Shape} {W : Nat → Bool} (htpl : sh.regions = S.mapped W) (hok : sh.ok S.size = true)
    (hknownS : known = S.known) (hregs : sh.regs = entryRegs (r2Of env.features S))
    (hstack : sh.stack ≤ Svm.stackMax) (hheap : sh.heap ≤ env.heapSize)
    (fm : Mapped env.features)
    (hco : env.sysvars.Coherent) (hgs : env.features.active .get_sysvar_syscall_enabled = true)
    {t : Svm.TxnCtx} {instr : Svm.InstrInfo} {pk : Svm.Pubkey} (htop : t.stackHeight = 1)
    (count : instr.accounts.size ≤ Svm.maxInstrAccounts) (prog : t.programKey? instr = some pk)
    (res : Resolves t instr)
    (hS : Shape.of (.ofFeatures env.features) t instr = S)
    (hW : ∀ k, k < instr.accounts.size → canChange t instr k = W k)
    (hcache : ∀ sh ∈ slotSysvars, ∃ d, env.sysvars.byId sh.id = some d ∧ d.size = sh.size)
    {sr : Svm.Serialized}
    (hser : Svm.serializeParameters (.ofFeatures env.features) t instr false = .ok sr)
    (cu : Nat) (hcu : cu < 2 ^ 63) (heapMax : env.heapSize ≤ Svm.heapMax)
    (hbud : Svm.heapCost env.heapSize + budget ≤ cu)
    {specs : List PathSpec} {links : List (List Link)} {finals : List Link}
    (hlen : specs.length = segs.length)
    (hlinks : planLinks (slotWords (tableOf env.sysvars)).length rc.prog.version [] [] (segs.zip specs) =
      some (links, finals))
    {pub : Nat → List (BitVec 64)}
    (hproved : ∀ (k : Nat) (P : PathSpec), specs[k]? = some P →
      Proved P (pub k) ∧ ReqsHold svmCrypto (pub k) P)
    (hwords : LinksHold (slotWords (tableOf env.sysvars))
      (spaceEnv rc.prog (legacyBuf (.ofFeatures env.features) t instr pk) (slotWords (tableOf env.sysvars)))
      pub links) :
    let ρ0 := spaceEnv rc.prog (legacyBuf (.ofFeatures env.features) t instr pk) (slotWords (tableOf env.sysvars))
    let vals := finals.map (Link.val (slotWords (tableOf env.sysvars)) ρ0 pub fun _ => 0#64)
    ∃ z, segs.getLast? = some z ∧
      Svm.bpfExecute invoke env t instr cu ⟨rc.loaded, rc.loaded.toProgram env.features⟩ false =
        spaceReturn (.ofFeatures env.features) sr t instr (sr.inputRegions t instr)
          (fun i => finalBytes (liftCtx rc.image rc.prog sh known) (finalSt z.out.st) (finalEnv ρ0 vals)
            (sh.regions[i]!).size i)
          (UInt64.ofBitVec (vals.headD 0#64))
          (cu - Svm.heapCost env.heapSize - z.out.st.used) := by
  intro ρ0 vals
  obtain ⟨hconds, J, hJ, ⟨z, hz, hJz⟩, hin, hres⟩ := planLinks_sound (ρ0 := ρ0)
    (pre := slotWords (tableOf env.sysvars)) rfl rfl hlen hlinks hproved hwords
  refine ⟨z, hz, ?_⟩
  cases hp : planOf (slotWords (tableOf env.sysvars)) ρ0 segs
      (planWords (slotWords (tableOf env.sysvars)).length pub (slotWords (tableOf env.sysvars)).length 0 segs
        links) with
  | nil => rw [hp] at hJ; cases hJ
  | cons I rest =>
    have h := hexec invoke env rc slots hchain htpl hok hknownS hregs hstack hheap fm hco hgs htop count prog
      res hS hW hcache hconds hser hp cu hcu heapMax hbud
    have hlast : planLast I rest = J := by
      rw [hp, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hJ
      exact Option.some.inj hJ
    rw [hlast, hJz] at h
    rw [hJz] at hres
    rw [h]
    have h0 : ((z.out.st.regs[0]!).eval J.ρ) = UInt64.ofBitVec (vals.headD 0#64) := by
      show _ = UInt64.ofBitVec ((finals.map _).headD 0#64)
      rw [← hres]
      simp [finalExprs]
    rw [h0]
    congr 1
    funext i
    exact finalBytes_final _ _ hin hres _ _

/-! ## The link file -/

/-- A link as three words: a constant (0, the value), an input read (1, offset, bytes, little
endian), a sysvar word (2, index), public word `p` of instance `k` (3, `k`, `p`), an own word (4,
variable). `none` for an input expression that is not an atom. -/
def Link.words : Link → Option (List UInt64)
  | .input (.k v) => some [0, v, 0]
  | .input (.byte j) => some [1, j.toUInt64, 1]
  | .input (.rd w o) => some [1, o.toUInt64, w.bytes]
  | .input _ => none
  | .sysvar i => some [2, i.toUInt64, 0]
  | .out k p => some [3, k.toUInt64, p.toUInt64]
  | .own i => some [4, i.toUInt64, 0]

/-- Where each value of `finalExprs t` goes: register 0 (`2^64 - 1`), then each store's input
region, offset and bytes. -/
def finalPlaces (t : St) : List (List UInt64) :=
  [0 - 1, 0, 0] ::
    ((compactSt t).input.map (fun x => [0, x.1.toUInt64, x.2.1.bytes]) ++
      (compactSt t).ext.map (fun x => [(x.1 + 1).toUInt64, x.2.1.toUInt64, x.2.2.1.bytes]))

/-- The link file as words: the instances, the sysvar words and the result values counted; per
instance its atom count and each atom's link; per result value its place and its link. -/
def linkFile (b : Nat) (t : St) (links : List (List Link)) (finals : List Link) : Option (List UInt64) := do
  let L ← allSome (fun L => (allSome Link.words L).map fun ws => L.length.toUInt64 :: ws.flatten) links
  let F ← allSome Link.words finals
  return [links.length.toUInt64, b.toUInt64, finals.length.toUInt64] ++ L.flatten ++
    ((finalPlaces t).zipWith (· ++ ·) F).flatten

end SolanaLift.Path
