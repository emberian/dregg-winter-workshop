import PanZk.Compile.Tooth

/-! # A descriptor-tamper tooth for `emitted_sound`

`emitted_sound` (`Artifact.lean`) says that a descriptor `d` decoded from the bytes of a built
artifact is the compiled one, `d = compileDescriptor (layoutOf base sIn) p`, and that every
witness satisfying `d` for a statement gives the crepLang run. It proves the second from the
first, through `recognized_sound` and `compile_sound`, which speak only of `compileDescriptor`.
This file shows that the soundness conclusion does not hold for descriptors in general: one that
differs from the compiled descriptor only by missing its two public-row gates accepts the honest
witness for every claimed final state, including a false one. A verifier that accepted any
descriptor, rather than the bytes whose pin matches the compiled one, would therefore accept false
claims. The theorems here are about `Sat` alone; they do not mention bytes, decoding or pins.

* `exprReads`, `Reads`: the column names a descriptor's gates, pulls, buses and bounds evaluate.
* `sat_pub_congr`: `Sat d pub w` depends on `pub` only at the columns `d` reads.
* `sat_mono`: dropping gates, pulls, buses or bounds keeps an assignment satisfying.
* `dropPubGates`: the gates that read the public columns `plo` or `phi` removed;
  `dropPubGates_compiled` says that on a compiled descriptor these are exactly `gPubLo` and
  `gPubHi`, and `dropPubGates_compiled_reads` that what is left reads neither column.
* `dropPubGates_accepts_any`: the honest witness satisfies the mutant for every claimed output.
* `tooth_emitted_descriptor_tamper`: for `x0 := 5` from `x0 = 0`, the mutant accepts the claim
  `x0 = 6`, which the compiled descriptor rejects for every witness. -/

namespace PanZk.Compile

open PanZk.Pancake
open Dsig.Piop
open Dsig.Ir
open Dsig.Compiler.PanCatenaWeld
open Dsig.Compiler.RegionDescriptor

set_option autoImplicit false

/-! ## The columns a descriptor reads -/

mutual
/-- Whether an expression evaluates the column `c`. -/
def exprReads (c : String) : EmitExpr → Bool
  | .col n => n == c
  | .const _ => false
  | .add xs => exprsRead c xs
  | .mul xs => exprsRead c xs
  | .sub a b => exprReads c a || exprReads c b
  | .neg a => exprReads c a
  | .pow a _ => exprReads c a

/-- Whether some expression of a list evaluates the column `c`. -/
def exprsRead (c : String) : List EmitExpr → Bool
  | [] => false
  | e :: es => exprReads c e || exprsRead c es
end

/-- Whether a pull evaluates the column `c`: in its selector, its tuples or its multiplicity. -/
def pullReads (c : String) (p : EmitLogUpPull) : Bool :=
  p.sources.any (fun s => exprReads c s.selector || exprsRead c s.tuple) || exprsRead c p.targetTuple ||
    p.multiplicity == c

/-- Whether a memory-bus term evaluates the column `c`. -/
def termReads (c : String) (tm : EmitLinMemTerm) : Bool :=
  exprReads c tm.multiplicity || exprsRead c tm.tuple

/-- Whether a before-bound evaluates the column `c`. -/
def boundReads (c : String) (bb : EmitBeforeBound) : Bool :=
  exprReads c bb.selector || exprReads c bb.lower || exprReads c bb.upper ||
    bb.multiplicity == c || bb.rangeColumn == c

/-- Whether some constraint of `d` that `Sat` checks evaluates the column `c`. -/
def Reads (d : CanonicalDescriptor) (c : String) : Bool :=
  d.polyGates.any (fun g => exprReads c g.expr) || d.logupPulls.any (pullReads c) ||
    d.linmemBuses.any (fun b => b.terms.any (termReads c)) || d.beforeBounds.any (boundReads c)

mutual
theorem evalEmitExpr_congr {env env' : String → Fp61} :
    ∀ e : EmitExpr, (∀ c, exprReads c e = true → env c = env' c) →
      evalEmitExpr env e = evalEmitExpr env' e
  | .col n, h => by simpa [evalEmitExpr] using h n (by simp [exprReads])
  | .const _, _ => rfl
  | .add xs, h => by
    simp only [evalEmitExpr]
    exact evalEmitAdd_congr xs fun c hc => h c (by simpa [exprReads] using hc)
  | .mul xs, h => by
    simp only [evalEmitExpr]
    exact evalEmitMul_congr xs fun c hc => h c (by simpa [exprReads] using hc)
  | .sub a b, h => by
    simp only [evalEmitExpr]
    rw [evalEmitExpr_congr a fun c hc => h c (by simp [exprReads, hc]),
      evalEmitExpr_congr b fun c hc => h c (by simp [exprReads, hc])]
  | .neg a, h => by
    simp only [evalEmitExpr]
    rw [evalEmitExpr_congr a fun c hc => h c (by simpa [exprReads] using hc)]
  | .pow a _, h => by
    simp only [evalEmitExpr]
    rw [evalEmitExpr_congr a fun c hc => h c (by simpa [exprReads] using hc)]

theorem evalEmitAdd_congr {env env' : String → Fp61} :
    ∀ xs : List EmitExpr, (∀ c, exprsRead c xs = true → env c = env' c) →
      evalEmitAdd env xs = evalEmitAdd env' xs
  | [], _ => rfl
  | e :: es, h => by
    simp only [evalEmitAdd]
    rw [evalEmitExpr_congr e fun c hc => h c (by simp [exprsRead, hc]),
      evalEmitAdd_congr es fun c hc => h c (by simp [exprsRead, hc])]

theorem evalEmitMul_congr {env env' : String → Fp61} :
    ∀ xs : List EmitExpr, (∀ c, exprsRead c xs = true → env c = env' c) →
      evalEmitMul env xs = evalEmitMul env' xs
  | [], _ => rfl
  | e :: es, h => by
    simp only [evalEmitMul]
    rw [evalEmitExpr_congr e fun c hc => h c (by simp [exprsRead, hc]),
      evalEmitMul_congr es fun c hc => h c (by simp [exprsRead, hc])]
end

theorem exprsRead_of_mem {c : String} :
    ∀ {es : List EmitExpr} {e : EmitExpr}, e ∈ es → exprReads c e = true → exprsRead c es = true
  | _ :: _, _, .head _, h => by simp [exprsRead, h]
  | _ :: _, _, .tail _ hm, h => by simp [exprsRead, exprsRead_of_mem hm h]

theorem evalEmitTuple_congr {env env' : String → Fp61} (es : List EmitExpr)
    (h : ∀ c, exprsRead c es = true → env c = env' c) :
    evalEmitTuple env es = evalEmitTuple env' es :=
  List.map_congr_left fun e he => evalEmitExpr_congr e fun c hc => h c (exprsRead_of_mem he hc)

/-- A column lookup reads the public assignment only at the column it names. -/
theorem evalEmitColAt_congr {d : CanonicalDescriptor} {pub pub' : PublicAssign d} {w : WitnessAssign d}
    (t : EmitTable) (r : Nat) (c : String) (h : ∀ tbl row, pub tbl c row = pub' tbl c row) :
    evalEmitColAt pub w t r c = evalEmitColAt pub' w t r c := by
  unfold evalEmitColAt
  split
  · rfl
  · rename_i n hf
    have hn : n = c := by
      have := List.find?_some hf
      simpa [EmitColumn.name] using this
    subst hn
    exact h _ _
  all_goals rfl

/-- The environment of a row, on a set of columns where the two public assignments agree. -/
theorem env_congr {d : CanonicalDescriptor} {pub pub' : PublicAssign d} {w : WitnessAssign d}
    (P : String → Bool) (hag : ∀ c, P c = true → ∀ tbl row, pub tbl c row = pub' tbl c row)
    (t : EmitTable) (r : Nat) :
    ∀ c, P c = true → evalEmitColAt pub w t r c = evalEmitColAt pub' w t r c :=
  fun c hc => evalEmitColAt_congr t r c (hag c hc)

theorem polyGateSat_pub_congr (d : CanonicalDescriptor) (pub pub' : PublicAssign d) (w : WitnessAssign d)
    (g : EmitPolyGate) (hag : ∀ c, exprReads c g.expr = true → ∀ tbl row, pub tbl c row = pub' tbl c row) :
    polyGateSat d pub w g = polyGateSat d pub' w g := by
  unfold polyGateSat
  split
  · rfl
  · rename_i t _
    congr 1
    funext r
    rw [evalEmitExpr_congr g.expr (env_congr _ hag t r)]

theorem logupPullSat_pub_congr (d : CanonicalDescriptor) (pub pub' : PublicAssign d) (w : WitnessAssign d)
    (p : EmitLogUpPull) (hag : ∀ c, pullReads c p = true → ∀ tbl row, pub tbl c row = pub' tbl c row) :
    logupPullSat d pub w p = logupPullSat d pub' w p := by
  unfold logupPullSat
  have sources (ss : List EmitPullSource) (hss : ∀ s ∈ ss, s ∈ p.sources) :
      pullSourcesEntries d pub w ss = pullSourcesEntries d pub' w ss := by
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      have hmem := hss s List.mem_cons_self
      have he : pullSourceEntries d pub w s = pullSourceEntries d pub' w s := by
        unfold pullSourceEntries
        congr 1
        funext tbl
        apply List.map_congr_left
        intro r _
        have allowed (c) (hc : exprReads c s.selector || exprsRead c s.tuple) :
            pullReads c p = true := by
          have h : p.sources.any (fun src => exprReads c src.selector || exprsRead c src.tuple) = true :=
            List.any_eq_true.mpr ⟨s, hmem, hc⟩
          simp [pullReads, h]
        exact Prod.ext (evalEmitExpr_congr _ fun c hc => evalEmitColAt_congr tbl r c
          (hag c (allowed c (by simp [hc])))) (evalEmitTuple_congr _ fun c hc =>
          evalEmitColAt_congr tbl r c (hag c (allowed c (by simp [hc]))))
      simp only [pullSourcesEntries_cons, he, ih (fun s hs => hss s (List.mem_cons_of_mem _ hs))]
  rw [sources p.sources (fun _ h => h)]
  split
  · rename_i src tgt _ _
    have htgt : ∀ j, evalEmitTuple (evalEmitColAt pub w tgt j) p.targetTuple =
        evalEmitTuple (evalEmitColAt pub' w tgt j) p.targetTuple := fun j =>
      evalEmitTuple_congr _ fun c hc => evalEmitColAt_congr tgt j c (hag c (by simp [pullReads, hc]))
    have hm : ∀ j, evalEmitExpr (evalEmitColAt pub w tgt j) (.col p.multiplicity) =
        evalEmitExpr (evalEmitColAt pub' w tgt j) (.col p.multiplicity) := fun j =>
      evalEmitExpr_congr _ fun c hc => evalEmitColAt_congr tgt j c (hag c (by
        simp only [exprReads, beq_iff_eq] at hc
        simp [pullReads, hc]))
    simp only [htgt, hm]
  · rfl

theorem linmemTermCollect_pub_congr (d : CanonicalDescriptor) (pub pub' : PublicAssign d)
    (w : WitnessAssign d) (tm : EmitLinMemTerm)
    (hag : ∀ c, termReads c tm = true → ∀ tbl row, pub tbl c row = pub' tbl c row) :
    linmemTermCollect d pub w tm = linmemTermCollect d pub' w tm := by
  unfold linmemTermCollect
  split
  · rfl
  · rename_i t _
    have hm : ∀ r, evalEmitExpr (evalEmitColAt pub w t r) tm.multiplicity =
        evalEmitExpr (evalEmitColAt pub' w t r) tm.multiplicity := fun r =>
      evalEmitExpr_congr _ fun c hc => evalEmitColAt_congr t r c (hag c (by simp [termReads, hc]))
    have ht : ∀ r, evalEmitTuple (evalEmitColAt pub w t r) tm.tuple =
        evalEmitTuple (evalEmitColAt pub' w t r) tm.tuple := fun r =>
      evalEmitTuple_congr _ fun c hc => evalEmitColAt_congr t r c (hag c (by simp [termReads, hc]))
    simp only [hm, ht]

theorem collectLinMemOp_pub_congr (d : CanonicalDescriptor) (pub pub' : PublicAssign d)
    (w : WitnessAssign d) (op : String) :
    ∀ terms : List EmitLinMemTerm,
      (∀ c, terms.any (termReads c) = true → ∀ tbl row, pub tbl c row = pub' tbl c row) →
      collectLinMemOp d pub w op terms = collectLinMemOp d pub' w op terms
  | [], _ => rfl
  | tm :: rest, hag => by
    simp only [collectLinMemOp]
    rw [linmemTermCollect_pub_congr d pub pub' w tm fun c hc => hag c (by simp [hc]),
      collectLinMemOp_pub_congr d pub pub' w op rest fun c hc => hag c (by simp [hc])]

theorem linmemBusSat_pub_congr (d : CanonicalDescriptor) (pub pub' : PublicAssign d) (w : WitnessAssign d)
    (b : EmitLinMemBus)
    (hag : ∀ c, b.terms.any (termReads c) = true → ∀ tbl row, pub tbl c row = pub' tbl c row) :
    linmemBusSat d pub w b = linmemBusSat d pub' w b := by
  unfold linmemBusSat
  rw [collectLinMemOp_pub_congr d pub pub' w "push" b.terms hag,
    collectLinMemOp_pub_congr d pub pub' w "pop" b.terms hag]

theorem beforeBoundSat_pub_congr (d : CanonicalDescriptor) (pub pub' : PublicAssign d) (w : WitnessAssign d)
    (bb : EmitBeforeBound) (hag : ∀ c, boundReads c bb = true → ∀ tbl row, pub tbl c row = pub' tbl c row) :
    beforeBoundSat d pub w bb = beforeBoundSat d pub' w bb := by
  unfold beforeBoundSat
  split
  · rename_i src rng _ _
    have hR : ∀ e, (∀ c, exprReads c e = true → boundReads c bb = true) → ∀ (t : EmitTable) r,
        evalEmitExpr (evalEmitColAt pub w t r) e = evalEmitExpr (evalEmitColAt pub' w t r) e :=
      fun e he t r => evalEmitExpr_congr _ fun c hc => evalEmitColAt_congr t r c (hag c (he c hc))
    have col : ∀ n, (n = bb.multiplicity ∨ n = bb.rangeColumn) → ∀ c, exprReads c (.col n) = true →
        boundReads c bb = true := by
      intro n hn c hc
      simp only [exprReads, beq_iff_eq] at hc
      subst hc
      rcases hn with rfl | rfl <;> simp [boundReads]
    simp only [hR bb.selector (fun c hc => by simp [boundReads, hc]),
      hR bb.lower (fun c hc => by simp [boundReads, hc]),
      hR bb.upper (fun c hc => by simp [boundReads, hc]),
      hR (.col bb.multiplicity) (col _ (.inl rfl)), hR (.col bb.rangeColumn) (col _ (.inr rfl))]
  · rfl

/-- **`Sat` reads the public assignment only at the columns the descriptor reads.** Two public
assignments that agree, in every table and row, on every column some gate, pull, bus or bound of
`d` evaluates are satisfied by the same witnesses. -/
theorem sat_pub_congr (d : CanonicalDescriptor) (pub pub' : PublicAssign d) (w : WitnessAssign d)
    (hag : ∀ c, Reads d c = true → ∀ tbl row, pub tbl c row = pub' tbl c row) :
    Sat d pub w ↔ Sat d pub' w := by
  have hg : ∀ g ∈ d.polyGates, polyGateSat d pub w g = polyGateSat d pub' w g := fun g hg' =>
    polyGateSat_pub_congr d pub pub' w g fun c hc => hag c (by
      simp only [Reads, Bool.or_eq_true, List.any_eq_true]; exact .inl (.inl (.inl ⟨g, hg', hc⟩)))
  have hp : ∀ p ∈ d.logupPulls, logupPullSat d pub w p = logupPullSat d pub' w p := fun p hp' =>
    logupPullSat_pub_congr d pub pub' w p fun c hc => hag c (by
      simp only [Reads, Bool.or_eq_true, List.any_eq_true]; exact .inl (.inl (.inr ⟨p, hp', hc⟩)))
  have hb : ∀ b ∈ d.linmemBuses, linmemBusSat d pub w b = linmemBusSat d pub' w b := fun b hb' =>
    linmemBusSat_pub_congr d pub pub' w b fun c hc => hag c (by
      simp only [Reads, Bool.or_eq_true, List.any_eq_true]
      exact .inl (.inr ⟨b, hb', List.any_eq_true.mp hc⟩))
  have hbb : ∀ bb ∈ d.beforeBounds, beforeBoundSat d pub w bb = beforeBoundSat d pub' w bb :=
    fun bb hbb' => beforeBoundSat_pub_congr d pub pub' w bb fun c hc => hag c (by
      simp only [Reads, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨bb, hbb', hc⟩)
  unfold Sat
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun g m => (hg g m) ▸ h1 g m, fun p m => (hp p m) ▸ h2 p m,
      fun b m => (hb b m) ▸ h3 b m, fun bb m => (hbb bb m) ▸ h4 bb m⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨fun g m => (hg g m).symm ▸ h1 g m, fun p m => (hp p m).symm ▸ h2 p m,
      fun b m => (hb b m).symm ▸ h3 b m, fun bb m => (hbb bb m).symm ▸ h4 bb m⟩

/-- **Fewer constraints, same tables: still satisfied.** -/
theorem sat_mono (d d' : CanonicalDescriptor) (pub : PublicAssign d) (w : WitnessAssign d)
    (ht : d'.tables = d.tables) (hg : ∀ g ∈ d'.polyGates, g ∈ d.polyGates)
    (hp : ∀ p ∈ d'.logupPulls, p ∈ d.logupPulls) (hb : ∀ b ∈ d'.linmemBuses, b ∈ d.linmemBuses)
    (hbb : ∀ bb ∈ d'.beforeBounds, bb ∈ d.beforeBounds) (hsat : Sat d pub w) : Sat d' pub w := by
  obtain ⟨h1, h2, h3, h4⟩ := hsat
  have eg : ∀ g, polyGateSat d' pub w g = polyGateSat d pub w g := fun g => by
    unfold polyGateSat; rw [ht]; rfl
  have ep : ∀ p, logupPullSat d' pub w p = logupPullSat d pub w p := fun p => by
    have he : pullSourceEntries d' pub w = pullSourceEntries d pub w := by
      funext s; unfold pullSourceEntries; rw [ht]; rfl
    unfold logupPullSat pullSourcesEntries
    rw [ht, he]; rfl
  have et : ∀ tm, linmemTermCollect d' pub w tm = linmemTermCollect d pub w tm := fun tm => by
    unfold linmemTermCollect; rw [ht]; rfl
  have ec : ∀ op terms, collectLinMemOp d' pub w op terms = collectLinMemOp d pub w op terms := by
    intro op terms
    induction terms with
    | nil => rfl
    | cons tm rest ih => simp only [collectLinMemOp, et, ih]
  have eb : ∀ b, linmemBusSat d' pub w b = linmemBusSat d pub w b := fun b => by
    simp only [linmemBusSat, ec]
  have ebb : ∀ bb, beforeBoundSat d' pub w bb = beforeBoundSat d pub w bb := fun bb => by
    unfold beforeBoundSat; rw [ht]; rfl
  exact ⟨fun g m => (eg g).symm ▸ h1 g (hg g m), fun p m => (ep p).symm ▸ h2 p (hp p m),
    fun b m => (eb b).symm ▸ h3 b (hb b m), fun bb m => (ebb bb).symm ▸ h4 bb (hbb bb m)⟩

/-! ## The mutant -/

/-- Whether a gate reads a column named `plo` or `phi`, in whatever table it is evaluated. In a
compiled descriptor these are the public columns of the word table `w`. -/
def readsPub (g : EmitPolyGate) : Bool := exprReads "plo" g.expr || exprReads "phi" g.expr

/-- The descriptor with every gate that reads `plo` or `phi` removed. On a compiled descriptor
these are the two public-row gates `ip · (o0 + 2^16 o1 − plo)` and `ip · (o2 + 2^16 o3 − phi)`
(`dropPubGates_compiled`), the only constraints that tie the claimed words to the wires. -/
def dropPubGates (d : CanonicalDescriptor) : CanonicalDescriptor :=
  { d with polyGates := d.polyGates.filter fun g => !readsPub g }

/-- On a compiled descriptor, `dropPubGates` removes exactly `gPubLo` and `gPubHi`. -/
theorem dropPubGates_compiled (L : Layout) (p : FStmt) :
    (dropPubGates (compileDescriptor L p)).polyGates = (wGates.erase gPubLo).erase gPubHi ∧
      (compileDescriptor L p).polyGates = wGates := by
  refine ⟨?_, rfl⟩
  show wGates.filter (fun g => !readsPub g) = (wGates.erase gPubLo).erase gPubHi
  decide

theorem wPulls_noPub : wPulls.any (pullReads "plo") = false ∧ wPulls.any (pullReads "phi") = false := by
  decide

/-- What `dropPubGates` leaves of a compiled descriptor reads neither public column. -/
theorem dropPubGates_compiled_reads (L : Layout) (p : FStmt) :
    Reads (dropPubGates (compileDescriptor L p)) "plo" = false ∧
      Reads (dropPubGates (compileDescriptor L p)) "phi" = false := by
  have hg : ∀ c, c = "plo" ∨ c = "phi" →
      (wGates.filter fun g => !readsPub g).any (fun g => exprReads c g.expr) = false := by
    intro c hc
    rw [List.any_eq_false]
    intro g hg
    have := (List.mem_filter.mp hg).2
    simp only [readsPub, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases hc with rfl | rfl
    · simp [this.1]
    · simp [this.2]
  have e : ∀ c, Reads (dropPubGates (compileDescriptor L p)) c =
      ((wGates.filter fun g => !readsPub g).any (fun g => exprReads c g.expr) ||
        wPulls.any (pullReads c) || false || false) := fun _ => rfl
  rw [e, e, hg _ (.inl rfl), hg _ (.inr rfl), wPulls_noPub.1, wPulls_noPub.2]
  exact ⟨rfl, rfl⟩

/-- Two statements of a region agree off the public columns, whatever words they claim. -/
theorem regionStatement_off_pub {a b : Nat} (r : Region a b) (ins : Fin a → Nat) (outs outs' : Fin b → Nat)
    (c : String) (h1 : c ≠ "plo") (h2 : c ≠ "phi") (tbl : String) (row : Nat) :
    regionStatement r ins outs tbl c row = regionStatement r ins outs' tbl c row := by
  have e1 : (c == "plo") = false := by simp [h1]
  have e2 : (c == "phi") = false := by simp [h2]
  simp [regionStatement, regionStatementW, publicColumnsW, List.lookup, e1, e2]

/-- **The mutant accepts every claim.** Without its public-row gates, the compiled descriptor of
any well-formed statement within the row bound is satisfied by the honest witness of the input
`sIn` together with any claimed final state `sOut`. The hypotheses are those of
`compile_complete`: `p` well formed for `L`, its loop bounds words (`BoundsWord`), and its row
count within `2 ^ 24`; no crepLang run is assumed. -/
theorem dropPubGates_accepts_any (L : Layout) (p : FStmt) (hwf : p.WF L) (hb : p.BoundsWord)
    (hfit : compileCost L p ≤ 2 ^ 24) (sIn sOut : MSt) :
    Sat (dropPubGates (compileDescriptor L p)) (statementOf L p sIn sOut)
      (regionWitness (fragRegion L p) (inputWords L sIn)) := by
  have hc := compileRegion_complete (fragRegion L p) (fragRegion_isWord L p hwf hb) hfit
    (inputWords L sIn) (encode_lt L _)
  have hm := sat_mono (compileDescriptor L p) (dropPubGates (compileDescriptor L p)) _ _ rfl
    (fun g hg => (List.mem_filter.mp hg).1) (fun _ h => h) (fun _ h => h) (fun _ h => h) hc
  refine (sat_pub_congr _ _ _ _ fun c hc tbl row => ?_).mp hm
  obtain ⟨hlo, hphi⟩ := dropPubGates_compiled_reads L p
  have h1 : c ≠ "plo" := by rintro rfl; rw [hlo] at hc; exact absurd hc (by decide)
  have h2 : c ≠ "phi" := by rintro rfl; rw [hphi] at hc; exact absurd hc (by decide)
  exact regionStatement_off_pub _ _ _ _ c h1 h2 tbl row

/-- **Tooth.** A descriptor that is not the compiled one can accept a false claim: the compiled
descriptor of `x0 := 5` without its two public-row gates is satisfied by the honest witness for
the statement that the run from `x0 = 0` ends in `x0 = 6`, which no witness satisfies for the
compiled descriptor itself (`tooth_wrong_final_value_unsat`). Both conjuncts are about the same
statement; only the descriptor differs. So the soundness conclusion of `emitted_sound` rests on
its conclusion `d = compileDescriptor …`, which the loader's pin check is there to enforce on the
bytes it is given: a descriptor that passed for the compiled one without being it would break
soundness. -/
#tooth tooth_emitted_descriptor_tamper :
    Sat (dropPubGates (compileDescriptor toothLayout setFive))
        (statementOf toothLayout setFive (stateWith 0 0) (stateWith 6 0))
        (regionWitness (fragRegion toothLayout setFive) (inputWords toothLayout (stateWith 0 0))) ∧
      ∀ wit, ¬ Sat (compileDescriptor toothLayout setFive)
        (statementOf toothLayout setFive (stateWith 0 0) (stateWith 6 0)) wit :=
  ⟨dropPubGates_accepts_any toothLayout setFive ⟨by decide, trivial⟩ trivial setFive_size _ _,
    tooth_wrong_final_value_unsat⟩

end PanZk.Compile
