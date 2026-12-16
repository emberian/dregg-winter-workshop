import PanZk.Zkvm.SemBookWP
import Dsig.Tactics.StdAxioms

/-! Public routing of immutable SemVM reads. A route names an index,
never its contents. The verifier supplies the heap when emitting the
rows. A rejected plan and an accepted plan with no rows are distinct. -/
namespace ReadProjection

open PanZk.Zkvm.WordCompile PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP
set_option autoImplicit false

abbrev Word := BitVec 64
abbrev Trace := Nat → Word
abbrev Route := Option Nat
abbrev Plan := List Route

structure Arena where
  len : Nat
  bounded : len ≤ 2^64
  heap : Heap

structure Site where
  en : Nat
  addr : Nat
  fst : Nat
  snd : Nat

/-- The rotation constraint equates consecutive bits, including bit 0
with bit 1. Induction suffices without a native SAT oracle. -/
theorem mask_iff (x : Word) : x = x.rotateRight 1 ↔ x = 0#64 ∨ x = BitVec.allOnes 64 := by
  constructor
  · intro h
    have chain (i : Nat) (hi : i < 64) : x.getLsbD i = x.getLsbD 0 := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have step := congrArg (fun y : Word => y.getLsbD i) h
        simp only [BitVec.getLsbD_rotateRight_of_lt (show 1 < 64 by decide),
          ite_eq_left (show i < 64 - 1 by omega), Nat.one_add] at step
        exact step.symm.trans (ih (by omega))
    cases hb : x.getLsbD 0 with
    | false =>
      left
      exact BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => by rw [chain i hi, hb]; simp
    | true =>
      right
      exact BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => by
        rw [chain i hi, hb, BitVec.getLsbD_allOnes, decide_eq_true hi]
  · rintro (rfl | rfl) <;> decide

def Sat (w : Trace) (rows : List WordAndRow) : Prop := ∀ r ∈ rows, r.Sat w

namespace Site
variable (s : Site) (a : Arena) (w : Trace)

def off : List WordAndRow :=
  [WordAndRow.eqLin (.word s.en) .zero, WordAndRow.eqLin (.word s.fst) .zero,
   WordAndRow.eqLin (.word s.snd) .zero]

def fixed (i : Nat) : List WordAndRow :=
  let cell := a.heap (BitVec.ofNat 64 i)
  [WordAndRow.eqLin (.word s.en) (.shift s.en (.rotr64 1)),
   ⟨.word s.en, (WordLin.word s.addr).xor (.const (BitVec.ofNat 64 i)), .zero⟩,
   ⟨.word s.en, .const cell.1, .word s.fst⟩,
   ⟨.word s.en, .const cell.2, .word s.snd⟩]

def emit : Route → Option (List WordAndRow)
  | none => some s.off
  | some i => if i < a.len then some (s.fixed a i) else none

def Disabled : Prop := w s.en = 0#64 ∧ w s.fst = 0#64 ∧ w s.snd = 0#64

def Active : Prop := w s.en = BitVec.allOnes 64

def Enabled : Prop :=
  s.Active w ∧ (w s.addr).toNat < a.len ∧
    ReplyOk a.heap (fun _ => False) (.read (w s.addr), [w s.fst, w s.snd])

def Valid : Prop := s.Disabled w ∨ s.Enabled a w

theorem off_iff : Sat w s.off ↔ s.Disabled w := by
  simp [Sat, off, WordAndRow.sat_eqLin_iff, Disabled]

theorem fixed_iff (i : Nat) (hi : i < a.len) :
    Sat w (s.fixed a i) ↔ s.Disabled w ∨ s.Enabled a w ∧ (w s.addr).toNat = i := by
  have index : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi a.bounded)]
  have eq : w s.addr = BitVec.ofNat 64 i ↔ (w s.addr).toNat = i :=
    ⟨fun h => by rw [h, index], fun h => by rw [← h]; simp⟩
  simp only [Sat, fixed, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, WordAndRow.sat_eqLin_iff]
  simp only [WordAndRow.sat_iff, WordLin.eval_word,
    WordLin.eval_xor, WordLin.eval_const, WordLin.eval_zero, WordLin.eval_shift]
  change (w s.en = (w s.en).rotateRight 1 ∧ _) ↔ _
  rw [mask_iff]
  constructor
  · rintro ⟨h | h, ha, hf, hs⟩
    · left
      simp only [h, BitVec.zero_and] at hf hs
      exact ⟨h, hf.symm, hs.symm⟩
    · simp only [h, BitVec.allOnes_and, BitVec.xor_eq_zero_iff] at ha hf hs
      right
      refine ⟨⟨h, by rw [ha, index]; exact hi, ?_⟩, eq.mp ha⟩
      simp [ReplyOk, ha, ← hf, ← hs]
  · rintro (⟨h,hf,hs⟩ | ⟨⟨h,_,hr⟩,hi'⟩)
    · simp [h, hf, hs]
    · have ha := eq.mpr hi'
      simp only [ReplyOk, List.cons.injEq] at hr
      unfold Active at h
      simp only [h, BitVec.allOnes_and, ← ha, hr.1, hr.2.1, BitVec.xor_self,
        or_true, and_self]

end Site

/-- Reject malformed lengths and out-of-bounds indices at specialization time. -/
def compile (a : Arena) : List Site → Plan → Option (List WordAndRow)
  | [], [] => some []
  | s :: ss, r :: rs => do
    let rows ← s.emit a r
    let rest ← compile a ss rs
    return rows ++ rest
  | _, _ => none

def Pass (a : Arena) (w : Trace) (ss : List Site) (rs : Plan) : Prop :=
  ∃ rows, compile a ss rs = some rows ∧ Sat w rows

variable {a b : Arena} {w : Trace} {ss : List Site} {rs : Plan} {s : Site}

theorem cons_iff {r : Route} :
    Pass a w (s :: ss) (r :: rs) ↔
      (∃ rows, s.emit a r = some rows ∧ Sat w rows) ∧ Pass a w ss rs := by
  unfold Pass
  rw [compile]
  cases s.emit a r <;> cases compile a ss rs <;>
    simp [Sat, or_imp, forall_and]

theorem site_projection :
    (∃ r rows, s.emit a r = some rows ∧ Sat w rows) ↔ s.Valid a w := by
  constructor
  · rintro ⟨_ | i, rows, h, sat⟩
    · simp [Site.emit] at h
      exact .inl ((s.off_iff w).mp (h.symm ▸ sat))
    · by_cases hi : i < a.len
      · simp [Site.emit, hi] at h
        subst rows
        exact ((s.fixed_iff a w i hi).mp sat).imp_right And.left
      · simp [Site.emit, hi] at h
  · rintro (h | h)
    · exact ⟨none, _, rfl, (s.off_iff w).mpr h⟩
    · exact ⟨some (w s.addr).toNat, _, by simp [Site.emit, h.2.1],
        (s.fixed_iff a w _ h.2.1).mpr (.inr ⟨h, rfl⟩)⟩

/-- No implicit zip truncation. The compiler consumes one route per site. -/
theorem arity (h : Pass a w ss rs) : ss.length = rs.length := by
  induction ss generalizing rs with
  | nil => cases rs <;> simp_all [Pass, compile]
  | cons s ss ih =>
    cases rs with
    | nil => simp [Pass, compile] at h
    | cons r rs => simp [ih (cons_iff.mp h).2]

/-- Existentially hiding the public plan leaves exactly bounded SemVM
read semantics over one fixed verifier heap. Site word indices may alias. -/
theorem projection :
    (∃ rs, Pass a w ss rs) ↔ ∀ s ∈ ss, s.Valid a w := by
  induction ss with
  | nil => exact ⟨by simp, fun _ => ⟨[], [], rfl, by simp [Sat]⟩⟩
  | cons s ss ih =>
    rw [List.forall_mem_cons, ← site_projection, ← ih]
    constructor
    · rintro ⟨_ | ⟨r,rs⟩, h⟩
      · simp [Pass, compile] at h
      · exact ⟨⟨r,(cons_iff.mp h).1⟩, ⟨rs,(cons_iff.mp h).2⟩⟩
    · rintro ⟨⟨r,h⟩,⟨rs,t⟩⟩
      exact ⟨r :: rs, cons_iff.mpr ⟨h,t⟩⟩

/-- Agreement on the public plan suffices for *identical emitted rows*.
No equality of whole arenas is needed. -/
theorem compile_congr (size : a.len = b.len)
    (same : ∀ i, some i ∈ rs → i < a.len →
      a.heap (BitVec.ofNat 64 i) = b.heap (BitVec.ofNat 64 i)) :
    compile a ss rs = compile b ss rs := by
  induction ss generalizing rs with
  | nil => cases rs <;> rfl
  | cons s ss ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      have site : s.emit a r = s.emit b r := by
        cases r with
        | none => rfl
        | some i =>
          by_cases hi : i < a.len
          · simp [Site.emit, ← size, hi, Site.fixed, same i (by simp) hi]
          · simp [Site.emit, ← size, hi]
      rw [compile, compile, site, ih (fun i h => same i (List.mem_cons_of_mem _ h))]

theorem Site.Valid.enabled (h : s.Valid a w) (active : s.Active w) : s.Enabled a w := by
  rcases h with disabled | ok
  · have contra := disabled.1.symm.trans active
    exact absurd contra (by decide)
  · exact ok

theorem Site.Enabled.pair (h : s.Enabled a w) :
    (w s.fst, w s.snd) = a.heap (w s.addr) := by
  have hr := h.2.2
  simp only [ReplyOk, List.cons.injEq] at hr
  exact Prod.ext hr.1 hr.2.1

/-- Repeated reads share the same pair even across separately compiled
frames, provided the verifier uses one heap. -/
theorem alias {ts : List Site} {us : Plan} {t : Site} {v : Trace}
    (h : Pass a w ss rs) (k : Pass a v ts us)
    (hs : s ∈ ss) (ht : t ∈ ts) (es : s.Active w) (et : t.Active v)
    (addr : w s.addr = v t.addr) :
    (w s.fst, w s.snd) = (v t.fst, v t.snd) := by
  rw [((projection.mp ⟨rs,h⟩ s hs).enabled es).pair,
    ((projection.mp ⟨us,k⟩ t ht).enabled et).pair, addr]

/-- A disabled site can have a speculative Some route. Changing that cell
can change the rows but cannot change acceptance of this trace. -/
theorem pass_transfer (size : a.len = b.len)
    (same : ∀ s ∈ ss, s.Active w → a.heap (w s.addr) = b.heap (w s.addr))
    (pass : Pass a w ss rs) : Pass b w ss rs := by
  induction ss generalizing rs with
  | nil => cases rs <;> simp_all [Pass, compile, Sat]
  | cons s ss ih =>
    cases rs with
    | nil => simp [Pass, compile] at pass
    | cons r rs =>
      obtain ⟨⟨rows,he,h⟩,tail⟩ := cons_iff.mp pass
      refine cons_iff.mpr ⟨?_,ih (fun t ht => same t (List.mem_cons_of_mem _ ht)) tail⟩
      cases r with
      | none => exact ⟨rows, he, h⟩
      | some i =>
        by_cases hi : i < a.len
        · have hj := hi
          rw [size] at hj
          simp only [Site.emit, hi, ↓reduceIte, Option.some.injEq] at he
          subst rows
          refine ⟨_, by simp [Site.emit, hj], (s.fixed_iff b w i hj).mpr ?_⟩
          rcases (s.fixed_iff a w i hi).mp h with off | ⟨on,idx⟩
          · exact .inl off
          · have agree := same s List.mem_cons_self on.1
            exact .inr ⟨⟨on.1, by rw [← size]; exact on.2.1, by
              simp only [ReplyOk, ← agree]; exact on.2.2⟩,idx⟩
        · simp [Site.emit, hi] at he

theorem pass_congr (size : a.len = b.len)
    (same : ∀ s ∈ ss, s.Active w → a.heap (w s.addr) = b.heap (w s.addr)) :
    Pass a w ss rs ↔ Pass b w ss rs :=
  ⟨pass_transfer size same, pass_transfer size.symm (fun s hs e => (same s hs e).symm)⟩

/-- One evaluator step, with no read reply consumed on a disabled
branch. The appended log entry satisfies the full WP environment. -/
theorem read_step (h : Pass a w ss rs) (hs : s ∈ ss) (es : ESt)
    (sponge : SpongeRel) (calls : SRec → Prop) :
    let en := (w s.en).getLsbD 0
    let out := [w s.fst, w s.snd]
    let log : List (Query × Reply) := if en then [(.read (w s.addr), out)] else []
    let start := { es with rs := if en then out :: es.rs else es.rs }
    readOp en (w s.addr) start =
      { es with vals := es.vals ++ out, log := es.log ++ log } ∧
      ∀ qr ∈ log, EnvLogOk a.heap sponge calls qr := by
  rcases projection.mp ⟨rs,h⟩ s hs with ⟨he,hf,hs⟩ | ⟨he,_,hr⟩
  · simp only [he,hf,hs]
    exact ⟨by simp [readOp, ESt.pushAll], by simp⟩
  · unfold Site.Active at he
    simp only [he]
    refine ⟨rfl, ?_⟩
    intro qr hqr
    change qr ∈ [(Query.read (w s.addr), [w s.fst, w s.snd])] at hqr
    obtain rfl := List.mem_singleton.mp hqr
    exact ⟨hr, fun _ h => by cases h⟩

/-- The literal three rows of Heap::project after the shared enable
check. `none` uses an enable pin and two gated zero constants. -/
def projectRows (s : Site) (a : Arena) (r : Route) : List WordAndRow :=
  let en := WordLin.word s.en
  let (first, cell) : WordAndRow × (Word × Word) := match r with
    | none => (⟨.zero,.zero,en⟩,(0#64,0#64))
    | some i =>
      let k := BitVec.ofNat 64 i
      (⟨en,(WordLin.word s.addr).xor (.const k),.zero⟩, a.heap k)
  [first, ⟨en, .const cell.1, .word s.fst⟩, ⟨en, .const cell.2, .word s.snd⟩]

def guard (s : Site) (arm : WordLin) : List WordAndRow :=
  [WordAndRow.eqLin (.word s.en) (.shift s.en (.rotr64 1)),
   ⟨arm, .word s.en, .word s.en⟩]

theorem raw_iff (arm : WordLin) (r : Route) (rows : List WordAndRow)
    (emit : s.emit a r = some rows) :
    Sat w (guard s arm ++ projectRows s a r) ↔
      (arm.eval w &&& w s.en = w s.en) ∧ Sat w rows := by
  have split : ∀ u v, Sat w (u ++ v) ↔ Sat w u ∧ Sat w v :=
    fun _ _ => by simp [Sat, or_imp, forall_and]
  rw [split]
  cases r with
  | none =>
    simp only [Site.emit, Option.some.injEq] at emit
    subst rows
    rw [Site.off_iff]
    simp only [Sat, guard, projectRows, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, WordAndRow.sat_eqLin_iff]
    simp only [WordAndRow.sat_iff, WordLin.eval_word, WordLin.eval_shift, WordLin.eval_zero,
      WordLin.eval_const, BitVec.and_zero, Site.Disabled]
    constructor
    · rintro ⟨⟨_,arm⟩,hen,hf,hs⟩
      exact ⟨arm,hen.symm,hf.symm,hs.symm⟩
    · rintro ⟨ha,hen,hf,hs⟩
      exact ⟨⟨by rw [hen]; decide,ha⟩,hen.symm,hf.symm,hs.symm⟩
  | some i =>
    simp only [Site.emit] at emit
    split at emit
    · obtain rfl := Option.some.inj emit
      simp only [Sat, guard, projectRows, Site.fixed, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true, and_true, WordAndRow.sat_iff, WordLin.eval_word]
      exact ⟨fun ⟨⟨m,g⟩,h⟩ => ⟨g,m,h⟩,fun ⟨g,m,h⟩ => ⟨⟨m,g⟩,h⟩⟩
    · contradiction


/-- Repeating a shared guard at each use has the same logical effect.
The caller supplies each site's containing arm expression. -/
def RawPass (a : Arena) (w : Trace) (arm : Site → WordLin) : List Site → Plan → Prop
  | [], [] => True
  | s :: ss, r :: rs =>
    (∀ i, r = some i → i < a.len) ∧ Sat w (guard s (arm s) ++ projectRows s a r) ∧
    RawPass a w arm ss rs
  | _, _ => False

theorem normalize (arm : Site → WordLin) :
    RawPass a w arm ss rs ↔
      (∀ s ∈ ss, (arm s).eval w &&& w s.en = w s.en) ∧ Pass a w ss rs := by
  induction ss generalizing rs with
  | nil => cases rs <;> simp [RawPass, Pass, compile, Sat]
  | cons s ss ih =>
    cases rs with
    | nil => simp [RawPass, Pass, compile]
    | cons r rs =>
      rw [RawPass, ih, List.forall_mem_cons, cons_iff]
      have bounds : (∀ i, r = some i → i < a.len) ↔ ∃ rows, s.emit a r = some rows := by
        cases r with
        | none => simp [Site.emit]
        | some i => by_cases hi : i < a.len <;> simp [Site.emit, hi]
      rw [bounds]
      constructor
      · rintro ⟨⟨rows,emit⟩,sat,tail,rest⟩
        obtain ⟨gate,ok⟩ := (raw_iff _ _ _ emit).mp sat
        exact ⟨⟨gate,tail⟩,⟨rows,emit,ok⟩,rest⟩
      · rintro ⟨⟨gate,tail⟩,⟨rows,emit,ok⟩,rest⟩
        exact ⟨⟨rows,emit⟩,(raw_iff _ _ _ emit).mpr ⟨gate,ok⟩,tail,rest⟩

theorem raw_projection (arm : Site → WordLin) :
    (∃ rs, RawPass a w arm ss rs) ↔
      ∀ s ∈ ss, (arm s).eval w &&& w s.en = w s.en ∧ s.Valid a w := by
  simp only [normalize, exists_and_left, projection, forall_and]

#assert_std_axioms mask_iff Site.off_iff Site.fixed_iff raw_iff site_projection
  arity projection compile_congr alias pass_congr read_step normalize raw_projection

end ReadProjection
