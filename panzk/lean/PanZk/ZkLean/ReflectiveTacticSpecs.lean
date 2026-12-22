import PanZk.Zkvm.SemDsl
import PanZk.Zkvm.SemVmBookDigest
import PanZk.ZkLean.SemVmBook
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.ZkLean.ReflectiveTacticBooks` — Pre-Verified Reflective `SemDsl` Regions & Soundness

Single-source Lean 4 `SemDsl` circuits, `SemBook` emitter, and machine-checked soundness proofs
for four reflective theorem-proving certificate checkers targeting `sem_vm`:

1. **`R_lrat_rup` + `R_rup_assign` (`R_1..R_4`):** Generation-stamped, 0-mutable-RAM, 0-sponge-hash
   LRAT RUP refutation checker using keyed static reads (`SP.look`, `StaticAt.shift 1`) into a
   certified derived-assignment table (`lratRupBook_sound : CNF.Unsat`).
2. **`R_farkas_lia` + `R_farkas_col` (`R_5..R_6`):** Integer Linear Arithmetic Farkas refutation
   checker verifying non-negative multipliers `λ_i ≥ 0` via `IntMulCo` (`mulW`) and overflow-safe
   split unsigned accumulators (`farkasLiaBook_sound : LinSystem.Unsat`).
3. **`R_pac_grobner` (`R_7..R_9`, `R_13..R_14`):** polynomials with integer coefficients, in two modes:
   - `subMode = 0`: sorted sparse merges in `ℤ[x_0..x_3]`, which give ideal membership with explicit
     cofactors (`pacMergeBook_sound : PolyIdeal.Mem`), and
   - `subMode = 1`: a univariate identity at one evaluation point, modulo four odd 61-bit primes
     (`2^61 - 1`, `2^61 - 31`, `2^61 - 45`, `2^61 - 229`) with an `ℓ₁` bound below their product
     (`pacCrt4Book_sound`). This is an identity of integers at that point, not ideal membership.
   No operation of the book uses characteristic-2 field arithmetic (`tooth_pac_two_x_ne_zero`).
4. **`R_cc_node` (`R_10`):** 0-hash ranked Union-Find congruence closure certifying
   `(u, rep[u], ccRank[u], why)` with strict `ccRank` descent (`ccBook_sound : EquivRel` and
   `ccBook_defEq_sound : DefEq`, over a DAG whose nodes are typed, `CcTyping`).
5. **Statement digest and export (`R_0`, `R_11`, `R_12`, `R_15`):** every run hashes the problem its
   checker read, header words included. A standalone run (`useBus = 0`) settles that digest; a run
   with `useBus = 1` settles a salted 48-byte `DRGLINK/BUS/v1` commitment to a proposition carrying it.
   `PanZk.ZkLean.ReflectiveTacticReceipt` proves what either says about the receiver's problem.
-/

namespace PanZk.ZkLean.ReflectiveTacticBooks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook

set_option autoImplicit false

/-! ## 1. Extended `SemDsl` Primitives, `SemWPLog` Engine, and `sem_packed` Layouts -/

/-- Exact 64×64 → 128 unsigned multiplication (`IntMulCo`, `SOp.mul`). -/
def mulW (a b : W .u64) : SemM (W .u64 × W .u64) := fun _ => do
  let lo ← CertSP.emitOp (.mul a.id b.id) rfl
  return (⟨lo⟩, ⟨lo + 1⟩)

/-- Guarded keyed static read (`SP.look`, `SOp.look`) of region `src` at static position `pos`,
returning `(fuel_in, ret0, fuel_out, status)` of the matched lane record. -/
def lookW (src : Nat) (pos : StaticAt) (a0 a1 : W .u64) (carry : List (W .u64) := []) :
    SemM (W .u64 × W .u64 × W .u64 × W .u64) := fun g => do
  let a ← CertSP.emitOp (.look g.id src pos a0.id a1.id (carry.map W.id)) rfl
  return (⟨a⟩, ⟨a + 1⟩, ⟨a + 2⟩, ⟨a + 3⟩)

/-- Bijective 32+32 packing: requires BOTH `lo < 2^32` and `hi < 2^32` (preventing 64→32 pointer
truncation splits!) and returns `lo ||| (hi <<< 32)`. -/
def pack32W (lo hi : W .u64) : SemM (W .u64) := do
  let lim32 ← constW 0x1_0000_0000#64
  requireLtW lo lim32
  requireLtW hi lim32
  let hiSh ← shlW hi 32
  orW lo hiSh

/-- Unpack `(lo, hi)` from a 64-bit word. -/
def split32W (x : W .u64) : SemM (W .u64 × W .u64) := do
  let lo ← extractFieldW 0 32 x
  let hi ← extractFieldW 32 32 x
  return (lo, hi)

/-- Top-level request header word for `R_0: reflective_root`. -/
sem_packed ReflReqHdr where
  mode     : 8
  useBus   : 1
  subMode  : 7
  reserved : 48

/-- Two 32-bit values packed into one 64-bit word. -/
sem_packed Pair32 where
  lo : 32
  hi : 32

/-- Sign-magnitude bounded signed integer (`|z| < 2^31`, zero two's-complement ambiguity). -/
sem_packed SignedCoeff where
  sign     : 1
  mag      : 31
  reserved : 32

/-- Generation-stamped LRAT RUP derived-assignment metadata word. -/
sem_packed RupAssignMeta where
  stepId   : 24
  varId    : 24
  sign     : 1
  justKind : 2
  reserved : 13

/-- 0-hash Union-Find congruence-closure witness header word. -/
sem_packed CcWitnessHdr where
  rep      : 24
  rank     : 24
  whyKind  : 8
  reserved : 8

/-! ### Log-Aware Weakest Precondition Engine (`SemWPLog`) -/

/-- `es₂.log` extends `es₁.log` by appending zero or more `(Query, Reply)` pairs. -/
def LogExtends (es₁ es₂ : ESt) : Prop :=
  ∃ extra : List (Query × Reply), es₂.log = es₁.log ++ extra

theorem LogExtends.refl (es : ESt) : LogExtends es es := ⟨[], by simp⟩

theorem LogExtends.trans {a b c : ESt} (h₁ : LogExtends a b) (h₂ : LogExtends b c) :
    LogExtends a c := by
  obtain ⟨e₁, he₁⟩ := h₁; obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩

theorem estep_log_extends (es : ESt) (op : SOp) (h : op.noField = true) :
    LogExtends es (estep es op) := by
  cases op with
  | const _ | xor _ _ | not _ | and _ _ | or _ _ | shift _ _ | add _ _ | sub _ _
  | mul _ _ | ltu _ _ | isZero _ | neZero _ | bit0 _ | mux _ _ _ =>
    exact LogExtends.refl es
  | trap c =>
    simp only [estep, trapOp]; split <;> exact LogExtends.refl es
  | consRead c p =>
    simp only [estep, readOp]; split
    · exact ⟨[(.read (es.v p), es.reply)], rfl⟩
    · exact LogExtends.refl es
  | consAlloc c f g =>
    simp only [estep, allocOp]; split
    · exact ⟨[(.alloc [(es.v f, es.v g)], es.reply)], rfl⟩
    · exact LogExtends.refl es
  | hashRead c p =>
    simp only [estep, hashReadOp]; split
    · exact ⟨[(.read (es.v p), es.reply), (.read (es.v p ^^^ 1#64), (es.ask (.read (es.v p))).reply)],
        by simp [ESt.pushAll, ESt.ask, List.append_assoc]⟩
    · exact LogExtends.refl es
  | hashAlloc c v0 v1 v2 v3 =>
    simp only [estep, allocOp]; split
    · exact ⟨[(.alloc [(es.v v0, es.v v1), (es.v v2, es.v v3)], es.reply)], rfl⟩
    · exact LogExtends.refl es
  | hash c ins =>
    simp only [estep, hashOp]; split
    · exact ⟨[(.hash (ins.map es.v) 4, es.reply)], rfl⟩
    · exact LogExtends.refl es
  | call c k a0 a1 cs adj =>
    simp only [estep, callOp]; split
    · exact ⟨[(.call (es.v k) (es.v a0) (es.v a1) es.fuel (cs.map es.v), es.reply)], rfl⟩
    · exact LogExtends.refl es
  | callRow0 c src a0 a1 cs =>
    simp only [estep, callOp]; split
    · exact ⟨[(.call (BitVec.ofNat 64 src) (es.v a0) (es.v a1) es.fuel (cs.map es.v), es.reply)], rfl⟩
    · exact LogExtends.refl es
  | hashAl ins nout =>
    exact ⟨[(.hash (ins.map es.v) nout, es.reply)], rfl⟩
  | look c src pos a0 a1 cs =>
    simp only [estep, lookOp]; split
    · exact ⟨[(.look (BitVec.ofNat 64 src) (es.v a0) (es.v a1) (cs.map es.v), es.reply)], rfl⟩
    · exact LogExtends.refl es
  | peek c src pos n =>
    simp only [estep, peekOp]; split
    · exact ⟨[(.peek (BitVec.ofNat 64 src), es.reply)], rfl⟩
    · exact LogExtends.refl es
  | tread c key tbl pos n =>
    simp only [estep, treadOp]; split
    · exact ⟨[(.table (normTbl n tbl) (es.v key), es.reply)], rfl⟩
    · exact LogExtends.refl es
  | block c ins =>
    exact ⟨[(.block c.val ((List.range c.val.inputWords).map fun i => (ins.map es.v).getD i 0#64), es.reply)], rfl⟩
  | twistRd p cell c a =>
    simp only [estep, twistRdOp]; split
    · exact ⟨[(.twistRd p cell (es.v a), es.reply)], rfl⟩
    · exact LogExtends.refl es
  | twistWr cell v =>
    exact ⟨[(.twistWr cell (es.v v), es.reply)], rfl⟩
  | reserve _ => exact LogExtends.refl es
  | extLin _ _ | extMul _ _ | extFromWords _ | extToWords _ =>
    simp [SOp.noField] at h

theorem evalSOps_log_extends : ∀ (ops : List SOp) (es : ESt),
    (∀ op ∈ ops, op.noField = true) → LogExtends es (evalSOps ops es)
  | [], es, _ => LogExtends.refl es
  | op :: ops, es, h =>
    LogExtends.trans (estep_log_extends es op (h op List.mem_cons_self))
      (evalSOps_log_extends ops (estep es op) (fun u hu => h u (List.mem_cons_of_mem _ hu)))

/-- Environmental log soundness predicate: every logged arena read/alloc agrees with `heap`,
and every logged `.call` / `.look` / `.peek` satisfies `Pcall`. -/
def LogOk (heap : BitVec 64 → BitVec 64 × BitVec 64) (Pcall : SRec → Prop)
    (log : List (Query × Reply)) : Prop :=
  (∀ p rep, (.read p, rep) ∈ log → rep = [(heap p).1, (heap p).2]) ∧
  (∀ cells rep, (.alloc cells, rep) ∈ log →
    ∃ p, rep = [p] ∧ ∀ (i : Nat) (c : BitVec 64 × BitVec 64), cells[i]? = some c →
      heap (p ^^^ BitVec.ofNat 64 i) = c) ∧
  (∀ c ∈ log.filterMap callRec, Pcall c)

theorem LogOk.of_extends {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {es₁ es₂ : ESt} (hext : LogExtends es₁ es₂) (h : LogOk heap Pcall es₂.log) :
    LogOk heap Pcall es₁.log := by
  obtain ⟨extra, hex⟩ := hext
  rw [hex] at h
  refine ⟨fun p rep hm => h.1 p rep (List.mem_append_left extra hm),
    fun cells rep hm => h.2.1 cells rep (List.mem_append_left extra hm),
    fun c hc => h.2.2 c ?_⟩
  obtain ⟨qr, hqr, hcr⟩ := List.mem_filterMap.mp hc
  exact List.mem_filterMap.mpr ⟨qr, List.mem_append_left extra hqr, hcr⟩

theorem logOk_of_book {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {Pcall : SRec → Prop} {log : List (Query × Reply)}
    (hrep : ∀ q ∈ log, ReplyOk heap sponge q)
    (hcall : ∀ c ∈ log.filterMap callRec, Pcall c) :
    LogOk heap Pcall log :=
  ⟨fun _ _ hm => hrep _ hm, fun _ _ hm => hrep _ hm, hcall⟩

/-- **Log-Aware Compositional Weakest-Precondition Judgment (`SemWPLog`).**
Every `consReadW` resolves directly against `heap`, every `consAllocW` binds `heap`, and every
`callW`/`callNextW`/`callRow0W`/`lookW` delivers `Pcall` directly into the proof context! -/
structure SemWPLog (heap : BitVec 64 → BitVec 64 × BitVec 64) (Pcall : SRec → Prop)
    (V : Nat → BitVec 64) (g : W .mask) (gVal : Bool) (n : Nat) (es : ESt)
    {α : Type} (m : SemM α) (Post : α → Nat → ESt → Prop) : Prop where
  hold :
    es.vals.length = n →
    g.id < n →
    (V g.id).getLsbD 0 = gVal →
    Agree V (evalSOps (runSem m g n).2.2 es) →
    (evalSOps (runSem m g n).2.2 es).status = 0#64 →
    LogOk heap Pcall (evalSOps (runSem m g n).2.2 es).log →
    Post (runSem m g n).1 (runSem m g n).2.1 (evalSOps (runSem m g n).2.2 es)

theorem SemWPLog.ofSemWP {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : Type} {m : SemM α} {Post : α → Nat → ESt → Prop}
    (h : SemWP V g gVal n es m Post) :
    SemWPLog heap Pcall V g gVal n es m Post :=
  ⟨fun hlen hg hgVal hAg hSt _ => h.hold hlen hg hgVal hAg hSt⟩

theorem SemWPLog.pure {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : Type} {a : α} {Post : α → Nat → ESt → Prop}
    (h : es.vals.length = n → Agree V es → es.status = 0#64 → Post a n es) :
    SemWPLog heap Pcall V g gVal n es (Pure.pure a) Post :=
  ⟨fun hlen _ _ hAg hSt _ => h hlen hAg hSt⟩

theorem SemWPLog.weaken {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {α : Type} {m : SemM α} {P Q : α → Nat → ESt → Prop}
    (hm : SemWPLog heap Pcall V g gVal n es m P)
    (himp : ∀ a n' es', n ≤ n' → P a n' es' → Q a n' es') :
    SemWPLog heap Pcall V g gVal n es m Q := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  have hle : n ≤ (runSem m g n).2.1 := ((m g).wf n 0 []).2.2.2.2.1
  exact himp _ _ _ hle (hm.hold hlen hg hgVal hAg hSt hLog)⟩

theorem SemWPLog.step {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {α β : Type} {m : SemM α} {k : α → SemM β}
    {P : α → Nat → ESt → Prop} {Goal : β → Nat → ESt → Prop}
    (hm : SemWPLog heap Pcall V g gVal n es₀ m P)
    (hk : ∀ a n₁ es₁, n ≤ n₁ → P a n₁ es₁ →
      SemWPLog heap Pcall V g gVal n₁ es₁ (k a) Goal) :
    SemWPLog heap Pcall V g gVal n es₀ (m >>= k) Goal := ⟨by
  intro hlen₀ hg₀ hgVal
  have hbind := runSem_bind m k g n
  dsimp only at hbind ⊢
  rw [hbind]; dsimp only; rw [evalSOps_append]
  intro hAg₂ hSt₂ hLog₂
  let r1 := runSem m g n
  let es₁ := evalSOps r1.2.2 es₀
  let r2 := runSem (k r1.1) g r1.2.1
  have hm_wf := (m g).wf n 0 []
  dsimp only at hm_wf
  have hle₁ : n ≤ r1.2.1 := hm_wf.2.2.2.2.1
  have hlen₁ : es₁.vals.length = r1.2.1 := hm_wf.2.2.2.2.2.2 es₀ hlen₀
  have hk_wf := (k r1.1 g).wf r1.2.1 0 []
  dsimp only at hk_wf
  have hk_nof : ∀ op ∈ r2.2.2, op.noField = true := fun op hop =>
    hk_wf.2.2.2.2.2.1 op (List.mem_reverse.1 hop)
  have hext₁₂ : es₁.Extends (evalSOps r2.2.2 es₁) := evalSOps_extends r2.2.2 es₁ hk_nof
  have hlog₁₂ : LogExtends es₁ (evalSOps r2.2.2 es₁) := evalSOps_log_extends r2.2.2 es₁ hk_nof
  have hAg₁ : Agree V es₁ := Agree.of_extends hext₁₂ hAg₂
  have hSt₁ : es₁.status = 0#64 := evalSOps_status_zero r2.2.2 es₁ hSt₂
  have hLog₁ : LogOk heap Pcall es₁.log := LogOk.of_extends hlog₁₂ hLog₂
  have hPa : P r1.1 r1.2.1 es₁ := hm.hold hlen₀ hg₀ hgVal hAg₁ hSt₁ hLog₁
  have hg₁ : g.id < r1.2.1 := Nat.lt_of_lt_of_le hg₀ hle₁
  exact (hk r1.1 r1.2.1 es₁ hle₁ hPa).hold hlen₁ hg₁ hgVal hAg₂ hSt₂ hLog₂⟩

private theorem agree_lookup_l {V : Nat → BitVec 64} {es es' : ESt} {i : Nat}
    (hext : es.Extends es') (hAg : Agree V es') (hi : i < es.vals.length) :
    es.v i = V i :=
  ((Agree.of_extends hext hAg) i hi).symm

private theorem getD_append_right_l {α : Type} (xs ys : List α) (d : α) (k : Nat) :
    (xs ++ ys).getD (xs.length + k) d = ys.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right xs.length k),
    Nat.add_sub_cancel_left]

private theorem agree_pushAll_l {V : Nat → BitVec 64} {es : ESt} {xs : List (BitVec 64)}
    (hAg : Agree V (es.pushAll xs)) (k : Nat) (hk : k < xs.length) :
    V (es.vals.length + k) = xs.getD k 0#64 := by
  have hlt : es.vals.length + k < (es.pushAll xs).vals.length := by
    show es.vals.length + k < (es.vals ++ xs).length
    rw [List.length_append]; omega
  rw [hAg (es.vals.length + k) hlt]; unfold ESt.pushAll ESt.v
  exact getD_append_right_l es.vals xs 0#64 k

private theorem map_v_eq_map_V_l {n : Nat} {V : Nat → BitVec 64} {es es' : ESt}
    (hext : es.Extends es') (hAg : Agree V es') (hlen : es.vals.length = n) :
    ∀ (ws : List (W .u64)), (∀ w ∈ ws, w.id < n) →
      (ws.map W.id).map es.v = ws.map (fun w => V w.id)
  | [], _ => rfl
  | w :: ws, hw => by
    simp only [List.map_cons, agree_lookup_l hext hAg (hlen ▸ hw w List.mem_cons_self)]
    rw [map_v_eq_map_V_l hext hAg hlen ws (fun u hu => hw u (List.mem_cons_of_mem _ hu))]

theorem wpL_mulW {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemWPLog heap Pcall V g gVal n es (mulW a b) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧
      V out.1.id = BitVec.ofNat 64 ((V a.id).toNat * (V b.id).toNat) ∧
      V out.2.id = BitVec.ofNat 64 ((V a.id).toNat * (V b.id).toNat / 2 ^ 64)) := ⟨by
  intro hlen _ _ hAg _ _
  dsimp only [runSem, mulW] at hAg ⊢
  let prod := (es.v a.id).toNat * (es.v b.id).toNat
  let es' := es.pushAll [BitVec.ofNat 64 prod, BitVec.ofNat 64 (prod / 2 ^ 64)]
  change Agree V es' at hAg
  have hext : es.Extends es' := ⟨[_, _], rfl⟩
  have hva := agree_lookup_l hext hAg (hlen ▸ ha)
  have hvb := agree_lookup_l hext hAg (hlen ▸ hb)
  have h0 := agree_pushAll_l hAg 0 (by simp)
  have h1 := agree_pushAll_l hAg 1 (by simp)
  rw [hlen, Nat.add_zero] at h0; rw [hlen] at h1
  refine ⟨by show n < n + 2; omega, by show n < n + 2; omega, by show n + 1 < n + 2; omega, ?_, ?_⟩
  · show V n = _; simpa [prod, hva, hvb] using h0
  · show V (n + 1) = _; simpa [prod, hva, hvb] using h1⟩

theorem wpL_consReadW {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {p : W .consPtr} (hp : p.id < n) :
    SemWPLog heap Pcall V g gVal n es (consReadW p) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧
      (gVal = true → V out.1.id = (heap (V p.id)).1 ∧ V out.2.id = (heap (V p.id)).2)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  dsimp only [runSem, consReadW] at hAg hSt hLog ⊢
  let es' := estep es (.consRead g.id p.id)
  change Agree V es' at hAg; change es'.status = 0#64 at hSt; change LogOk heap Pcall es'.log at hLog
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.consRead g.id p.id) rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.consRead g.id p.id) hSt
  have hvg := agree_lookup_l hext hAg (hlen ▸ hg)
  have hvp := agree_lookup_l hext hAg (hlen ▸ hp)
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  refine ⟨by show n < n + 2; omega, by show n < n + 2; omega, by show n + 1 < n + 2; omega, fun hgT => ?_⟩
  have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
  have hes' : es' = (es.ask (.read (V p.id))).pushAll
      [es.reply.getD 0 0#64, es.reply.getD 1 0#64] := by
    simp only [es', estep, readOp, hrT, ↓reduceIte, hvp]
  have hmem : (.read (V p.id), es.reply) ∈ es'.log := by
    rw [hes']; simp [ESt.pushAll, ESt.ask]
  have hrep := hLog.1 _ _ hmem
  have hAg' : Agree V ((es.ask (.read (V p.id))).pushAll [es.reply.getD 0 0#64, es.reply.getD 1 0#64]) :=
    hes' ▸ hAg
  have h0 := agree_pushAll_l hAg' 0 (by simp)
  have h1 := agree_pushAll_l hAg' 1 (by simp)
  simp only [ESt.ask, hlen, Nat.add_zero, hrep, List.getD_cons_zero, List.getD_cons_succ] at h0 h1
  exact ⟨h0, h1⟩⟩

theorem wpL_consAllocW {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {f s : W .u64} (hf : f.id < n) (hs : s.id < n) :
    SemWPLog heap Pcall V g gVal n es (consAllocW f s) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧ (gVal = true → heap (V out.id) = (V f.id, V s.id))) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  dsimp only [runSem, consAllocW] at hAg hSt hLog ⊢
  let es' := estep es (.consAlloc g.id f.id s.id)
  change Agree V es' at hAg; change es'.status = 0#64 at hSt; change LogOk heap Pcall es'.log at hLog
  have hext : es.Extends es' := (estep_vals_len_and_extends es (.consAlloc g.id f.id s.id) rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es (.consAlloc g.id f.id s.id) hSt
  have hvg := agree_lookup_l hext hAg (hlen ▸ hg)
  have hvf := agree_lookup_l hext hAg (hlen ▸ hf)
  have hvs := agree_lookup_l hext hAg (hlen ▸ hs)
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  refine ⟨by show n < n + 1; omega, by show n < n + 1; omega, fun hgT => ?_⟩
  have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
  have hes' : es' = (es.ask (.alloc [(V f.id, V s.id)])).pushAll [es.reply.getD 0 0#64] := by
    simp only [es', estep, allocOp, hrT, ↓reduceIte, hvf, hvs, ESt.push]
  have hmem : (.alloc [(V f.id, V s.id)], es.reply) ∈ es'.log := by
    rw [hes']; simp [ESt.pushAll, ESt.ask]
  obtain ⟨p, hp, halloc⟩ := hLog.2.1 _ _ hmem
  have hAg' : Agree V ((es.ask (.alloc [(V f.id, V s.id)])).pushAll [es.reply.getD 0 0#64]) :=
    hes' ▸ hAg
  have h0 := agree_pushAll_l hAg' 0 (by simp)
  simp only [ESt.ask, hlen, Nat.add_zero, hp, List.getD_cons_zero] at h0
  have hcell := halloc 0 (V f.id, V s.id) rfl
  simp only [BitVec.xor_zero] at hcell
  show heap (V n) = (V f.id, V s.id)
  rwa [h0]⟩

theorem wpL_call_generic {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {callee a0 a1 : W .u64} {carry : List (W .u64)} {adj : Bool}
    (hk : callee.id < n) (ha0 : a0.id < n) (ha1 : a1.id < n) (hcs : ∀ w ∈ carry, w.id < n) :
    SemWPLog heap Pcall V g gVal n es (fun g' => do
      let r ← CertSP.emitOp (.call g'.id callee.id a0.id a1.id (carry.map W.id) adj) rfl
      return (⟨r⟩ : W .u64)) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧
      (gVal = true → ∃ fIn fOut,
        Pcall ⟨V callee.id, V a0.id, V a1.id, fIn, V out.id, fOut, 0#64, carry.map (fun w => V w.id)⟩)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  dsimp only [runSem] at hAg hSt hLog ⊢
  let op : SOp := .call g.id callee.id a0.id a1.id (carry.map W.id) adj
  let es' := estep es op
  change Agree V es' at hAg; change es'.status = 0#64 at hSt; change LogOk heap Pcall es'.log at hLog
  have hext : es.Extends es' := (estep_vals_len_and_extends es op rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es op hSt
  have hvg := agree_lookup_l hext hAg (hlen ▸ hg)
  have hvk := agree_lookup_l hext hAg (hlen ▸ hk)
  have hva0 := agree_lookup_l hext hAg (hlen ▸ ha0)
  have hva1 := agree_lookup_l hext hAg (hlen ▸ ha1)
  have hvcs := map_v_eq_map_V_l hext hAg hlen carry hcs
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  refine ⟨by show n < n + 1; omega, by show n < n + 1; omega, fun hgT => ?_⟩
  have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
  have hes' : es' = ({ es.ask (.call (V callee.id) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id))) with
      fuel := es.reply.getD 1 0#64, status := es.reply.getD 2 0#64 } : ESt).pushAll [es.reply.getD 0 0#64] := by
    simp only [es', op, estep, callOp, hrT, ↓reduceIte, hvk, hva0, hva1, hvcs, ESt.push]
  have hAg' : Agree V (({ es.ask (.call (V callee.id) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id))) with
      fuel := es.reply.getD 1 0#64, status := es.reply.getD 2 0#64 } : ESt).pushAll [es.reply.getD 0 0#64]) :=
    hes' ▸ hAg
  have h0 := agree_pushAll_l hAg' 0 (by simp)
  simp only [ESt.ask, hlen, Nat.add_zero] at h0
  have hst2 : es.reply.getD 2 0#64 = 0#64 := by rw [hes'] at hSt; exact hSt
  have hmem : (.call (V callee.id) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), es.reply) ∈ es'.log := by
    rw [hes']; simp [ESt.pushAll, ESt.ask]
  have hpc := hLog.2.2 _ (List.mem_filterMap.mpr ⟨_, hmem, rfl⟩)
  change Pcall ⟨V callee.id, V a0.id, V a1.id, es.fuel, es.reply.getD 0 0#64, es.reply.getD 1 0#64, es.reply.getD 2 0#64, carry.map (fun w => V w.id)⟩ at hpc
  rw [hst2] at hpc
  refine ⟨es.fuel, es.reply.getD 1 0#64, ?_⟩
  show Pcall ⟨V callee.id, V a0.id, V a1.id, es.fuel, V n, es.reply.getD 1 0#64, 0#64, carry.map (fun w => V w.id)⟩
  rwa [h0]⟩

theorem wpL_callRow0W {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {src : Nat} {a0 a1 : W .u64} {carry : List (W .u64)}
    (ha0 : a0.id < n) (ha1 : a1.id < n) (hcs : ∀ w ∈ carry, w.id < n) :
    SemWPLog heap Pcall V g gVal n es (callRow0W src a0 a1 carry) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧
      (gVal = true → ∃ fIn fOut,
        Pcall ⟨BitVec.ofNat 64 src, V a0.id, V a1.id, fIn, V out.id, fOut, 0#64, carry.map (fun w => V w.id)⟩)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  dsimp only [runSem, callRow0W] at hAg hSt hLog ⊢
  let op : SOp := .callRow0 g.id src a0.id a1.id (carry.map W.id)
  let es' := estep es op
  change Agree V es' at hAg; change es'.status = 0#64 at hSt; change LogOk heap Pcall es'.log at hLog
  have hext : es.Extends es' := (estep_vals_len_and_extends es op rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es op hSt
  have hvg := agree_lookup_l hext hAg (hlen ▸ hg)
  have hva0 := agree_lookup_l hext hAg (hlen ▸ ha0)
  have hva1 := agree_lookup_l hext hAg (hlen ▸ ha1)
  have hvcs := map_v_eq_map_V_l hext hAg hlen carry hcs
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  refine ⟨by show n < n + 1; omega, by show n < n + 1; omega, fun hgT => ?_⟩
  have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
  have hes' : es' = ({ es.ask (.call (BitVec.ofNat 64 src) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id))) with
      fuel := es.reply.getD 1 0#64, status := es.reply.getD 2 0#64 } : ESt).pushAll [es.reply.getD 0 0#64] := by
    simp only [es', op, estep, callOp, hrT, ↓reduceIte, hva0, hva1, hvcs, ESt.push]
  have hAg' : Agree V (({ es.ask (.call (BitVec.ofNat 64 src) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id))) with
      fuel := es.reply.getD 1 0#64, status := es.reply.getD 2 0#64 } : ESt).pushAll [es.reply.getD 0 0#64]) :=
    hes' ▸ hAg
  have h0 := agree_pushAll_l hAg' 0 (by simp)
  simp only [ESt.ask, hlen, Nat.add_zero] at h0
  have hst2 : es.reply.getD 2 0#64 = 0#64 := by rw [hes'] at hSt; exact hSt
  have hmem : (.call (BitVec.ofNat 64 src) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), es.reply) ∈ es'.log := by
    rw [hes']; simp [ESt.pushAll, ESt.ask]
  have hpc := hLog.2.2 _ (List.mem_filterMap.mpr ⟨_, hmem, rfl⟩)
  change Pcall ⟨BitVec.ofNat 64 src, V a0.id, V a1.id, es.fuel, es.reply.getD 0 0#64, es.reply.getD 1 0#64, es.reply.getD 2 0#64, carry.map (fun w => V w.id)⟩ at hpc
  rw [hst2] at hpc
  refine ⟨es.fuel, es.reply.getD 1 0#64, ?_⟩
  show Pcall ⟨BitVec.ofNat 64 src, V a0.id, V a1.id, es.fuel, V n, es.reply.getD 1 0#64, 0#64, carry.map (fun w => V w.id)⟩
  rwa [h0]⟩

theorem wpL_lookW {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {src : Nat} {pos : StaticAt} {a0 a1 : W .u64} {carry : List (W .u64)}
    (ha0 : a0.id < n) (ha1 : a1.id < n) (hcs : ∀ w ∈ carry, w.id < n) :
    SemWPLog heap Pcall V g gVal n es (lookW src pos a0 a1 carry) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.1.id < n' ∧ out.2.2.1.id < n' ∧ out.2.2.2.id < n' ∧
      (gVal = true →
        Pcall ⟨BitVec.ofNat 64 src, V a0.id, V a1.id, V out.1.id, V out.2.1.id, V out.2.2.1.id, V out.2.2.2.id,
          carry.map (fun w => V w.id)⟩)) := ⟨by
  intro hlen hg hgVal hAg hSt hLog
  dsimp only [runSem, lookW] at hAg hSt hLog ⊢
  let op : SOp := .look g.id src pos a0.id a1.id (carry.map W.id)
  let es' := estep es op
  change Agree V es' at hAg; change es'.status = 0#64 at hSt; change LogOk heap Pcall es'.log at hLog
  have hext : es.Extends es' := (estep_vals_len_and_extends es op rfl).2
  have hSt₀ : es.status = 0#64 := estep_status_zero es op hSt
  have hvg := agree_lookup_l hext hAg (hlen ▸ hg)
  have hva0 := agree_lookup_l hext hAg (hlen ▸ ha0)
  have hva1 := agree_lookup_l hext hAg (hlen ▸ ha1)
  have hvcs := map_v_eq_map_V_l hext hAg hlen carry hcs
  have hruns : es.runs (es.v g.id) = gVal := by
    unfold ESt.runs; simp only [hSt₀, decide_true, Bool.true_and, hvg, hgVal]
  refine ⟨by show n < n + 4; omega, by show n < n + 4; omega, by show n + 1 < n + 4; omega,
    by show n + 2 < n + 4; omega, by show n + 3 < n + 4; omega, fun hgT => ?_⟩
  have hrT : es.runs (es.v g.id) = true := hruns.trans hgT
  have hes' : es' = (es.ask (.look (BitVec.ofNat 64 src) (V a0.id) (V a1.id) (carry.map (fun w => V w.id)))).pushAll
      [es.reply.getD 0 0#64, es.reply.getD 1 0#64, es.reply.getD 2 0#64, es.reply.getD 3 0#64] := by
    simp only [es', op, estep, lookOp, hrT, ↓reduceIte, hva0, hva1, hvcs]
  have hAg' : Agree V ((es.ask (.look (BitVec.ofNat 64 src) (V a0.id) (V a1.id) (carry.map (fun w => V w.id)))).pushAll
      [es.reply.getD 0 0#64, es.reply.getD 1 0#64, es.reply.getD 2 0#64, es.reply.getD 3 0#64]) :=
    hes' ▸ hAg
  have h0 := agree_pushAll_l hAg' 0 (by simp)
  have h1 := agree_pushAll_l hAg' 1 (by simp)
  have h2 := agree_pushAll_l hAg' 2 (by simp)
  have h3 := agree_pushAll_l hAg' 3 (by simp)
  simp only [ESt.ask, hlen, Nat.add_zero] at h0 h1 h2 h3
  have hmem : (.look (BitVec.ofNat 64 src) (V a0.id) (V a1.id) (carry.map (fun w => V w.id)), es.reply) ∈ es'.log := by
    rw [hes']; simp [ESt.pushAll, ESt.ask]
  have hpc := hLog.2.2 _ (List.mem_filterMap.mpr ⟨_, hmem, rfl⟩)
  change Pcall ⟨BitVec.ofNat 64 src, V a0.id, V a1.id, es.reply.getD 0 0#64, es.reply.getD 1 0#64, es.reply.getD 2 0#64, es.reply.getD 3 0#64, carry.map (fun w => V w.id)⟩ at hpc
  show Pcall ⟨BitVec.ofNat 64 src, V a0.id, V a1.id, V n, V (n + 1), V (n + 2), V (n + 3), carry.map (fun w => V w.id)⟩
  rwa [h0, h1, h2, h3]⟩

theorem wpL_withGuard_tail {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g cond : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {α : Type} {body : SemM α} {Goal : α → Nat → ESt → Prop}
    (hcond : cond.id < n)
    (hbody : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt),
      n < n₀ → g'.id < n₀ →
      SemWPLog heap Pcall V g' (gVal && (V cond.id).getLsbD 0) n₀ es_g body Goal) :
    SemWPLog heap Pcall V g gVal n es₀ (withGuard cond body) Goal := ⟨by
  intro hlen₀ hg₀ hgVal
  let mAnd : SemM (W .mask) := emitW .mask (.and g.id cond.id)
  let kBody : W .mask → SemM α := fun g' => fun _ => body g'
  have hEq : runSem (withGuard cond body) g n = runSem (mAnd >>= kBody) g n := rfl
  rw [hEq, runSem_bind]; dsimp only; rw [evalSOps_append]
  intro hAg₁ hSt₁ hLog₁
  let rAnd := runSem mAnd g n
  let es_g := evalSOps rAnd.2.2 es₀
  let rB := runSem (kBody rAnd.1) g rAnd.2.1
  have hAnd_wp := wp_andW (V := V) (g := g) (gVal := gVal) (es := es₀) hg₀ hcond
  have hB_wf := (body rAnd.1).wf rAnd.2.1 0 []
  dsimp only at hB_wf
  have hB_nof : ∀ op ∈ rB.2.2, op.noField = true := fun op hop =>
    hB_wf.2.2.2.2.2.1 op (List.mem_reverse.1 hop)
  have hext : es_g.Extends (evalSOps rB.2.2 es_g) := evalSOps_extends rB.2.2 es_g hB_nof
  have hAg_g : Agree V es_g := Agree.of_extends hext hAg₁
  have hSt_g : es_g.status = 0#64 := evalSOps_status_zero rB.2.2 es_g hSt₁
  obtain ⟨hn₀, hg'_lt, _, hvg'⟩ := hAnd_wp.hold hlen₀ hg₀ hgVal hAg_g hSt_g
  change V rAnd.1.id = V g.id &&& V cond.id at hvg'
  have hlen_g : es_g.vals.length = rAnd.2.1 :=
    ((mAnd g).wf n 0 []).2.2.2.2.2.2 es₀ hlen₀
  have hg'Bit : (V rAnd.1.id).getLsbD 0 = (gVal && (V cond.id).getLsbD 0) := by
    rw [hvg', BitVec.getLsbD_and, hgVal]
  exact (hbody rAnd.1 rAnd.2.1 es_g hn₀ hg'_lt).hold hlen_g hg'_lt hg'Bit hAg₁ hSt₁ hLog₁⟩

theorem wpL_withGuard_bind {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g cond : W .mask} {gVal : Bool} {n : Nat} {es₀ : ESt}
    {α β : Type} {body : SemM α} {k : α → SemM β}
    {Goal : β → Nat → ESt → Prop}
    (hcond : cond.id < n)
    (hbody : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt),
      n < n₀ → g'.id < n₀ →
      SemWPLog heap Pcall V g' (gVal && (V cond.id).getLsbD 0) n₀ es_g body (fun a n₁ es₁ =>
        n₀ ≤ n₁ → SemWPLog heap Pcall V g gVal n₁ es₁ (k a) Goal)) :
    SemWPLog heap Pcall V g gVal n es₀ (withGuard cond body >>= k) Goal :=
  (wpL_withGuard_tail hcond (fun g' n₀ es_g hn₀ hg' =>
    (hbody g' n₀ es_g hn₀ hg').weaken fun _ _ _ hle hwp => hwp hle)).step fun _ _ _ _ hwp => hwp

theorem wpL_pack32W {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {lo hi : W .u64} (hlo : lo.id < n) (hhi : hi.id < n) :
    SemWPLog heap Pcall V g gVal n es (pack32W lo hi) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧
      (gVal = true → (V lo.id).toNat < 2 ^ 32 ∧ (V hi.id).toNat < 2 ^ 32) ∧
      V out.id = V lo.id ||| (V hi.id <<< 32)) := by
  unfold pack32W
  apply (SemWPLog.ofSemWP (wp_constW 0x1_0000_0000#64)).step; intro lim n0 _ h0 ⟨hn0, hlim, _, hvlim⟩
  apply (SemWPLog.ofSemWP (wp_requireLtW (Nat.lt_of_lt_of_le hlo h0) hlim)).step; intro _ n1 _ h1 ⟨hn1, _, hltLo⟩
  have h01 := Nat.le_trans h0 h1
  apply (SemWPLog.ofSemWP (wp_requireLtW (Nat.lt_of_lt_of_le hhi h01) (Nat.lt_of_lt_of_le hlim h1))).step; intro _ n2 _ h2 ⟨hn2, _, hltHi⟩
  have h02 := Nat.le_trans h01 h2
  apply (SemWPLog.ofSemWP (wp_shlW (Nat.lt_of_lt_of_le hhi h02))).step; intro hiSh n3 _ h3 ⟨hn3, hsh, _, hvsh⟩
  refine (SemWPLog.ofSemWP (wp_orW (Nat.lt_of_lt_of_le hlo (Nat.le_trans h02 h3)) hsh)).weaken
    fun out n4 _ _ ⟨hn4, hout, _, hvout⟩ => ?_
  have hlimN : (0x1_0000_0000#64 : BitVec 64).toNat = 2 ^ 32 := rfl
  refine ⟨by omega, hout, fun hgT => ⟨?_, ?_⟩, by rw [hvout, hvsh]; rfl⟩
  · have := hltLo hgT; rwa [hvlim, hlimN] at this
  · have := hltHi hgT; rwa [hvlim, hlimN] at this

theorem wpL_split32W {heap : BitVec 64 → BitVec 64 × BitVec 64} {Pcall : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {x : W .u64} (hx : x.id < n) :
    SemWPLog heap Pcall V g gVal n es (split32W x) (fun out n' _ =>
      n ≤ n' ∧ out.1.id < n' ∧ out.2.id < n' ∧
      V out.1.id = extractField64 0 32 (V x.id) ∧
      V out.2.id = extractField64 32 32 (V x.id)) := by
  unfold split32W
  apply (SemWPLog.ofSemWP (wp_extractFieldW (off := 0) (width := 32) hx (by decide))).step
  intro lo n₁ _ hle₁ ⟨_, hlo, _, hvlo⟩
  apply (SemWPLog.ofSemWP (wp_extractFieldW (off := 32) (width := 32) (Nat.lt_of_lt_of_le hx hle₁) (by decide))).step
  intro hi n₂ _ hle₂ ⟨_, hhi, _, hvhi⟩
  exact SemWPLog.pure fun _ _ _ => ⟨Nat.le_trans hle₁ hle₂, Nat.lt_of_lt_of_le hlo hle₂, hhi, hvlo, hvhi⟩

/-- Generalized `semRegionC_no_slots` for `SemM.regionC` with arbitrary `ncarry`. -/
theorem semRegionC_no_slots {α : SemTy} (regionId : Nat) (name : String) (cost ncarry : Nat)
    (prog : SemM (W α)) :
    let r := (SemM.toSP prog).run { nvals := 2 + ncarry, nexts := 0, ops := [] }
    let src0 : SemSrc := { regionId, name, cost, ops := r.2.ops.reverse, ret := r.1, slotBase := 0, ncarry }
    SemM.regionC regionId name cost ncarry prog = src0 ∧
    (∀ op ∈ src0.ops, op.noField = true) ∧
    (SemReg.runX src0).nslot = 0 ∧
    (SemReg.runX src0).bx = [] := by
  dsimp only [SemM.regionC, SP.regionC, SemM.toSP]
  have hwf := (prog ⟨2 + ncarry⟩).wf (2 + ncarry + 1) 0 [.const (BitVec.allOnes 64)]
  dsimp only at hwf
  obtain ⟨h1, h2, h3, h4, _, h6, _⟩ := hwf
  have hrun : ((SemM.toSP prog).run { nvals := 2 + ncarry, nexts := 0, ops := [] }) =
      (((prog ⟨2 + ncarry⟩).act.run ⟨2 + ncarry + 1, 0, []⟩).1.id,
       { nvals := ((prog ⟨2 + ncarry⟩).act.run ⟨2 + ncarry + 1, 0, []⟩).2.nvals,
         nexts := 0,
         ops := ((prog ⟨2 + ncarry⟩).act.run ⟨2 + ncarry + 1, 0, []⟩).2.ops ++ [.const (BitVec.allOnes 64)] }) := by
    show (match (prog ⟨2 + ncarry⟩).act.run ⟨2 + ncarry + 1, 0, [.const (BitVec.allOnes 64)]⟩ with | (a, s) => (a.id, s)) = _
    cases hpair : (prog ⟨2 + ncarry⟩).act.run ⟨2 + ncarry + 1, 0, [.const (BitVec.allOnes 64)]⟩ with
    | mk a st =>
      cases st
      simp only [hpair] at h1 h2 h3 h4
      subst h1 h2 h3 h4; rfl
  have hnof : ∀ op ∈ (((SemM.toSP prog).run { nvals := 2 + ncarry, nexts := 0, ops := [] }).2.ops.reverse),
      op.noField = true := by
    intro op hop
    rw [hrun] at hop; dsimp only at hop
    rw [List.mem_reverse, List.mem_append, List.mem_singleton] at hop
    rcases hop with hp | rfl
    · exact h6 op hp
    · rfl
  let r := (SemM.toSP prog).run { nvals := 2 + ncarry, nexts := 0, ops := [] }
  let src0 : SemSrc := { regionId, name, cost, ops := r.2.ops.reverse, ret := r.1, slotBase := 0, ncarry }
  have hx : SemReg.runX src0 = x0 := by
    unfold SemReg.runX SemReg.run2
    exact foldl_stepX_x0_of_noField 0 src0.ops hnof _
  have hns : (SemReg.runX src0).nslot = 0 := by rw [hx]; rfl
  have hbx : (SemReg.runX src0).bx = [] := by rw [hx]; rfl
  refine ⟨?_, hnof, hns, hbx⟩
  change (if (SemReg.runX src0).nslot = 0 then src0 else _) = src0
  simp [hns]

/-- Top-level `SemWPLog` bridge for `SemM.regionC`: connects `evalSrc` + `LogOk` directly to `SemWPLog`! -/
theorem evalSrc_wpLogC {α : SemTy} (regionId : Nat) (name : String) (cost ncarry : Nat)
    (prog : SemM (W α))
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (Pcall : SRec → Prop)
    (a0 a1 fuelIn : BitVec 64) (cs : List (BitVec 64)) (hcsLen : cs.length = ncarry) (rs : List Reply)
    (Spec : BitVec 64 → Prop)
    (hwp : ∀ (V : Nat → BitVec 64) (es₁ : ESt),
      V 0 = a0 →
      V 1 = a1 →
      (∀ i, i < ncarry → V (2 + i) = cs.getD i 0#64) →
      SemWPLog heap Pcall V ⟨2 + ncarry⟩ true (2 + ncarry + 1) es₁ prog (fun retW _ _ => Spec (V retW.id)))
    (hstatus : (evalSrc (SemM.regionC regionId name cost ncarry prog) a0 a1 fuelIn cs rs).status = 0#64)
    (hlogOk : LogOk heap Pcall (evalSrc (SemM.regionC regionId name cost ncarry prog) a0 a1 fuelIn cs rs).log) :
    Spec (evalSrc (SemM.regionC regionId name cost ncarry prog) a0 a1 fuelIn cs rs).ret := by
  obtain ⟨hsrc, hnof, _, _⟩ := semRegionC_no_slots regionId name cost ncarry prog
  let src := SemM.regionC regionId name cost ncarry prog
  have hsrc' : src = _ := hsrc
  have hwf := (prog ⟨2 + ncarry⟩).wf (2 + ncarry + 1) 0 [.const (BitVec.allOnes 64)]
  dsimp only at hwf
  obtain ⟨h1, _, _, h4, _, _, _⟩ := hwf
  have hops : src.ops = .const (BitVec.allOnes 64) :: (runSem prog ⟨2 + ncarry⟩ (2 + ncarry + 1)).2.2 ∧
      src.ret = (runSem prog ⟨2 + ncarry⟩ (2 + ncarry + 1)).1.id := by
    rw [hsrc']
    show ((match (prog ⟨2 + ncarry⟩).act.run ⟨2 + ncarry + 1, 0, [.const (BitVec.allOnes 64)]⟩ with | (a, s) => (a.id, s)).2.ops.reverse = _) ∧
         ((match (prog ⟨2 + ncarry⟩).act.run ⟨2 + ncarry + 1, 0, [.const (BitVec.allOnes 64)]⟩ with | (a, s) => (a.id, s)).1 = _)
    cases hpair : (prog ⟨2 + ncarry⟩).act.run ⟨2 + ncarry + 1, 0, [.const (BitVec.allOnes 64)]⟩ with
    | mk a st =>
      dsimp only [runSem]
      simp only [hpair] at h1 h4
      rw [h4, List.reverse_append, List.reverse_singleton, List.singleton_append, h1]
      exact ⟨rfl, rfl⟩
  have hnof_src : ∀ op ∈ src.ops, op.noField = true := by rw [hsrc']; exact hnof
  let es₀ := einit src a0 a1 fuelIn cs rs
  have heval_eq : (src.ops.foldl estepX (es₀, [])).1 = evalSOps src.ops es₀ :=
    congrArg Prod.fst (foldl_estepX_eq_evalSOps src.ops hnof_src es₀)
  have hStF : (evalSOps src.ops es₀).status = 0#64 := by
    unfold evalSrc at hstatus; dsimp only at hstatus; rwa [heval_eq] at hstatus
  have hLogF : LogOk heap Pcall (evalSOps src.ops es₀).log := by
    unfold evalSrc at hlogOk; dsimp only at hlogOk; rwa [heval_eq] at hlogOk
  let es₁ := estep es₀ (.const (BitVec.allOnes 64))
  let rP := runSem prog ⟨2 + ncarry⟩ (2 + ncarry + 1)
  let esF := evalSOps rP.2.2 es₁
  have hesF_eq : evalSOps src.ops es₀ = esF := by rw [hops.1, evalSOps_cons]
  let V : Nat → BitVec 64 := fun i => esF.v i
  have hAgF : Agree V esF := fun _ _ => rfl
  have hStF' : esF.status = 0#64 := hesF_eq ▸ hStF
  have hLogF' : LogOk heap Pcall esF.log := hesF_eq ▸ hLogF
  have hp_nof : ∀ op ∈ rP.2.2, op.noField = true := fun op hop =>
    ((prog ⟨2 + ncarry⟩).wf (2 + ncarry + 1) 0 []).2.2.2.2.2.1 op (List.mem_reverse.1 hop)
  have hext₁F : es₁.Extends esF := evalSOps_extends rP.2.2 es₁ hp_nof
  have hAg₁ : Agree V es₁ := Agree.of_extends hext₁F hAgF
  have hlen₁ : es₁.vals.length = 2 + ncarry + 1 := by
    simp only [es₁, estep, ESt.push, ESt.pushAll, es₀, einit, List.length_append, List.length_cons,
      List.length_nil, hcsLen]; try omega
  have hV0 : V 0 = a0 := by
    rw [hAg₁ 0 (by omega)]; simp [es₁, estep, ESt.push, ESt.pushAll, ESt.v, es₀, einit]
  have hV1 : V 1 = a1 := by
    rw [hAg₁ 1 (by omega)]; simp [es₁, estep, ESt.push, ESt.pushAll, ESt.v, es₀, einit]
  have hVc : ∀ i, i < ncarry → V (2 + i) = cs.getD i 0#64 := by
    intro i hi
    rw [hAg₁ (2 + i) (by omega)]
    simp only [es₁, estep, ESt.push, ESt.pushAll, ESt.v, es₀, einit, List.cons_append, List.nil_append,
      List.getD_eq_getElem?_getD]
    have hidx : 2 + i = i + 2 := by omega
    rw [hidx]; simp only [List.getElem?_cons_succ]; rw [List.getElem?_append_left (by omega)]
  have hVg : V (2 + ncarry) = BitVec.allOnes 64 := by
    rw [hAg₁ (2 + ncarry) (by omega)]
    simp only [es₁, estep, ESt.push, ESt.pushAll, ESt.v, es₀, einit]
    have hlen0 : ([a0, a1] ++ cs).length = 2 + ncarry := by
      simp only [List.length_append, List.length_cons, List.length_nil, hcsLen]; try omega
    rw [← hlen0, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero]; rfl
  have hgBit : (V (2 + ncarry)).getLsbD 0 = true := by rw [hVg]; decide
  have hSpec := (hwp V es₁ hV0 hV1 hVc).hold hlen₁ (Nat.lt_succ_self (2 + ncarry)) hgBit hAgF hStF' hLogF'
  dsimp only [evalSrc]
  change Spec (if (src.ops.foldl estepX (es₀, [])).1.status = 0#64
    then (src.ops.foldl estepX (es₀, [])).1.v src.ret else 0#64)
  rw [heval_eq, hesF_eq, hStF']; simp only [↓reduceIte, hops.2]; exact hSpec

/-! ## 2. Pure Mathematical Specifications & Core Metatheorems -/

/-! ### 2A. Propositional CNF & LRAT RUP Soundness -/

/-- Literal encoded as `2 * var + sign` (`sign = 0` positive `x_v`, `sign = 1` negative `¬x_v`). -/
def evalLit (α : Nat → Bool) (lit : Nat) : Bool :=
  if lit % 2 = 0 then α (lit / 2) else !(α (lit / 2))

theorem evalLit_neg (α : Nat → Bool) (lit : Nat) :
    evalLit α (lit ^^^ 1) = !(evalLit α lit) := by
  unfold evalLit
  have h1 : (lit ^^^ 1) / 2 = lit / 2 := by
    have : (lit ^^^ 1) >>> 1 = lit >>> 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_xor]
      have h0 : Nat.testBit 1 (1 + i) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have : 1 / 2 ^ (1 + i) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
        simp [this]
      rw [h0, Bool.xor_false]
    simpa [Nat.shiftRight_eq_div_pow] using this
  have h2 : (lit ^^^ 1) % 2 = 1 - lit % 2 := by
    have htb : (lit ^^^ 1).testBit 0 = !(lit.testBit 0) := by
      rw [Nat.testBit_xor]; rfl
    simp only [Nat.testBit_zero] at htb
    have hmod : lit % 2 = 0 ∨ lit % 2 = 1 := by omega
    have hmod' : (lit ^^^ 1) % 2 = 0 ∨ (lit ^^^ 1) % 2 = 1 := by omega
    rcases hmod with h | h <;> rcases hmod' with h' | h'
    · rw [h, h'] at htb; simp at htb
    · omega
    · omega
    · rw [h, h'] at htb; simp at htb
  rw [h1, h2]
  by_cases hm : lit % 2 = 0
  · simp [hm]
  · have hm1 : lit % 2 = 1 := by omega
    simp [hm1]

abbrev Clause := List Nat
abbrev CNF := List Clause

def evalClause (α : Nat → Bool) (c : Clause) : Bool :=
  c.any (evalLit α)

def evalCNF (α : Nat → Bool) (cnf : CNF) : Bool :=
  cnf.all (evalClause α)

/-- Propositional unsatisfiability of a CNF formula. -/
def CNF.Unsat (cnf : CNF) : Prop :=
  ∀ α : Nat → Bool, evalCNF α cnf = false

theorem evalClause_nil (α : Nat → Bool) : evalClause α [] = false := rfl

theorem evalClause_false_iff (α : Nat → Bool) (c : Clause) :
    evalClause α c = false ↔ ∀ ℓ ∈ c, evalLit α ℓ = false := by
  unfold evalClause; simp [List.any_eq_false]

theorem evalClause_true_iff (α : Nat → Bool) (c : Clause) :
    evalClause α c = true ↔ ∃ ℓ ∈ c, evalLit α ℓ = true := by
  unfold evalClause; simp [List.any_eq_true]

theorem evalCNF_true_iff (α : Nat → Bool) (cnf : CNF) :
    evalCNF α cnf = true ↔ ∀ c ∈ cnf, evalClause α c = true := by
  unfold evalCNF; simp [List.all_eq_true]

/-- Unit-propagation lemma: if `α` satisfies clause `c` and falsifies every literal of `c` other
than `u`, then `α` MUST satisfy `u`. -/
theorem unit_prop_sound (α : Nat → Bool) (c : Clause) (u : Nat)
    (hsat : evalClause α c = true)
    (hother : ∀ ℓ ∈ c, ℓ ≠ u → evalLit α (ℓ ^^^ 1) = true) :
    evalLit α u = true := by
  obtain ⟨ℓ, hmem, hℓ⟩ := (evalClause_true_iff α c).mp hsat
  by_cases heq : ℓ = u
  · rwa [← heq]
  · have hneg := hother ℓ hmem heq
    rw [evalLit_neg, hℓ] at hneg; simp at hneg

/-- Conflict-clause lemma: if every literal `ℓ ∈ c` has `¬ℓ` true under `α`, then `c` is false. -/
theorem conflict_clause_false (α : Nat → Bool) (c : Clause)
    (hfals : ∀ ℓ ∈ c, evalLit α (ℓ ^^^ 1) = true) :
    evalClause α c = false := by
  rw [evalClause_false_iff]
  intro ℓ hmem
  have hneg := hfals ℓ hmem
  rw [evalLit_neg] at hneg
  cases h : evalLit α ℓ
  · rfl
  · rw [h] at hneg; simp at hneg

/-! ### 2B. Integer Linear Arithmetic & Farkas Refutation Soundness -/

/-- Decode a `SignedCoeff` into an exact mathematical integer `Int`. -/
def SignedCoeff.toInt (sc : SignedCoeff) : Int :=
  if sc.sign = 0#64 then Int.ofNat sc.mag.toNat else -(Int.ofNat sc.mag.toNat)

structure LinIneq where
  coeffs : List Int
  rhs    : Int
  deriving DecidableEq, Repr

abbrev LinSystem := List LinIneq

def dotInt (cs : List Int) (x : Nat → Int) : Int :=
  (List.range cs.length).foldl (fun acc j => acc + cs.getD j 0 * x j) 0

def LinIneq.Sat (x : Nat → Int) (ineq : LinIneq) : Prop :=
  dotInt ineq.coeffs x ≤ ineq.rhs

def LinSystem.Sat (x : Nat → Int) (sys : LinSystem) : Prop :=
  ∀ ineq ∈ sys, ineq.Sat x

/-- Unsatisfiability of an integer linear inequality system over `ℤ`. -/
def LinSystem.Unsat (sys : LinSystem) : Prop :=
  ∀ x : Nat → Int, ¬ sys.Sat x

theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc a => acc + f a) init = init + l.foldl (fun acc a => acc + f a) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a), Int.add_assoc]

private theorem foldl_sum_mul_left (l : List Nat) (c : Int) (f : Nat → Int) :
    l.foldl (fun acc i => acc + c * f i) 0 = c * l.foldl (fun acc i => acc + f i) 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift tl (fun i => c * f i) (c * f a), foldl_add_shift tl f (f a), ih, Int.mul_add]

private theorem foldl_sum_mul_right (l : List Nat) (f : Nat → Int) (c : Int) :
    l.foldl (fun acc i => acc + f i * c) 0 = l.foldl (fun acc i => acc + f i) 0 * c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift tl (fun i => f i * c) (f a * c), foldl_add_shift tl f (f a), ih, Int.add_mul]

private theorem foldl_sum_add (l : List Nat) (f g : Nat → Int) :
    l.foldl (fun acc i => acc + (f i + g i)) 0 =
      l.foldl (fun acc i => acc + f i) 0 + l.foldl (fun acc i => acc + g i) 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift tl (fun i => f i + g i) (f a + g a),
      foldl_add_shift tl f (f a), foldl_add_shift tl g (g a), ih]
    omega

private theorem foldl_sum_zero (l : List Nat) (f : Nat → Int) (hz : ∀ i ∈ l, f i = 0) :
    l.foldl (fun acc i => acc + f i) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons, hz a List.mem_cons_self, Int.add_zero]
    exact ih (fun i hi => hz i (List.mem_cons_of_mem _ hi))

private theorem foldl_sum_le (l : List Nat) (f g : Nat → Int) (hle : ∀ i ∈ l, f i ≤ g i) :
    l.foldl (fun acc i => acc + f i) 0 ≤ l.foldl (fun acc i => acc + g i) 0 := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift tl f (f a), foldl_add_shift tl g (g a)]
    have h1 := hle a List.mem_cons_self
    have h2 := ih (fun i hi => hle i (List.mem_cons_of_mem _ hi))
    omega

private theorem foldl_double_sum_swap (is js : List Nat) (f : Nat → Nat → Int) :
    is.foldl (fun acc i => acc + js.foldl (fun acc2 j => acc2 + f i j) 0) 0 =
      js.foldl (fun acc j => acc + is.foldl (fun acc2 i => acc2 + f i j) 0) 0 := by
  induction is with
  | nil =>
    simp only [List.foldl_nil]; symm; exact foldl_sum_zero js _ (fun _ _ => rfl)
  | cons i tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift tl (fun i' => js.foldl (fun acc2 j => acc2 + f i' j) 0) _, ih]
    rw [← foldl_sum_add js (fun j => f i j) (fun j => tl.foldl (fun acc2 i' => acc2 + f i' j) 0)]
    congr 1; funext acc j; rw [foldl_add_shift tl (fun i' => f i' j) (f i j)]

/-- **Integer Farkas Soundness Theorem (`farkas_unsat_sound`):**
If non-negative multipliers `lam : List Nat` satisfy `∑_i λ_i a_{i,j} = 0` for every column
`j < nVars` and `∑_i λ_i c_i < 0`, then the linear system `sys` is unsatisfiable over `ℤ`. -/
theorem farkas_unsat_sound (nVars : Nat) (sys : LinSystem) (lam : List Nat)
    (hlen : ∀ ineq ∈ sys, ineq.coeffs.length = nVars)
    (hcol : ∀ j < nVars,
      (List.range sys.length).foldl
        (fun acc i => acc + Int.ofNat (lam.getD i 0) * (sys.getD i ⟨[], 0⟩).coeffs.getD j 0) 0 = 0)
    (hrhs :
      (List.range sys.length).foldl
        (fun acc i => acc + Int.ofNat (lam.getD i 0) * (sys.getD i ⟨[], 0⟩).rhs) 0 < 0) :
    LinSystem.Unsat sys := by
  intro x hsat
  have hle_row : ∀ i ∈ List.range sys.length,
      Int.ofNat (lam.getD i 0) * dotInt (sys.getD i ⟨[], 0⟩).coeffs x ≤
        Int.ofNat (lam.getD i 0) * (sys.getD i ⟨[], 0⟩).rhs := by
    intro i hi
    have hlt : i < sys.length := List.mem_range.mp hi
    have hmem : sys.getD i ⟨[], 0⟩ ∈ sys := by
      have : sys.getD i ⟨[], 0⟩ = sys[i] := by simp [List.getD_eq_getElem?_getD, hlt]
      rw [this]; exact List.getElem_mem hlt
    exact Int.mul_le_mul_of_nonneg_left (hsat _ hmem) (Int.natCast_nonneg _)
  have hsum_le := foldl_sum_le (List.range sys.length) _ _ hle_row
  have hrow_eq : (List.range sys.length).foldl
      (fun acc i => acc + Int.ofNat (lam.getD i 0) * dotInt (sys.getD i ⟨[], 0⟩).coeffs x) 0 =
      (List.range sys.length).foldl
        (fun acc i => acc + (List.range nVars).foldl
          (fun acc2 j => acc2 + (Int.ofNat (lam.getD i 0) * (sys.getD i ⟨[], 0⟩).coeffs.getD j 0) * x j) 0) 0 := by
    have hpt : ∀ i ∈ List.range sys.length,
        Int.ofNat (lam.getD i 0) * dotInt (sys.getD i ⟨[], 0⟩).coeffs x =
        (List.range nVars).foldl
          (fun acc2 j => acc2 + (Int.ofNat (lam.getD i 0) * (sys.getD i ⟨[], 0⟩).coeffs.getD j 0) * x j) 0 := by
      intro i hi
      have hlt : i < sys.length := List.mem_range.mp hi
      have hmem : sys.getD i ⟨[], 0⟩ ∈ sys := by
        have : sys.getD i ⟨[], 0⟩ = sys[i] := by simp [List.getD_eq_getElem?_getD, hlt]
        rw [this]; exact List.getElem_mem hlt
      unfold dotInt
      rw [hlen _ hmem, ← foldl_sum_mul_left (List.range nVars) (Int.ofNat (lam.getD i 0))]
      congr 1; funext acc j; rw [Int.mul_assoc]
    clear hle_row hsum_le
    generalize hls : List.range sys.length = ls at hpt ⊢
    clear hls
    induction ls with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_add_shift tl (fun i => Int.ofNat (lam.getD i 0) * dotInt (sys.getD i ⟨[], 0⟩).coeffs x),
        foldl_add_shift tl (fun i => (List.range nVars).foldl (fun acc2 j => acc2 + Int.ofNat (lam.getD i 0) * (sys.getD i ⟨[], 0⟩).coeffs.getD j 0 * x j) 0),
        hpt a List.mem_cons_self, ih (fun i hi => hpt i (List.mem_cons_of_mem _ hi))]
  rw [hrow_eq, foldl_double_sum_swap] at hsum_le
  have hlhs_zero : (List.range nVars).foldl
      (fun acc j => acc + (List.range sys.length).foldl
        (fun acc2 i => acc2 + (Int.ofNat (lam.getD i 0) * (sys.getD i ⟨[], 0⟩).coeffs.getD j 0) * x j) 0) 0 = 0 := by
    apply foldl_sum_zero
    intro j hj
    rw [foldl_sum_mul_right, hcol j (List.mem_range.mp hj), Int.zero_mul]
  rw [hlhs_zero] at hsum_le
  omega

/-- Unsigned 64-bit `addNoOverflow` lemma: `a ≤ a + b` (unsigned) implies `a.toNat + b.toNat < 2^64`. -/
theorem bv64_add_no_overflow {a b : BitVec 64} (hle : a.toNat ≤ (a + b).toNat) :
    (a + b).toNat = a.toNat + b.toNat := by
  have hmod : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := BitVec.toNat_add a b
  have ha := a.isLt; have hb := b.isLt
  rw [hmod] at hle ⊢
  by_cases hlt : a.toNat + b.toNat < 2 ^ 64
  · exact Nat.mod_eq_of_lt hlt
  · have hsub : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by omega
    omega

/-! ### 2C. Characteristic-Safe CommRing `ℤ[x₀..x₃]` & 4-Prime Odd CRT (`M61` + 3 Primes) -/

/-- Packed 4-variable monomial exponent vector (`4 × 16`-bit lanes, each `< 2^15`). -/
def monLaneValid (m : BitVec 64) : Prop :=
  (m &&& 0x8000_8000_8000_8000#64) = 0#64

def monExp (m : BitVec 64) (v : Fin 4) : Nat :=
  (extractField64 (16 * v.val) 16 m).toNat

/-- Evaluate a packed 4-variable monomial in `ℤ`. -/
def monEval (env : Fin 4 → Int) (m : BitVec 64) : Int :=
  (env 0) ^ (monExp m 0) * (env 1) ^ (monExp m 1) *
  (env 2) ^ (monExp m 2) * (env 3) ^ (monExp m 3)

private theorem nat_div_add_of_carry_free {a b M : Nat} (hM : 0 < M)
    (hrem : a % M + b % M < M) :
    (a + b) / M = a / M + b / M ∧ (a + b) % M = a % M + b % M := by
  have ha : a = M * (a / M) + a % M := (Nat.div_add_mod a M).symm
  have hb : b = M * (b / M) + b % M := (Nat.div_add_mod b M).symm
  have hsum : a + b = M * (a / M + b / M) + (a % M + b % M) := by rw [Nat.mul_add]; omega
  exact ⟨by rw [hsum, Nat.mul_add_div hM, Nat.div_eq_of_lt hrem, Nat.add_zero],
    by rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]⟩

private theorem lane_lt_half_of_valid {m : BitVec 64} (h : monLaneValid m) (v : Fin 4) :
    monExp m v < 2 ^ 15 := by
  unfold monExp
  have hbit15 : (extractField64 (16 * v.val) 16 m).getLsbD 15 = false := by
    have hmask : (0x8000_8000_8000_8000#64 : BitVec 64).getLsbD (16 * v.val + 15) = true := by
      rcases v with ⟨_ | _ | _ | _ | k, hk⟩
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · omega
    have hzero := congrArg (fun x => x.getLsbD (16 * v.val + 15)) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmask, Bool.and_true] at hzero
    rw [extractField64_getLsbD (16 * v.val) 16 m (by omega) 15 (by decide)]
    simp [hzero]
  have hlt16 : (extractField64 (16 * v.val) 16 m).toNat < 2 ^ 16 :=
    extractField64_lt (16 * v.val) 16 m (by omega)
  have htb : ((extractField64 (16 * v.val) 16 m).toNat).testBit 15 = false := hbit15
  rw [Nat.testBit_eq_decide_div_mod_eq] at htb
  have hdiv0 : (extractField64 (16 * v.val) 16 m).toNat / 2 ^ 15 % 2 = 0 := by
    cases hd : decide ((extractField64 (16 * v.val) 16 m).toNat / 2 ^ 15 % 2 = 1)
    · have := of_decide_eq_false hd; omega
    · rw [hd] at htb; simp at htb
  have : 2 ^ 16 = 2 ^ 15 * 2 := by decide
  omega

private theorem monExp_eq_div_mod (m : BitVec 64) (v : Fin 4) :
    monExp m v = (m.toNat / 2 ^ (16 * v.val)) % 2 ^ 16 := by
  unfold monExp extractField64 bitMask64
  rcases v with ⟨_ | _ | _ | _ | k, hk⟩
  · simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, ↓reduceIte, show (16 : Nat) ≠ 64 by decide,
      BitVec.toNat_and, BitVec.toNat_ofNat]
    exact Nat.and_two_pow_sub_one_eq_mod m.toNat 16
  · simp only [show (16 : Nat) ≠ 0 by decide, show (16 : Nat) + 16 ≠ 64 by decide,
      ↓reduceIte, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    exact Nat.and_two_pow_sub_one_eq_mod (m.toNat / 2 ^ 16) 16
  · simp only [show 16 * 2 = 32 from rfl, show (32 : Nat) ≠ 0 by decide, show (32 : Nat) + 16 ≠ 64 by decide,
      ↓reduceIte, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    exact Nat.and_two_pow_sub_one_eq_mod (m.toNat / 2 ^ 32) 16
  · simp only [show 16 * 3 = 48 from rfl, show (48 : Nat) ≠ 0 by decide, show (48 : Nat) + 16 = 64 from rfl,
      ↓reduceIte, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hq : m.toNat / 2 ^ 48 < 2 ^ 16 := Nat.div_lt_of_lt_mul m.isLt
    exact (Nat.mod_eq_of_lt hq).symm
  · omega

private theorem mon_no_ovf_helper {q1 q2 r1 r2 : Nat}
    (hq1 : q1 < 2 ^ 15) (hq2 : q2 < 2 ^ 15) (hr1 : r1 < 2 ^ 48) (hr2 : r2 < 2 ^ 48) :
    (2 ^ 48 * q1 + r1) + (2 ^ 48 * q2 + r2) < 2 ^ 64 := by
  omega

/-- Carry-free packed monomial addition equals exponent-wise addition on all 4 lanes. -/
theorem monExp_add {m₁ m₂ : BitVec 64} (h₁ : monLaneValid m₁) (h₂ : monLaneValid m₂) (v : Fin 4) :
    monExp (m₁ + m₂) v = monExp m₁ v + monExp m₂ v := by
  have l0₁ := lane_lt_half_of_valid h₁ 0; have l0₂ := lane_lt_half_of_valid h₂ 0
  have l1₁ := lane_lt_half_of_valid h₁ 1; have l1₂ := lane_lt_half_of_valid h₂ 1
  have l2₁ := lane_lt_half_of_valid h₁ 2; have l2₂ := lane_lt_half_of_valid h₂ 2
  have l3₁ := lane_lt_half_of_valid h₁ 3; have l3₂ := lane_lt_half_of_valid h₂ 3
  rw [monExp_eq_div_mod] at l0₁ l0₂ l1₁ l1₂ l2₁ l2₂ l3₁ l3₂
  simp only [Fin.val_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at l0₁ l0₂
  have h0 := nat_div_add_of_carry_free (a := m₁.toNat) (b := m₂.toNat) (M := 2 ^ 16) (Nat.two_pow_pos 16) (by
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add l0₁ l0₂) (by decide))
  have h1 := nat_div_add_of_carry_free (a := m₁.toNat / 2 ^ 16) (b := m₂.toNat / 2 ^ 16) (M := 2 ^ 16) (Nat.two_pow_pos 16) (by
    have h16 : 16 * (1 : Fin 4).val = 16 := rfl
    rw [h16] at l1₁ l1₂
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add l1₁ l1₂) (by decide))
  have hdiv32₁ : m₁.toNat / 2 ^ 16 / 2 ^ 16 = m₁.toNat / 2 ^ 32 := by rw [Nat.div_div_eq_div_mul]
  have hdiv32₂ : m₂.toNat / 2 ^ 16 / 2 ^ 16 = m₂.toNat / 2 ^ 32 := by rw [Nat.div_div_eq_div_mul]
  have hdiv32s : (m₁.toNat + m₂.toNat) / 2 ^ 32 = m₁.toNat / 2 ^ 32 + m₂.toNat / 2 ^ 32 := by
    have : (m₁.toNat + m₂.toNat) / 2 ^ 32 = (m₁.toNat + m₂.toNat) / 2 ^ 16 / 2 ^ 16 := by
      rw [Nat.div_div_eq_div_mul]
    rw [this, h0.1, h1.1, hdiv32₁, hdiv32₂]
  have h2 := nat_div_add_of_carry_free (a := m₁.toNat / 2 ^ 32) (b := m₂.toNat / 2 ^ 32) (M := 2 ^ 16) (Nat.two_pow_pos 16) (by
    have : 16 * (2 : Fin 4).val = 32 := rfl; rw [this] at l2₁ l2₂
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add l2₁ l2₂) (by decide))
  have hdiv48₁ : m₁.toNat / 2 ^ 32 / 2 ^ 16 = m₁.toNat / 2 ^ 48 := by rw [Nat.div_div_eq_div_mul]
  have hdiv48₂ : m₂.toNat / 2 ^ 32 / 2 ^ 16 = m₂.toNat / 2 ^ 48 := by rw [Nat.div_div_eq_div_mul]
  have hdiv48s : (m₁.toNat + m₂.toNat) / 2 ^ 48 = m₁.toNat / 2 ^ 48 + m₂.toNat / 2 ^ 48 := by
    have : (m₁.toNat + m₂.toNat) / 2 ^ 48 = (m₁.toNat + m₂.toNat) / 2 ^ 32 / 2 ^ 16 := by
      rw [Nat.div_div_eq_div_mul]
    rw [this, hdiv32s, h2.1, hdiv48₁, hdiv48₂]
  have h3_lt : m₁.toNat / 2 ^ 48 < 2 ^ 15 ∧ m₂.toNat / 2 ^ 48 < 2 ^ 15 := by
    have h48 : 16 * (3 : Fin 4).val = 48 := rfl
    rw [h48] at l3₁ l3₂
    have hq1 : m₁.toNat / 2 ^ 48 < 2 ^ 16 := Nat.div_lt_of_lt_mul m₁.isLt
    have hq2 : m₂.toNat / 2 ^ 48 < 2 ^ 16 := Nat.div_lt_of_lt_mul m₂.isLt
    rw [Nat.mod_eq_of_lt hq1] at l3₁; rw [Nat.mod_eq_of_lt hq2] at l3₂
    exact ⟨l3₁, l3₂⟩
  have hno_ovf : m₁.toNat + m₂.toNat < 2 ^ 64 := by
    rw [← Nat.div_add_mod m₁.toNat (2 ^ 48), ← Nat.div_add_mod m₂.toNat (2 ^ 48)]
    exact mon_no_ovf_helper h3_lt.1 h3_lt.2
      (Nat.mod_lt m₁.toNat (Nat.two_pow_pos 48)) (Nat.mod_lt m₂.toNat (Nat.two_pow_pos 48))
  have hadd : (m₁ + m₂).toNat = m₁.toNat + m₂.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hno_ovf]
  rcases v with ⟨_ | _ | _ | _ | k, hk⟩
  · simp only [monExp_eq_div_mod, Nat.mul_zero, Nat.pow_zero, Nat.div_one, hadd]; exact h0.2
  · simp only [monExp_eq_div_mod, hadd, h0.1]; exact h1.2
  · simp only [monExp_eq_div_mod, show 16 * 2 = 32 from rfl, hadd, hdiv32s]; exact h2.2
  · simp only [monExp_eq_div_mod, show 16 * 3 = 48 from rfl, hadd, hdiv48s]
    have hs3 : m₁.toNat / 2 ^ 48 + m₂.toNat / 2 ^ 48 < 2 ^ 16 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add h3_lt.1 h3_lt.2) (by decide)
    rw [Nat.mod_eq_of_lt hs3, Nat.mod_eq_of_lt (Nat.lt_trans h3_lt.1 (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans h3_lt.2 (by decide))]
  · omega

/-- Homomorphism: packed monomial addition multiplies monomial evaluations in `ℤ`. -/
theorem monEval_add (env : Fin 4 → Int) {m₁ m₂ : BitVec 64}
    (h₁ : monLaneValid m₁) (h₂ : monLaneValid m₂) :
    monEval env (m₁ + m₂) = monEval env m₁ * monEval env m₂ := by
  unfold monEval
  rw [monExp_add h₁ h₂ 0, monExp_add h₁ h₂ 1, monExp_add h₁ h₂ 2, monExp_add h₁ h₂ 3,
    Int.pow_add, Int.pow_add, Int.pow_add, Int.pow_add]
  ac_rfl

theorem monEval_zero (env : Fin 4 → Int) : monEval env 0#64 = 1 := by
  have h0 : ∀ v : Fin 4, monExp 0#64 v = 0 := by
    intro v; rcases v with ⟨_ | _ | _ | _ | k, hk⟩
    · dsimp only [monExp]; decide
    · dsimp only [monExp]; decide
    · dsimp only [monExp]; decide
    · dsimp only [monExp]; decide
    · omega
  unfold monEval; simp [h0]

/-- Sparse multivariate polynomial in `ℤ[x₀, x₁, x₂, x₃]`. -/
abbrev SPoly := List (BitVec 64 × Int)

def SPoly.eval (env : Fin 4 → Int) : SPoly → Int
  | [] => 0
  | (m, c) :: rest => c * monEval env m + SPoly.eval env rest

/-- `∑_j cs_j · gens_j` evaluated at an integer point. -/
def SPoly.linComb (env : Fin 4 → Int) : List SPoly → List SPoly → Int
  | c :: cs, p :: ps => c.eval env * p.eval env + SPoly.linComb env cs ps
  | _, _ => 0

/-- Ideal membership: there are integer cofactor polynomials, one per generator, with
`g = ∑_j cs_j · gens_j` at every integer point. Integer polynomials that agree at every integer
point have the same coefficients, so this is membership in the ideal of `ℤ[x₀, x₁, x₂, x₃]` that
`gens` generate. -/
def PolyIdeal.Mem (gens : List SPoly) (g : SPoly) : Prop :=
  ∃ cs : List SPoly, cs.length = gens.length ∧
    ∀ env : Fin 4 → Int, g.eval env = SPoly.linComb env cs gens

theorem SPoly.linComb_replicate_nil (env : Fin 4 → Int) :
    ∀ gens : List SPoly, SPoly.linComb env (List.replicate gens.length []) gens = 0
  | [] => rfl
  | _ :: ps => by
    simp [List.replicate_succ, SPoly.linComb, SPoly.eval, SPoly.linComb_replicate_nil env ps]

/-- Adding the term `c · m` to the cofactor of generator `j` adds `c · m · gens_j`. -/
theorem SPoly.linComb_modify (env : Fin 4 → Int) (m : BitVec 64) (c : Int) :
    ∀ (cs gens : List SPoly) (j : Nat), cs.length = gens.length → j < gens.length →
      SPoly.linComb env (cs.modify j ((m, c) :: ·)) gens =
        SPoly.linComb env cs gens + c * monEval env m * (gens.getD j []).eval env
  | [], p :: ps, _, h, _ => by simp at h
  | _, [], _, _, hj => by simp at hj
  | a :: cs, p :: ps, 0, _, _ => by
    simp only [List.modify_zero_cons, SPoly.linComb, SPoly.eval, List.getD_cons_zero, Int.add_mul]
    omega
  | a :: cs, p :: ps, j + 1, h, hj => by
    simp only [List.modify_succ_cons, SPoly.linComb, List.getD_cons_succ]
    rw [SPoly.linComb_modify env m c cs ps j (by simpa using h) (by simpa using hj)]
    omega

/-- A member of the ideal vanishes at every common integer zero of the generators. The converse
fails: `x` vanishes wherever `x²` does. -/
theorem PolyIdeal.Mem.vanishes {gens : List SPoly} {g : SPoly} (h : PolyIdeal.Mem gens g)
    (env : Fin 4 → Int) (hzero : ∀ p ∈ gens, p.eval env = 0) : g.eval env = 0 := by
  obtain ⟨cs, hl, hg⟩ := h
  rw [hg env]
  clear hg hl
  induction gens generalizing cs with
  | nil => cases cs <;> rfl
  | cons p ps ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      simp only [SPoly.linComb]
      rw [hzero p List.mem_cons_self, Int.mul_zero, Int.zero_add]
      exact ih (fun q hq => hzero q (List.mem_cons_of_mem _ hq)) cs

/-- Exact signed-integer multiplication of two `SignedCoeff` values. -/
theorem signedCoeff_mul_eval (a b : SignedCoeff) (ha : a.WF) (hb : b.WF) :
    let signOut := a.sign ^^^ b.sign
    let magOut := a.mag.toNat * b.mag.toNat
    (if signOut = 0#64 then Int.ofNat magOut else -(Int.ofNat magOut)) = a.toInt * b.toInt := by
  unfold SignedCoeff.WF at ha hb
  unfold SignedCoeff.toInt
  have hsa : a.sign = 0#64 ∨ a.sign = 1#64 := by
    have hlt := ha.1; have h01 : a.sign.toNat = 0 ∨ a.sign.toNat = 1 := by omega
    rcases h01 with h | h
    · left; exact BitVec.eq_of_toNat_eq (by simpa using h)
    · right; exact BitVec.eq_of_toNat_eq (by simpa using h)
  have hsb : b.sign = 0#64 ∨ b.sign = 1#64 := by
    have hlt := hb.1; have h01 : b.sign.toNat = 0 ∨ b.sign.toNat = 1 := by omega
    rcases h01 with h | h
    · left; exact BitVec.eq_of_toNat_eq (by simpa using h)
    · right; exact BitVec.eq_of_toNat_eq (by simpa using h)
  rcases hsa with h | h <;> rcases hsb with h' | h' <;>
    (simp only [h, h', BitVec.xor_zero, BitVec.zero_xor, BitVec.xor_self, ↓reduceIte,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, Int.neg_mul, Int.mul_neg, Int.neg_neg];
     try rfl)

/-- Split unsigned-sum characterization of exact signed addition `a + b = o` in `ℤ`. -/
theorem signedCoeff_add_iff (a b o : SignedCoeff) :
    let posL : Nat := (if a.sign = 0#64 then a.mag.toNat else 0) +
                      (if b.sign = 0#64 then b.mag.toNat else 0) +
                      (if o.sign ≠ 0#64 then o.mag.toNat else 0)
    let negL : Nat := (if a.sign ≠ 0#64 then a.mag.toNat else 0) +
                      (if b.sign ≠ 0#64 then b.mag.toNat else 0) +
                      (if o.sign = 0#64 then o.mag.toNat else 0)
    posL = negL ↔ a.toInt + b.toInt = o.toInt := by
  unfold SignedCoeff.toInt
  by_cases ha : a.sign = 0#64 <;> by_cases hb : b.sign = 0#64 <;> by_cases ho : o.sign = 0#64 <;>
    simp [ha, hb, ho] <;> omega

/-! #### 4× 61-Bit Odd Primes (`M61` + 3 Pseudo-Mersenne Primes) & Exact CRT Soundness -/

def crtPrime0 : Nat := 2 ^ 61 - 1    -- M61 (0x1fffffffffffffff), δ₀ = 1
def crtPrime1 : Nat := 2 ^ 61 - 31   -- 0x1fffffffffffffe1, δ₁ = 31
def crtPrime2 : Nat := 2 ^ 61 - 45   -- 0x1fffffffffffffd3, δ₂ = 45
def crtPrime3 : Nat := 2 ^ 61 - 229  -- 0x1fffffffffffff1b, δ₃ = 229

def crtDelta0 : Nat := 1
def crtDelta1 : Nat := 31
def crtDelta2 : Nat := 45
def crtDelta3 : Nat := 229

def crtProd4 : Nat := crtPrime0 * crtPrime1 * crtPrime2 * crtPrime3

private theorem coprime_of_bezout {a b u v : Nat} (h : v * b + 1 = u * a) :
    Nat.Coprime a b := by
  unfold Nat.Coprime
  have hda : Nat.gcd a b ∣ u * a := Nat.dvd_trans (Nat.gcd_dvd_left a b) (Nat.dvd_mul_left a u)
  have hdb : Nat.gcd a b ∣ v * b := Nat.dvd_trans (Nat.gcd_dvd_right a b) (Nat.dvd_mul_left b v)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hdb).mp (h ▸ hda))

theorem crtPrimes_pairwise_coprime :
    Nat.Coprime crtPrime0 crtPrime1 ∧
    Nat.Coprime crtPrime0 crtPrime2 ∧
    Nat.Coprime crtPrime0 crtPrime3 ∧
    Nat.Coprime crtPrime1 crtPrime2 ∧
    Nat.Coprime crtPrime1 crtPrime3 ∧
    Nat.Coprime crtPrime2 crtPrime3 := by
  refine ⟨coprime_of_bezout (u := 2228981575573237457) (v := 2228981575573237486) rfl,
    coprime_of_bezout (u := 1100515981670172092) (v := 1100515981670172113) rfl,
    coprime_of_bezout (u := 1506888633214212126) (v := 1506888633214212275) rfl,
    coprime_of_bezout (u := 164703072086692422) (v := 164703072086692423) rfl,
    coprime_of_bezout (u := 477472542311926478) (v := 477472542311926519) rfl,
    coprime_of_bezout (u := 363420909060853902) (v := 363420909060853931) rfl⟩

theorem crtPrimes_odd_and_gt2 :
    crtPrime0 % 2 = 1 ∧ crtPrime1 % 2 = 1 ∧ crtPrime2 % 2 = 1 ∧ crtPrime3 % 2 = 1 ∧
    2 < crtPrime0 ∧ 2 < crtPrime1 ∧ 2 < crtPrime2 ∧ 2 < crtPrime3 := by
  decide

theorem crtProd4_gt_2pow243 : 2 ^ 243 < crtProd4 := by
  decide

/-- **4-Prime Odd CRT Exact Zero Theorem (`crt4_zero_of_l1_bound`):**
If an integer `z : Int` satisfies `|z| < p₀·p₁·p₂·p₃` (`> 2^243`) and `z ≡ 0 (mod p_k)` for all
four 61-bit odd primes `p₀, p₁, p₂, p₃`, then `z = 0` in `ℤ`! -/
theorem crt4_zero_of_l1_bound (z : Int)
    (hbound : z.natAbs < crtProd4)
    (h0 : z % Int.ofNat crtPrime0 = 0)
    (h1 : z % Int.ofNat crtPrime1 = 0)
    (h2 : z % Int.ofNat crtPrime2 = 0)
    (h3 : z % Int.ofNat crtPrime3 = 0) :
    z = 0 := by
  have toNatDvd : ∀ (p : Nat), z % Int.ofNat p = 0 → p ∣ z.natAbs := fun p hp =>
    Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hp)
  have d0 := toNatDvd crtPrime0 h0; have d1 := toNatDvd crtPrime1 h1
  have d2 := toNatDvd crtPrime2 h2; have d3 := toNatDvd crtPrime3 h3
  obtain ⟨c01, c02, c03, c12, c13, c23⟩ := crtPrimes_pairwise_coprime
  have d01 : crtPrime0 * crtPrime1 ∣ z.natAbs := Nat.Coprime.mul_dvd_of_dvd_of_dvd c01 d0 d1
  have d012 : crtPrime0 * crtPrime1 * crtPrime2 ∣ z.natAbs :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left c02 c12) d01 d2
  have dAll : crtProd4 ∣ z.natAbs :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left (Nat.Coprime.mul_left c03 c13) c23) d012 d3
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt dAll hbound)

/-- Pure specification of pseudo-Mersenne modular multiplication for `p = 2^61 - δ` (`δ ≤ 229`). -/
def mulMod61Pure (p delta a b : Nat) : Nat :=
  let prod := a * b
  let low61 := prod % 2 ^ 61
  let high61 := prod / 2 ^ 61
  let dProd := high61 * delta
  let dLow61 := dProd % 2 ^ 61
  let dHigh61 := dProd / 2 ^ 61
  let eProd := dHigh61 * delta
  let s0 := low61 + dLow61 + eProd
  let s1 := if p ≤ s0 then s0 - p else s0
  if p ≤ s1 then s1 - p else s1

/-- **Exact Soundness of Pseudo-Mersenne Modular Multiplication (`mulMod61Pure_sound`):**
For any `p = 2^61 - δ` with `1 ≤ δ ≤ 229` and `a, b < p`, `mulMod61Pure p δ a b = (a * b) % p`. -/
theorem mulMod61Pure_sound {p delta a b : Nat}
    (hp : p = 2 ^ 61 - delta) (hd1 : 1 ≤ delta) (hd2 : delta ≤ 229)
    (ha : a < p) (hb : b < p) :
    mulMod61Pure p delta a b = (a * b) % p ∧ mulMod61Pure p delta a b < p := by
  unfold mulMod61Pure; dsimp only
  have hpow61 : 2 ^ 61 = p + delta := by omega
  have hmod2 : 2 ^ 61 % p = delta % p := by
    rw [hpow61, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
  have hprod_lt : a * b < 2 ^ 61 * 2 ^ 61 := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have hhi_lt : a * b / 2 ^ 61 < 2 ^ 61 := Nat.div_lt_of_lt_mul hprod_lt
  have hd_lt : (a * b / 2 ^ 61) * delta < 2 ^ 61 * 229 := by
    have := Nat.mul_lt_mul_of_pos_right hhi_lt (show 0 < delta by omega)
    have := Nat.mul_le_mul_left (2 ^ 61) hd2; omega
  have hdhi_lt : (a * b / 2 ^ 61) * delta / 2 ^ 61 < 229 :=
    Nat.div_lt_of_lt_mul hd_lt
  have he_lt : (a * b / 2 ^ 61) * delta / 2 ^ 61 * delta < 229 * 229 := by
    have h1 := Nat.mul_lt_mul_of_pos_right hdhi_lt (show 0 < delta by omega)
    have h2 := Nat.mul_le_mul_left 229 hd2; omega
  have hlo1 := Nat.mod_lt (a * b) (Nat.two_pow_pos 61)
  have hlo2 := Nat.mod_lt ((a * b / 2 ^ 61) * delta) (Nat.two_pow_pos 61)
  let s0 := a * b % 2 ^ 61 + (a * b / 2 ^ 61) * delta % 2 ^ 61 + (a * b / 2 ^ 61) * delta / 2 ^ 61 * delta
  have hs0_lt : s0 < 3 * p := by
    change a * b % 2 ^ 61 + (a * b / 2 ^ 61) * delta % 2 ^ 61 + (a * b / 2 ^ 61) * delta / 2 ^ 61 * delta < 3 * p
    omega
  have hcong : s0 % p = (a * b) % p := by
    have hstep1 : (a * b) % p = ((a * b / 2 ^ 61) * delta + a * b % 2 ^ 61) % p := by
      have h1 : (2 ^ 61 * (a * b / 2 ^ 61) + a * b % 2 ^ 61) % p =
          ((a * b / 2 ^ 61) * delta + a * b % 2 ^ 61) % p := by
        rw [Nat.add_mod, Nat.mul_mod, hmod2, ← Nat.mul_mod, Nat.mul_comm delta _, ← Nat.add_mod]
      rwa [Nat.div_add_mod] at h1
    have hstep2 : ((a * b / 2 ^ 61) * delta) % p =
        ((a * b / 2 ^ 61) * delta / 2 ^ 61 * delta + (a * b / 2 ^ 61) * delta % 2 ^ 61) % p := by
      have h2 : (2 ^ 61 * ((a * b / 2 ^ 61) * delta / 2 ^ 61) + (a * b / 2 ^ 61) * delta % 2 ^ 61) % p =
          ((a * b / 2 ^ 61) * delta / 2 ^ 61 * delta + (a * b / 2 ^ 61) * delta % 2 ^ 61) % p := by
        rw [Nat.add_mod, Nat.mul_mod, hmod2, ← Nat.mul_mod, Nat.mul_comm delta _, ← Nat.add_mod]
      rwa [Nat.div_add_mod] at h2
    rw [hstep1]
    rw [Nat.add_mod ((a * b / 2 ^ 61) * delta), hstep2, ← Nat.add_mod]
    congr 1; dsimp only [s0]; omega
  let s1 := if p ≤ s0 then s0 - p else s0
  let s2 := if p ≤ s1 then s1 - p else s1
  have hs2_lt : s2 < p := by
    dsimp only [s2, s1]
    by_cases h1 : p ≤ s0
    · simp only [h1, ↓reduceIte]; by_cases h2 : p ≤ s0 - p <;> simp only [h2, ↓reduceIte] <;> omega
    · simp only [h1, ↓reduceIte]; omega
  have hs2_mod : s2 % p = s0 % p := by
    dsimp only [s2, s1]
    by_cases h1 : p ≤ s0
    · simp only [h1, ↓reduceIte]
      by_cases h2 : p ≤ s0 - p
      · simp only [h2, ↓reduceIte]
        have hsum : (s0 - p - p + 2 * p) % p = s0 % p := by
          congr 1; omega
        rw [← hsum, Nat.add_mul_mod_self_right]
      · simp only [h2, ↓reduceIte]
        have hsum : (s0 - p + p) % p = s0 % p := by
          congr 1; omega
        rw [← hsum, Nat.add_mod_right]
    · simp only [h1, ↓reduceIte]
  exact ⟨(Nat.mod_eq_of_lt hs2_lt).symm.trans (hs2_mod.trans hcong), hs2_lt⟩

/-- Pure Horner evaluation of a univariate polynomial (highest degree first) in `ℤ`. -/
def hornerEvalZ (r : Int) : List Int → Int → Int
  | [], acc => acc
  | c :: cs, acc => hornerEvalZ r cs (acc * r + c)

/-- Pure Horner `ℓ₁` magnitude bound accumulator. -/
def hornerL1 (rNat : Nat) : List Int → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => hornerL1 rNat cs (acc * rNat + c.natAbs)

theorem hornerEvalZ_natAbs_le (rNat : Nat) :
    ∀ (cs : List Int) (acc : Int) (b : Nat), acc.natAbs ≤ b →
      (hornerEvalZ (Int.ofNat rNat) cs acc).natAbs ≤ hornerL1 rNat cs b
  | [], acc, b, h => h
  | c :: cs, acc, b, h => by
    apply hornerEvalZ_natAbs_le rNat cs
    have hmul : (acc * Int.ofNat rNat).natAbs ≤ b * rNat := by
      rw [Int.natAbs_mul]; change acc.natAbs * rNat ≤ b * rNat; exact Nat.mul_le_mul_right rNat h
    have htri := Int.natAbs_add_le (acc * Int.ofNat rNat) c
    omega

/-! ### 2D. 0-Hash Ranked Union-Find Congruence Closure (`EquivRel` & `DefEq` Bridge) -/

/-- DAG node for EUF / HOL / Lean congruence closure. -/
inductive CcNode where
  | atom (sym : Nat)
  | app (f a : Nat)
  deriving DecidableEq, Repr

/-- Declarative equivalence + congruence closure generated by hypotheses `hyps` over DAG `nodes`. -/
inductive EquivRel (nodes : List CcNode) (hyps : List (Nat × Nat)) : Nat → Nat → Prop where
  | refl (u : Nat) : EquivRel nodes hyps u u
  | symm {u v : Nat} : EquivRel nodes hyps u v → EquivRel nodes hyps v u
  | trans {u v w : Nat} : EquivRel nodes hyps u v → EquivRel nodes hyps v w → EquivRel nodes hyps u w
  | hyp {u v : Nat} : (u, v) ∈ hyps → EquivRel nodes hyps u v
  | congApp {u v f a f' a' : Nat} :
      nodes[u]? = some (.app f a) →
      nodes[v]? = some (.app f' a') →
      EquivRel nodes hyps f f' →
      EquivRel nodes hyps a a' →
      EquivRel nodes hyps u v

/-- A single CC witness justification for node `u` with strict `rank` descent. -/
def CcNodeValid (nodes : List CcNode) (hyps : List (Nat × Nat))
    (rep rank : Nat → Nat) (u : Nat) : Prop :=
  (rep u = u) ∨
  (∃ hIdx < hyps.length, ∃ dir : Bool, ∃ v < nodes.length,
    (if dir then hyps[hIdx]? = some (v, u) else hyps[hIdx]? = some (u, v)) ∧
    rep v = rep u ∧ rank v < rank u) ∨
  (∃ target < nodes.length, ∃ f a f' a' : Nat,
    nodes[u]? = some (.app f a) ∧
    nodes[target]? = some (.app f' a') ∧
    f < nodes.length ∧ a < nodes.length ∧ f' < nodes.length ∧ a' < nodes.length ∧
    rep f = rep f' ∧ rep a = rep a' ∧ rep target = rep u ∧
    rank f < rank u ∧ rank f' < rank u ∧ rank a < rank u ∧ rank a' < rank u ∧
    rank target < rank u)

/-- **Well-Founded `ccRank` Induction Soundness (`cc_rank_induction_sound`):**
Every node `u < nodes.length` in a valid CC table satisfies `EquivRel nodes hyps u (rep u)`! -/
theorem cc_rank_induction_sound (nodes : List CcNode) (hyps : List (Nat × Nat))
    (rep rank : Nat → Nat)
    (hvalid : ∀ u < nodes.length, CcNodeValid nodes hyps rep rank u) :
    ∀ u < nodes.length, EquivRel nodes hyps u (rep u) := by
  have hstrong : ∀ (R : Nat) (u : Nat), u < nodes.length → rank u < R →
      EquivRel nodes hyps u (rep u) := by
    intro R
    induction R with
    | zero => intro _ _ hlt; omega
    | succ r ih =>
      intro u hu hru
      rcases hvalid u hu with hroot | hhyp | hcong
      · rw [hroot]; exact EquivRel.refl u
      · obtain ⟨_, _, dir, v, hv, hpair, hrep, hrlt⟩ := hhyp
        have hvEq : EquivRel nodes hyps v (rep v) := ih v hv (by omega)
        have huv : EquivRel nodes hyps u v := by
          cases dir
          · exact EquivRel.hyp (List.mem_of_getElem? hpair)
          · exact EquivRel.symm (EquivRel.hyp (List.mem_of_getElem? hpair))
        rw [hrep] at hvEq; exact EquivRel.trans huv hvEq
      · obtain ⟨target, ht, f, a, f', a', hnu, hnt, hf, ha, hf', ha', hrf, hra, hrt,
          hrlt_f, hrlt_f', hrlt_a, hrlt_a', hrlt_t⟩ := hcong
        have eq_f : EquivRel nodes hyps f f' :=
          EquivRel.trans (ih f hf (by omega))
            (by rw [hrf]; exact EquivRel.symm (ih f' hf' (by omega)))
        have eq_a : EquivRel nodes hyps a a' :=
          EquivRel.trans (ih a ha (by omega))
            (by rw [hra]; exact EquivRel.symm (ih a' ha' (by omega)))
        have eq_ut : EquivRel nodes hyps u target := EquivRel.congApp hnu hnt eq_f eq_a
        have eq_tr : EquivRel nodes hyps target (rep u) := by
          rw [← hrt]; exact ih target ht (by omega)
        exact EquivRel.trans eq_ut eq_tr
  intro u hu; exact hstrong (rank u + 1) u hu (Nat.lt_succ_self _)

/-- Final CC query discharge: `rep s = rep t` implies `EquivRel nodes hyps s t` in `O(1)`! -/
theorem cc_rep_eq_implies_equiv (nodes : List CcNode) (hyps : List (Nat × Nat))
    (rep rank : Nat → Nat)
    (hvalid : ∀ u < nodes.length, CcNodeValid nodes hyps rep rank u)
    {s t : Nat} (hs : s < nodes.length) (ht : t < nodes.length)
    (hrep : rep s = rep t) :
    EquivRel nodes hyps s t := by
  have es := cc_rank_induction_sound nodes hyps rep rank hvalid s hs
  have et := cc_rank_induction_sound nodes hyps rep rank hvalid t ht
  rw [hrep] at es; exact EquivRel.trans es (EquivRel.symm et)

/-- A typing of the DAG: node `u` denotes `interp u : ty u`, and an application node `f a` has
`f : ty a → ty u` with `ty u` free of the bound variable. Congruence closure merges nodes without
looking at types, so this is what makes a merge an equation: equal nodes then have the same type.
A node whose type depends on its argument is outside this statement. -/
structure CcTyping (T : TCtx) (Γ : LCtx) (nodes : List CcNode) (interp ty : Nat → Expr) : Prop where
  node : ∀ u, HasType T Γ (interp u) (ty u)
  app : ∀ u f a, nodes[u]? = some (.app f a) →
    interp u = .app (interp f) (interp a) ∧ ty f = .forallE (ty a) (ty u) ∧ (ty u).bvarRange = 0

/-- Over a typed DAG whose hypotheses are kernel equations between nodes of one type, congruent
nodes have the same type and the kernel equates them there. -/
theorem equivRel_implies_defEq (T : TCtx) (Γ : LCtx)
    (nodes : List CcNode) (hyps : List (Nat × Nat)) (interp ty : Nat → Expr)
    (htyped : CcTyping T Γ nodes interp ty)
    (hhyps : ∀ p ∈ hyps, ty p.1 = ty p.2 ∧ DefEq T Γ (interp p.1) (interp p.2) (ty p.1))
    {s t : Nat} (heq : EquivRel nodes hyps s t) :
    ty s = ty t ∧ DefEq T Γ (interp s) (interp t) (ty s) := by
  induction heq with
  | refl u => exact ⟨rfl, .refl (htyped.node u)⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.1 ▸ .symm ih.2⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, .trans ih1.2 (ih1.1 ▸ ih2.2)⟩
  | hyp hmem => exact hhyps _ hmem
  | congApp hu hv _ _ ihf iha =>
    obtain ⟨eu, tu, cu⟩ := htyped.app _ _ _ hu
    obtain ⟨ev, tv, _⟩ := htyped.app _ _ _ hv
    have hty := ihf.1
    rw [tu, tv] at hty
    have h := DefEq.congApp (tu ▸ ihf.2) iha.2
    rw [Expr.inst1, Expr.instAt_of_range_le _ 0 _ (Nat.le_of_eq cu)] at h
    exact ⟨(Expr.forallE.inj hty).2, by rw [eu, ev]; exact h⟩

section CcExample
open PanZk.ZkLean.ClosureNbeAndPropErasure

/-- `x : Nat`, `y : Nat := x`. -/
private def ccCtx : LCtx := [.ldecl 1 teethNat (.fvar 0), .cdecl 0 teethNat]
private def ccNodes : List CcNode := [.atom 0, .atom 1, .atom 2, .app 0 1, .app 0 2]
private def ccInterp : Nat → Expr
  | 0 => .const 3 []
  | 2 => .fvar 1
  | 3 => .app (.const 3 []) (.fvar 0)
  | 4 => .app (.const 3 []) (.fvar 1)
  | _ => .fvar 0
private def ccTy : Nat → Expr
  | 0 => .forallE teethNat teethNat
  | _ => teethNat

/-- The typing hypotheses hold of a DAG with a real merge: from `x ≡ y`, `succ x ≡ succ y : Nat`. -/
theorem equivRel_defEq_succ_example :
    DefEq teethTCtx ccCtx (.app (.const 3 []) (.fvar 0)) (.app (.const 3 []) (.fvar 1)) teethNat := by
  have hx : HasType teethTCtx ccCtx (.fvar 0) teethNat := hasType_of_search 5 (by decide +kernel)
  have hs : HasType teethTCtx ccCtx (.const 3 []) (.forallE teethNat teethNat) :=
    hasType_of_search 5 (by decide +kernel)
  have hxy : DefEq teethTCtx ccCtx (.fvar 0) (.fvar 1) teethNat :=
    .symm (.zetaFVar (x := 1) (ty := teethNat) rfl)
  have hT : CcTyping teethTCtx ccCtx ccNodes ccInterp ccTy := by
    refine ⟨fun u => ?_, fun u f a h => ?_⟩
    · rcases u with _ | _ | _ | _ | _ | u
      · exact hs
      · exact hx
      · exact hxy.right
      · exact .app hs hx
      · exact .app hs hxy.right
      · exact hx
    · rcases u with _ | _ | _ | _ | _ | u <;> simp [ccNodes] at h <;>
        (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩)
  exact (equivRel_implies_defEq teethTCtx ccCtx ccNodes [(1, 2)] ccInterp ccTy hT
    (by simpa [ccInterp, ccTy] using hxy) (s := 3) (t := 4)
    (.congApp rfl rfl (.refl 0) (.hyp (by simp)))).2

end CcExample

#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.equivRel_implies_defEq
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.equivRel_defEq_succ_example
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.crtPrimes_pairwise_coprime
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.crtPrimes_odd_and_gt2
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.crtProd4_gt_2pow243
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.crt4_zero_of_l1_bound
#assert_std_axioms PanZk.ZkLean.ReflectiveTacticBooks.mulMod61Pure_sound

end PanZk.ZkLean.ReflectiveTacticBooks
