import PanZk.Zkvm.SemDsl
import PanZk.Zkvm.SemVmBookDigest
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.EqSatAndCfgBooks` — `@eqsat_cert` Congruence/Rewrite DAG Checker, Universal Knuth LCRS CFG Parse-Tree Checker & Cold-Arm Branch Outliner Showcase

Single-source Lean 4 specification, `SemDsl` region books (`SVB7`), and kernel-checked soundness
theorems (`#assert_std_axioms`) for three post-ISA semantic zkVM architectures:

1. **`@eqsat_cert` E-Graph Equality-Saturation DAG Checker (`eqSatBook`):**
   * Hash-consed curried binary term arena `Sym(tag, lit)` / `App(f_u32, a_u32)` checked for
     strict topological acyclicity (`f < tid`, `a < tid`) in a 4-terms/lane `callNextW` sweep.
   * Indexed `ProofDag` cells `(ProofStepHdr, lhs_u32 | (rhs_u32 << 32))` with strict
     `prem_rank < my_rank` well-foundedness across narrow `SemDsl` step regions (`ReflSym`,
     `TransSym`, `CongrApp`, and 15 specialized `RuleInst` regions where unused rewrite rules
     have `0` activations and commit `0` bits via `RaggedSimdWordAndCo`).
   * Proves `eqSatBook_sound`: any accepted `BookSem` root `(e_start, e_opt)` implies
     `TermEquiv RtlAlgebraRule (termOf heap e_start) (termOf heap e_opt)`, plus negative
     cyclic-rank and unsound-rewrite falsifiability teeth.
   * `evalRtlNat` reads terms as unbounded naturals, where all fifteen rules hold
     (`rtlAlgebraRule_eval_sound`). Two of them, `divMulCancel` and `shrShlCancel`, fail for 64-bit words
     when the product or the shift overflows; whoever applies the result to machine words must show that
     it does not.

2. **Universal Knuth LCRS Context-Free Grammar Parse-Tree Checker (`lcrsCfgSemBook`):**
   * Hashes the production table (`A -> B C`, terminal byte classes `A -> [lo..hi]`, and `A -> ε`) and
     the input byte string in `TurboShake12` chains (`lcrs_verify_gram`, `lcrs_verify_input`) and settles
     on the hash of the two digests.
   * Checks post-order Knuth LCRS parse-tree nodes (`lcrs_leaf_loop`, `lcrs_internal_loop`, 4 nodes/lane)
     with strict post-order rank (`leftId < u`, `rightId < u`), packed 48-bit symbol+span checks,
     and `0` timestamp range-checks.
   * Proves `lcrsCfgBook_sound`: for any accepted `BookSem` root, the input bytes in the heap belong to
     `InCfgLang rules startSym inputBytes` for the rules in the heap, plus negative malformed-parse teeth.
     The theorem does not say that the two digests in the settled root are those of these rules and
     bytes: that is a statement about the two chain regions, which the parse loops do not use.

3. **`SemDsl` Cold-Arm Branch Outliner Showcase (`inlineBranchBook` vs `outlinedBranchBook`):**
   * Demonstrates `SemBookBuilder` + `sem_outline_arm` factoring a heavy cold branch arm into a
     dedicated callee region invoked via guarded `callW`, proven functionally equivalent via
     `wp_outlined_call` and `bookSem_outlined_arm_sound`.
-/

namespace PanZk.Zkvm.EqSatAndCfgBooks

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl

set_option autoImplicit false

/-! ## 0. Shared Bit-Packing & Heap/BookSem Weakest-Precondition Engine (`SemWPH`) -/

/-- Pack two 32-bit values `(lo, hi)` into a single 64-bit word. -/
def pack32 (lo hi : BitVec 64) : BitVec 64 :=
  (lo &&& 0xFFFFFFFF#64) ||| (hi <<< 32)

/-- Extract low 32-bit field (`lo32`). -/
def lo32 (w : BitVec 64) : BitVec 64 := w &&& 0xFFFFFFFF#64

/-- Extract high 32-bit field (`hi32`). -/
def hi32 (w : BitVec 64) : BitVec 64 := w >>> 32

theorem lo32_toNat_lt (w : BitVec 64) : (lo32 w).toNat < 2 ^ 32 := by
  have h := extractField64_lt 0 32 w (by decide)
  simpa [lo32, extractField64, bitMask64] using h

theorem hi32_toNat_lt (w : BitVec 64) : (hi32 w).toNat < 2 ^ 32 := by
  have h := extractField64_lt 32 32 w (by decide)
  simpa [hi32, extractField64] using h

theorem ofNat_toNat_id (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

theorem bitvec_add_toNat_of_lt {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

theorem bitvec_ofNat_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-- Helper: extract a logged call's `BookSem` derivation from `BookSem`'s inductive constructor. -/
theorem bookSem_call_of_mem {b : SemBook} {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {calls : List SRec}
    (hcalls : ∀ c ∈ calls, BookSem b heap sponge c)
    {log : List (Query × Reply)} (hfilt : log.filterMap callRec = calls)
    {qr : Query × Reply} (hmem : qr ∈ log) {c : SRec} (hcr : callRec qr = some c) :
    BookSem b heap sponge c := by
  apply hcalls c
  rw [← hfilt]
  exact List.mem_filterMap.mpr ⟨qr, hmem, hcr⟩

theorem extractField64_toNat (off width : Nat) (w : BitVec 64)
    (hw : off + width ≤ 64) (hlt : width < 64) :
    (extractField64 off width w).toNat = (w.toNat / 2 ^ off) % 2 ^ width := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 64
  · have hgt : (extractField64 off width w).getLsbD i = (extractField64 off width w).toNat.testBit i := rfl
    rw [← hgt, extractField64_getLsbD off width w hw i hi,
        Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm off i]; rfl
  · have h1 : (extractField64 off width w).toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le (extractField64 off width w).isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : (w.toNat / 2 ^ off) % 2 ^ width < 2 ^ i :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos width))
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- Every `estep` only appends to `ESt.log`. -/
theorem estep_log_prefix (es : ESt) (op : SOp) :
    ∃ extra, (estep es op).log = es.log ++ extra := by
  cases op <;> simp only [estep, trapOp, readOp, allocOp, hashReadOp, hashOp, hashAlOp,
    callOp, lookOp, peekOp, treadOp, blockOp, twistRdOp, twistWrOp, ESt.push, ESt.pushAll, ESt.ask]
  all_goals try split
  all_goals first
    | exact ⟨[], (List.append_nil _).symm⟩
    | exact ⟨[_], rfl⟩
    | exact ⟨[_, _], List.append_assoc _ _ _⟩

/-- Every `evalSOps` only appends to `ESt.log`. -/
theorem evalSOps_log_prefix : ∀ (ops : List SOp) (es : ESt),
    ∃ extra, (evalSOps ops es).log = es.log ++ extra
  | [], es => ⟨[], by simp⟩
  | op :: ops, es => by
    obtain ⟨e1, h1⟩ := estep_log_prefix es op
    obtain ⟨e2, h2⟩ := evalSOps_log_prefix ops (estep es op)
    exact ⟨e1 ++ e2, by rw [evalSOps_cons, h2, h1, List.append_assoc]⟩

/-- **Heap- & Call-Oracle-Aware Weakest-Precondition Judgment (`SemWPH`):**
Wraps `SemWP` with `ReplyOk heap sponge` and an arbitrary `CallOk : SRec → Prop` invariant
(`BookSem b heap sponge` for multi-region books, or `fun _ => True` for single-region teeth and
call-free callees). Because `ESt.log` is strictly append-only (`evalSOps_log_prefix`), every
intermediate read/alloc/hash/call effect directly yields its semantic fact with zero manual
log-concatenation boilerplate! -/
def SemWPH (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop) (CallOk : SRec → Prop)
    (V : Nat → BitVec 64) (g : W .mask) (gVal : Bool) (n : Nat) (es : ESt)
    {α : Type} (m : SemM α) (Post : α → Nat → ESt → Prop) : Prop :=
  SemWP V g gVal n es m (fun a n' es' =>
    (∀ qr ∈ es'.log, ReplyOk heap sponge qr) →
    (∀ qr ∈ es'.log, ∀ c, callRec qr = some c → CallOk c) →
    Post a n' es')

theorem SemWPH.pure {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {α : Type} {a : α} {Post : α → Nat → ESt → Prop}
    (h : Post a n es) : SemWPH heap sponge CallOk V g gVal n es (Pure.pure a) Post :=
  SemWP.pure fun _ _ _ _ _ => h

theorem SemWPH.of_semWP {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {α : Type} {m : SemM α} {P : α → Nat → ESt → Prop}
    (hm : SemWP V g gVal n es m P) : SemWPH heap sponge CallOk V g gVal n es m P :=
  hm.weaken fun _ _ _ _ hp _ _ => hp

theorem SemWPH.weaken {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {α : Type} {m : SemM α} {P Q : α → Nat → ESt → Prop}
    (hm : SemWPH heap sponge CallOk V g gVal n es m P)
    (himp : ∀ a n' es', n ≤ n' → P a n' es' → Q a n' es') :
    SemWPH heap sponge CallOk V g gVal n es m Q :=
  SemWP.weaken hm fun a n' es' hle hp hR hC => himp a n' es' hle (hp hR hC)

theorem SemWPH.step {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es₀ : ESt} {α β : Type} {m : SemM α} {k : α → SemM β}
    {P : α → Nat → ESt → Prop} {Goal : β → Nat → ESt → Prop}
    (hm : SemWPH heap sponge CallOk V g gVal n es₀ m P)
    (hk : ∀ a n₁ es₁, n ≤ n₁ → P a n₁ es₁ → SemWPH heap sponge CallOk V g gVal n₁ es₁ (k a) Goal) :
    SemWPH heap sponge CallOk V g gVal n es₀ (m >>= k) Goal := by
  unfold SemWPH at hm ⊢
  refine hm.step fun a n₁ es₁ hle hP => ⟨fun hlen₁ hg₁ hgVal hAg₂ hSt₂ hR₂ hC₂ => ?_⟩
  obtain ⟨extra, hextra⟩ := evalSOps_log_prefix (runSem (k a) g n₁).2.2 es₁
  have hR₁ : ∀ qr ∈ es₁.log, ReplyOk heap sponge qr := fun qr hmem =>
    hR₂ qr (by rw [hextra]; exact List.mem_append_left extra hmem)
  have hC₁ : ∀ qr ∈ es₁.log, ∀ c, callRec qr = some c → CallOk c := fun qr hmem c hcr =>
    hC₂ qr (by rw [hextra]; exact List.mem_append_left extra hmem) c hcr
  exact (hk a n₁ es₁ hle (hP hR₁ hC₁)).hold hlen₁ hg₁ hgVal hAg₂ hSt₂ hR₂ hC₂

theorem wph_withGuard_tail {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g cond : W .mask} {gVal : Bool}
    {n : Nat} {es₀ : ESt} {α : Type} {body : SemM α} {Goal : α → Nat → ESt → Prop}
    (hcond : cond.id < n)
    (hbody : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt), n < n₀ → g'.id < n₀ →
      SemWPH heap sponge CallOk V g' (gVal && (V cond.id).getLsbD 0) n₀ es_g body Goal) :
    SemWPH heap sponge CallOk V g gVal n es₀ (withGuard cond body) Goal :=
  wp_withGuard_tail hcond fun g' n₀ es_g hn hg' _ => hbody g' n₀ es_g hn hg'

theorem wph_withGuard_bind {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g cond : W .mask} {gVal : Bool}
    {n : Nat} {es₀ : ESt} {α β : Type} {body : SemM α} {k : α → SemM β}
    {Goal : β → Nat → ESt → Prop}
    (hcond : cond.id < n)
    (hbody : ∀ (g' : W .mask) (n₀ : Nat) (es_g : ESt), n < n₀ → g'.id < n₀ →
      SemWPH heap sponge CallOk V g' (gVal && (V cond.id).getLsbD 0) n₀ es_g body (fun a n₁ es₁ =>
        SemWPH heap sponge CallOk V g gVal n₁ es₁ (k a) Goal)) :
    SemWPH heap sponge CallOk V g gVal n es₀ (withGuard cond body >>= k) Goal :=
  (wph_withGuard_tail hcond hbody).step fun _ _ _ _ hwp => hwp

theorem wph_consReadW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {p : W .consPtr} (hp : p.id < n) :
    SemWPH heap sponge CallOk V g gVal n es (consReadW p) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧
      (gVal = true → V out.1.id = (heap (V p.id)).1 ∧ V out.2.id = (heap (V p.id)).2) ∧
      (gVal = false → V out.1.id = 0#64 ∧ V out.2.id = 0#64)) := by
  refine (wp_consReadW hp).weaken fun out n' es' _ ⟨hn, h1, h2, hT, hF⟩ hR _ => ?_
  refine ⟨hn, h1, h2, fun hgT => ?_, fun hgF => ⟨(hF hgF).2.1, (hF hgF).2.2⟩⟩
  obtain ⟨hlog, hv1, hv2⟩ := hT hgT
  have hmem : (.read (V p.id), es.reply) ∈ es'.log := by rw [hlog]; exact List.mem_append_right _ List.mem_cons_self
  have hok := hR _ hmem
  simp only [ReplyOk] at hok
  rw [hv1, hv2, hok]; exact ⟨rfl, rfl⟩

theorem wph_hashReadW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {p : W .hashPtr} (hp : p.id < n) :
    SemWPH heap sponge CallOk V g gVal n es (hashReadW p) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.1.id < n' ∧ out.2.2.1.id < n' ∧ out.2.2.2.id < n' ∧
      (gVal = true →
        V out.1.id = (heap (V p.id)).1 ∧
        V out.2.1.id = (heap (V p.id)).2 ∧
        V out.2.2.1.id = (heap (V p.id ^^^ 1#64)).1 ∧
        V out.2.2.2.id = (heap (V p.id ^^^ 1#64)).2)) := by
  refine (wp_hashReadW hp).weaken fun out n' es' _ ⟨hn, h1, h2, h3, h4, hT, _⟩ hR _ => ?_
  refine ⟨hn, h1, h2, h3, h4, fun hgT => ?_⟩
  obtain ⟨r0, r1, hlog, hv0, hv1, hv2, hv3⟩ := hT hgT
  have hm0 : (.read (V p.id), r0) ∈ es'.log := by rw [hlog]; exact List.mem_append_right _ (by simp)
  have hm1 : (.read (V p.id ^^^ 1#64), r1) ∈ es'.log := by rw [hlog]; exact List.mem_append_right _ (by simp)
  have ho0 := hR _ hm0
  have ho1 := hR _ hm1
  simp only [ReplyOk] at ho0 ho1
  rw [hv0, hv1, hv2, hv3, ho0, ho1]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem wph_hashAllocW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {v0 v1 v2 v3 : W .u64}
    (h0 : v0.id < n) (h1 : v1.id < n) (h2 : v2.id < n) (h3 : v3.id < n) :
    SemWPH heap sponge CallOk V g gVal n es (hashAllocW v0 v1 v2 v3) (fun out n' _ =>
      n < n' ∧ out.id < n' ∧
      (gVal = true →
        heap (V out.id) = (V v0.id, V v1.id) ∧
        heap (V out.id ^^^ 1#64) = (V v2.id, V v3.id))) := by
  refine (wp_hashAllocW h0 h1 h2 h3).weaken fun out n' es' _ ⟨hn, ho, hT, _⟩ hR _ => ?_
  refine ⟨hn, ho, fun hgT => ?_⟩
  obtain ⟨hlog, hvo⟩ := hT hgT
  have hm : (.alloc [(V v0.id, V v1.id), (V v2.id, V v3.id)], es.reply) ∈ es'.log := by
    rw [hlog]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨p, hr, hcells⟩ := hR _ hm
  have hp0 := hcells 0 (V v0.id, V v1.id) rfl
  have hp1 := hcells 1 (V v2.id, V v3.id) rfl
  simp only [BitVec.xor_zero] at hp0
  rw [hvo, hr]; exact ⟨hp0, hp1⟩

theorem wph_hash8W {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {w0 w1 w2 w3 w4 w5 w6 w7 : W .u64}
    (h0 : w0.id < n) (h1 : w1.id < n) (h2 : w2.id < n) (h3 : w3.id < n)
    (h4 : w4.id < n) (h5 : w5.id < n) (h6 : w6.id < n) (h7 : w7.id < n) :
    SemWPH heap sponge CallOk V g gVal n es (hash8W w0 w1 w2 w3 w4 w5 w6 w7) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.1.id < n' ∧ out.2.2.1.id < n' ∧ out.2.2.2.id < n' ∧
      (gVal = true →
        sponge ([V w0.id, V w1.id, V w2.id, V w3.id, V w4.id, V w5.id, V w6.id, V w7.id] ++
          [V out.1.id, V out.2.1.id, V out.2.2.1.id, V out.2.2.2.id]))) := by
  refine (wp_hash8W h0 h1 h2 h3 h4 h5 h6 h7).weaken fun out n' es' _ ⟨hn, h1, h2, h3, h4, hT, _⟩ hR _ => ?_
  refine ⟨hn, h1, h2, h3, h4, fun hgT => ?_⟩
  obtain ⟨hlog, hv0, hv1, hv2, hv3⟩ := hT hgT
  have hm := hR _ (by rw [hlog]; exact List.mem_append_right _ List.mem_cons_self)
  rw [hv0, hv1, hv2, hv3]
  exact replyOk_hash4 hm

theorem wph_callW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {callee a0 a1 : W .u64} {carry : List (W .u64)}
    (hk : callee.id < n) (h0 : a0.id < n) (h1 : a1.id < n) (hc : ∀ w ∈ carry, w.id < n) :
    SemWPH heap sponge CallOk V g gVal n es (callW callee a0 a1 carry) (fun ret n' _ =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        ∃ fIn fOut : BitVec 64,
          CallOk ⟨V callee.id, V a0.id, V a1.id, fIn, V ret.id, fOut, 0#64, carry.map (fun w => V w.id)⟩) ∧
      (gVal = false → V ret.id = 0#64)) := by
  refine (wp_callW hk h0 h1 hc).weaken fun ret n' es' _ ⟨hn, hret, hT, hF⟩ _ hC => ?_
  refine ⟨hn, hret, fun hgT => ?_, fun hgF => (hF hgF).2⟩
  obtain ⟨r, hlog, hvr, _, hst⟩ := hT hgT
  have hm : (.call (V callee.id) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r) ∈ es'.log := by
    rw [hlog]; exact List.mem_append_right _ List.mem_cons_self
  have hsem := hC _ hm ⟨V callee.id, V a0.id, V a1.id, es.fuel, r.getD 0 0#64, r.getD 1 0#64, r.getD 2 0#64,
    carry.map (fun w => V w.id)⟩ rfl
  rw [← hvr, hst] at hsem
  exact ⟨es.fuel, r.getD 1 0#64, hsem⟩

theorem wph_callNextW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {callee a0 a1 : W .u64} {carry : List (W .u64)}
    (hk : callee.id < n) (h0 : a0.id < n) (h1 : a1.id < n) (hc : ∀ w ∈ carry, w.id < n) :
    SemWPH heap sponge CallOk V g gVal n es (callNextW callee a0 a1 carry) (fun ret n' _ =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        ∃ fIn fOut : BitVec 64,
          CallOk ⟨V callee.id, V a0.id, V a1.id, fIn, V ret.id, fOut, 0#64, carry.map (fun w => V w.id)⟩) ∧
      (gVal = false → V ret.id = 0#64)) := by
  refine (wp_callNextW hk h0 h1 hc).weaken fun ret n' es' _ ⟨hn, hret, hT, hF⟩ _ hC => ?_
  refine ⟨hn, hret, fun hgT => ?_, fun hgF => (hF hgF).2⟩
  obtain ⟨r, hlog, hvr, _, hst⟩ := hT hgT
  have hm : (.call (V callee.id) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r) ∈ es'.log := by
    rw [hlog]; exact List.mem_append_right _ List.mem_cons_self
  have hsem := hC _ hm ⟨V callee.id, V a0.id, V a1.id, es.fuel, r.getD 0 0#64, r.getD 1 0#64, r.getD 2 0#64,
    carry.map (fun w => V w.id)⟩ rfl
  rw [← hvr, hst] at hsem
  exact ⟨es.fuel, r.getD 1 0#64, hsem⟩

theorem wph_outlineCallW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop}
    {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} (arm : OutlinedArm) {a0 a1 : W .u64} {carry : List (W .u64)}
    (h0 : a0.id < n) (h1 : a1.id < n) (hc : ∀ w ∈ carry, w.id < n) :
    SemWPH heap sponge CallOk V g gVal n es (outlineCallW arm a0 a1 carry) (fun ret n' _ =>
      n < n' ∧ ret.id < n' ∧
      (gVal = true →
        ∃ fIn fOut : BitVec 64,
          CallOk ⟨BitVec.ofNat 64 arm.regionId, V a0.id, V a1.id, fIn, V ret.id, fOut, 0#64, carry.map (fun w => V w.id)⟩) ∧
      (gVal = false → V ret.id = 0#64)) := by
  refine (wp_outlined_call arm h0 h1 hc).weaken fun ret n' es' _ ⟨hn, hret, hT, hF⟩ _ hC => ?_
  refine ⟨hn, hret, fun hgT => ?_, fun hgF => (hF hgF).2⟩
  obtain ⟨r, hlog, hvr, _, hst⟩ := hT hgT
  have hm : (.call (BitVec.ofNat 64 arm.regionId) (V a0.id) (V a1.id) es.fuel (carry.map (fun w => V w.id)), r) ∈ es'.log := by
    rw [hlog]; exact List.mem_append_right _ List.mem_cons_self
  have hsem := hC _ hm ⟨BitVec.ofNat 64 arm.regionId, V a0.id, V a1.id, es.fuel, r.getD 0 0#64, r.getD 1 0#64, r.getD 2 0#64,
    carry.map (fun w => V w.id)⟩ rfl
  rw [← hvr, hst] at hsem
  exact ⟨es.fuel, r.getD 1 0#64, hsem⟩

/-- Top-level bridge from `Runs` + subcall `BookSem` to `SemWPH` on `SemM.regionC`. -/
theorem SemWPH.of_runsC {b : SemBook} {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {α : SemTy}
    (rid : Nat) (name : String) (cost ncarry : Nat) (prog : SemM (W α))
    (rec : SRec) (calls : List SRec)
    (hcalls : ∀ c ∈ calls, BookSem b heap sponge c)
    (hclen : rec.carry.length = ncarry)
    (rs : List Reply)
    (hret : (evalSrc (SemM.regionC rid name cost ncarry prog) rec.arg0 rec.arg1 rec.fuelIn rec.carry rs).ret = rec.ret)
    (hst : (evalSrc (SemM.regionC rid name cost ncarry prog) rec.arg0 rec.arg1 rec.fuelIn rec.carry rs).status = 0#64)
    (hfilt : (evalSrc (SemM.regionC rid name cost ncarry prog) rec.arg0 rec.arg1 rec.fuelIn rec.carry rs).log.filterMap callRec = calls)
    (hlogOk : ∀ qr ∈ (evalSrc (SemM.regionC rid name cost ncarry prog) rec.arg0 rec.arg1 rec.fuelIn rec.carry rs).log,
      ReplyOk heap sponge qr)
    (Spec : BitVec 64 → Prop)
    (hwp : ∀ (V : Nat → BitVec 64) (es₁ : ESt),
      V 0 = rec.arg0 →
      V 1 = rec.arg1 →
      (∀ i < ncarry, V (2 + i) = rec.carry.getD i 0#64) →
      SemWPH heap sponge (BookSem b heap sponge) V ⟨2 + ncarry⟩ true (3 + ncarry) es₁ prog (fun retW _ _ => Spec (V retW.id))) :
    Spec rec.ret := by
  have hres := (SemM.evalSrcC_wp rid name cost ncarry prog rec.arg0 rec.arg1 rec.fuelIn rec.carry hclen rs
    (fun ret log =>
      (∀ qr ∈ log, ReplyOk heap sponge qr) →
      (∀ qr ∈ log, ∀ c, callRec qr = some c → BookSem b heap sponge c) →
      Spec ret)
    (fun V es₁ h0 h1 hc _ => hwp V es₁ h0 h1 hc) hst).2
  rw [← hret]
  exact hres hlogOk fun qr hmem c hcr => bookSem_call_of_mem hcalls hfilt hmem hcr

/-- Single-region bridge (no `BookSem` needed: `CallOk := fun _ => True`), for call-free callees and negative teeth. -/
theorem SemWPH.of_evalSrc {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {α : SemTy}
    (rid : Nat) (name : String) (cost : Nat) (prog : SemM (W α))
    (a0 a1 fuelIn : BitVec 64) (rs : List Reply)
    (hst : (evalSrc (SemM.region rid name cost prog) a0 a1 fuelIn [] rs).status = 0#64)
    (hlogOk : ∀ qr ∈ (evalSrc (SemM.region rid name cost prog) a0 a1 fuelIn [] rs).log,
      ReplyOk heap sponge qr)
    (Spec : BitVec 64 → Prop)
    (hwp : ∀ (V : Nat → BitVec 64) (es₁ : ESt),
      V 0 = a0 → V 1 = a1 →
      SemWPH heap sponge (fun _ => True) V ⟨2⟩ true 3 es₁ prog (fun retW _ _ => Spec (V retW.id))) :
    Spec (evalSrc (SemM.region rid name cost prog) a0 a1 fuelIn [] rs).ret :=
  (SemM.evalSrc_wp rid name cost prog a0 a1 fuelIn rs
    (fun ret log => (∀ qr ∈ log, ReplyOk heap sponge qr) → (∀ qr ∈ log, ∀ c, callRec qr = some c → True) → Spec ret)
    (fun V es₁ h0 h1 _ => hwp V es₁ h0 h1) hst).2 hlogOk (fun _ _ _ _ => trivial)

/-! ### Automated `sem_wph_vcgen` Tactic over `SemWPH` -/

/-- Reduce phantom-cast wire wrappers before calling `omega`. -/
macro "sem_wph_omega" : tactic =>
  `(tactic| ((try dsimp only [W.toU64, W.toConsPtr, W.toHashPtr, W.fromConsPtr, W.fromHashPtr]); first | assumption | omega))

private theorem carry_nil {n : Nat} : ∀ w ∈ ([] : List (W .u64)), w.id < n :=
  fun _ h => nomatch h

private theorem carry_cons {n : Nat} {x : W .u64} {xs : List (W .u64)}
    (hx : x.id < n) (hxs : ∀ w ∈ xs, w.id < n) : ∀ w ∈ x :: xs, w.id < n := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hmem
  · exact hx
  · exact hxs w hmem

macro "sem_wph_carry_bounds" : tactic =>
  `(tactic| (
    repeat (refine carry_cons (by sem_wph_omega) ?_)
    exact carry_nil
  ))

section SemWphVcgen
open Lean Meta Elab Tactic

elab "sem_wph_step" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  unless tgt.isAppOfArity ``SemWPH 11 do
    throwError "sem_wph_step: goal is not SemWPH"
  let m := ((tgt.getAppArgs)[9]!).consumeMData
  if m.isLet then
    evalTactic (← `(tactic| dsimp only))
  else if m.isAppOfArity ``Bind.bind 6 then
    let headOp := ((m.getAppArgs)[4]!).consumeMData
    if headOp.isLet then
      evalTactic (← `(tactic| dsimp only)); return
    match headOp.getAppFn.constName? with
    | some n =>
      if n == ``Bind.bind then evalTactic (← `(tactic| rw [sem_bind_assoc]))
      else if n == ``Pure.pure then evalTactic (← `(tactic| (rw [sem_pure_bind]; try dsimp only)))
      else if n == ``whenW then evalTactic (← `(tactic| refine wph_withGuard_bind (by sem_wph_omega) (fun _ _ _ _ _ => ?_)))
      else if n == ``withGuard then evalTactic (← `(tactic| refine wph_withGuard_bind (by sem_wph_omega) (fun _ _ _ _ _ => ?_)))
      else if n == ``consReadW then evalTactic (← `(tactic| (refine (wph_consReadW (by sem_wph_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``hashReadW then evalTactic (← `(tactic| (refine (wph_hashReadW (by sem_wph_omega)).step ?_; intro _ _ _ _ ⟨_, _, _, _, _, _⟩)))
      else if n == ``hashAllocW then evalTactic (← `(tactic| (refine SemWPH.step (wph_hashAllocW ?_ ?_ ?_ ?_) (fun _ _ _ _ ⟨_, _, _⟩ => ?_); all_goals try sem_wph_omega)))
      else if n == ``hash8W then evalTactic (← `(tactic| (refine SemWPH.step (wph_hash8W ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (fun _ _ _ _ ⟨_, _, _, _, _, _⟩ => ?_); all_goals first | sem_wph_omega | exact Nat.lt_of_lt_of_le (by assumption) (by assumption) | skip)))
      else if n == ``callW then evalTactic (← `(tactic| (refine (wph_callW (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_carry_bounds)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``callNextW then evalTactic (← `(tactic| (refine (wph_callNextW (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_carry_bounds)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``outlineCallW then evalTactic (← `(tactic| (refine (wph_outlineCallW _ (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_carry_bounds)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``arg0W then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_arg0W _ (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``arg1W then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_arg1W _ (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``carryInW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_carryInW _ _ (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _, _⟩)))
      else if n == ``constW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_constW _)).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``xorW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_xorW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``andW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_andW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``orW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_orW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``notW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_notW (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``shlW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_shlW (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``shrW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_shrW (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``rotr64W then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_rotr64W (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``addW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_addW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``subW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_subW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``addKW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_addKW (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``subKW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_subKW (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``isZeroW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_isZeroW (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``neZeroW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_neZeroW (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``bit0W then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_bit0W (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``eqW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_eqW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``ltW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_ltW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``leW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_leW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``muxW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_muxW (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``trapWhenW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_trapWhenW (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_requireW (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireEqW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_requireEqW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireLtW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_requireLtW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``requireLeW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_requireLeW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else if n == ``extractFieldW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_extractFieldW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _, _⟩)))
      else if n == ``requireZeroFieldW then evalTactic (← `(tactic| (refine (SemWPH.of_semWP (wp_requireZeroFieldW (by sem_wph_omega) (by sem_wph_omega))).step ?_; intro _ _ _ _ ⟨_, _, _⟩)))
      else throwError s!"sem_wph_step: unhandled head op '{n}'"
    | none => throwError "sem_wph_step: non-constant head op"
  else
    match m.getAppFn.constName? with
    | some n =>
      if n == ``Pure.pure then evalTactic (← `(tactic| refine SemWPH.pure ?_))
      else if n == ``whenW then evalTactic (← `(tactic| refine wph_withGuard_tail (by sem_wph_omega) (fun _ _ _ _ _ => ?_)))
      else if n == ``withGuard then evalTactic (← `(tactic| refine wph_withGuard_tail (by sem_wph_omega) (fun _ _ _ _ _ => ?_)))
      else if n == ``consReadW then evalTactic (← `(tactic| refine (wph_consReadW (by sem_wph_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _⟩ => ?_)))
      else if n == ``hashReadW then evalTactic (← `(tactic| refine (wph_hashReadW (by sem_wph_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _, _⟩ => ?_)))
      else if n == ``hashAllocW then evalTactic (← `(tactic| refine (wph_hashAllocW (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega)).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_)))
      else if n == ``hash8W then evalTactic (← `(tactic| refine (wph_hash8W (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega)).weaken (fun _ _ _ _ ⟨_, _, _, _, _, _⟩ => ?_)))
      else if n == ``callW then evalTactic (← `(tactic| refine (wph_callW (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_carry_bounds)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``callNextW then evalTactic (← `(tactic| refine (wph_callNextW (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_carry_bounds)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``outlineCallW then evalTactic (← `(tactic| refine (wph_outlineCallW _ (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_carry_bounds)).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``muxW then evalTactic (← `(tactic| refine (SemWPH.of_semWP (wp_muxW (by sem_wph_omega) (by sem_wph_omega) (by sem_wph_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``addW then evalTactic (← `(tactic| refine (SemWPH.of_semWP (wp_addW (by sem_wph_omega) (by sem_wph_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``xorW then evalTactic (← `(tactic| refine (SemWPH.of_semWP (wp_xorW (by sem_wph_omega) (by sem_wph_omega))).weaken (fun _ _ _ _ ⟨_, _, _, _⟩ => ?_)))
      else if n == ``requireW then evalTactic (← `(tactic| refine (SemWPH.of_semWP (wp_requireW (by sem_wph_omega))).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_)))
      else if n == ``requireEqW then evalTactic (← `(tactic| refine (SemWPH.of_semWP (wp_requireEqW (by sem_wph_omega) (by sem_wph_omega))).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_)))
      else if n == ``requireLtW then evalTactic (← `(tactic| refine (SemWPH.of_semWP (wp_requireLtW (by sem_wph_omega) (by sem_wph_omega))).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_)))
      else if n == ``requireLeW then evalTactic (← `(tactic| refine (SemWPH.of_semWP (wp_requireLeW (by sem_wph_omega) (by sem_wph_omega))).weaken (fun _ _ _ _ ⟨_, _, _⟩ => ?_)))
      else throwError s!"sem_wph_step: unhandled tail op '{n}'"
    | none => throwError "sem_wph_step: non-constant tail op"

end SemWphVcgen

private theorem u8_toNat_1  : UInt8.toNat 1  = 1  := rfl
private theorem u8_toNat_2  : UInt8.toNat 2  = 2  := rfl
private theorem u8_toNat_3  : UInt8.toNat 3  = 3  := rfl
private theorem u8_toNat_8  : UInt8.toNat 8  = 8  := rfl
private theorem u8_toNat_13 : UInt8.toNat 13 = 13 := rfl
private theorem u8_toNat_16 : UInt8.toNat 16 = 16 := rfl
private theorem u8_toNat_17 : UInt8.toNat 17 = 17 := rfl
private theorem u8_toNat_18 : UInt8.toNat 18 = 18 := rfl
private theorem u8_toNat_19 : UInt8.toNat 19 = 19 := rfl
private theorem u8_toNat_29 : UInt8.toNat 29 = 29 := rfl
private theorem u8_toNat_31 : UInt8.toNat 31 = 31 := rfl
private theorem u8_toNat_32 : UInt8.toNat 32 = 32 := rfl
private theorem u8_toNat_36 : UInt8.toNat 36 = 36 := rfl
private theorem u8_toNat_48 : UInt8.toNat 48 = 48 := rfl
private theorem zero_lt_64  : (0 : Nat) < 64 := by decide

macro "sem_wph_vcgen" : tactic => `(tactic| (
  try dsimp only [ifW, whenW, outlineElseW, outlineThenW, semBranchJoin_unit, semBranchJoin_wire, semBranchJoin_prod]
  repeat sem_wph_step
  try simp only [W.toU64, W.toConsPtr, W.toHashPtr, W.fromConsPtr, W.fromHashPtr,
    List.map_nil, List.map_cons,
    u8_toNat_1, u8_toNat_2, u8_toNat_3, u8_toNat_8, u8_toNat_13, u8_toNat_16, u8_toNat_17,
    u8_toNat_18, u8_toNat_19, u8_toNat_29, u8_toNat_31, u8_toNat_32, u8_toNat_36, u8_toNat_48,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, zero_lt_64, decide_true,
    maskOf_getLsbD_zero, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, true_implies] at *
))

/-- Fast closed-world wire-equality solver: substitutes local `V w.id = ...` hypotheses and reduces
boolean/mask/ite expressions without triggering global `@[simp]` fixpoint blowups. -/
macro "sem_solve" "[" ids:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp_all only [W.toU64, W.toConsPtr, W.toHashPtr, W.fromConsPtr, W.fromHashPtr,
    List.map_nil, List.map_cons,
    u8_toNat_1, u8_toNat_2, u8_toNat_3, u8_toNat_8, u8_toNat_13, u8_toNat_16, u8_toNat_17,
    u8_toNat_18, u8_toNat_19, u8_toNat_29, u8_toNat_31, u8_toNat_32, u8_toNat_36, u8_toNat_48,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, zero_lt_64, decide_true,
    maskOf_getLsbD_zero, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, true_implies, Bool.false_eq_true, ↓reduceIte,
    not_false_eq_true, not_true_eq_false, true_and, and_true,
    $ids,*]
  try assumption
))

/-! ============================================================================================
## PART 1: `@eqsat_cert` E-Graph Equality-Saturation DAG Checker (`eqSatBook`)
============================================================================================ -/

section EqSatCert

def symTagVar   : BitVec 64 := 0#64
def symTagConst : BitVec 64 := 1#64
def symTagAdd   : BitVec 64 := 2#64
def symTagMul   : BitVec 64 := 3#64
def symTagDiv   : BitVec 64 := 4#64
def symTagSub   : BitVec 64 := 5#64
def symTagShl   : BitVec 64 := 6#64
def symTagShr   : BitVec 64 := 7#64
def symTagXor   : BitVec 64 := 8#64
def symTagAnd   : BitVec 64 := 9#64

/-- Curried binary term algebra matching the hash-consed arena cells `Sym(tag, lit)` / `App(f, a)`. -/
inductive EqTerm where
  | sym (tag : BitVec 64) (lit : BitVec 64)
  | app (f a : EqTerm)
  deriving DecidableEq, Repr, Inhabited

/-- Curried binary operator application `App(App(Sym(opTag, 0), x), y)`. -/
def binApp (opTag : BitVec 64) (x y : EqTerm) : EqTerm :=
  .app (.app (.sym opTag 0#64) x) y

/-- Constant literal term `Sym(TAG_CONST, k)`. -/
def constTerm (k : BitVec 64) : EqTerm :=
  .sym symTagConst k

/-- The fifteen rewrite rules. They are laws of arithmetic on unbounded naturals (`evalRtlNat`,
`rtlAlgebraRule_eval_sound`). On 64-bit words `divMulCancel` holds only when `x * k < 2 ^ 64`, and
`shrShlCancel` only when `x * 2 ^ k < 2 ^ 64`; the relation does not carry those conditions. -/
inductive RtlAlgebraRule : EqTerm → EqTerm → Prop where
  | divMulCancel (x : EqTerm) (k : BitVec 64) (hk : k ≠ 0#64) :
      RtlAlgebraRule (binApp symTagDiv (binApp symTagMul x (constTerm k)) (constTerm k)) x
  | mul2Shl1 (x : EqTerm) :
      RtlAlgebraRule (binApp symTagMul x (constTerm 2#64)) (binApp symTagShl x (constTerm 1#64))
  | shl1Add (x : EqTerm) :
      RtlAlgebraRule (binApp symTagShl x (constTerm 1#64)) (binApp symTagAdd x x)
  | addComm (x y : EqTerm) :
      RtlAlgebraRule (binApp symTagAdd x y) (binApp symTagAdd y x)
  | mulComm (x y : EqTerm) :
      RtlAlgebraRule (binApp symTagMul x y) (binApp symTagMul y x)
  | addAssoc (x y z : EqTerm) :
      RtlAlgebraRule (binApp symTagAdd (binApp symTagAdd x y) z)
                     (binApp symTagAdd x (binApp symTagAdd y z))
  | mulAssoc (x y z : EqTerm) :
      RtlAlgebraRule (binApp symTagMul (binApp symTagMul x y) z)
                     (binApp symTagMul x (binApp symTagMul y z))
  | distribMulAdd (x y z : EqTerm) :
      RtlAlgebraRule (binApp symTagMul x (binApp symTagAdd y z))
                     (binApp symTagAdd (binApp symTagMul x y) (binApp symTagMul x z))
  | addZero (x : EqTerm) :
      RtlAlgebraRule (binApp symTagAdd x (constTerm 0#64)) x
  | mulOne (x : EqTerm) :
      RtlAlgebraRule (binApp symTagMul x (constTerm 1#64)) x
  | mulZero (x : EqTerm) :
      RtlAlgebraRule (binApp symTagMul x (constTerm 0#64)) (constTerm 0#64)
  | subSelf (x : EqTerm) :
      RtlAlgebraRule (binApp symTagSub x x) (constTerm 0#64)
  | shrShlCancel (x : EqTerm) (k : BitVec 64) :
      RtlAlgebraRule (binApp symTagShr (binApp symTagShl x (constTerm k)) (constTerm k)) x
  | xorSelf (x : EqTerm) :
      RtlAlgebraRule (binApp symTagXor x x) (constTerm 0#64)
  | andSelf (x : EqTerm) :
      RtlAlgebraRule (binApp symTagAnd x x) x

/-- Congruence-equivalence closure `TermEquiv rules a b` over curried binary terms. -/
inductive TermEquiv (RuleRel : EqTerm → EqTerm → Prop) : EqTerm → EqTerm → Prop where
  | refl (t : EqTerm) : TermEquiv RuleRel t t
  | symm {a b : EqTerm} : TermEquiv RuleRel a b → TermEquiv RuleRel b a
  | trans {a b c : EqTerm} : TermEquiv RuleRel a b → TermEquiv RuleRel b c → TermEquiv RuleRel a c
  | congrApp {f₁ f₂ a₁ a₂ : EqTerm} :
      TermEquiv RuleRel f₁ f₂ → TermEquiv RuleRel a₁ a₂ → TermEquiv RuleRel (.app f₁ a₁) (.app f₂ a₂)
  | rule {a b : EqTerm} : RuleRel a b → TermEquiv RuleRel a b

/-- Application in the arithmetic model: an operator below `8` applied to its first argument is a code for the
pair, and that code applied to the second argument is the result, on naturals without wraparound. -/
def natApp (f a : Nat) : Nat :=
  if f < 8 then
    8 + 8 * a + f
  else
    let op := (f - 8) % 8
    let x  := (f - 8) / 8
    match op with
    | 0 => x + a
    | 1 => x * a
    | 2 => x / a
    | 3 => x - a
    | 4 => x * (2 ^ a)
    | 5 => x / (2 ^ a)
    | 6 => x ^^^ a
    | _ => x &&& a

/-- The value of a term over unbounded naturals; `env` gives the variables. -/
def evalRtlNat (env : BitVec 64 → Nat) : EqTerm → Nat
  | .sym tag lit =>
      if tag = symTagVar then env lit
      else if tag = symTagConst then lit.toNat
      else if tag = symTagAdd then 0
      else if tag = symTagMul then 1
      else if tag = symTagDiv then 2
      else if tag = symTagSub then 3
      else if tag = symTagShl then 4
      else if tag = symTagShr then 5
      else if tag = symTagXor then 6
      else if tag = symTagAnd then 7
      else 0
  | .app f a => natApp (evalRtlNat env f) (evalRtlNat env a)

private theorem natApp_bin (op : Nat) (hop : op < 8) (x y : Nat) :
    natApp (natApp op x) y =
      match op with
      | 0 => x + y | 1 => x * y | 2 => x / y | 3 => x - y
      | 4 => x * (2 ^ y) | 5 => x / (2 ^ y) | 6 => x ^^^ y | _ => x &&& y := by
  unfold natApp
  have hge : ¬ (8 + 8 * x + op < 8) := by omega
  have hsub : 8 + 8 * x + op - 8 = 8 * x + op := by omega
  have hmod : (8 * x + op) % 8 = op := by omega
  have hdiv : (8 * x + op) / 8 = x := by omega
  simp only [hop, ↓reduceIte, hge, hsub, hmod, hdiv]
  rcases op with _ | _ | _ | _ | _ | _ | _ | _ | op <;> first | rfl | omega

theorem rtlAlgebraRule_eval_sound (env : BitVec 64 → Nat) {a b : EqTerm}
    (h : RtlAlgebraRule a b) : evalRtlNat env a = evalRtlNat env b := by
  cases h with
  | divMulCancel x k hk =>
    have hkPos : 0 < k.toNat :=
      match Nat.eq_zero_or_pos k.toNat with
      | Or.inl h0 => absurd (BitVec.eq_of_toNat_eq h0) hk
      | Or.inr hp => hp
    simp only [binApp, constTerm, evalRtlNat, symTagDiv, symTagMul, symTagConst, symTagVar,
      symTagAdd, show (4#64 : BitVec 64) ≠ 0#64 by decide, show (4#64 : BitVec 64) ≠ 1#64 by decide,
      show (4#64 : BitVec 64) ≠ 2#64 by decide, show (4#64 : BitVec 64) ≠ 3#64 by decide,
      show (3#64 : BitVec 64) ≠ 0#64 by decide, show (3#64 : BitVec 64) ≠ 1#64 by decide,
      show (3#64 : BitVec 64) ≠ 2#64 by decide, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    rw [natApp_bin 2 (by decide), natApp_bin 1 (by decide)]
    exact Nat.mul_div_cancel _ hkPos
  | mul2Shl1 x =>
    simp only [binApp, constTerm, evalRtlNat, symTagMul, symTagShl, symTagConst, symTagVar,
      symTagAdd, symTagDiv, symTagSub,
      show (3#64 : BitVec 64) ≠ 0#64 by decide, show (3#64 : BitVec 64) ≠ 1#64 by decide,
      show (3#64 : BitVec 64) ≠ 2#64 by decide, show (6#64 : BitVec 64) ≠ 0#64 by decide,
      show (6#64 : BitVec 64) ≠ 1#64 by decide, show (6#64 : BitVec 64) ≠ 2#64 by decide,
      show (6#64 : BitVec 64) ≠ 3#64 by decide, show (6#64 : BitVec 64) ≠ 4#64 by decide,
      show (6#64 : BitVec 64) ≠ 5#64 by decide, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    rw [natApp_bin 1 (by decide), natApp_bin 4 (by decide)]; rfl
  | shl1Add x =>
    simp only [binApp, constTerm, evalRtlNat, symTagShl, symTagAdd, symTagConst, symTagVar,
      symTagMul, symTagDiv, symTagSub,
      show (6#64 : BitVec 64) ≠ 0#64 by decide, show (6#64 : BitVec 64) ≠ 1#64 by decide,
      show (6#64 : BitVec 64) ≠ 2#64 by decide, show (6#64 : BitVec 64) ≠ 3#64 by decide,
      show (6#64 : BitVec 64) ≠ 4#64 by decide, show (6#64 : BitVec 64) ≠ 5#64 by decide,
      show (2#64 : BitVec 64) ≠ 0#64 by decide, show (2#64 : BitVec 64) ≠ 1#64 by decide,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    rw [natApp_bin 4 (by decide), natApp_bin 0 (by decide)]
    exact Nat.mul_two (evalRtlNat env x)
  | addComm x y =>
    simp only [binApp, evalRtlNat, symTagAdd, symTagVar, symTagConst,
      show (2#64 : BitVec 64) ≠ 0#64 by decide, show (2#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
    rw [natApp_bin 0 (by decide), natApp_bin 0 (by decide)]; exact Nat.add_comm _ _
  | mulComm x y =>
    simp only [binApp, evalRtlNat, symTagMul, symTagAdd, symTagVar, symTagConst,
      show (3#64 : BitVec 64) ≠ 0#64 by decide, show (3#64 : BitVec 64) ≠ 1#64 by decide,
      show (3#64 : BitVec 64) ≠ 2#64 by decide, ↓reduceIte]
    rw [natApp_bin 1 (by decide), natApp_bin 1 (by decide)]; exact Nat.mul_comm _ _
  | addAssoc x y z =>
    simp only [binApp, evalRtlNat, symTagAdd, symTagVar, symTagConst,
      show (2#64 : BitVec 64) ≠ 0#64 by decide, show (2#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
    rw [natApp_bin 0 (by decide), natApp_bin 0 (by decide),
        natApp_bin 0 (by decide), natApp_bin 0 (by decide)]; exact Nat.add_assoc _ _ _
  | mulAssoc x y z =>
    simp only [binApp, evalRtlNat, symTagMul, symTagAdd, symTagVar, symTagConst,
      show (3#64 : BitVec 64) ≠ 0#64 by decide, show (3#64 : BitVec 64) ≠ 1#64 by decide,
      show (3#64 : BitVec 64) ≠ 2#64 by decide, ↓reduceIte]
    rw [natApp_bin 1 (by decide), natApp_bin 1 (by decide),
        natApp_bin 1 (by decide), natApp_bin 1 (by decide)]; exact Nat.mul_assoc _ _ _
  | distribMulAdd x y z =>
    simp only [binApp, evalRtlNat, symTagMul, symTagAdd, symTagVar, symTagConst,
      show (3#64 : BitVec 64) ≠ 0#64 by decide, show (3#64 : BitVec 64) ≠ 1#64 by decide,
      show (3#64 : BitVec 64) ≠ 2#64 by decide, show (2#64 : BitVec 64) ≠ 0#64 by decide,
      show (2#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
    rw [natApp_bin 1 (by decide), natApp_bin 0 (by decide),
        natApp_bin 0 (by decide), natApp_bin 1 (by decide), natApp_bin 1 (by decide)]
    exact Nat.mul_add _ _ _
  | addZero x =>
    simp only [binApp, constTerm, evalRtlNat, symTagAdd, symTagVar, symTagConst,
      show (2#64 : BitVec 64) ≠ 0#64 by decide, show (2#64 : BitVec 64) ≠ 1#64 by decide,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    rw [natApp_bin 0 (by decide)]; exact Nat.add_zero _
  | mulOne x =>
    simp only [binApp, constTerm, evalRtlNat, symTagMul, symTagAdd, symTagVar, symTagConst,
      show (3#64 : BitVec 64) ≠ 0#64 by decide, show (3#64 : BitVec 64) ≠ 1#64 by decide,
      show (3#64 : BitVec 64) ≠ 2#64 by decide, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    rw [natApp_bin 1 (by decide)]; exact Nat.mul_one _
  | mulZero x =>
    simp only [binApp, constTerm, evalRtlNat, symTagMul, symTagAdd, symTagVar, symTagConst,
      show (3#64 : BitVec 64) ≠ 0#64 by decide, show (3#64 : BitVec 64) ≠ 1#64 by decide,
      show (3#64 : BitVec 64) ≠ 2#64 by decide, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    rw [natApp_bin 1 (by decide)]; exact Nat.mul_zero _
  | subSelf x =>
    simp only [binApp, constTerm, evalRtlNat, symTagSub, symTagDiv, symTagMul, symTagAdd,
      symTagVar, symTagConst,
      show (5#64 : BitVec 64) ≠ 0#64 by decide, show (5#64 : BitVec 64) ≠ 1#64 by decide,
      show (5#64 : BitVec 64) ≠ 2#64 by decide, show (5#64 : BitVec 64) ≠ 3#64 by decide,
      show (5#64 : BitVec 64) ≠ 4#64 by decide, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    rw [natApp_bin 3 (by decide)]; exact Nat.sub_self _
  | shrShlCancel x k =>
    simp only [binApp, constTerm, evalRtlNat, symTagShr, symTagShl, symTagSub, symTagDiv,
      symTagMul, symTagAdd, symTagVar, symTagConst,
      show (7#64 : BitVec 64) ≠ 0#64 by decide, show (7#64 : BitVec 64) ≠ 1#64 by decide,
      show (7#64 : BitVec 64) ≠ 2#64 by decide, show (7#64 : BitVec 64) ≠ 3#64 by decide,
      show (7#64 : BitVec 64) ≠ 4#64 by decide, show (7#64 : BitVec 64) ≠ 5#64 by decide,
      show (7#64 : BitVec 64) ≠ 6#64 by decide, show (6#64 : BitVec 64) ≠ 0#64 by decide,
      show (6#64 : BitVec 64) ≠ 1#64 by decide, show (6#64 : BitVec 64) ≠ 2#64 by decide,
      show (6#64 : BitVec 64) ≠ 3#64 by decide, show (6#64 : BitVec 64) ≠ 4#64 by decide,
      show (6#64 : BitVec 64) ≠ 5#64 by decide, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    rw [natApp_bin 5 (by decide), natApp_bin 4 (by decide)]
    exact Nat.mul_div_cancel _ (Nat.two_pow_pos k.toNat)
  | xorSelf x =>
    simp only [binApp, constTerm, evalRtlNat, symTagXor, symTagShr, symTagShl, symTagSub, symTagDiv,
      symTagMul, symTagAdd, symTagVar, symTagConst,
      show (8#64 : BitVec 64) ≠ 0#64 by decide, show (8#64 : BitVec 64) ≠ 1#64 by decide,
      show (8#64 : BitVec 64) ≠ 2#64 by decide, show (8#64 : BitVec 64) ≠ 3#64 by decide,
      show (8#64 : BitVec 64) ≠ 4#64 by decide, show (8#64 : BitVec 64) ≠ 5#64 by decide,
      show (8#64 : BitVec 64) ≠ 6#64 by decide, show (8#64 : BitVec 64) ≠ 7#64 by decide,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    rw [natApp_bin 6 (by decide)]; exact Nat.xor_self _
  | andSelf x =>
    simp only [binApp, evalRtlNat, symTagAnd, symTagXor, symTagShr, symTagShl, symTagSub, symTagDiv,
      symTagMul, symTagAdd, symTagVar, symTagConst,
      show (9#64 : BitVec 64) ≠ 0#64 by decide, show (9#64 : BitVec 64) ≠ 1#64 by decide,
      show (9#64 : BitVec 64) ≠ 2#64 by decide, show (9#64 : BitVec 64) ≠ 3#64 by decide,
      show (9#64 : BitVec 64) ≠ 4#64 by decide, show (9#64 : BitVec 64) ≠ 5#64 by decide,
      show (9#64 : BitVec 64) ≠ 6#64 by decide, show (9#64 : BitVec 64) ≠ 7#64 by decide,
      show (9#64 : BitVec 64) ≠ 8#64 by decide, ↓reduceIte]
    rw [natApp_bin 7 (by decide)]; exact Nat.and_self _

theorem termEquiv_eval_sound (env : BitVec 64 → Nat) {a b : EqTerm}
    (h : TermEquiv RtlAlgebraRule a b) : evalRtlNat env a = evalRtlNat env b := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congrApp _ _ ihf iha => simp only [evalRtlNat, ihf, iha]
  | rule hr => exact rtlAlgebraRule_eval_sound env hr

/-! ### 1.2 Well-Founded Term Arena Decoding (`TermArenaWf`, `termOf`) -/

def decodeTerm (heap : BitVec 64 → BitVec 64 × BitVec 64) : Nat → Nat → EqTerm
  | 0, _ => .sym 0#64 0#64
  | fuel + 1, tid =>
    let (w0, w1) := heap (BitVec.ofNat 64 tid)
    if w0.getLsbD 0 then
      .app (decodeTerm heap fuel (lo32 w1).toNat) (decodeTerm heap fuel (hi32 w1).toNat)
    else
      .sym (w0 >>> 1) w1

def termOf (heap : BitVec 64 → BitVec 64 × BitVec 64) (tid : Nat) : EqTerm :=
  decodeTerm heap (tid + 1) tid

def TermArenaWf (heap : BitVec 64 → BitVec 64 × BitVec 64) (numTerms : Nat) : Prop :=
  ∀ t : Nat, t < numTerms →
    let (w0, w1) := heap (BitVec.ofNat 64 t)
    w0.getLsbD 0 = true → (lo32 w1).toNat < t ∧ (hi32 w1).toNat < t

theorem decodeTerm_fuel_irrel {heap : BitVec 64 → BitVec 64 × BitVec 64} {numTerms : Nat}
    (hwf : TermArenaWf heap numTerms) :
    ∀ (t : Nat), t < numTerms → ∀ (f₁ f₂ : Nat), t < f₁ → t < f₂ →
      decodeTerm heap f₁ t = decodeTerm heap f₂ t := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht f₁ f₂ hf₁ hf₂
    rcases f₁ with _ | f₁; · omega
    rcases f₂ with _ | f₂; · omega
    simp only [decodeTerm]
    by_cases hApp : (heap (BitVec.ofNat 64 t)).1.getLsbD 0 = true
    · obtain ⟨hfl, hal⟩ := hwf t ht hApp
      simp only [hApp, ↓reduceIte]
      rw [ih _ hfl (by omega) f₁ f₂ (by omega) (by omega),
          ih _ hal (by omega) f₁ f₂ (by omega) (by omega)]
    · have hF : (heap (BitVec.ofNat 64 t)).1.getLsbD 0 = false := by
        cases hc : (heap (BitVec.ofNat 64 t)).1.getLsbD 0 <;> simp_all
      simp only [hF, Bool.false_eq_true, ↓reduceIte]

theorem termOf_sym {heap : BitVec 64 → BitVec 64 × BitVec 64} {tid : Nat}
    (hSym : (heap (BitVec.ofNat 64 tid)).1.getLsbD 0 = false) :
    termOf heap tid = .sym ((heap (BitVec.ofNat 64 tid)).1 >>> 1) (heap (BitVec.ofNat 64 tid)).2 := by
  simp only [termOf, decodeTerm, hSym, Bool.false_eq_true, ↓reduceIte]

theorem termOf_app {heap : BitVec 64 → BitVec 64 × BitVec 64} {numTerms tid : Nat}
    (hwf : TermArenaWf heap numTerms) (ht : tid < numTerms)
    (hApp : (heap (BitVec.ofNat 64 tid)).1.getLsbD 0 = true) :
    let w1 := (heap (BitVec.ofNat 64 tid)).2
    (lo32 w1).toNat < tid ∧ (hi32 w1).toNat < tid ∧
    termOf heap tid = .app (termOf heap (lo32 w1).toNat) (termOf heap (hi32 w1).toNat) := by
  obtain ⟨hfl, hal⟩ := hwf tid ht hApp
  refine ⟨hfl, hal, ?_⟩
  show decodeTerm heap (tid + 1) tid = _
  simp only [decodeTerm, hApp, ↓reduceIte]
  rw [decodeTerm_fuel_irrel hwf _ (by omega) tid ((lo32 (heap (BitVec.ofNat 64 tid)).2).toNat + 1) hfl (by omega),
      decodeTerm_fuel_irrel hwf _ (by omega) tid ((hi32 (heap (BitVec.ofNat 64 tid)).2).toNat + 1) hal (by omega)]
  rfl

theorem termOf_of_matchBinOp {heap : BitVec 64 → BitVec 64 × BitVec 64} {numTerms : Nat}
    (hwf : TermArenaWf heap numTerms) {t fx op x y : BitVec 64} {opTag : BitVec 64}
    (ht : t.toNat < numTerms) (hTagBound : opTag.toNat < 2 ^ 63)
    (h1 : (heap t).1 = 1#64) (hfx : fx = lo32 (heap t).2) (hy : y = hi32 (heap t).2)
    (h2 : (heap fx).1 = 1#64) (hop : op = lo32 (heap fx).2) (hx : x = hi32 (heap fx).2)
    (h3 : (heap op).1 = opTag <<< 1) (h4 : (heap op).2 = 0#64) :
    fx.toNat < t.toNat ∧ y.toNat < t.toNat ∧ op.toNat < fx.toNat ∧ x.toNat < fx.toNat ∧
    termOf heap t.toNat = binApp opTag (termOf heap x.toNat) (termOf heap y.toNat) := by
  have hApp1 : (heap (BitVec.ofNat 64 t.toNat)).1.getLsbD 0 = true := by
    rw [ofNat_toNat_id, h1]; decide
  obtain ⟨hfxLt, hyLt, htm1⟩ := termOf_app hwf ht hApp1
  rw [ofNat_toNat_id] at hfxLt hyLt htm1
  rw [← hfx] at hfxLt htm1; rw [← hy] at hyLt htm1
  have hApp2 : (heap (BitVec.ofNat 64 fx.toNat)).1.getLsbD 0 = true := by
    rw [ofNat_toNat_id, h2]; decide
  obtain ⟨hopLt, hxLt, htm2⟩ := termOf_app hwf (by omega) hApp2
  rw [ofNat_toNat_id] at hopLt hxLt htm2
  rw [← hop] at hopLt htm2; rw [← hx] at hxLt htm2
  have hSym3 : (heap (BitVec.ofNat 64 op.toNat)).1.getLsbD 0 = false := by
    rw [ofNat_toNat_id, h3]; simp
  have htm3 := termOf_sym hSym3
  rw [ofNat_toNat_id, h3, h4] at htm3
  have hsh : (opTag <<< 1) >>> 1 = opTag := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_ushiftRight]
    by_cases h63 : i < 63
    · have hsum : 1 + i < 64 := by omega
      have hne0 : ¬ (1 + i < 1) := by omega
      rw [BitVec.getLsbD_shiftLeft, decide_eq_true hsum, Bool.true_and,
          decide_eq_false hne0, Bool.not_false, Bool.true_and, show 1 + i - 1 = i by omega]
    · have hi63 : i = 63 := by omega
      subst hi63
      rw [BitVec.getLsbD_of_ge _ _ (by omega)]
      symm; simp only [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow hTagBound
  rw [hsh] at htm3
  refine ⟨hfxLt, hyLt, hopLt, hxLt, ?_⟩
  rw [htm1, htm2, htm3]; rfl

theorem termOf_of_matchConst {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {t lit : BitVec 64} (h1 : (heap t).1 = symTagConst <<< 1) (h2 : (heap t).2 = lit) :
    termOf heap t.toNat = constTerm lit := by
  have hSym : (heap (BitVec.ofNat 64 t.toNat)).1.getLsbD 0 = false := by
    rw [ofNat_toNat_id, h1]; decide
  have htm := termOf_sym hSym
  rw [ofNat_toNat_id, h1, h2] at htm
  simpa [constTerm, symTagConst] using htm

/-! ### 1.3 `sem_packed` Layouts & Narrow `SemDsl` Regions of `eqSatBook` -/

sem_packed EqRootMeta where
  numTerms     : 16
  numSteps     : 16
  proofBase    : 16
  firstStepTag : 6
  reserved     : 10

sem_packed EqStepArg where
  stepIdx   : 16
  proofBase : 16
  numSteps  : 16
  numTerms  : 16

sem_packed ProofStepHdr where
  tag     : 6
  nextTag : 6
  flags   : 4
  rank    : 16
  p1      : 16
  p2      : 16

def eqTagReflSym       : Nat := 2
def eqTagTransSym      : Nat := 3
def eqTagCongrApp      : Nat := 4
def eqTagDivMulCancel  : Nat := 5
def eqTagMul2Shl1      : Nat := 6
def eqTagShl1Add       : Nat := 7
def eqTagAddComm       : Nat := 8
def eqTagMulComm       : Nat := 9
def eqTagAddAssoc      : Nat := 10
def eqTagMulAssoc      : Nat := 11
def eqTagDistribMulAdd : Nat := 12
def eqTagAddZero       : Nat := 13
def eqTagMulOne        : Nat := 14
def eqTagMulZero       : Nat := 15
def eqTagSubSelf       : Nat := 16
def eqTagShrShlCancel  : Nat := 17
def eqTagXorSelf       : Nat := 18
def eqTagAndSelf       : Nat := 19
def eqMaxTag           : Nat := 19

def checkOneTermW (tid numTerms : W .u64) : SemM Unit := do
  let inB ← (tid <w numTerms)
  sem_when inB do
    let (w0, w1) ← consReadW tid.toConsPtr
    let isApp ← bit0W w0
    let mask32 ← constW 0xFFFFFFFF#64
    let f ← (w1 &&w mask32)
    let a ← shrW w1 32
    sem_when isApp do
      requireLtW f tid
      requireLtW a tid

theorem wph_checkOneTermW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {tid numTerms : W .u64} (ht : tid.id < n) (hn : numTerms.id < n) :
    SemWPH heap sponge CallOk V g gVal n es (checkOneTermW tid numTerms) (fun _ n' _ =>
      n ≤ n' ∧
      (gVal = true → (V tid.id).toNat < (V numTerms.id).toNat →
        (heap (V tid.id)).1.getLsbD 0 = true →
        (lo32 (heap (V tid.id)).2).toNat < (V tid.id).toNat ∧
        (hi32 (heap (V tid.id)).2).toNat < (V tid.id).toNat)) := by
  dsimp only [checkOneTermW]
  sem_wph_vcgen
  refine ⟨by omega, fun hgT hlt hApp => ?_⟩
  have hltB : decide ((V tid.id).toNat < (V numTerms.id).toNat) = true := decide_eq_true hlt
  simp_all only [lo32, hi32]
  exact ⟨by simp_all, by simp_all⟩

def eqSatCheckTermsProg : SemM (W .u64) := do
  let tid ← arg0W
  let numTerms ← arg1W
  let selfId ← constW 1#64
  checkOneTermW tid numTerms
  let t1 ← addKW tid 1#64
  checkOneTermW t1 numTerms
  let t2 ← addKW tid 2#64
  checkOneTermW t2 numTerms
  let t3 ← addKW tid 3#64
  checkOneTermW t3 numTerms
  let t4 ← addKW tid 4#64
  let more ← (t4 <w numTerms)
  let _ ← withGuard more (callNextW selfId t4 numTerms)
  return numTerms

def eqSatCheckTermsSrc : SemSrc := SemM.region 1 "eqsat_check_terms" 1 eqSatCheckTermsProg

def matchAppW (t : W .u64) : SemM (W .u64 × W .u64) := do
  let (w0, w1) ← consReadW t.toConsPtr
  let one ← constW 1#64
  requireEqW w0 one
  let mask32 ← constW 0xFFFFFFFF#64
  let f ← (w1 &&w mask32)
  let a ← shrW w1 32
  return (f, a)

theorem wph_matchAppW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {t : W .u64} (ht : t.id < n) :
    SemWPH heap sponge CallOk V g gVal n es (matchAppW t) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧
      (gVal = true →
        (heap (V t.id)).1 = 1#64 ∧
        V out.1.id = lo32 (heap (V t.id)).2 ∧
        V out.2.id = hi32 (heap (V t.id)).2)) := by
  dsimp only [matchAppW]
  sem_wph_vcgen
  exact ⟨by omega, by omega, by omega, fun hgT => by sem_solve [lo32, hi32]⟩

def matchSymW (t : W .u64) (expectedTag : BitVec 64) : SemM (W .u64) := do
  let (w0, w1) ← consReadW t.toConsPtr
  let exp ← constW (expectedTag <<< 1)
  requireEqW w0 exp
  return w1

theorem wph_matchSymW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {t : W .u64} (expectedTag : BitVec 64) (ht : t.id < n) :
    SemWPH heap sponge CallOk V g gVal n es (matchSymW t expectedTag) (fun lit n' _ =>
      n < n' ∧ lit.id < n' ∧
      (gVal = true →
        (heap (V t.id)).1 = expectedTag <<< 1 ∧
        V lit.id = (heap (V t.id)).2)) := by
  dsimp only [matchSymW]
  sem_wph_vcgen
  exact ⟨by omega, by omega, fun hgT => by simp_all⟩

def matchBinOpW (t : W .u64) (opTag : BitVec 64) : SemM (W .u64 × W .u64) := do
  let (fx, y) ← matchAppW t
  let (op, x) ← matchAppW fx
  let lit ← matchSymW op opTag
  let z ← constW 0#64
  requireEqW lit z
  return (x, y)

theorem wph_matchBinOpW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {numTerms : Nat} (hwf : TermArenaWf heap numTerms)
    {t : W .u64} (opTag : BitVec 64) (hTagB : opTag.toNat < 2 ^ 63)
    (ht : t.id < n) (htB : gVal = true → (V t.id).toNat < numTerms) :
    SemWPH heap sponge CallOk V g gVal n es (matchBinOpW t opTag) (fun out n' _ =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧
      (gVal = true →
        (V out.1.id).toNat < (V t.id).toNat ∧
        (V out.2.id).toNat < (V t.id).toNat ∧
        termOf heap (V t.id).toNat =
          binApp opTag (termOf heap (V out.1.id).toNat) (termOf heap (V out.2.id).toNat))) := by
  dsimp only [matchBinOpW]
  apply (wph_matchAppW ht).step; intro p1 n₁ _ hle₁ ⟨hn₁, hfx, hy, h1⟩
  apply (wph_matchAppW hfx).step; intro p2 n₂ _ hle₂ ⟨hn₂, hop, hx, h2⟩
  apply (wph_matchSymW opTag hop).step; intro lit n₃ _ hle₃ ⟨hn₃, hlit, h3⟩
  apply (SemWPH.of_semWP (wp_constW 0#64)).step; intro z n₄ _ hle₄ ⟨hn₄, hz, _, hvz⟩
  apply (SemWPH.of_semWP (wp_requireEqW (by omega) hz)).step; intro _ n₅ _ hle₅ ⟨hn₅, _, heq⟩
  refine SemWPH.pure ⟨by omega, by dsimp only; omega, by dsimp only; omega, fun hgT => ?_⟩
  obtain ⟨h1a, h1b, h1c⟩ := h1 hgT
  obtain ⟨h2a, h2b, h2c⟩ := h2 hgT
  obtain ⟨h3a, h3b⟩ := h3 hgT
  have hlit0 : (heap (V p2.1.id)).2 = 0#64 := by rw [← h3b, heq hgT, hvz]
  obtain ⟨hfxLt, hyLt, _, hxLt, htm⟩ :=
    termOf_of_matchBinOp hwf (htB hgT) hTagB h1a h1b h1c h2a h2b h2c h3a hlit0
  exact ⟨Nat.lt_trans hxLt hfxLt, hyLt, htm⟩

def matchConstLitW (t : W .u64) (expectedVal : BitVec 64) : SemM Unit := do
  let lit ← matchSymW t symTagConst
  let exp ← constW expectedVal
  requireEqW lit exp

theorem wph_matchConstLitW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {t : W .u64} (expectedVal : BitVec 64) (ht : t.id < n) :
    SemWPH heap sponge CallOk V g gVal n es (matchConstLitW t expectedVal) (fun _ n' _ =>
      n < n' ∧ (gVal = true → termOf heap (V t.id).toNat = constTerm expectedVal)) := by
  dsimp only [matchConstLitW]
  apply (wph_matchSymW symTagConst ht).step; intro lit n₁ _ hle₁ ⟨hn₁, hlit, h1⟩
  apply (SemWPH.of_semWP (wp_constW expectedVal)).step; intro exp n₂ _ hle₂ ⟨hn₂, hexp, _, hvexp⟩
  apply (SemWPH.of_semWP (wp_requireEqW (by omega) hexp)).weaken
  intro _ n₃ _ hle₃ ⟨hn₃, _, heq⟩
  refine ⟨by omega, fun hgT => ?_⟩
  obtain ⟨h1a, h1b⟩ := h1 hgT
  have hv : (heap (V t.id)).2 = expectedVal := by rw [← h1b, heq hgT, hvexp]
  exact termOf_of_matchConst h1a hv

def eqStepShell (myTag : Nat)
    (checkBody : W .u64 → W .u64 → ProofStepHdrW → W .u64 → W .u64 → SemM Unit) : SemM (W .u64) := do
  let a0 ← arg0W
  let stepArg ← EqStepArg.unpackW a0
  let stepAddr ← (stepArg.proofBase +w stepArg.stepIdx)
  let (hdrWord, pairWord) ← consReadW stepAddr.toConsPtr
  let hdr ← ProofStepHdr.unpackW hdrWord
  let tagK ← constW (BitVec.ofNat 64 myTag)
  requireEqW hdr.tag tagK
  requireEqW hdr.rank stepArg.stepIdx
  let mask32 ← constW 0xFFFFFFFF#64
  let lhs ← (pairWord &&w mask32)
  let rhs ← shrW pairWord 32
  requireLtW lhs stepArg.numTerms
  requireLtW rhs stepArg.numTerms
  checkBody stepArg.stepIdx stepArg.proofBase hdr lhs rhs
  let nextIdx ← addKW stepArg.stepIdx 1#64
  let more ← (nextIdx <w stepArg.numSteps)
  let nextArg0 ← addKW a0 1#64
  let z ← constW 0#64
  let nextRet ← withGuard more do
    let minT ← constW (BitVec.ofNat 64 eqTagReflSym)
    let maxT ← constW (BitVec.ofNat 64 eqMaxTag)
    requireLeW minT hdr.nextTag
    requireLeW hdr.nextTag maxT
    callW hdr.nextTag nextArg0 z
  muxW more nextRet pairWord

def eqBodyReflSym (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let z ← constW 0#64
  let one ← constW 1#64
  let isRefl ← (hdr.flags === z)
  let isSym  ← (hdr.flags === one)
  let validF ← (isRefl ||w isSym)
  requireW validF
  sem_when isRefl do
    requireEqW lhs rhs
  sem_when isSym do
    requireLtW hdr.p1 stepIdx
    let pAddr ← (proofBase +w hdr.p1)
    let (_, pPair) ← consReadW pAddr.toConsPtr
    let mask32 ← constW 0xFFFFFFFF#64
    let pl ← (pPair &&w mask32)
    let pr ← shrW pPair 32
    requireEqW pl rhs
    requireEqW pr lhs

def eqBodyTransSym (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  requireLtW hdr.p1 stepIdx
  requireLtW hdr.p2 stepIdx
  let addr1 ← (proofBase +w hdr.p1)
  let (_, pair1) ← consReadW addr1.toConsPtr
  let addr2 ← (proofBase +w hdr.p2)
  let (_, pair2) ← consReadW addr2.toConsPtr
  let mask32 ← constW 0xFFFFFFFF#64
  let l1 ← (pair1 &&w mask32)
  let r1 ← shrW pair1 32
  let l2 ← (pair2 &&w mask32)
  let r2 ← shrW pair2 32
  let flip1 ← bit0W hdr.flags
  let fShift ← shrW hdr.flags 1
  let flip2 ← bit0W fShift
  let a1 ← muxW flip1 r1 l1
  let b1 ← muxW flip1 l1 r1
  let a2 ← muxW flip2 r2 l2
  let b2 ← muxW flip2 l2 r2
  requireEqW a1 lhs
  requireEqW b1 a2
  requireEqW b2 rhs

def eqBodyCongrApp (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (f1, a1) ← matchAppW lhs
  let (f2, a2) ← matchAppW rhs
  let reflF ← bit0W hdr.flags
  let sh1 ← shrW hdr.flags 1
  let reflA ← bit0W sh1
  let sh2 ← shrW hdr.flags 2
  let flipF ← bit0W sh2
  let sh3 ← shrW hdr.flags 3
  let flipA ← bit0W sh3
  let mask32 ← constW 0xFFFFFFFF#64
  sem_when reflF do
    requireEqW f1 f2
  let needF ← ~w reflF
  sem_when needF do
    requireLtW hdr.p1 stepIdx
    let addr1 ← (proofBase +w hdr.p1)
    let (_, pair1) ← consReadW addr1.toConsPtr
    let l1 ← (pair1 &&w mask32)
    let r1 ← shrW pair1 32
    let u1 ← muxW flipF r1 l1
    let v1 ← muxW flipF l1 r1
    requireEqW u1 f1
    requireEqW v1 f2
  sem_when reflA do
    requireEqW a1 a2
  let needA ← ~w reflA
  sem_when needA do
    requireLtW hdr.p2 stepIdx
    let addr2 ← (proofBase +w hdr.p2)
    let (_, pair2) ← consReadW addr2.toConsPtr
    let l2 ← (pair2 &&w mask32)
    let r2 ← shrW pair2 32
    let u2 ← muxW flipA r2 l2
    let v2 ← muxW flipA l2 r2
    requireEqW u2 a1
    requireEqW v2 a2

def eqBodyDivMulCancel (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (mx, k1) ← matchBinOpW lhs symTagDiv
  let (x, k2) ← matchBinOpW mx symTagMul
  let kv1 ← matchSymW k1 symTagConst
  let kv2 ← matchSymW k2 symTagConst
  let nz ← neZeroW kv1
  requireW nz
  requireEqW kv1 kv2
  requireEqW x rhs

def eqBodyMul2Shl1 (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (x1, c2) ← matchBinOpW lhs symTagMul
  matchConstLitW c2 2#64
  let (x2, c1) ← matchBinOpW rhs symTagShl
  matchConstLitW c1 1#64
  requireEqW x1 x2

def eqBodyShl1Add (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (x1, c1) ← matchBinOpW lhs symTagShl
  matchConstLitW c1 1#64
  let (x2, x3) ← matchBinOpW rhs symTagAdd
  requireEqW x1 x2
  requireEqW x1 x3

def eqBodyAddComm (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (x1, y1) ← matchBinOpW lhs symTagAdd
  let (y2, x2) ← matchBinOpW rhs symTagAdd
  requireEqW x1 x2
  requireEqW y1 y2

def eqBodyMulComm (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (x1, y1) ← matchBinOpW lhs symTagMul
  let (y2, x2) ← matchBinOpW rhs symTagMul
  requireEqW x1 x2
  requireEqW y1 y2

def eqBodyAddAssoc (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (xy, z1) ← matchBinOpW lhs symTagAdd
  let (x1, y1) ← matchBinOpW xy symTagAdd
  let (x2, yz) ← matchBinOpW rhs symTagAdd
  let (y2, z2) ← matchBinOpW yz symTagAdd
  requireEqW x1 x2
  requireEqW y1 y2
  requireEqW z1 z2

def eqBodyMulAssoc (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (xy, z1) ← matchBinOpW lhs symTagMul
  let (x1, y1) ← matchBinOpW xy symTagMul
  let (x2, yz) ← matchBinOpW rhs symTagMul
  let (y2, z2) ← matchBinOpW yz symTagMul
  requireEqW x1 x2
  requireEqW y1 y2
  requireEqW z1 z2

def eqBodyDistribMulAdd (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (x1, yz) ← matchBinOpW lhs symTagMul
  let (y1, z1) ← matchBinOpW yz symTagAdd
  let (xy, xz) ← matchBinOpW rhs symTagAdd
  let (x2, y2) ← matchBinOpW xy symTagMul
  let (x3, z2) ← matchBinOpW xz symTagMul
  requireEqW x1 x2
  requireEqW x1 x3
  requireEqW y1 y2
  requireEqW z1 z2

def eqBodyAddZero (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (x1, c0) ← matchBinOpW lhs symTagAdd
  matchConstLitW c0 0#64
  requireEqW x1 rhs

def eqBodyMulOne (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (x1, c1) ← matchBinOpW lhs symTagMul
  matchConstLitW c1 1#64
  requireEqW x1 rhs

def eqBodyMulZero (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (_, c0) ← matchBinOpW lhs symTagMul
  matchConstLitW c0 0#64
  matchConstLitW rhs 0#64

def eqBodySubSelf (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (x1, x2) ← matchBinOpW lhs symTagSub
  requireEqW x1 x2
  matchConstLitW rhs 0#64

def eqBodyShrShlCancel (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (sx, k1) ← matchBinOpW lhs symTagShr
  let (x, k2) ← matchBinOpW sx symTagShl
  let kv1 ← matchSymW k1 symTagConst
  let kv2 ← matchSymW k2 symTagConst
  requireEqW kv1 kv2
  requireEqW x rhs

def eqBodyXorSelf (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (x1, x2) ← matchBinOpW lhs symTagXor
  requireEqW x1 x2
  matchConstLitW rhs 0#64

def eqBodyAndSelf (_ _ : W .u64) (_ : ProofStepHdrW) (lhs rhs : W .u64) : SemM Unit := do
  let (x1, x2) ← matchBinOpW lhs symTagAnd
  requireEqW x1 x2
  requireEqW x1 rhs

def eqSatRootProg : SemM (W .u64) := do
  let metaW ← arg0W
  let goalPair ← arg1W
  let m ← EqRootMeta.unpackW metaW
  let z ← constW 0#64
  requireLtW z m.numTerms
  requireLtW z m.numSteps
  requireLeW m.numTerms m.proofBase
  let mask32 ← constW 0xFFFFFFFF#64
  let eStart ← (goalPair &&w mask32)
  let eOpt ← shrW goalPair 32
  requireLtW eStart m.numTerms
  requireLtW eOpt m.numTerms
  let minT ← constW (BitVec.ofNat 64 eqTagReflSym)
  let maxT ← constW (BitVec.ofNat 64 eqMaxTag)
  requireLeW minT m.firstStepTag
  requireLeW m.firstStepTag maxT
  let termCheckId ← constW 1#64
  let _ ← callW termCheckId z m.numTerms
  let pbSh ← shlW m.proofBase 16
  let nsSh ← shlW m.numSteps 32
  let ntSh ← shlW m.numTerms 48
  let s01 ← (pbSh ^w nsSh)
  let stepArg0 ← (s01 ^w ntSh)
  let finalPair ← callW m.firstStepTag stepArg0 z
  requireEqW finalPair goalPair
  return goalPair

def eqSatRootSrc : SemSrc := SemM.region 0 "eqsat_root" 1 eqSatRootProg
def eqSatReflSymSrc : SemSrc := SemM.region eqTagReflSym "eqsat_refl_sym" 1 (eqStepShell eqTagReflSym eqBodyReflSym)
def eqSatTransSymSrc : SemSrc := SemM.region eqTagTransSym "eqsat_trans_sym" 1 (eqStepShell eqTagTransSym eqBodyTransSym)
def eqSatCongrAppSrc : SemSrc := SemM.region eqTagCongrApp "eqsat_congr_app" 1 (eqStepShell eqTagCongrApp eqBodyCongrApp)
def eqSatDivMulCancelSrc : SemSrc := SemM.region eqTagDivMulCancel "eqsat_rule_div_mul_cancel" 1 (eqStepShell eqTagDivMulCancel eqBodyDivMulCancel)
def eqSatMul2Shl1Src : SemSrc := SemM.region eqTagMul2Shl1 "eqsat_rule_mul2_shl1" 1 (eqStepShell eqTagMul2Shl1 eqBodyMul2Shl1)
def eqSatShl1AddSrc : SemSrc := SemM.region eqTagShl1Add "eqsat_rule_shl1_add" 1 (eqStepShell eqTagShl1Add eqBodyShl1Add)
def eqSatAddCommSrc : SemSrc := SemM.region eqTagAddComm "eqsat_rule_add_comm" 1 (eqStepShell eqTagAddComm eqBodyAddComm)
def eqSatMulCommSrc : SemSrc := SemM.region eqTagMulComm "eqsat_rule_mul_comm" 1 (eqStepShell eqTagMulComm eqBodyMulComm)
def eqSatAddAssocSrc : SemSrc := SemM.region eqTagAddAssoc "eqsat_rule_add_assoc" 1 (eqStepShell eqTagAddAssoc eqBodyAddAssoc)
def eqSatMulAssocSrc : SemSrc := SemM.region eqTagMulAssoc "eqsat_rule_mul_assoc" 1 (eqStepShell eqTagMulAssoc eqBodyMulAssoc)
def eqSatDistribMulAddSrc : SemSrc := SemM.region eqTagDistribMulAdd "eqsat_rule_distrib_mul_add" 1 (eqStepShell eqTagDistribMulAdd eqBodyDistribMulAdd)
def eqSatAddZeroSrc : SemSrc := SemM.region eqTagAddZero "eqsat_rule_add_zero" 1 (eqStepShell eqTagAddZero eqBodyAddZero)
def eqSatMulOneSrc : SemSrc := SemM.region eqTagMulOne "eqsat_rule_mul_one" 1 (eqStepShell eqTagMulOne eqBodyMulOne)
def eqSatMulZeroSrc : SemSrc := SemM.region eqTagMulZero "eqsat_rule_mul_zero" 1 (eqStepShell eqTagMulZero eqBodyMulZero)
def eqSatSubSelfSrc : SemSrc := SemM.region eqTagSubSelf "eqsat_rule_sub_self" 1 (eqStepShell eqTagSubSelf eqBodySubSelf)
def eqSatShrShlCancelSrc : SemSrc := SemM.region eqTagShrShlCancel "eqsat_rule_shr_shl_cancel" 1 (eqStepShell eqTagShrShlCancel eqBodyShrShlCancel)
def eqSatXorSelfSrc : SemSrc := SemM.region eqTagXorSelf "eqsat_rule_xor_self" 1 (eqStepShell eqTagXorSelf eqBodyXorSelf)
def eqSatAndSelfSrc : SemSrc := SemM.region eqTagAndSelf "eqsat_rule_and_self" 1 (eqStepShell eqTagAndSelf eqBodyAndSelf)

/-- **The 20-Region `@eqsat_cert` Book (`eqSatBook`).** -/
def eqSatBook : SemBook :=
  { name := "eqsat_cert"
  , hashKind := .turboShake12
  , rootMode := .retWord
  , srcs :=
    [ eqSatRootSrc, eqSatCheckTermsSrc,
      eqSatReflSymSrc, eqSatTransSymSrc, eqSatCongrAppSrc,
      eqSatDivMulCancelSrc, eqSatMul2Shl1Src, eqSatShl1AddSrc,
      eqSatAddCommSrc, eqSatMulCommSrc, eqSatAddAssocSrc, eqSatMulAssocSrc,
      eqSatDistribMulAddSrc, eqSatAddZeroSrc, eqSatMulOneSrc, eqSatMulZeroSrc,
      eqSatSubSelfSrc, eqSatShrShlCancelSrc, eqSatXorSelfSrc, eqSatAndSelfSrc ] }

theorem eqSatBook_costs : ∀ src ∈ eqSatBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by
  intro src hsrc
  simp only [eqSatBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
  rcases hsrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

/-! ### 1.4 Soundness Proofs (`eqSatBook_sound`) via `sem_wph_vcgen` + Strong Rank Induction -/

def EqStepLocallySound (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (proofBase numTerms i : Nat) : Prop :=
  let pair := (heap (BitVec.ofNat 64 (proofBase + i))).2
  let lhs := (lo32 pair).toNat
  let rhs := (hi32 pair).toNat
  lhs < numTerms ∧ rhs < numTerms ∧
  ((∀ p < i,
      let pp := (heap (BitVec.ofNat 64 (proofBase + p))).2
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
    TermEquiv RtlAlgebraRule (termOf heap lhs) (termOf heap rhs))

theorem eqSteps_strong_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {proofBase numTerms numSteps : Nat}
    (hall : ∀ i < numSteps, EqStepLocallySound heap proofBase numTerms i) :
    ∀ i < numSteps,
      let pp := (heap (BitVec.ofNat 64 (proofBase + i))).2
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    exact (hall i hi).2.2 fun p hp => ih p hp (by omega)

theorem eqStepArg_add_one (a0 : BitVec 64)
    (hlt : (EqStepArg.unpack a0).stepIdx.toNat + 1 < (EqStepArg.unpack a0).numSteps.toNat) :
    EqStepArg.unpack (a0 + 1#64) =
      { stepIdx   := (EqStepArg.unpack a0).stepIdx + 1#64
      , proofBase := (EqStepArg.unpack a0).proofBase
      , numSteps  := (EqStepArg.unpack a0).numSteps
      , numTerms  := (EqStepArg.unpack a0).numTerms } := by
  have hwf := EqStepArg.unpack_wf a0
  unfold EqStepArg.WF at hwf
  have hns : (EqStepArg.unpack a0).numSteps.toNat < 2 ^ 16 := hwf.1.2
  have hsi : (EqStepArg.unpack a0).stepIdx.toNat + 1 < 2 ^ 16 := by omega
  have hlo : a0.toNat % 65536 = (EqStepArg.unpack a0).stepIdx.toNat := by
    show a0.toNat % 65536 = (extractField64 0 16 a0).toNat
    rw [extractField64_toNat 0 16 a0 (by decide) (by decide)]; simp
  have ha1 : (a0 + 1#64).toNat = a0.toNat + 1 := by
    have hlt64 := a0.isLt
    have hmod : a0.toNat % 65536 < 65535 := by omega
    have hne : a0.toNat < 2 ^ 64 - 1 := by omega
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
  have hdiv : ∀ k ≥ 16, (a0.toNat + 1) / 2 ^ k = a0.toNat / 2 ^ k := by
    intro k hk
    have hpow : 65536 ∣ 2 ^ k := by
      have : 2 ^ k = 2 ^ 16 * 2 ^ (k - 16) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
      rw [this]; exact Nat.dvd_mul_right _ _
    obtain ⟨m, hm⟩ := hpow
    have hpos : 0 < m :=
      match Nat.eq_zero_or_pos m with
      | Or.inl h0 => by rw [h0, Nat.mul_zero] at hm; exact absurd hm (Nat.ne_of_gt (Nat.two_pow_pos k))
      | Or.inr hp => hp
    have hrem : a0.toNat % 65536 < 65535 := by omega
    rw [hm]
    have hrem2 : a0.toNat % (65536 * m) + 1 < 65536 * m := by
      have h1 : (a0.toNat % (65536 * m)) % 65536 = a0.toNat % 65536 := Nat.mod_mul_right_mod _ _ _
      have h2 : a0.toNat % (65536 * m) < 65536 * m := Nat.mod_lt _ (by omega)
      omega
    have hsplit : a0.toNat + 1 = (a0.toNat % (65536 * m) + 1) + (65536 * m) * (a0.toNat / (65536 * m)) := by
      have := Nat.div_add_mod a0.toNat (65536 * m); omega
    rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem2, Nat.zero_add]
  unfold EqStepArg.unpack
  congr 1
  · apply BitVec.eq_of_toNat_eq
    dsimp only
    rw [extractField64_toNat 0 16 (a0 + 1#64) (by decide) (by decide), ha1,
        BitVec.toNat_add, extractField64_toNat 0 16 a0 (by decide) (by decide),
        show (1#64 : BitVec 64).toNat = 1 by decide]
    simp only [Nat.pow_zero, Nat.div_one, show 2 ^ 16 = 65536 by decide]
    omega
  · apply BitVec.eq_of_toNat_eq
    dsimp only
    rw [extractField64_toNat 16 16 (a0 + 1#64) (by decide) (by decide),
        extractField64_toNat 16 16 a0 (by decide) (by decide), ha1, hdiv 16 (by decide)]
  · apply BitVec.eq_of_toNat_eq
    dsimp only
    rw [extractField64_toNat 32 16 (a0 + 1#64) (by decide) (by decide),
        extractField64_toNat 32 16 a0 (by decide) (by decide), ha1, hdiv 32 (by decide)]
  · apply BitVec.eq_of_toNat_eq
    dsimp only
    rw [extractField64_toNat 48 16 (a0 + 1#64) (by decide) (by decide),
        extractField64_toNat 48 16 a0 (by decide) (by decide), ha1, hdiv 48 (by decide)]

/-- Clean strong-induction proof of Region `1: eqsat_check_terms`. -/
theorem eqSatCheckTerms_wf {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} :
    ∀ (rem : Nat) (rec : SRec),
      BookSem eqSatBook heap sponge rec →
      rec.region = 1#64 → rec.status = 0#64 → rec.arg1.toNat < 2 ^ 16 →
      rec.arg1.toNat - rec.arg0.toNat ≤ rem →
      ∀ t : Nat, rec.arg0.toNat ≤ t → t < rec.arg1.toNat →
        let (w0, w1) := heap (BitVec.ofNat 64 t)
        w0.getLsbD 0 = true → (lo32 w1).toNat < t ∧ (hi32 w1).toNat < t := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro rec hsem hreg hok hbound hrem
    cases hsem with
    | mk _ calls hruns hcalls =>
      obtain ⟨src, hsrc, hsrcReg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
      have hsrcEq : src = eqSatCheckTermsSrc := by
        simp only [eqSatBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
        rw [hreg] at hsrcReg
        rcases hsrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (exfalso; exact absurd hsrcReg (by decide))
      subst hsrcEq
      have hspec := SemWPH.of_runsC 1 "eqsat_check_terms" 1 0 eqSatCheckTermsProg rec calls hcalls
        hclen rs hret (hst.trans hok) hfilt hlogOk
        (fun _ =>
          (∀ k < 4, rec.arg0.toNat + k < rec.arg1.toNat →
            (heap (BitVec.ofNat 64 (rec.arg0.toNat + k))).1.getLsbD 0 = true →
            (lo32 (heap (BitVec.ofNat 64 (rec.arg0.toNat + k))).2).toNat < rec.arg0.toNat + k ∧
            (hi32 (heap (BitVec.ofNat 64 (rec.arg0.toNat + k))).2).toNat < rec.arg0.toNat + k) ∧
          (rec.arg0.toNat + 4 < rec.arg1.toNat →
            ∃ fIn rv fOut, BookSem eqSatBook heap sponge ⟨1#64, rec.arg0 + 4#64, rec.arg1, fIn, rv, fOut, 0#64, []⟩))
        (fun V _ h0 h1 _ => by
          dsimp only [eqSatCheckTermsProg]
          apply (SemWPH.of_semWP (wp_arg0W .u64 (by omega))).step; intro tid _ _ _ ⟨_, _, _, htid, hvtid⟩
          apply (SemWPH.of_semWP (wp_arg1W .u64 (by omega))).step; intro nt _ _ _ ⟨_, _, _, hnt, hvnt⟩
          apply (SemWPH.of_semWP (wp_constW 1#64)).step; intro selfId _ _ _ ⟨_, hself, _, hvself⟩
          apply (wph_checkOneTermW (by omega) (by omega)).step; intro _ _ _ _ ⟨_, hC0⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro t1 _ _ _ ⟨_, ht1, _, hvt1⟩
          apply (wph_checkOneTermW (by omega) (by omega)).step; intro _ _ _ _ ⟨_, hC1⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro t2 _ _ _ ⟨_, ht2, _, hvt2⟩
          apply (wph_checkOneTermW (by omega) (by omega)).step; intro _ _ _ _ ⟨_, hC2⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro t3 _ _ _ ⟨_, ht3, _, hvt3⟩
          apply (wph_checkOneTermW (by omega) (by omega)).step; intro _ _ _ _ ⟨_, hC3⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro t4 _ _ _ ⟨_, ht4, _, hvt4⟩
          apply (SemWPH.of_semWP (wp_ltW (by omega) (by omega))).step; intro more _ _ _ ⟨_, hmore, _, hvmore⟩
          refine wph_withGuard_bind (by omega) (fun g' _ _ _ _ => ?_)
          refine (wph_callNextW (by omega) (by omega) (by omega) (by sem_wph_carry_bounds)).weaken fun rCall _ _ _ ⟨_, _, hCallT, _⟩ => ?_
          refine SemWPH.pure ⟨fun k hk hlt hApp => ?_, fun hlt4 => ?_⟩
          · have hadd : ∀ c : Nat, c < 4 → rec.arg0.toNat + c < rec.arg1.toNat →
                (rec.arg0 + BitVec.ofNat 64 c).toNat = rec.arg0.toNat + c ∧
                rec.arg0 + BitVec.ofNat 64 c = BitVec.ofNat 64 (rec.arg0.toNat + c) := by
              intro c hc hltc
              have hct : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have htn : (rec.arg0 + BitVec.ofNat 64 c).toNat = rec.arg0.toNat + c := by
                rw [BitVec.toNat_add, hct, Nat.mod_eq_of_lt (by omega)]
              exact ⟨htn, by rw [← ofNat_toNat_id (rec.arg0 + BitVec.ofNat 64 c), htn]⟩
            rcases k with _ | _ | _ | _ | k
            · have h0eq : rec.arg0 = BitVec.ofNat 64 (rec.arg0.toNat + 0) := by simp
              have hres := hC0 rfl (by rw [hvtid, hvnt, h0, h1]; omega) (by rw [hvtid, h0, h0eq]; exact hApp)
              rw [hvtid, h0] at hres
              simpa only [Nat.add_zero, ofNat_toNat_id] using hres
            · obtain ⟨htn, heq⟩ := hadd 1 (by decide) hlt
              have hres := hC1 rfl (by rw [hvt1, hvtid, hvnt, h0, h1, htn]; exact hlt) (by rw [hvt1, hvtid, h0, heq]; exact hApp)
              rw [hvt1, hvtid, h0] at hres
              rw [htn, heq] at hres
              exact hres
            · obtain ⟨htn, heq⟩ := hadd 2 (by decide) hlt
              have hres := hC2 rfl (by rw [hvt2, hvtid, hvnt, h0, h1, htn]; exact hlt) (by rw [hvt2, hvtid, h0, heq]; exact hApp)
              rw [hvt2, hvtid, h0] at hres
              rw [htn, heq] at hres
              exact hres
            · obtain ⟨htn, heq⟩ := hadd 3 (by decide) hlt
              have hres := hC3 rfl (by rw [hvt3, hvtid, hvnt, h0, h1, htn]; exact hlt) (by rw [hvt3, hvtid, h0, heq]; exact hApp)
              rw [hvt3, hvtid, h0] at hres
              rw [htn, heq] at hres
              exact hres
            · omega
          · have htn4 : (rec.arg0 + 4#64).toNat = rec.arg0.toNat + 4 := by
              rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 by decide, Nat.mod_eq_of_lt (by omega)]
            have hmoreT : (true && (V more.id).getLsbD 0) = true := by
              rw [Bool.true_and, hvmore, maskOf_getLsbD_zero, hvt4, hvtid, hvnt, h0, h1, htn4]
              exact decide_eq_true hlt4
            obtain ⟨fIn, fOut, hsub⟩ := hCallT hmoreT
            rw [hvself, hvt4, hvtid, hvnt, h0, h1] at hsub
            exact ⟨fIn, V rCall.id, fOut, hsub⟩)
      intro t hle hlt hApp
      by_cases hlt4 : t < rec.arg0.toNat + 4
      · have hk : t - rec.arg0.toNat < 4 := by omega
        have heq : rec.arg0.toNat + (t - rec.arg0.toNat) = t := by omega
        simpa only [heq] using hspec.1 (t - rec.arg0.toNat) hk (by omega) (by rw [heq]; exact hApp)
      · have h4lt : rec.arg0.toNat + 4 < rec.arg1.toNat := by omega
        have htn4 : (rec.arg0 + 4#64).toNat = rec.arg0.toNat + 4 := by
          rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 by decide, Nat.mod_eq_of_lt (by omega)]
        obtain ⟨fIn, rv, fOut, hsub⟩ := hspec.2 h4lt
        exact ih (rec.arg1.toNat - (rec.arg0 + 4#64).toNat) (by omega)
          ⟨1#64, rec.arg0 + 4#64, rec.arg1, fIn, rv, fOut, 0#64, []⟩
          hsub rfl rfl hbound (Nat.le_refl _) t (by dsimp; omega) hlt hApp

/-- Universal WP bridge for `eqStepShell`: reduces proving the local step + chain continuation of
ANY step region `2..19` directly to proving its narrow `checkBody` produces `TermEquiv`! -/
theorem wph_eqStepShell {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} (myTag : Nat)
    (checkBody : W .u64 → W .u64 → ProofStepHdrW → W .u64 → W .u64 → SemM Unit)
    {V : Nat → BitVec 64} {es₁ : ESt} {a0 : BitVec 64}
    (hV0 : V 0 = a0)
    (hBody : ∀ (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt),
      stepIdx.id < nB → proofBase.id < nB →
      hdr.tag.id < nB → hdr.nextTag.id < nB → hdr.flags.id < nB → hdr.rank.id < nB → hdr.p1.id < nB → hdr.p2.id < nB →
      lhs.id < nB → rhs.id < nB →
      V stepIdx.id = (EqStepArg.unpack a0).stepIdx →
      V proofBase.id = (EqStepArg.unpack a0).proofBase →
      (let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
       V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
       (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
       (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) →
      SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (checkBody stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
        nB ≤ n' ∧
        let sArg := EqStepArg.unpack a0
        let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
        (∀ p < sArg.stepIdx.toNat,
          let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
          TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat))) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true 3 es₁ (eqStepShell myTag checkBody) (fun retW _ _ =>
      let sArg := EqStepArg.unpack a0
      sArg.stepIdx.toNat < sArg.numSteps.toNat →
      EqStepLocallySound heap sArg.proofBase.toNat sArg.numTerms.toNat sArg.stepIdx.toNat ∧
      (sArg.stepIdx.toNat + 1 < sArg.numSteps.toNat →
        ∃ nextTag fIn fOut,
          2 ≤ nextTag.toNat ∧ nextTag.toNat ≤ eqMaxTag ∧
          BookSem eqSatBook heap sponge ⟨nextTag, a0 + 1#64, 0#64, fIn, V retW.id, fOut, 0#64, []⟩) ∧
      (sArg.stepIdx.toNat + 1 = sArg.numSteps.toNat →
        V retW.id = (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + sArg.stepIdx.toNat))).2)) := by
  dsimp only [eqStepShell, EqStepArg.unpackW, ProofStepHdr.unpackW]
  apply (SemWPH.of_semWP (wp_arg0W .u64 (by omega))).step; intro a0W _ _ hle0 ⟨_, _, _, ha0, hva0⟩
  rw [sem_bind_assoc]
  apply (SemWPH.of_semWP (wp_extractFieldW ha0 (by decide))).step; intro wSI _ _ hle1 ⟨_, hwSI, _, hvSI⟩
  rw [sem_bind_assoc]
  apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wPB _ _ hle2 ⟨_, hwPB, _, hvPB⟩
  rw [sem_bind_assoc]
  apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wNS _ _ hle3 ⟨_, hwNS, _, hvNS⟩
  rw [sem_bind_assoc]
  apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wNT _ _ hle4 ⟨_, hwNT, _, hvNT⟩
  rw [sem_pure_bind]; dsimp only
  apply (SemWPH.of_semWP (wp_addW (by omega) (by omega))).step; intro wAddr _ _ hle5 ⟨_, hwAddr, _, hvAddr⟩
  apply (wph_consReadW (by sem_wph_omega)).step; intro rStep _ _ hle6 ⟨_, hr0, hr1, hStepR, _⟩
  rw [sem_bind_assoc]
  apply (SemWPH.of_semWP (wp_extractFieldW hr0 (by decide))).step; intro hTag _ _ hle7 ⟨_, hhTag, _, hvTag⟩
  rw [sem_bind_assoc]
  apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro hNext _ _ hle8 ⟨_, hhNext, _, hvNext⟩
  rw [sem_bind_assoc]
  apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro hFlags _ _ hle9 ⟨_, hhFlags, _, hvFlags⟩
  rw [sem_bind_assoc]
  apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro hRank _ _ hle10 ⟨_, hhRank, _, hvRank⟩
  rw [sem_bind_assoc]
  apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro hP1 _ _ hle11 ⟨_, hhP1, _, hvP1⟩
  rw [sem_bind_assoc]
  apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro hP2 _ _ hle12 ⟨_, hhP2, _, hvP2⟩
  rw [sem_pure_bind]; dsimp only
  apply (SemWPH.of_semWP (wp_constW _)).step; intro tagK _ _ hle13 ⟨_, htagK, _, hvtagK⟩
  apply (SemWPH.of_semWP (wp_requireEqW (by omega) htagK)).step; intro _ _ _ hle14 ⟨_, _, hTagEq⟩
  apply (SemWPH.of_semWP (wp_requireEqW (by omega) (by omega))).step; intro _ _ _ hle15 ⟨_, _, hRankEq⟩
  apply (SemWPH.of_semWP (wp_constW 0xFFFFFFFF#64)).step; intro mask32 _ _ hle16 ⟨_, hmask, _, hvmask⟩
  apply (SemWPH.of_semWP (wp_andW (by omega) hmask)).step; intro wLhs _ _ hle17 ⟨_, hwLhs, _, hvLhs⟩
  apply (SemWPH.of_semWP (wp_shrW (by omega))).step; intro wRhs _ _ hle18 ⟨_, hwRhs, _, hvRhs⟩
  apply (SemWPH.of_semWP (wp_requireLtW (by omega) (by omega))).step; intro _ _ _ hle19 ⟨_, _, hLhsLt⟩
  apply (SemWPH.of_semWP (wp_requireLtW (by omega) (by omega))).step; intro _ _ _ hle20 ⟨_, _, hRhsLt⟩
  have hSI_eq : V wSI.id = (EqStepArg.unpack a0).stepIdx := by rw [hvSI, hva0, hV0]; rfl
  have hPB_eq : V wPB.id = (EqStepArg.unpack a0).proofBase := by rw [hvPB, hva0, hV0]; rfl
  have hNS_eq : V wNS.id = (EqStepArg.unpack a0).numSteps := by rw [hvNS, hva0, hV0]; rfl
  have hNT_eq : V wNT.id = (EqStepArg.unpack a0).numTerms := by rw [hvNT, hva0, hV0]; rfl
  have hAddr_eq : V wAddr.id = (EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx := by
    rw [hvAddr, hPB_eq, hSI_eq]
  have hPair_eq : V rStep.2.id = (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
    have hR := (hStepR rfl).2; dsimp only [W.toConsPtr] at hR; rw [hR, hAddr_eq]
  have hLhs_eq : V wLhs.id = lo32 (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
    rw [hvLhs, hPair_eq, hvmask]; rfl
  have hRhs_eq : V wRhs.id = hi32 (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
    rw [hvRhs, hPair_eq]; rfl
  apply (hBody wSI wPB ⟨hTag, hNext, hFlags, hRank, hP1, hP2⟩ wLhs wRhs _ _
    (by omega) (by omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by omega) (by omega) hSI_eq hPB_eq
    ⟨hLhs_eq, hRhs_eq, by rw [← hLhs_eq, ← hNT_eq]; exact hLhsLt rfl, by rw [← hRhs_eq, ← hNT_eq]; exact hRhsLt rfl⟩).step
  intro _ _ _ hleB ⟨_, hEqBody⟩
  apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro nextIdx _ _ hle21 ⟨_, hnextIdx, _, hvNextIdx⟩
  apply (SemWPH.of_semWP (wp_ltW (by omega) (by omega))).step; intro more _ _ hle22 ⟨_, hmore, _, hvMore⟩
  apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro nextA0 _ _ hle23 ⟨_, hnextA0, _, hvNextA0⟩
  apply (SemWPH.of_semWP (wp_constW 0#64)).step; intro zW _ _ hle24 ⟨_, hzW, _, hvZ⟩
  refine wph_withGuard_bind (by omega) (fun g' _ _ hnG _ => ?_)
  apply (SemWPH.of_semWP (wp_constW _)).step; intro minT _ _ hle25 ⟨_, hminT, _, hvMinT⟩
  apply (SemWPH.of_semWP (wp_constW _)).step; intro maxT _ _ hle26 ⟨_, hmaxT, _, hvMaxT⟩
  apply (SemWPH.of_semWP (wp_requireLeW (by omega) (by omega))).step; intro _ _ _ hle27 ⟨_, _, hGeMin⟩
  apply (SemWPH.of_semWP (wp_requireLeW (by omega) (by omega))).step; intro _ _ _ hle28 ⟨_, _, hLeMax⟩
  refine (wph_callW (by omega) (by omega) (by omega) (by sem_wph_carry_bounds)).weaken fun nextRet _ _ hle29 ⟨_, hnextRet, hCallT, _⟩ => ?_
  apply (SemWPH.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken
  intro retW _ _ _ ⟨_, _, _, hvRet⟩
  intro hStepLt
  have hwfA := EqStepArg.unpack_wf a0
  unfold EqStepArg.WF at hwfA
  have hAddrNat : (EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx =
      BitVec.ofNat 64 ((EqStepArg.unpack a0).proofBase.toNat + (EqStepArg.unpack a0).stepIdx.toNat) := by
    rw [← bitvec_ofNat_add, ofNat_toNat_id, ofNat_toNat_id]
  have hStepAdd1 : ((EqStepArg.unpack a0).stepIdx + 1#64).toNat = (EqStepArg.unpack a0).stepIdx.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, fun hMore => ?_, fun hLast => ?_⟩
  · unfold EqStepLocallySound
    rw [← hAddrNat]
    exact ⟨by rw [← hLhs_eq, ← hNT_eq]; exact hLhsLt rfl,
           by rw [← hRhs_eq, ← hNT_eq]; exact hRhsLt rfl, hEqBody⟩
  · have hMoreB : (V more.id).getLsbD 0 = true := by
      rw [hvMore, maskOf_getLsbD_zero, hvNextIdx, hSI_eq, hNS_eq, hStepAdd1]
      exact decide_eq_true hMore
    have hgT : (true && (V more.id).getLsbD 0) = true := by simp [hMoreB]
    obtain ⟨fIn, fOut, hsub⟩ := hCallT hgT
    rw [hvNextA0, hva0, hV0, hvZ] at hsub
    have hretEq : V retW.id = V nextRet.id := by rw [hvRet, hMoreB]; rfl
    rw [← hretEq] at hsub
    have hmin := hGeMin hgT; rw [hvMinT] at hmin
    have hmax := hLeMax hgT; rw [hvMaxT] at hmax
    exact ⟨V hNext.id, fIn, fOut, by simpa [eqTagReflSym] using hmin, by simpa [eqMaxTag] using hmax, hsub⟩
  · have hMoreF : (V more.id).getLsbD 0 = false := by
      rw [hvMore, maskOf_getLsbD_zero, hvNextIdx, hSI_eq, hNS_eq, hStepAdd1]
      exact decide_eq_false (by omega)
    rw [hvRet, hMoreF]
    simpa only [Bool.false_eq_true, ↓reduceIte, hAddrNat] using hPair_eq

/-! Local `SemWPH` soundness for each of the 18 narrow ProofDag step bodies (`2..19`)! -/

private theorem step_body_reflSym {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h1 : stepIdx.id < nB) (h2 : proofBase.id < nB)
    (h5 : hdr.flags.id < nB) (h7 : hdr.p1.id < nB) (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hvSI : V stepIdx.id = (EqStepArg.unpack a0).stepIdx)
    (hvPB : V proofBase.id = (EqStepArg.unpack a0).proofBase)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyReflSym stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  dsimp only [eqBodyReflSym]
  sem_wph_vcgen
  refine ⟨by omega, fun hPrem => ?_⟩
  have hFlagDisj : V hdr.flags.id = 0#64 ∨ V hdr.flags.id = 1#64 := by
    clear hPrem; sem_solve []
  rcases hFlagDisj with hF0 | hF1
  · have hEq : V lhs.id = V rhs.id := by clear hPrem; sem_solve []
    rw [hPair.1, hPair.2] at hEq
    rw [hEq]; exact TermEquiv.refl _
  · have hF0F : decide (V hdr.flags.id = 0#64) = false := by rw [hF1]; decide
    have hF1T : decide (V hdr.flags.id = 1#64) = true := decide_eq_true hF1
    have hp1Lt : (V hdr.p1.id).toNat < (EqStepArg.unpack a0).stepIdx.toNat := by
      have : (V hdr.p1.id).toNat < (V stepIdx.id).toNat := by clear hPrem; sem_solve []
      rwa [hvSI] at this
    have hPAddr : (EqStepArg.unpack a0).proofBase + V hdr.p1.id =
        BitVec.ofNat 64 ((EqStepArg.unpack a0).proofBase.toNat + (V hdr.p1.id).toNat) := by
      rw [← bitvec_ofNat_add, ofNat_toNat_id, ofNat_toNat_id]
    have hPl : lo32 (heap (BitVec.ofNat 64 ((EqStepArg.unpack a0).proofBase.toNat + (V hdr.p1.id).toNat))).2 =
        hi32 (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
      clear hPrem; rw [← hPAddr, ← hPair.2]; sem_solve [lo32]
    have hPr : hi32 (heap (BitVec.ofNat 64 ((EqStepArg.unpack a0).proofBase.toNat + (V hdr.p1.id).toNat))).2 =
        lo32 (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
      clear hPrem; rw [← hPAddr, ← hPair.1]; sem_solve [hi32]
    have hp := hPrem (V hdr.p1.id).toNat hp1Lt
    rw [hPl, hPr] at hp
    exact TermEquiv.symm hp

private theorem step_body_transSym {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h1 : stepIdx.id < nB) (h2 : proofBase.id < nB)
    (h5 : hdr.flags.id < nB) (h7 : hdr.p1.id < nB) (h8 : hdr.p2.id < nB) (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hvSI : V stepIdx.id = (EqStepArg.unpack a0).stepIdx)
    (hvPB : V proofBase.id = (EqStepArg.unpack a0).proofBase)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyTransSym stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  dsimp only [eqBodyTransSym]
  sem_wph_vcgen
  refine ⟨by omega, fun hPrem => ?_⟩
  have hP1 : (EqStepArg.unpack a0).proofBase + V hdr.p1.id =
      BitVec.ofNat 64 ((EqStepArg.unpack a0).proofBase.toNat + (V hdr.p1.id).toNat) := by
    rw [← bitvec_ofNat_add, ofNat_toNat_id, ofNat_toNat_id]
  have hP2 : (EqStepArg.unpack a0).proofBase + V hdr.p2.id =
      BitVec.ofNat 64 ((EqStepArg.unpack a0).proofBase.toNat + (V hdr.p2.id).toNat) := by
    rw [← bitvec_ofNat_add, ofNat_toNat_id, ofNat_toNat_id]
  have hp1 := hPrem (V hdr.p1.id).toNat (by clear hPrem; sem_solve [])
  have hp2 := hPrem (V hdr.p2.id).toNat (by clear hPrem; sem_solve [])
  clear hPrem
  rw [← hP1] at hp1; rw [← hP2] at hp2
  cases hf1 : (V hdr.flags.id).getLsbD 0 <;> cases hf2 : (V hdr.flags.id >>> 1).getLsbD 0
  · have hEq1 : lo32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p1.id)).2 =
        lo32 (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
      clear hp1 hp2; sem_solve [lo32, hi32]
    have hEq2 : hi32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p1.id)).2 =
        lo32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p2.id)).2 := by
      clear hp1 hp2; sem_solve [lo32, hi32]
    have hEq3 : hi32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p2.id)).2 =
        hi32 (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
      clear hp1 hp2; sem_solve [lo32, hi32]
    rw [← hEq1, ← hEq3]; exact TermEquiv.trans hp1 (by rw [hEq2]; exact hp2)
  · have hEq1 : lo32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p1.id)).2 =
        lo32 (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
      clear hp1 hp2; sem_solve [lo32, hi32]
    have hEq2 : hi32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p1.id)).2 =
        hi32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p2.id)).2 := by
      clear hp1 hp2; sem_solve [lo32, hi32]
    have hEq3 : lo32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p2.id)).2 =
        hi32 (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
      clear hp1 hp2; sem_solve [lo32, hi32]
    rw [← hEq1, ← hEq3]; exact TermEquiv.trans hp1 (TermEquiv.symm (by rw [hEq2]; exact hp2))
  · have hEq1 : hi32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p1.id)).2 =
        lo32 (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
      clear hp1 hp2; sem_solve [lo32, hi32]
    have hEq2 : lo32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p1.id)).2 =
        lo32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p2.id)).2 := by
      clear hp1 hp2; sem_solve [lo32, hi32]
    have hEq3 : hi32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p2.id)).2 =
        hi32 (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
      clear hp1 hp2; sem_solve [lo32, hi32]
    rw [← hEq1, ← hEq3]; exact TermEquiv.trans (TermEquiv.symm hp1) (by rw [hEq2]; exact hp2)
  · have hEq1 : hi32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p1.id)).2 =
        lo32 (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
      clear hp1 hp2; sem_solve [lo32, hi32]
    have hEq2 : lo32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p1.id)).2 =
        hi32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p2.id)).2 := by
      clear hp1 hp2; sem_solve [lo32, hi32]
    have hEq3 : lo32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p2.id)).2 =
        hi32 (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2 := by
      clear hp1 hp2; sem_solve [lo32, hi32]
    rw [← hEq1, ← hEq3]; exact TermEquiv.trans (TermEquiv.symm hp1) (TermEquiv.symm (by rw [hEq2]; exact hp2))

set_option maxHeartbeats 600000 in
private theorem step_body_congrApp {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h1 : stepIdx.id < nB) (h2 : proofBase.id < nB)
    (h5 : hdr.flags.id < nB) (h7 : hdr.p1.id < nB) (h8 : hdr.p2.id < nB) (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hvSI : V stepIdx.id = (EqStepArg.unpack a0).stepIdx)
    (hvPB : V proofBase.id = (EqStepArg.unpack a0).proofBase)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyCongrApp stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hPair1, hPair2, hPair3, hPair4⟩ := hPair
  dsimp only [eqBodyCongrApp]
  apply (wph_matchAppW h9).step; intro pL _ _ _ ⟨_, hf1, ha1, hML⟩
  apply (wph_matchAppW (by omega)).step; intro pR _ _ _ ⟨_, hf2, ha2, hMR⟩
  obtain ⟨hL1, hLf, hLa⟩ := hML rfl
  obtain ⟨hR1, hRf, hRa⟩ := hMR rfl
  sem_wph_vcgen
  refine ⟨by omega, fun hPrem => ?_⟩
  have hAppL : (heap (BitVec.ofNat 64 (V lhs.id).toNat)).1.getLsbD 0 = true := by
    rw [ofNat_toNat_id, hL1]; decide
  have hAppR : (heap (BitVec.ofNat 64 (V rhs.id).toNat)).1.getLsbD 0 = true := by
    rw [ofNat_toNat_id, hR1]; decide
  have htmL := (termOf_app hwf (hPair1 ▸ hPair3) hAppL).2.2
  have htmR := (termOf_app hwf (hPair2 ▸ hPair4) hAppR).2.2
  rw [ofNat_toNat_id] at htmL htmR
  rw [← hLf, ← hLa] at htmL
  rw [← hRf, ← hRa] at htmR
  rw [← hPair1, ← hPair2, htmL, htmR]
  have hEquivF : TermEquiv RtlAlgebraRule (termOf heap (V pL.1.id).toNat) (termOf heap (V pR.1.id).toNat) := by
    cases hrf : (V hdr.flags.id).getLsbD 0
    · have hP1 : (EqStepArg.unpack a0).proofBase + V hdr.p1.id =
          BitVec.ofNat 64 ((EqStepArg.unpack a0).proofBase.toNat + (V hdr.p1.id).toNat) := by
        rw [← bitvec_ofNat_add, ofNat_toNat_id, ofNat_toNat_id]
      have hp1 := hPrem (V hdr.p1.id).toNat (by clear hPrem htmL htmR; sem_solve [])
      clear hPrem htmL htmR
      rw [← hP1] at hp1
      cases hflF : (V hdr.flags.id >>> 2).getLsbD 0
      · have hE1 : lo32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p1.id)).2 = V pL.1.id := by
          clear hp1; sem_solve [lo32, hi32]
        have hE2 : hi32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p1.id)).2 = V pR.1.id := by
          clear hp1; sem_solve [lo32, hi32]
        rwa [hE1, hE2] at hp1
      · have hE1 : hi32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p1.id)).2 = V pL.1.id := by
          clear hp1; sem_solve [lo32, hi32]
        have hE2 : lo32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p1.id)).2 = V pR.1.id := by
          clear hp1; sem_solve [lo32, hi32]
        rw [hE1, hE2] at hp1; exact TermEquiv.symm hp1
    · have : V pL.1.id = V pR.1.id := by clear hPrem htmL htmR; sem_solve []
      rw [this]; exact TermEquiv.refl _
  have hEquivA : TermEquiv RtlAlgebraRule (termOf heap (V pL.2.id).toNat) (termOf heap (V pR.2.id).toNat) := by
    cases hra : (V hdr.flags.id >>> 1).getLsbD 0
    · have hP2 : (EqStepArg.unpack a0).proofBase + V hdr.p2.id =
          BitVec.ofNat 64 ((EqStepArg.unpack a0).proofBase.toNat + (V hdr.p2.id).toNat) := by
        rw [← bitvec_ofNat_add, ofNat_toNat_id, ofNat_toNat_id]
      have hp2 := hPrem (V hdr.p2.id).toNat (by clear hPrem htmL htmR hEquivF; sem_solve [])
      clear hPrem htmL htmR hEquivF
      rw [← hP2] at hp2
      cases hflA : (V hdr.flags.id >>> 3).getLsbD 0
      · have hE1 : lo32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p2.id)).2 = V pL.2.id := by
          clear hp2; sem_solve [lo32, hi32]
        have hE2 : hi32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p2.id)).2 = V pR.2.id := by
          clear hp2; sem_solve [lo32, hi32]
        rwa [hE1, hE2] at hp2
      · have hE1 : hi32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p2.id)).2 = V pL.2.id := by
          clear hp2; sem_solve [lo32, hi32]
        have hE2 : lo32 (heap ((EqStepArg.unpack a0).proofBase + V hdr.p2.id)).2 = V pR.2.id := by
          clear hp2; sem_solve [lo32, hi32]
        rw [hE1, hE2] at hp2; exact TermEquiv.symm hp2
    · have : V pL.2.id = V pR.2.id := by clear hPrem htmL htmR hEquivF; sem_solve []
      rw [this]; exact TermEquiv.refl _
  exact TermEquiv.congrApp hEquivF hEquivA

/-- Local soundness for every one of the 15 specialized `RuleInst` bodies (`5..19`). -/
private theorem step_body_divMulCancel {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyDivMulCancel stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPair
  dsimp only [eqBodyDivMulCancel]
  apply (wph_matchBinOpW hwf symTagDiv (by decide) h9 (fun _ => hP1 ▸ hP3)).step
  intro p1 _ _ _ ⟨_, hmx, hk1, hD⟩
  apply (wph_matchBinOpW hwf symTagMul (by decide) hmx (fun _ => Nat.lt_trans (hD rfl).1 (hP1 ▸ hP3))).step
  intro p2 _ _ _ ⟨_, hx, hk2, hM⟩
  apply (wph_matchSymW symTagConst (by omega)).step; intro kv1 _ _ _ ⟨_, hkv1, hK1⟩
  apply (wph_matchSymW symTagConst (by omega)).step; intro kv2 _ _ _ ⟨_, hkv2, hK2⟩
  obtain ⟨_, _, htmL⟩ := hD rfl
  obtain ⟨_, _, htmMx⟩ := hM rfl
  obtain ⟨hK1a, hK1b⟩ := hK1 rfl
  obtain ⟨hK2a, hK2b⟩ := hK2 rfl
  sem_wph_vcgen
  refine ⟨by omega, fun _ => ?_⟩
  have hk1tm := termOf_of_matchConst hK1a rfl
  have hk2tm := termOf_of_matchConst hK2a rfl
  have hkvEq : (heap (V p1.2.id)).2 = (heap (V p2.2.id)).2 := by sem_solve []
  have hkvNz : (heap (V p1.2.id)).2 ≠ 0#64 := by sem_solve []
  have hxEq : V p2.1.id = V rhs.id := by sem_solve []
  rw [← hP1, ← hP2, htmL, htmMx, hk1tm, hk2tm, ← hkvEq, ← hxEq]
  exact TermEquiv.rule (RtlAlgebraRule.divMulCancel _ _ hkvNz)

private theorem step_body_mul2Shl1 {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyMul2Shl1 stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPair
  dsimp only [eqBodyMul2Shl1]
  apply (wph_matchBinOpW hwf symTagMul (by decide) h9 (fun _ => hP1 ▸ hP3)).step
  intro p1 _ _ _ ⟨_, hx1, hc2, hL⟩
  apply (wph_matchConstLitW 2#64 hc2).step; intro _ _ _ _ ⟨_, hC2⟩
  apply (wph_matchBinOpW hwf symTagShl (by decide) (by omega) (fun _ => hP2 ▸ hP4)).step
  intro p2 _ _ _ ⟨_, hx2, hc1, hR⟩
  apply (wph_matchConstLitW 1#64 hc1).step; intro _ _ _ _ ⟨_, hC1⟩
  have htmL := (hL rfl).2.2; have htmR := (hR rfl).2.2; have htmC2 := hC2 rfl; have htmC1 := hC1 rfl
  sem_wph_vcgen
  refine ⟨by omega, fun _ => ?_⟩
  have hxEq : V p1.1.id = V p2.1.id := by simp_all
  rw [← hP1, ← hP2, htmL, htmR, htmC2, htmC1, hxEq]
  exact TermEquiv.rule (RtlAlgebraRule.mul2Shl1 _)

private theorem step_body_shl1Add {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyShl1Add stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPair
  dsimp only [eqBodyShl1Add]
  apply (wph_matchBinOpW hwf symTagShl (by decide) h9 (fun _ => hP1 ▸ hP3)).step
  intro p1 _ _ _ ⟨_, hx1, hc1, hL⟩
  apply (wph_matchConstLitW 1#64 hc1).step; intro _ _ _ _ ⟨_, hC1⟩
  apply (wph_matchBinOpW hwf symTagAdd (by decide) (by omega) (fun _ => hP2 ▸ hP4)).step
  intro p2 _ _ _ ⟨_, hx2, hx3, hR⟩
  have htmL := (hL rfl).2.2; have htmR := (hR rfl).2.2; have htmC1 := hC1 rfl
  sem_wph_vcgen
  refine ⟨by omega, fun _ => ?_⟩
  have h1 : V p1.1.id = V p2.1.id := by simp_all
  have h2 : V p1.1.id = V p2.2.id := by simp_all
  rw [← hP1, ← hP2, htmL, htmR, htmC1, ← h1, ← h2]
  exact TermEquiv.rule (RtlAlgebraRule.shl1Add _)

private theorem step_body_addComm {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyAddComm stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPair
  dsimp only [eqBodyAddComm]
  apply (wph_matchBinOpW hwf symTagAdd (by decide) h9 (fun _ => hP1 ▸ hP3)).step
  intro p1 _ _ _ ⟨_, _, _, hL⟩
  apply (wph_matchBinOpW hwf symTagAdd (by decide) (by omega) (fun _ => hP2 ▸ hP4)).step
  intro p2 _ _ _ ⟨_, _, _, hR⟩
  have htmL := (hL rfl).2.2; have htmR := (hR rfl).2.2
  sem_wph_vcgen
  refine ⟨by omega, fun _ => ?_⟩
  have h1 : V p1.1.id = V p2.2.id := by simp_all
  have h2 : V p1.2.id = V p2.1.id := by simp_all
  rw [← hP1, ← hP2, htmL, htmR, h1, h2]
  exact TermEquiv.rule (RtlAlgebraRule.addComm _ _)

private theorem step_body_mulComm {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyMulComm stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPair
  dsimp only [eqBodyMulComm]
  apply (wph_matchBinOpW hwf symTagMul (by decide) h9 (fun _ => hP1 ▸ hP3)).step
  intro p1 _ _ _ ⟨_, _, _, hL⟩
  apply (wph_matchBinOpW hwf symTagMul (by decide) (by omega) (fun _ => hP2 ▸ hP4)).step
  intro p2 _ _ _ ⟨_, _, _, hR⟩
  have htmL := (hL rfl).2.2; have htmR := (hR rfl).2.2
  sem_wph_vcgen
  refine ⟨by omega, fun _ => ?_⟩
  have h1 : V p1.1.id = V p2.2.id := by simp_all
  have h2 : V p1.2.id = V p2.1.id := by simp_all
  rw [← hP1, ← hP2, htmL, htmR, h1, h2]
  exact TermEquiv.rule (RtlAlgebraRule.mulComm _ _)

private theorem step_body_addAssoc {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyAddAssoc stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPair
  dsimp only [eqBodyAddAssoc]
  apply (wph_matchBinOpW hwf symTagAdd (by decide) h9 (fun _ => hP1 ▸ hP3)).step
  intro p1 _ _ _ ⟨_, hxy, _, hL1⟩
  apply (wph_matchBinOpW hwf symTagAdd (by decide) hxy (fun _ => Nat.lt_trans (hL1 rfl).1 (hP1 ▸ hP3))).step
  intro p2 _ _ _ ⟨_, _, _, hL2⟩
  apply (wph_matchBinOpW hwf symTagAdd (by decide) (by omega) (fun _ => hP2 ▸ hP4)).step
  intro p3 _ _ _ ⟨_, _, hyz, hR1⟩
  apply (wph_matchBinOpW hwf symTagAdd (by decide) hyz (fun _ => Nat.lt_trans (hR1 rfl).2.1 (hP2 ▸ hP4))).step
  intro p4 _ _ _ ⟨_, _, _, hR2⟩
  have htmL1 := (hL1 rfl).2.2; have htmL2 := (hL2 rfl).2.2
  have htmR1 := (hR1 rfl).2.2; have htmR2 := (hR2 rfl).2.2
  sem_wph_vcgen
  refine ⟨by omega, fun _ => ?_⟩
  have h1 : V p2.1.id = V p3.1.id := by simp_all
  have h2 : V p2.2.id = V p4.1.id := by simp_all
  have h3 : V p1.2.id = V p4.2.id := by simp_all
  rw [← hP1, ← hP2, htmL1, htmL2, htmR1, htmR2, h1, h2, h3]
  exact TermEquiv.rule (RtlAlgebraRule.addAssoc _ _ _)

private theorem step_body_mulAssoc {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyMulAssoc stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPair
  dsimp only [eqBodyMulAssoc]
  apply (wph_matchBinOpW hwf symTagMul (by decide) h9 (fun _ => hP1 ▸ hP3)).step
  intro p1 _ _ _ ⟨_, hxy, _, hL1⟩
  apply (wph_matchBinOpW hwf symTagMul (by decide) hxy (fun _ => Nat.lt_trans (hL1 rfl).1 (hP1 ▸ hP3))).step
  intro p2 _ _ _ ⟨_, _, _, hL2⟩
  apply (wph_matchBinOpW hwf symTagMul (by decide) (by omega) (fun _ => hP2 ▸ hP4)).step
  intro p3 _ _ _ ⟨_, _, hyz, hR1⟩
  apply (wph_matchBinOpW hwf symTagMul (by decide) hyz (fun _ => Nat.lt_trans (hR1 rfl).2.1 (hP2 ▸ hP4))).step
  intro p4 _ _ _ ⟨_, _, _, hR2⟩
  have htmL1 := (hL1 rfl).2.2; have htmL2 := (hL2 rfl).2.2
  have htmR1 := (hR1 rfl).2.2; have htmR2 := (hR2 rfl).2.2
  sem_wph_vcgen
  refine ⟨by omega, fun _ => ?_⟩
  have h1 : V p2.1.id = V p3.1.id := by simp_all
  have h2 : V p2.2.id = V p4.1.id := by simp_all
  have h3 : V p1.2.id = V p4.2.id := by simp_all
  rw [← hP1, ← hP2, htmL1, htmL2, htmR1, htmR2, h1, h2, h3]
  exact TermEquiv.rule (RtlAlgebraRule.mulAssoc _ _ _)

private theorem step_body_distribMulAdd {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyDistribMulAdd stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPair
  dsimp only [eqBodyDistribMulAdd]
  apply (wph_matchBinOpW hwf symTagMul (by decide) h9 (fun _ => hP1 ▸ hP3)).step
  intro p1 _ _ _ ⟨_, _, hyz, hL1⟩
  apply (wph_matchBinOpW hwf symTagAdd (by decide) hyz (fun _ => Nat.lt_trans (hL1 rfl).2.1 (hP1 ▸ hP3))).step
  intro p2 _ _ _ ⟨_, _, _, hL2⟩
  apply (wph_matchBinOpW hwf symTagAdd (by decide) (by omega) (fun _ => hP2 ▸ hP4)).step
  intro p3 _ _ _ ⟨_, hxy, hxz, hR1⟩
  apply (wph_matchBinOpW hwf symTagMul (by decide) hxy (fun _ => Nat.lt_trans (hR1 rfl).1 (hP2 ▸ hP4))).step
  intro p4 _ _ _ ⟨_, _, _, hR2⟩
  apply (wph_matchBinOpW hwf symTagMul (by decide) (by omega) (fun _ => Nat.lt_trans (hR1 rfl).2.1 (hP2 ▸ hP4))).step
  intro p5 _ _ _ ⟨_, _, _, hR3⟩
  have htmL1 := (hL1 rfl).2.2; have htmL2 := (hL2 rfl).2.2
  have htmR1 := (hR1 rfl).2.2; have htmR2 := (hR2 rfl).2.2; have htmR3 := (hR3 rfl).2.2
  sem_wph_vcgen
  refine ⟨by omega, fun _ => ?_⟩
  have h1 : V p1.1.id = V p4.1.id := by simp_all
  have h2 : V p1.1.id = V p5.1.id := by simp_all
  have h3 : V p2.1.id = V p4.2.id := by simp_all
  have h4 : V p2.2.id = V p5.2.id := by simp_all
  rw [← hP1, ← hP2, htmL1, htmL2, htmR1, htmR2, htmR3, ← h1, ← h2, ← h3, ← h4]
  exact TermEquiv.rule (RtlAlgebraRule.distribMulAdd _ _ _)

private theorem step_body_addZero {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyAddZero stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPair
  dsimp only [eqBodyAddZero]
  apply (wph_matchBinOpW hwf symTagAdd (by decide) h9 (fun _ => hP1 ▸ hP3)).step
  intro p1 _ _ _ ⟨_, _, hc0, hL⟩
  apply (wph_matchConstLitW 0#64 hc0).step; intro _ _ _ _ ⟨_, hC0⟩
  have htmL := (hL rfl).2.2; have htmC0 := hC0 rfl
  sem_wph_vcgen
  refine ⟨by omega, fun _ => ?_⟩
  have hxEq : V p1.1.id = V rhs.id := by simp_all
  rw [← hP1, ← hP2, htmL, htmC0, hxEq]
  exact TermEquiv.rule (RtlAlgebraRule.addZero _)

private theorem step_body_mulOne {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyMulOne stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPair
  dsimp only [eqBodyMulOne]
  apply (wph_matchBinOpW hwf symTagMul (by decide) h9 (fun _ => hP1 ▸ hP3)).step
  intro p1 _ _ _ ⟨_, _, hc1, hL⟩
  apply (wph_matchConstLitW 1#64 hc1).step; intro _ _ _ _ ⟨_, hC1⟩
  have htmL := (hL rfl).2.2; have htmC1 := hC1 rfl
  sem_wph_vcgen
  refine ⟨by omega, fun _ => ?_⟩
  have hxEq : V p1.1.id = V rhs.id := by simp_all
  rw [← hP1, ← hP2, htmL, htmC1, hxEq]
  exact TermEquiv.rule (RtlAlgebraRule.mulOne _)

private theorem step_body_mulZero {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyMulZero stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  dsimp only [eqBodyMulZero]
  apply (wph_matchBinOpW hwf symTagMul (by decide) h9 (fun _ => hPair.1 ▸ hPair.2.2.1)).step
  intro p1 _ _ _ ⟨_, _, hc0, hL⟩
  apply (wph_matchConstLitW 0#64 hc0).step; intro _ _ _ _ ⟨_, hC0⟩
  apply (wph_matchConstLitW 0#64 (by omega)).weaken
  intro _ _ _ _ ⟨_, hCR⟩
  refine ⟨by omega, fun _ => ?_⟩
  rw [← hPair.1, ← hPair.2.1, (hL rfl).2.2, hC0 rfl, hCR rfl]
  exact TermEquiv.rule (RtlAlgebraRule.mulZero _)

private theorem step_body_subSelf {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodySubSelf stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  dsimp only [eqBodySubSelf]
  apply (wph_matchBinOpW hwf symTagSub (by decide) h9 (fun _ => hPair.1 ▸ hPair.2.2.1)).step
  intro p1 _ _ _ ⟨_, hx1, hx2, hL⟩
  apply (SemWPH.of_semWP (wp_requireEqW hx1 hx2)).step; intro _ _ _ _ ⟨_, _, hxEq⟩
  apply (wph_matchConstLitW 0#64 (by omega)).weaken
  intro _ _ _ _ ⟨_, hCR⟩
  refine ⟨by omega, fun _ => ?_⟩
  rw [← hPair.1, ← hPair.2.1, (hL rfl).2.2, hxEq rfl, hCR rfl]
  exact TermEquiv.rule (RtlAlgebraRule.subSelf _)

private theorem step_body_shrShlCancel {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyShrShlCancel stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPair
  dsimp only [eqBodyShrShlCancel]
  apply (wph_matchBinOpW hwf symTagShr (by decide) h9 (fun _ => hP1 ▸ hP3)).step
  intro p1 _ _ _ ⟨_, hsx, hk1, hShr⟩
  apply (wph_matchBinOpW hwf symTagShl (by decide) hsx (fun _ => Nat.lt_trans (hShr rfl).1 (hP1 ▸ hP3))).step
  intro p2 _ _ _ ⟨_, hx, hk2, hShl⟩
  apply (wph_matchSymW symTagConst (by omega)).step; intro kv1 _ _ _ ⟨_, hkv1, hK1⟩
  apply (wph_matchSymW symTagConst (by omega)).step; intro kv2 _ _ _ ⟨_, hkv2, hK2⟩
  obtain ⟨_, _, htmL⟩ := hShr rfl
  obtain ⟨_, _, htmS⟩ := hShl rfl
  obtain ⟨hK1a, hK1b⟩ := hK1 rfl
  obtain ⟨hK2a, hK2b⟩ := hK2 rfl
  sem_wph_vcgen
  refine ⟨by omega, fun _ => ?_⟩
  have hk1tm := termOf_of_matchConst hK1a rfl
  have hk2tm := termOf_of_matchConst hK2a rfl
  have hkvEq : (heap (V p1.2.id)).2 = (heap (V p2.2.id)).2 := by simp_all
  have hxEq : V p2.1.id = V rhs.id := by simp_all
  rw [← hP1, ← hP2, htmL, htmS, hk1tm, hk2tm, ← hkvEq, ← hxEq]
  exact TermEquiv.rule (RtlAlgebraRule.shrShlCancel _ _)

private theorem step_body_xorSelf {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyXorSelf stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  dsimp only [eqBodyXorSelf]
  apply (wph_matchBinOpW hwf symTagXor (by decide) h9 (fun _ => hPair.1 ▸ hPair.2.2.1)).step
  intro p1 _ _ _ ⟨_, hx1, hx2, hL⟩
  apply (SemWPH.of_semWP (wp_requireEqW hx1 hx2)).step; intro _ _ _ _ ⟨_, _, hxEq⟩
  apply (wph_matchConstLitW 0#64 (by omega)).weaken
  intro _ _ _ _ ⟨_, hCR⟩
  refine ⟨by omega, fun _ => ?_⟩
  rw [← hPair.1, ← hPair.2.1, (hL rfl).2.2, hxEq rfl, hCR rfl]
  exact TermEquiv.rule (RtlAlgebraRule.xorSelf _)

private theorem step_body_andSelf {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {a0 : BitVec 64}
    (hwf : TermArenaWf heap (EqStepArg.unpack a0).numTerms.toNat)
    (stepIdx proofBase : W .u64) (hdr : ProofStepHdrW) (lhs rhs : W .u64) (nB : Nat) (esB : ESt)
    (h9 : lhs.id < nB) (h10 : rhs.id < nB)
    (hPair : let pair := (heap ((EqStepArg.unpack a0).proofBase + (EqStepArg.unpack a0).stepIdx)).2
      V lhs.id = lo32 pair ∧ V rhs.id = hi32 pair ∧
      (lo32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat ∧
      (hi32 pair).toNat < (EqStepArg.unpack a0).numTerms.toNat) :
    SemWPH heap sponge (BookSem eqSatBook heap sponge) V ⟨2⟩ true nB esB (eqBodyAndSelf stepIdx proofBase hdr lhs rhs) (fun _ n' _ =>
      nB ≤ n' ∧
      let sArg := EqStepArg.unpack a0
      let pair := (heap (sArg.proofBase + sArg.stepIdx)).2
      (∀ p < sArg.stepIdx.toNat,
        let pp := (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + p))).2
        TermEquiv RtlAlgebraRule (termOf heap (lo32 pp).toNat) (termOf heap (hi32 pp).toNat)) →
      TermEquiv RtlAlgebraRule (termOf heap (lo32 pair).toNat) (termOf heap (hi32 pair).toNat)) := by
  obtain ⟨hP1, hP2, hP3, hP4⟩ := hPair
  dsimp only [eqBodyAndSelf]
  apply (wph_matchBinOpW hwf symTagAnd (by decide) h9 (fun _ => hP1 ▸ hP3)).step
  intro p1 _ _ _ ⟨_, hx1, hx2, hL⟩
  have htmL := (hL rfl).2.2
  sem_wph_vcgen
  refine ⟨by omega, fun _ => ?_⟩
  have h1 : V p1.1.id = V p1.2.id := by simp_all
  have h2 : V p1.1.id = V rhs.id := by simp_all
  rw [← hP1, ← hP2, htmL, ← h1, ← h2]
  exact TermEquiv.rule (RtlAlgebraRule.andSelf _)

/-- Induction over the ProofDag step chain `stepIdx .. numSteps - 1`:
every accepted step call (`2 ≤ rec.region ≤ eqMaxTag`) verifies `EqStepLocallySound` for all
`i ∈ [stepIdx, numSteps)` and returns the final step's `(lhs, rhs)` pair! -/
theorem eqStepChain_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} :
    ∀ (rem : Nat) (rec : SRec),
      BookSem eqSatBook heap sponge rec →
      2 ≤ rec.region.toNat → rec.region.toNat ≤ eqMaxTag → rec.status = 0#64 →
      TermArenaWf heap (EqStepArg.unpack rec.arg0).numTerms.toNat →
      (EqStepArg.unpack rec.arg0).stepIdx.toNat < (EqStepArg.unpack rec.arg0).numSteps.toNat →
      (EqStepArg.unpack rec.arg0).numSteps.toNat - (EqStepArg.unpack rec.arg0).stepIdx.toNat ≤ rem →
      (∀ i, (EqStepArg.unpack rec.arg0).stepIdx.toNat ≤ i → i < (EqStepArg.unpack rec.arg0).numSteps.toNat →
        EqStepLocallySound heap (EqStepArg.unpack rec.arg0).proofBase.toNat (EqStepArg.unpack rec.arg0).numTerms.toNat i) ∧
      rec.ret = (heap (BitVec.ofNat 64 ((EqStepArg.unpack rec.arg0).proofBase.toNat + ((EqStepArg.unpack rec.arg0).numSteps.toNat - 1)))).2 := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro rec hsem hMin hMax hok hwf hStepLt hRem
    cases hsem with
    | mk _ calls hruns hcalls =>
      obtain ⟨src, hsrc, hsrcReg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
      let stepSpec : BitVec 64 → Prop := fun retVal =>
        let sArg := EqStepArg.unpack rec.arg0
        sArg.stepIdx.toNat < sArg.numSteps.toNat →
        EqStepLocallySound heap sArg.proofBase.toNat sArg.numTerms.toNat sArg.stepIdx.toNat ∧
        (sArg.stepIdx.toNat + 1 < sArg.numSteps.toNat →
          ∃ nextTag fIn fOut,
            2 ≤ nextTag.toNat ∧ nextTag.toNat ≤ eqMaxTag ∧
            BookSem eqSatBook heap sponge ⟨nextTag, rec.arg0 + 1#64, 0#64, fIn, retVal, fOut, 0#64, []⟩) ∧
        (sArg.stepIdx.toNat + 1 = sArg.numSteps.toNat →
          retVal = (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + sArg.stepIdx.toNat))).2)
      have hStepConcl :
          let sArg := EqStepArg.unpack rec.arg0
          EqStepLocallySound heap sArg.proofBase.toNat sArg.numTerms.toNat sArg.stepIdx.toNat ∧
          (sArg.stepIdx.toNat + 1 < sArg.numSteps.toNat →
            ∃ nextTag fIn fOut,
              2 ≤ nextTag.toNat ∧ nextTag.toNat ≤ eqMaxTag ∧
              BookSem eqSatBook heap sponge ⟨nextTag, rec.arg0 + 1#64, 0#64, fIn, rec.ret, fOut, 0#64, []⟩) ∧
          (sArg.stepIdx.toNat + 1 = sArg.numSteps.toNat →
            rec.ret = (heap (BitVec.ofNat 64 (sArg.proofBase.toNat + sArg.stepIdx.toNat))).2) := by
        simp only [eqSatBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
        have hBad0 : rec.region ≠ 0#64 := fun h => by rw [h] at hMin; simp at hMin
        have hBad1 : rec.region ≠ 1#64 := fun h => by rw [h] at hMin; simp at hMin
        rcases hsrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hsrcReg.symm hBad0
        · exact absurd hsrcReg.symm hBad1
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagReflSym eqBodyReflSym h0
              (fun si pb hdr l r nB esB h1 h2 _ _ h5 _ h7 _ h9 h10 hv1 hv2 hp =>
                step_body_reflSym si pb hdr l r nB esB h1 h2 h5 h7 h9 h10 hv1 hv2 ⟨hp.1, hp.2.1⟩))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagTransSym eqBodyTransSym h0
              (fun si pb hdr l r nB esB h1 h2 _ _ h5 _ h7 h8 h9 h10 hv1 hv2 hp =>
                step_body_transSym si pb hdr l r nB esB h1 h2 h5 h7 h8 h9 h10 hv1 hv2 ⟨hp.1, hp.2.1⟩))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagCongrApp eqBodyCongrApp h0
              (fun si pb hdr l r nB esB h1 h2 _ _ h5 _ h7 h8 h9 h10 hv1 hv2 hp =>
                step_body_congrApp hwf si pb hdr l r nB esB h1 h2 h5 h7 h8 h9 h10 hv1 hv2 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagDivMulCancel eqBodyDivMulCancel h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_divMulCancel hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagMul2Shl1 eqBodyMul2Shl1 h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_mul2Shl1 hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagShl1Add eqBodyShl1Add h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_shl1Add hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagAddComm eqBodyAddComm h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_addComm hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagMulComm eqBodyMulComm h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_mulComm hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagAddAssoc eqBodyAddAssoc h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_addAssoc hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagMulAssoc eqBodyMulAssoc h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_mulAssoc hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagDistribMulAdd eqBodyDistribMulAdd h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_distribMulAdd hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagAddZero eqBodyAddZero h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_addZero hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagMulOne eqBodyMulOne h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_mulOne hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagMulZero eqBodyMulZero h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_mulZero hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagSubSelf eqBodySubSelf h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_subSelf hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagShrShlCancel eqBodyShrShlCancel h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_shrShlCancel hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagXorSelf eqBodyXorSelf h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_xorSelf hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
        · exact (SemWPH.of_runsC _ _ _ 0 _ rec calls hcalls hclen rs hret (hst.trans hok) hfilt hlogOk stepSpec
            (fun V _ h0 _ _ => wph_eqStepShell eqTagAndSelf eqBodyAndSelf h0
              (fun si pb hdr l r nB esB _ _ _ _ _ _ _ _ h9 h10 _ _ hp =>
                step_body_andSelf hwf si pb hdr l r nB esB h9 h10 hp))) hStepLt
      obtain ⟨hLocal, hNext, hLast⟩ := hStepConcl
      by_cases hMore : (EqStepArg.unpack rec.arg0).stepIdx.toNat + 1 < (EqStepArg.unpack rec.arg0).numSteps.toNat
      · obtain ⟨nextTag, fIn, fOut, hNMin, hNMax, hSub⟩ := hNext hMore
        have hUnp1 := eqStepArg_add_one rec.arg0 hMore
        have hwfA := EqStepArg.unpack_wf rec.arg0
        have hAdd1 : ((EqStepArg.unpack rec.arg0).stepIdx + 1#64).toNat = (EqStepArg.unpack rec.arg0).stepIdx.toNat + 1 := by
          unfold EqStepArg.WF at hwfA
          have hns := hwfA.1.2
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
        have hLtRem : (EqStepArg.unpack rec.arg0).numSteps.toNat - ((EqStepArg.unpack rec.arg0).stepIdx.toNat + 1) < rem :=
          Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left hStepLt (Nat.lt_succ_self _)) hRem
        have hSubRes := ih ((EqStepArg.unpack rec.arg0).numSteps.toNat - ((EqStepArg.unpack rec.arg0).stepIdx.toNat + 1)) hLtRem
          ⟨nextTag, rec.arg0 + 1#64, 0#64, fIn, rec.ret, fOut, 0#64, []⟩
          hSub hNMin hNMax rfl (by dsimp only; rw [hUnp1]; exact hwf) (by dsimp only; rw [hUnp1]; dsimp only; rw [hAdd1]; exact hMore)
          (by dsimp only; rw [hUnp1]; dsimp only; rw [hAdd1]; exact Nat.le_refl _)
        dsimp only at hSubRes
        rw [hUnp1] at hSubRes
        dsimp only at hSubRes
        rw [hAdd1] at hSubRes
        refine ⟨fun i hge hilt => ?_, hSubRes.2⟩
        by_cases heq : i = (EqStepArg.unpack rec.arg0).stepIdx.toNat
        · subst heq; exact hLocal
        · exact hSubRes.1 i (by omega) hilt
      · have hEqLast : (EqStepArg.unpack rec.arg0).stepIdx.toNat + 1 = (EqStepArg.unpack rec.arg0).numSteps.toNat := by omega
        refine ⟨fun i hge hilt => ?_, ?_⟩
        · have heq : i = (EqStepArg.unpack rec.arg0).stepIdx.toNat := by omega
          subst heq; exact hLocal
        · have hsub1 : (EqStepArg.unpack rec.arg0).numSteps.toNat - 1 = (EqStepArg.unpack rec.arg0).stepIdx.toNat := by omega
          rw [hsub1]; exact hLast hEqLast

/-- Helper: XOR of non-overlapping shifted fields equals their bitwise OR (`EqStepArg.pack`). -/
private theorem eqStepArg_xor_pack (pb ns nt : BitVec 64)
    (hpb : pb.toNat < 2 ^ 16) (hns : ns.toNat < 2 ^ 16) (hnt : nt.toNat < 2 ^ 16) :
    EqStepArg.unpack (((pb <<< 16) ^^^ (ns <<< 32)) ^^^ (nt <<< 48)) =
      { stepIdx := 0#64, proofBase := pb, numSteps := ns, numTerms := nt } := by
  have hdisj : ∀ a b : BitVec 64, (∀ i < 64, (a.getLsbD i && b.getLsbD i) = false) → a ^^^ b = a ||| b := by
    intro a b h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' := h i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  have hltBit : ∀ (x : BitVec 64), x.toNat < 2 ^ 16 → ∀ j ≥ 16, x.getLsbD j = false := by
    intro x hx j hj
    have hpow : x.toNat < 2 ^ j := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj)
    simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hpow]
  have heq1 : (pb <<< 16) ^^^ (ns <<< 32) = (pb <<< 16) ||| (ns <<< 32) := by
    apply hdisj; intro i hi
    by_cases h32 : i < 32
    · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, h32, Bool.not_true, Bool.false_and, Bool.and_false]
    · have hp : (pb <<< 16).getLsbD i = false := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, show ¬ (i < 16) by omega,
          decide_false, Bool.not_false, hltBit pb hpb (i - 16) (by omega)]
      simp only [hp, Bool.false_and]
  have heq2 : ((pb <<< 16) ||| (ns <<< 32)) ^^^ (nt <<< 48) =
      ((pb <<< 16) ||| (ns <<< 32)) ||| (nt <<< 48) := by
    apply hdisj; intro i hi
    by_cases h48 : i < 48
    · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, h48, Bool.not_true, Bool.false_and, Bool.and_false]
    · have hp : (pb <<< 16).getLsbD i = false := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, show ¬ (i < 16) by omega,
          decide_false, Bool.not_false, hltBit pb hpb (i - 16) (by omega)]
      have hn : (ns <<< 32).getLsbD i = false := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, show ¬ (i < 32) by omega,
          decide_false, Bool.not_false, hltBit ns hns (i - 32) (by omega)]
      simp only [BitVec.getLsbD_or, hp, hn, Bool.or_false, Bool.false_and]
  rw [heq1, heq2]
  have hpack : EqStepArg.pack { stepIdx := 0#64, proofBase := pb, numSteps := ns, numTerms := nt } =
      ((pb <<< 16) ||| (ns <<< 32)) ||| (nt <<< 48) := by
    unfold EqStepArg.pack placeField64
    simp only [↓reduceIte, show (16 : Nat) ≠ 64 by decide, show (16 : Nat) ≠ 0 by decide,
      show (32 : Nat) ≠ 0 by decide, show (48 : Nat) ≠ 0 by decide,
      and_bitMask64_of_lt (by decide) hpb, and_bitMask64_of_lt (by decide) hns,
      and_bitMask64_of_lt (by decide) hnt, BitVec.zero_and, BitVec.zero_or]
  rw [← hpack]
  exact EqStepArg.unpack_pack _ ⟨⟨⟨(show (0#64 : BitVec 64).toNat < 2 ^ 16 by decide), hpb⟩, hns⟩, hnt⟩

/-- **Main Theorem 1 (`eqSatBook_sound`, `#assert_std_axioms`):**
Any accepted `BookSem eqSatBook heap sponge rec` root (`region = 0`, `status = 0`) certifies:
1. Well-formed padded root metadata and strictly acyclic term arena `TermArenaWf heap numTerms`;
2. Valid endpoints `eStart < numTerms`, `eOpt < numTerms`, with `rec.ret = pack32(eStart, eOpt)`;
3. **`TermEquiv RtlAlgebraRule (termOf heap eStart) (termOf heap eOpt)`**! -/
theorem eqSatBook_sound
    (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop)
    (rec : SRec)
    (hsem : BookSem eqSatBook heap sponge rec)
    (hreg : rec.region = 0#64)
    (hok : rec.status = 0#64) :
    let eStart := (lo32 rec.arg1).toNat
    let eOpt   := (hi32 rec.arg1).toNat
    let m      := EqRootMeta.unpack rec.arg0
    EqRootMeta.padOk rec.arg0 ∧
    TermArenaWf heap m.numTerms.toNat ∧
    eStart < m.numTerms.toNat ∧
    eOpt < m.numTerms.toNat ∧
    rec.ret = rec.arg1 ∧
    TermEquiv RtlAlgebraRule (termOf heap eStart) (termOf heap eOpt) := by
  cases hsem with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hsrcReg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
    have hsrcEq : src = eqSatRootSrc := by
      simp only [eqSatBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
      rw [hreg] at hsrcReg
      rcases hsrc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; exact absurd hsrcReg (by decide))
    subst hsrcEq
    have hroot := SemWPH.of_runsC 0 "eqsat_root" 1 0 eqSatRootProg rec calls hcalls hclen rs
      hret (hst.trans hok) hfilt hlogOk
      (fun retVal =>
        let m := EqRootMeta.unpack rec.arg0
        EqRootMeta.padOk rec.arg0 ∧
        0 < m.numTerms.toNat ∧ 0 < m.numSteps.toNat ∧
        (lo32 rec.arg1).toNat < m.numTerms.toNat ∧
        (hi32 rec.arg1).toNat < m.numTerms.toNat ∧
        retVal = rec.arg1 ∧
        (∃ fIn rv fOut, BookSem eqSatBook heap sponge ⟨1#64, 0#64, m.numTerms, fIn, rv, fOut, 0#64, []⟩) ∧
        (∃ fIn fOut,
          2 ≤ m.firstStepTag.toNat ∧ m.firstStepTag.toNat ≤ eqMaxTag ∧
          BookSem eqSatBook heap sponge
            ⟨m.firstStepTag, (((m.proofBase <<< 16) ^^^ (m.numSteps <<< 32)) ^^^ (m.numTerms <<< 48)),
             0#64, fIn, rec.arg1, fOut, 0#64, []⟩))
      (fun V _ h0 h1 _ => by
        dsimp only [eqSatRootProg, EqRootMeta.unpackW]
        sem_wph_vcgen
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · sem_solve [EqRootMeta.padOk]
        · sem_solve [EqRootMeta.unpack, show (0#64 : BitVec 64).toNat = 0 by decide]
        · sem_solve [EqRootMeta.unpack, show (0#64 : BitVec 64).toNat = 0 by decide]
        · sem_solve [EqRootMeta.unpack, lo32]
        · sem_solve [EqRootMeta.unpack, hi32]
        · sem_solve []
        · sem_solve [EqRootMeta.unpack]
          obtain ⟨fIn, fOut, hT⟩ := ‹∃ fIn fOut, BookSem eqSatBook heap sponge ⟨1#64, _, _, fIn, _, fOut, 0#64, []⟩›
          exact ⟨fIn, _, fOut, hT⟩
        · sem_solve [EqRootMeta.unpack, eqTagReflSym, eqMaxTag,
            show (BitVec.ofNat 64 2).toNat = 2 by decide, show (BitVec.ofNat 64 19).toNat = 19 by decide])
    obtain ⟨hPad, hNtPos, hNsPos, hStartLt, hOptLt, hRetEq, ⟨fT1, rvT, fT2, hTermSem⟩,
            ⟨fS1, fS2, hMinT, hMaxT, hStepSem⟩⟩ := hroot
    let m := EqRootMeta.unpack rec.arg0
    have hmwf := EqRootMeta.unpack_wf rec.arg0
    unfold EqRootMeta.WF at hmwf
    have hwf : TermArenaWf heap m.numTerms.toNat := by
      intro t ht hApp
      exact eqSatCheckTerms_wf m.numTerms.toNat ⟨1#64, 0#64, m.numTerms, fT1, rvT, fT2, 0#64, []⟩
        hTermSem rfl rfl hmwf.1.1.1 (by simp) t (by simp) ht hApp
    have hStepArg0 := eqStepArg_xor_pack m.proofBase m.numSteps m.numTerms hmwf.1.2 hmwf.1.1.2 hmwf.1.1.1
    have hChain := eqStepChain_sound m.numSteps.toNat
      ⟨m.firstStepTag, (((m.proofBase <<< 16) ^^^ (m.numSteps <<< 32)) ^^^ (m.numTerms <<< 48)),
       0#64, fS1, rec.arg1, fS2, 0#64, []⟩
      hStepSem hMinT hMaxT rfl (by rw [hStepArg0]; exact hwf)
      (by rw [hStepArg0]; exact hNsPos) (by rw [hStepArg0]; simp)
    rw [hStepArg0] at hChain
    dsimp only at hChain
    have hAll : ∀ i < m.numSteps.toNat, EqStepLocallySound heap m.proofBase.toNat m.numTerms.toNat i :=
      fun i hi => hChain.1 i (Nat.zero_le i) hi
    have hLastEquiv := eqSteps_strong_sound hAll (m.numSteps.toNat - 1) (Nat.sub_lt hNsPos (by decide))
    rw [← hChain.2] at hLastEquiv
    exact ⟨hPad, hwf, hStartLt, hOptLt, hRetEq, hLastEquiv⟩

/-! ### 1.5 Negative Falsifiability Teeth on `eqSatBook` -/

/-- **Negative Tooth 1 (Cyclic ProofDag Rank Rejected):**
A `TransSym` step at index `stepIdx` whose premise `p1` cites `p1 ≥ stepIdx` (self-cycle or
forward cycle) ALWAYS traps (`status ≠ 0#64`) in `eqSatTransSymSrc`! -/
theorem tooth_eqSat_cyclic_rank_traps
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (stepIdx proofBase numSteps numTerms : Nat) (p1 p2 : Nat)
    (hsi : stepIdx < 2 ^ 16) (hpb : proofBase < 2 ^ 16) (hns : numSteps < 2 ^ 16) (hnt : numTerms < 2 ^ 16)
    (hp1 : p1 < 2 ^ 16) (hp2 : p2 < 2 ^ 16) (hcyc : stepIdx ≤ p1)
    (hHdr : (heap (BitVec.ofNat 64 proofBase + BitVec.ofNat 64 stepIdx)).1 =
      ProofStepHdr.pack (ProofStepHdr.mk (BitVec.ofNat 64 eqTagTransSym) 2#64 0#64
        (BitVec.ofNat 64 stepIdx) (BitVec.ofNat 64 p1) (BitVec.ofNat 64 p2)))
    (fuelIn : BitVec 64) (rs : List Reply)
    (hLog : ∀ qr ∈ (evalSrc eqSatTransSymSrc
        (EqStepArg.pack (EqStepArg.mk (BitVec.ofNat 64 stepIdx) (BitVec.ofNat 64 proofBase)
          (BitVec.ofNat 64 numSteps) (BitVec.ofNat 64 numTerms)))
        0#64 fuelIn [] rs).log, ReplyOk heap sponge qr) :
    (evalSrc eqSatTransSymSrc
      (EqStepArg.pack (EqStepArg.mk (BitVec.ofNat 64 stepIdx) (BitVec.ofNat 64 proofBase)
        (BitVec.ofNat 64 numSteps) (BitVec.ofNat 64 numTerms)))
      0#64 fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  let a0 := EqStepArg.pack (EqStepArg.mk (BitVec.ofNat 64 stepIdx) (BitVec.ofNat 64 proofBase)
    (BitVec.ofNat 64 numSteps) (BitVec.ofNat 64 numTerms))
  have hUnpA : EqStepArg.unpack a0 = EqStepArg.mk (BitVec.ofNat 64 stepIdx)
      (BitVec.ofNat 64 proofBase) (BitVec.ofNat 64 numSteps) (BitVec.ofNat 64 numTerms) := by
    apply EqStepArg.unpack_pack
    exact ⟨⟨⟨by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : stepIdx < 2 ^ 64), hsi],
             by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : proofBase < 2 ^ 64), hpb]⟩,
            by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : numSteps < 2 ^ 64), hns]⟩,
           by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : numTerms < 2 ^ 64), hnt]⟩
  have hLt := SemWPH.of_evalSrc eqTagTransSym "eqsat_trans_sym" 1 (eqStepShell eqTagTransSym eqBodyTransSym)
    a0 0#64 fuelIn rs hok hLog (fun _ => p1 < stepIdx)
    (fun V _ h0 _ => by
      dsimp only [eqStepShell, eqBodyTransSym, EqStepArg.unpackW, ProofStepHdr.unpackW]
      apply (SemWPH.of_semWP (wp_arg0W .u64 (by omega))).step; intro a0W _ _ _ ⟨_, _, _, ha0, hva0⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW ha0 (by decide))).step; intro wSI _ _ _ ⟨_, hwSI, _, hvSI⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wPB _ _ _ ⟨_, hwPB, _, hvPB⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wNS _ _ _ ⟨_, hwNS, _, _⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wNT _ _ _ ⟨_, hwNT, _, _⟩
      rw [sem_pure_bind]; dsimp only
      apply (SemWPH.of_semWP (wp_addW (by omega) (by omega))).step; intro wAddr _ _ _ ⟨_, hwAddr, _, hvAddr⟩
      apply (wph_consReadW (by sem_wph_omega)).step; intro rStep _ _ _ ⟨_, hr0, hr1, hStepR, _⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW hr0 (by decide))).step; intro hTag _ _ _ ⟨_, hhTag, _, _⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro hNext _ _ _ ⟨_, hhNext, _, _⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro hFlags _ _ _ ⟨_, hhFlags, _, _⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro hRank _ _ _ ⟨_, hhRank, _, _⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro hP1 _ _ _ ⟨_, hhP1, _, hvP1⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro hP2 _ _ _ ⟨_, hhP2, _, _⟩
      rw [sem_pure_bind]; dsimp only
      apply (SemWPH.of_semWP (wp_constW _)).step; intro tagK _ _ _ ⟨_, htagK, _, _⟩
      apply (SemWPH.of_semWP (wp_requireEqW (by omega) htagK)).step; intro _ _ _ _ ⟨_, _, _⟩
      apply (SemWPH.of_semWP (wp_requireEqW (by omega) (by omega))).step; intro _ _ _ _ ⟨_, _, _⟩
      apply (SemWPH.of_semWP (wp_constW 0xFFFFFFFF#64)).step; intro mask32 _ _ _ ⟨_, hmask, _, _⟩
      apply (SemWPH.of_semWP (wp_andW (by omega) hmask)).step; intro wLhs _ _ _ ⟨_, hwLhs, _, _⟩
      apply (SemWPH.of_semWP (wp_shrW (by omega))).step; intro wRhs _ _ _ ⟨_, hwRhs, _, _⟩
      apply (SemWPH.of_semWP (wp_requireLtW (by omega) (by omega))).step; intro _ _ _ _ ⟨_, _, _⟩
      apply (SemWPH.of_semWP (wp_requireLtW (by omega) (by omega))).step; intro _ _ _ _ ⟨_, _, _⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_requireLtW (by omega) (by omega))).step; intro _ _ _ _ ⟨_, _, hP1LtSI⟩
      have hSiEq : V wSI.id = BitVec.ofNat 64 stepIdx := by
        have h := congrArg EqStepArg.stepIdx hUnpA
        rw [hvSI, hva0, h0]; simpa [EqStepArg.unpack] using h
      have hPbEq : V wPB.id = BitVec.ofNat 64 proofBase := by
        have h := congrArg EqStepArg.proofBase hUnpA
        rw [hvPB, hva0, h0]; simpa [EqStepArg.unpack] using h
      have hUnpH : ProofStepHdr.unpack (heap (BitVec.ofNat 64 proofBase + BitVec.ofNat 64 stepIdx)).1 =
          ProofStepHdr.mk (BitVec.ofNat 64 eqTagTransSym) 2#64 0#64
            (BitVec.ofNat 64 stepIdx) (BitVec.ofNat 64 p1) (BitVec.ofNat 64 p2) := by
        rw [hHdr]
        apply ProofStepHdr.unpack_pack
        unfold ProofStepHdr.WF; dsimp only
        exact ⟨⟨⟨⟨⟨by decide, by decide⟩, by decide⟩,
                 by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : stepIdx < 2 ^ 64), hsi]⟩,
                by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p1 < 2 ^ 64), hp1]⟩,
               by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p2 < 2 ^ 64), hp2]⟩
      have hP1Eq : V hP1.id = BitVec.ofNat 64 p1 := by
        have hR1 := (hStepR rfl).1; dsimp only [W.toConsPtr] at hR1
        rw [hvP1, hR1, hvAddr, hPbEq, hSiEq]
        have h := congrArg ProofStepHdr.p1 hUnpH; simpa [ProofStepHdr.unpack] using h
      have hltBv : (BitVec.ofNat 64 p1).toNat < (BitVec.ofNat 64 stepIdx).toNat := by
        have h := hP1LtSI rfl; rwa [hP1Eq, hSiEq] at h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : stepIdx < 2 ^ 64)] at hltBv
      exact ⟨fun _ _ _ _ _ _ _ => hltBv⟩)
  omega

/-- **Negative Tooth 2 (Unsound Rewrite Unprovable & Rejected by `eqSatBook`):**
No accepted `BookSem eqSatBook` execution can prove `const 0 ≡ const 1` or `a + 1 ≡ a`! -/
theorem tooth_eqSat_unsound_rewrite_unprovable :
    ¬ TermEquiv RtlAlgebraRule (constTerm 0#64) (constTerm 1#64) ∧
    ¬ TermEquiv RtlAlgebraRule (binApp symTagAdd (.sym symTagVar 0#64) (constTerm 1#64)) (.sym symTagVar 0#64) := by
  constructor
  · intro h
    have he := termEquiv_eval_sound (fun _ => 0) h
    simp [constTerm, evalRtlNat, symTagConst, symTagVar] at he
  · intro h
    have he := termEquiv_eval_sound (fun _ => 0) h
    simp only [binApp, constTerm, evalRtlNat, symTagAdd, symTagVar, symTagConst,
      show (2#64 : BitVec 64) ≠ 0#64 by decide, show (2#64 : BitVec 64) ≠ 1#64 by decide,
      show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte] at he
    rw [natApp_bin 0 (by decide)] at he
    simp at he

theorem tooth_eqSatBook_rejects_unsound_claim
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) (rec : SRec)
    (hStart : termOf heap (lo32 rec.arg1).toNat = constTerm 0#64)
    (hOpt   : termOf heap (hi32 rec.arg1).toNat = constTerm 1#64)
    (hreg : rec.region = 0#64) (hok : rec.status = 0#64) :
    ¬ BookSem eqSatBook heap sponge rec := by
  intro hsem
  have heq := (eqSatBook_sound heap sponge rec hsem hreg hok).2.2.2.2.2
  rw [hStart, hOpt] at heq
  exact tooth_eqSat_unsound_rewrite_unprovable.1 heq

end EqSatCert

/-! ============================================================================================
## PART 2: Universal Knuth LCRS Context-Free Grammar Parse-Tree Checker (`lcrsCfgSemBook`)
============================================================================================ -/

section LcrsCfg

/-! ### 2.1 Textbook Context-Free Grammar Language Specification (`CfgRule`, `InCfgLang`) -/

/-- A production rule of an arbitrary binarized / Knuth LCRS Context-Free Grammar:
- `termByte sym lo hi`: `sym -> b` for any byte `b ∈ [lo, hi]`
- `bin sym leftSym rightSym`: `sym -> leftSym rightSym`
- `eps sym`: `sym -> ε` -/
inductive CfgRule where
  | termByte (sym lo hi : Nat)
  | bin (sym leftSym rightSym : Nat)
  | eps (sym : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Inductive Context-Free Language membership `InCfgLang rules sym bytes` (`bytes ∈ Lang(G, sym)`). -/
inductive InCfgLang (rules : List CfgRule) : Nat → List UInt8 → Prop where
  | termByte {sym lo hi : Nat} {b : UInt8} :
      CfgRule.termByte sym lo hi ∈ rules →
      lo ≤ b.toNat → b.toNat ≤ hi →
      InCfgLang rules sym [b]
  | eps {sym : Nat} :
      CfgRule.eps sym ∈ rules →
      InCfgLang rules sym []
  | bin {sym leftSym rightSym : Nat} {xs ys : List UInt8} :
      CfgRule.bin sym leftSym rightSym ∈ rules →
      InCfgLang rules leftSym xs →
      InCfgLang rules rightSym ys →
      InCfgLang rules sym (xs ++ ys)

/-- Contiguous byte slice `bytes[s .. e)`. -/
def sliceBytes (bytes : List UInt8) (s e : Nat) : List UInt8 :=
  (bytes.drop s).take (e - s)

theorem sliceBytes_empty (bytes : List UInt8) (s : Nat) :
    sliceBytes bytes s s = [] := by
  simp [sliceBytes]

theorem sliceBytes_full (bytes : List UInt8) :
    sliceBytes bytes 0 bytes.length = bytes := by
  simp [sliceBytes]

theorem sliceBytes_single (bytes : List UInt8) (s : Nat) (hs : s < bytes.length) :
    sliceBytes bytes s (s + 1) = [bytes[s]] := by
  unfold sliceBytes
  have h1 : s + 1 - s = 1 := by omega
  rw [h1]
  have hdrop : bytes.drop s = bytes[s] :: bytes.drop (s + 1) := List.drop_eq_getElem_cons hs
  rw [hdrop]; rfl

theorem sliceBytes_concat (bytes : List UInt8) {s m e : Nat} (h1 : s ≤ m) (h2 : m ≤ e) :
    sliceBytes bytes s m ++ sliceBytes bytes m e = sliceBytes bytes s e := by
  unfold sliceBytes
  have hdrop : bytes.drop m = (bytes.drop s).drop (m - s) := by
    rw [List.drop_drop, Nat.add_sub_of_le h1]
  rw [hdrop]
  have hsplit := List.take_add (l := bytes.drop s) (i := m - s) (j := e - m)
  rw [show m - s + (e - m) = e - s by omega] at hsplit
  exact hsplit.symm

/-! ### 2.2 `sem_packed` Layouts & Heap Decoders for `lcrsCfgSemBook` -/

/-- Domain separators of the two `TurboShake12` chains of `lcrsCfgSemBook`. Each literal spells its tag from the
most significant byte down, so the sponge, which absorbs words little-endian, sees the bytes reversed. -/
def domLcrsGram : BitVec 64 := 0x4C43525347524D31#64 -- "LCRSGRM1", absorbed as "1MRGSRCL"
def domLcrsIn   : BitVec 64 := 0x4C435253494E5031#64 -- "LCRSINP1", absorbed as "1PNISRCL"

/-- Packed root metadata word 0 (`arg0` of `lcrs_root`). -/
sem_packed LcrsMeta0 where
  numRules  : 12
  numLeaves : 18
  numNodes  : 18
  inputLen  : 16

/-- Packed root metadata word 1 (`arg1` of `lcrs_root`). -/
sem_packed LcrsMeta1 where
  startSym  : 16
  gramBase  : 16
  inputBase : 16
  nodeBase  : 16

/-- Packed CFG production rule (`w0` at arena cell `gramBase + r`).
- `kind = 0`: `termByte symA symB symC` (`symB = lo`, `symC = hi`)
- `kind = 1`: `bin symA symB symC` (`symA -> symB symC`)
- `kind = 2`: `eps symA` (`symA -> ε`) -/
sem_packed CfgRuleWord where
  symA : 16
  symB : 16
  symC : 16
  kind : 16

/-- Packed LCRS node span (`w0` at arena cell `nodeBase + u`).
`reserved = 0` is enforced so 48-bit packed equality checks all three fields in 1 XOR! -/
sem_packed LcrsNodeSpan where
  sym      : 16
  startPos : 16
  endPos   : 16
  reserved : 16

/-- Packed LCRS node link (`w1` at arena cell `nodeBase + u`). -/
sem_packed LcrsNodeLink where
  prodId  : 12
  leftId  : 18
  rightId : 18
  midPos  : 16

/-- Packed loop cursor word (`arg0` of `lcrs_leaf_loop` and `lcrs_internal_loop`).
Incrementing `u` by 4 in place is `addKW arg0 4#64` with zero repacking! -/
sem_packed LcrsLoopArg where
  nodeIdx  : 18
  limitIdx : 18
  inputLen : 16
  reserved : 12

/-- Packed arena base offsets (`arg1` of `lcrs_leaf_loop` and `lcrs_internal_loop`). -/
sem_packed LcrsLoopCtx where
  gramBase  : 16
  inputBase : 16
  nodeBase  : 16
  numRules  : 16

/-- Decode a 64-bit `CfgRuleWord` into a `CfgRule`. -/
def decodeCfgRule (w : BitVec 64) : CfgRule :=
  let r := CfgRuleWord.unpack w
  if r.kind = 0#64 then .termByte r.symA.toNat r.symB.toNat r.symC.toNat
  else if r.kind = 1#64 then .bin r.symA.toNat r.symB.toNat r.symC.toNat
  else .eps r.symA.toNat

/-- Extract the grammar rule list `rules` of length `numRules` from `heap` at `gramBase`. -/
def cfgRulesOfHeap (heap : BitVec 64 → BitVec 64 × BitVec 64) (gramBase numRules : Nat) : List CfgRule :=
  (List.range numRules).map fun r => decodeCfgRule (heap (BitVec.ofNat 64 (gramBase + r))).1

theorem mem_cfgRulesOfHeap {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {gramBase numRules r : Nat} (hr : r < numRules) :
    decodeCfgRule (heap (BitVec.ofNat 64 (gramBase + r))).1 ∈ cfgRulesOfHeap heap gramBase numRules := by
  unfold cfgRulesOfHeap
  exact List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩

/-- Read byte `pos` from 2-bytes-per-cell input arena at `inputBase` (`cell = inputBase + pos / 2`). -/
def inputByteAt (heap : BitVec 64 → BitVec 64 × BitVec 64) (inputBase pos : Nat) : BitVec 64 :=
  let cell := heap (BitVec.ofNat 64 (inputBase + pos / 2))
  if pos % 2 = 0 then cell.1 else cell.2

/-- Extract the committed input byte string of length `inputLen` from `heap` at `inputBase`. -/
def inputBytesOfHeap (heap : BitVec 64 → BitVec 64 × BitVec 64) (inputBase inputLen : Nat) : List UInt8 :=
  (List.range inputLen).map fun i => UInt8.ofNat (inputByteAt heap inputBase i).toNat

theorem inputBytesOfHeap_length (heap : BitVec 64 → BitVec 64 × BitVec 64) (inputBase inputLen : Nat) :
    (inputBytesOfHeap heap inputBase inputLen).length = inputLen := by
  simp [inputBytesOfHeap]

theorem inputBytesOfHeap_getElem (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (inputBase inputLen i : Nat) (hi : i < inputLen) :
    (inputBytesOfHeap heap inputBase inputLen)[i]'(by rw [inputBytesOfHeap_length]; exact hi) =
      UInt8.ofNat (inputByteAt heap inputBase i).toNat := by
  simp [inputBytesOfHeap]

/-! ### 2.3 Narrow `SemDsl` Regions of `lcrsCfgSemBook` (`0` Timestamp Range-Checks!) -/

/-- Pack 8 bytes (4 arena pairs `(b0, b1), (b2, b3), (b4, b5), (b6, b7)`) into 1 `u64` word
in **0 `WordAndRow`s** (`shlW` + `xorW`), while verifying every byte `< 256`! -/
def readAndPack8BytesW (baseCell : W .u64) : SemM (W .u64) := do
  let (b0, b1) ← consReadW baseCell.toConsPtr
  let c1 ← addKW baseCell 1#64
  let (b2, b3) ← consReadW c1.toConsPtr
  let c2 ← addKW baseCell 2#64
  let (b4, b5) ← consReadW c2.toConsPtr
  let c3 ← addKW baseCell 3#64
  let (b6, b7) ← consReadW c3.toConsPtr
  let o01 ← (b0 ||w b1)
  let o23 ← (b2 ||w b3)
  let o45 ← (b4 ||w b5)
  let o67 ← (b6 ||w b7)
  let o03 ← (o01 ||w o23)
  let o47 ← (o45 ||w o67)
  let oAll ← (o03 ||w o47)
  let hiBits ← shrW oAll 8
  let z ← constW 0#64
  requireEqW hiBits z
  let s1 ← shlW b1 8
  let s2 ← shlW b2 16
  let s3 ← shlW b3 24
  let s4 ← shlW b4 32
  let s5 ← shlW b5 40
  let s6 ← shlW b6 48
  let s7 ← shlW b7 56
  let x01 ← (b0 ^w s1)
  let x23 ← (s2 ^w s3)
  let x45 ← (s4 ^w s5)
  let x67 ← (s6 ^w s7)
  let x03 ← (x01 ^w x23)
  let x47 ← (x45 ^w x67)
  x03 ^w x47

private theorem byte_lt_256_of_or_shr8_zero {b rest : BitVec 64}
    (h : (b ||| rest) >>> 8 = 0#64) : b.toNat < 256 := by
  have hb : b >>> 8 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' := congrArg (fun v => v.getLsbD i) h
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi' ⊢
    cases hbi : b.getLsbD (8 + i)
    · rfl
    · rw [hbi] at hi'; simp at hi'
  have hto : (b >>> 8).toNat = 0 := by rw [hb]; rfl
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hto
  simp only [show 2 ^ 8 = 256 by decide] at hto
  omega

/-- Region `1: lcrs_verify_grammar` (`ncarry = 4`, `callNextW`):
authenticates `4` CFG rules per `TurboShake12` sponge step into a 256-bit `gramDigest`
allocated via `hashAllocW`. -/
def lcrsVerifyGramProg : SemM (W .u64) := do
  let idx ← arg0W
  let packed ← arg1W -- `numRules | (gramBase << 16)`
  let h0 ← carryInW 0; let h1 ← carryInW 1; let h2 ← carryInW 2; let h3 ← carryInW 3
  let mask16 ← constW 0xFFFF#64
  let numRules ← (packed &&w mask16)
  let gramBase ← shrW packed 16
  let base ← (gramBase +w idx)
  let in0 ← (idx <w numRules)
  let (g0, _) ← withGuard in0 (consReadW base.toConsPtr)
  let i1 ← addKW idx 1#64; let in1 ← (i1 <w numRules); let b1 ← addKW base 1#64
  let (g1, _) ← withGuard in1 (consReadW b1.toConsPtr)
  let i2 ← addKW idx 2#64; let in2 ← (i2 <w numRules); let b2 ← addKW base 2#64
  let (g2, _) ← withGuard in2 (consReadW b2.toConsPtr)
  let i3 ← addKW idx 3#64; let in3 ← (i3 <w numRules); let b3 ← addKW base 3#64
  let (g3, _) ← withGuard in3 (consReadW b3.toConsPtr)
  let (nh0, nh1, nh2, nh3) ← hash8W h0 h1 h2 h3 g0 g1 g2 g3
  let i4 ← addKW idx 4#64
  let more ← (i4 <w numRules)
  let selfId ← constW 1#64
  let recPtr ← withGuard more (callNextW selfId i4 packed [nh0, nh1, nh2, nh3])
  let done ← ~w more
  let outPtr ← withGuard done (hashAllocW nh0 nh1 nh2 nh3)
  muxW more recPtr outPtr.fromHashPtr

def lcrsVerifyGramSrc : SemSrc := SemM.regionC 1 "lcrs_verify_grammar" 1 4 lcrsVerifyGramProg

/-- Region `2: lcrs_verify_input` (`ncarry = 4`, `callNextW`):
authenticates `32` input bytes (`16` cells = `4` packed `u64` words) per `TurboShake12` sponge step
and enforces every byte `< 256`! -/
def lcrsVerifyInputProg : SemM (W .u64) := do
  let bytePos ← arg0W
  let packed ← arg1W -- `inputLen | (inputBase << 16)`
  let h0 ← carryInW 0; let h1 ← carryInW 1; let h2 ← carryInW 2; let h3 ← carryInW 3
  let mask16 ← constW 0xFFFF#64
  let inputLen ← (packed &&w mask16)
  let inputBase ← shrW packed 16
  let cellOff ← shrW bytePos 1
  let c0 ← (inputBase +w cellOff)
  let w0 ← readAndPack8BytesW c0
  let c4 ← addKW c0 4#64
  let w1 ← readAndPack8BytesW c4
  let c8 ← addKW c0 8#64
  let w2 ← readAndPack8BytesW c8
  let c12 ← addKW c0 12#64
  let w3 ← readAndPack8BytesW c12
  let (nh0, nh1, nh2, nh3) ← hash8W h0 h1 h2 h3 w0 w1 w2 w3
  let nextPos ← addKW bytePos 32#64
  let more ← (nextPos <w inputLen)
  let selfId ← constW 2#64
  let recPtr ← withGuard more (callNextW selfId nextPos packed [nh0, nh1, nh2, nh3])
  let done ← ~w more
  let outPtr ← withGuard done (hashAllocW nh0 nh1 nh2 nh3)
  muxW more recPtr outPtr.fromHashPtr

def lcrsVerifyInputSrc : SemSrc := SemM.regionC 2 "lcrs_verify_input" 1 4 lcrsVerifyInputProg

/-- Check one terminal/epsilon leaf slot `u` in `lcrs_leaf_loop` when `u < numLeaves`. -/
def checkLcrsLeafSlotW (u numLeaves inputLen gramBase inputBase nodeBase numRules : W .u64) : SemM Unit := do
  let inB ← (u <w numLeaves)
  sem_when inB do
    let nAddr ← (nodeBase +w u)
    let (w0, w1) ← consReadW nAddr.toConsPtr
    let sp ← LcrsNodeSpan.unpackW w0
    let lk ← LcrsNodeLink.unpackW w1
    requireLtW lk.prodId numRules
    let gAddr ← (gramBase +w lk.prodId)
    let (g0, _) ← consReadW gAddr.toConsPtr
    let r ← CfgRuleWord.unpackW g0
    requireEqW sp.sym r.symA
    let z ← constW 0#64
    let two ← constW 2#64
    let isTerm ← (r.kind === z)
    let isEps  ← (r.kind === two)
    let validK ← (isTerm ||w isEps)
    requireW validK
    sem_when isEps do
      requireEqW sp.startPos sp.endPos
      requireLeW sp.endPos inputLen
    sem_when isTerm do
      let sp1 ← addKW sp.startPos 1#64
      requireEqW sp.endPos sp1
      requireLeW sp.endPos inputLen
      let half ← shrW sp.startPos 1
      let odd ← bit0W sp.startPos
      let inAddr ← (inputBase +w half)
      let (bEven, bOdd) ← consReadW inAddr.toConsPtr
      let b ← muxW odd bOdd bEven
      let bHi ← shrW b 8
      requireEqW bHi z
      requireLeW r.symB b
      requireLeW b r.symC

/-- Region `3: lcrs_leaf_loop` (`ncarry = 0`, `callNextW`, 4 terminal/epsilon leaves per lane). -/
def lcrsLeafLoopProg : SemM (W .u64) := do
  let a0 ← arg0W
  let a1 ← arg1W
  let la ← LcrsLoopArg.unpackW a0
  let ctx ← LcrsLoopCtx.unpackW a1
  checkLcrsLeafSlotW la.nodeIdx la.limitIdx la.inputLen ctx.gramBase ctx.inputBase ctx.nodeBase ctx.numRules
  let u1 ← addKW la.nodeIdx 1#64
  checkLcrsLeafSlotW u1 la.limitIdx la.inputLen ctx.gramBase ctx.inputBase ctx.nodeBase ctx.numRules
  let u2 ← addKW la.nodeIdx 2#64
  checkLcrsLeafSlotW u2 la.limitIdx la.inputLen ctx.gramBase ctx.inputBase ctx.nodeBase ctx.numRules
  let u3 ← addKW la.nodeIdx 3#64
  checkLcrsLeafSlotW u3 la.limitIdx la.inputLen ctx.gramBase ctx.inputBase ctx.nodeBase ctx.numRules
  let u4 ← addKW la.nodeIdx 4#64
  let more ← (u4 <w la.limitIdx)
  let nextA0 ← addKW a0 4#64
  let selfId ← constW 3#64
  let _ ← withGuard more (callNextW selfId nextA0 a1)
  return la.limitIdx

def lcrsLeafLoopSrc : SemSrc := SemM.region 3 "lcrs_leaf_loop" 1 lcrsLeafLoopProg

/-- **Ultra-Lean Internal Knuth LCRS Node Check (`checkLcrsInternalSlotW`):**
Checks `A -> B C` on post-order node `u` using ONLY **4 core constraint checks**
(`leftId < u`, `rightId < u`, `prodId < numRules`, and one packed 48-bit XOR+OR check covering
`sym == A`, `ruleKind == 1`, `left.span == (B, start, mid)`, `right.span == (C, mid, end)`, and
`reserved == 0` simultaneously) with **`0` timestamp range-checks**! -/
def checkLcrsInternalSlotW (u numNodes gramBase nodeBase numRules : W .u64) : SemM Unit := do
  let inB ← (u <w numNodes)
  sem_when inB do
    let nAddr ← (nodeBase +w u)
    let (w0, w1) ← consReadW nAddr.toConsPtr
    let lk ← LcrsNodeLink.unpackW w1
    requireLtW lk.prodId numRules
    requireLtW lk.leftId u
    requireLtW lk.rightId u
    let gAddr ← (gramBase +w lk.prodId)
    let (g0, _) ← consReadW gAddr.toConsPtr
    let r ← CfgRuleWord.unpackW g0
    let lAddr ← (nodeBase +w lk.leftId)
    let (lw0, _) ← consReadW lAddr.toConsPtr
    let rAddr ← (nodeBase +w lk.rightId)
    let (rw0, _) ← consReadW rAddr.toConsPtr
    -- Extract `(start, end)` from `w0` and verify all 48-bit spans (`w0`, `lw0`, `rw0`) + `r.kind == 1` in 1 trap!
    let startPos ← extractFieldW 16 16 w0
    let endPos   ← extractFieldW 32 16 w0
    let startSh  ← shlW startPos 16
    let midSh16  ← shlW lk.midPos 16
    let midSh32  ← shlW lk.midPos 32
    let endSh32  ← shlW endPos 32
    let expSelf0 ← (r.symA ^w startSh)
    let expSelf  ← (expSelf0 ^w endSh32)
    let expLeft0 ← (r.symB ^w startSh)
    let expLeft  ← (expLeft0 ^w midSh32)
    let expRight0 ← (r.symC ^w midSh16)
    let expRight  ← (expRight0 ^w endSh32)
    let one ← constW 1#64
    let dSelf  ← (w0 ^w expSelf)
    let dLeft  ← (lw0 ^w expLeft)
    let dRight ← (rw0 ^w expRight)
    let dKind  ← (r.kind ^w one)
    let d01 ← (dSelf ||w dLeft)
    let d23 ← (dRight ||w dKind)
    let dAll ← (d01 ||w d23)
    let z ← constW 0#64
    requireEqW dAll z

/-- Region `4: lcrs_internal_loop` (`ncarry = 0`, `callNextW`, 4 internal LCRS nodes per lane). -/
def lcrsInternalLoopProg : SemM (W .u64) := do
  let a0 ← arg0W
  let a1 ← arg1W
  let la ← LcrsLoopArg.unpackW a0
  let ctx ← LcrsLoopCtx.unpackW a1
  checkLcrsInternalSlotW la.nodeIdx la.limitIdx ctx.gramBase ctx.nodeBase ctx.numRules
  let u1 ← addKW la.nodeIdx 1#64
  checkLcrsInternalSlotW u1 la.limitIdx ctx.gramBase ctx.nodeBase ctx.numRules
  let u2 ← addKW la.nodeIdx 2#64
  checkLcrsInternalSlotW u2 la.limitIdx ctx.gramBase ctx.nodeBase ctx.numRules
  let u3 ← addKW la.nodeIdx 3#64
  checkLcrsInternalSlotW u3 la.limitIdx ctx.gramBase ctx.nodeBase ctx.numRules
  let u4 ← addKW la.nodeIdx 4#64
  let more ← (u4 <w la.limitIdx)
  let nextA0 ← addKW a0 4#64
  let selfId ← constW 4#64
  let _ ← withGuard more (callNextW selfId nextA0 a1)
  return la.limitIdx

def lcrsInternalLoopSrc : SemSrc := SemM.region 4 "lcrs_internal_loop" 1 lcrsInternalLoopProg

/-- Region `0: lcrs_root` (`rootMode := .arenaHashPtr`):
hashes the grammar table and input byte string (`TurboShake12` chains), verifies all leaf
nodes `[0, numLeaves)` and all internal post-order LCRS nodes `[numLeaves, numNodes)`, checks
root node `numNodes - 1` covers `(startSym, 0, inputLen)`, and commits
`settled_root = TurboShake12(inputDigest || gramDigest)`. -/
def lcrsRootProg : SemM (W .u64) := do
  let m0W ← arg0W
  let m1W ← arg1W
  let m0 ← LcrsMeta0.unpackW m0W
  let m1 ← LcrsMeta1.unpackW m1W
  let z ← constW 0#64
  requireLtW z m0.numRules
  requireLtW z m0.numNodes
  requireLeW m0.numLeaves m0.numNodes
  -- 1. Authenticate grammar rule table -> `gramPtr`
  let gramBaseSh ← shlW m1.gramBase 16
  let gramArg1 ← (m0.numRules ^w gramBaseSh)
  let domG ← constW domLcrsGram
  let rGramId ← constW 1#64
  let gramPtr ← callW rGramId z gramArg1 [domG, m0.numRules, m1.startSym, z]
  -- 2. Authenticate input byte string -> `inPtr`
  let inBaseSh ← shlW m1.inputBase 16
  let inArg1 ← (m0.inputLen ^w inBaseSh)
  let domI ← constW domLcrsIn
  let rInId ← constW 2#64
  let inPtr ← callW rInId z inArg1 [domI, m0.inputLen, z, z]
  -- Pack shared loop context `ctx = gramBase | (inputBase << 16) | (nodeBase << 32) | (numRules << 48)`
  let nbSh ← shlW m1.nodeBase 32
  let nrSh ← shlW m0.numRules 48
  let c01 ← (m1.gramBase ^w inBaseSh)
  let c23 ← (nbSh ^w nrSh)
  let loopCtx ← (c01 ^w c23)
  -- 3. Verify all leaf nodes `0 .. numLeaves - 1`
  let hasLeaves ← (z <w m0.numLeaves)
  let nlSh ← shlW m0.numLeaves 18
  let ilSh ← shlW m0.inputLen 36
  let leafArg0 ← (nlSh ^w ilSh)
  let rLeafId ← constW 3#64
  let _ ← withGuard hasLeaves (callW rLeafId leafArg0 loopCtx)
  -- 4. Verify all internal LCRS nodes `numLeaves .. numNodes - 1`
  let hasInternals ← (m0.numLeaves <w m0.numNodes)
  let nnSh ← shlW m0.numNodes 18
  let intArg0a ← (m0.numLeaves ^w nnSh)
  let intArg0 ← (intArg0a ^w ilSh)
  let rIntId ← constW 4#64
  let _ ← withGuard hasInternals (callW rIntId intArg0 loopCtx)
  -- 5. Verify root node `numNodes - 1` has `(startSym, 0, inputLen, reserved=0)`
  let rootIdx ← subKW m0.numNodes 1#64
  let rootAddr ← (m1.nodeBase +w rootIdx)
  let (rootW0, _) ← consReadW rootAddr.toConsPtr
  let ilSh32 ← shlW m0.inputLen 32
  let expRootW0 ← (m1.startSym ^w ilSh32)
  requireEqW rootW0 expRootW0
  -- 6. Bind `settled_root = TurboShake12(inputDigest || gramDigest)` via `hashAllocW`
  let (ih0, ih1, ih2, ih3) ← hashReadW inPtr.toHashPtr
  let (gh0, gh1, gh2, gh3) ← hashReadW gramPtr.toHashPtr
  let (fh0, fh1, fh2, fh3) ← hash8W ih0 ih1 ih2 ih3 gh0 gh1 gh2 gh3
  let outPtr ← hashAllocW fh0 fh1 fh2 fh3
  return outPtr.fromHashPtr

def lcrsRootSrc : SemSrc := SemM.region 0 "lcrs_root" 1 lcrsRootProg

/-- **The 5-Region Universal Knuth LCRS CFG Parse-Tree Verifier Book (`lcrsCfgSemBook`).** -/
def lcrsCfgSemBook : SemBook :=
  { name := "lcrs_cfg"
  , hashKind := .turboShake12
  , rootMode := .arenaHashPtr
  , srcs := [lcrsRootSrc, lcrsVerifyGramSrc, lcrsVerifyInputSrc, lcrsLeafLoopSrc, lcrsInternalLoopSrc] }

theorem lcrsCfgSemBook_costs : ∀ src ∈ lcrsCfgSemBook.srcs, 1 ≤ src.cost ∧ src.cost < 2 ^ 64 := by
  intro src hsrc
  simp only [lcrsCfgSemBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
  rcases hsrc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-! ### 2.4 Soundness Proof (`lcrsCfgBook_sound`, `#assert_std_axioms`) & Negative Teeth -/

/-- Exact packed 48-bit span word `sym | (startPos << 16) | (endPos << 32)` (reserved = 0). -/
private theorem lcrsSpan_xor_eq_pack (sym s e : BitVec 64)
    (hsym : sym.toNat < 2 ^ 16) (hs : s.toNat < 2 ^ 16) (he : e.toNat < 2 ^ 16) :
    (sym ^^^ (s <<< 16)) ^^^ (e <<< 32) =
      LcrsNodeSpan.pack { sym, startPos := s, endPos := e } := by
  have hdisj : ∀ a b : BitVec 64, (∀ i < 64, (a.getLsbD i && b.getLsbD i) = false) → a ^^^ b = a ||| b := by
    intro a b h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' := h i hi; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  have hltBit : ∀ (x : BitVec 64), x.toNat < 2 ^ 16 → ∀ j ≥ 16, x.getLsbD j = false := by
    intro x hx j hj
    have hpow : x.toNat < 2 ^ j := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj)
    simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hpow]
  have h1 : sym ^^^ (s <<< 16) = sym ||| (s <<< 16) := by
    apply hdisj; intro i hi
    by_cases h16 : i < 16
    · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, h16, Bool.not_true, Bool.false_and, Bool.and_false]
    · simp only [hltBit sym hsym i (by omega), Bool.false_and]
  have h2 : (sym ||| (s <<< 16)) ^^^ (e <<< 32) = (sym ||| (s <<< 16)) ||| (e <<< 32) := by
    apply hdisj; intro i hi
    by_cases h32 : i < 32
    · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, h32, Bool.not_true, Bool.false_and, Bool.and_false]
    · have ha : sym.getLsbD i = false := hltBit sym hsym i (by omega)
      have hb : (s <<< 16).getLsbD i = false := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, show ¬ (i < 16) by omega,
          decide_false, Bool.not_false, hltBit s hs (i - 16) (by omega)]
      simp only [BitVec.getLsbD_or, ha, hb, Bool.or_false, Bool.false_and]
  rw [h1, h2]
  unfold LcrsNodeSpan.pack placeField64
  simp only [↓reduceIte, show (16 : Nat) ≠ 64 by decide, show (16 : Nat) ≠ 0 by decide,
    show (32 : Nat) ≠ 0 by decide,
    and_bitMask64_of_lt (by decide) hsym, and_bitMask64_of_lt (by decide) hs,
    and_bitMask64_of_lt (by decide) he]

private theorem lcrsLoopArg_add4 (a0 : BitVec 64)
    (hpad : LcrsLoopArg.padOk a0)
    (hlt : (LcrsLoopArg.unpack a0).nodeIdx.toNat + 4 < (LcrsLoopArg.unpack a0).limitIdx.toNat) :
    LcrsLoopArg.padOk (a0 + 4#64) ∧
    LcrsLoopArg.unpack (a0 + 4#64) =
      { nodeIdx  := (LcrsLoopArg.unpack a0).nodeIdx + 4#64
      , limitIdx := (LcrsLoopArg.unpack a0).limitIdx
      , inputLen := (LcrsLoopArg.unpack a0).inputLen } := by
  have hwf := LcrsLoopArg.unpack_wf a0
  unfold LcrsLoopArg.WF at hwf
  have hlim : (LcrsLoopArg.unpack a0).limitIdx.toNat < 2 ^ 18 := hwf.1.2
  have hni : (LcrsLoopArg.unpack a0).nodeIdx.toNat + 4 < 2 ^ 18 := by omega
  have hlo : a0.toNat % 262144 = (LcrsLoopArg.unpack a0).nodeIdx.toNat := by
    show a0.toNat % 262144 = (extractField64 0 18 a0).toNat
    rw [extractField64_toNat 0 18 a0 (by decide) (by decide)]
    simp only [Nat.pow_zero, Nat.div_one, show 2 ^ 18 = 262144 by decide]
  have ha4 : (a0 + 4#64).toNat = a0.toNat + 4 := by
    have hlt64 := a0.isLt
    have hmod : a0.toNat % 262144 + 4 < 262144 := by omega
    have hne : a0.toNat + 4 < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 by decide, Nat.mod_eq_of_lt hne]
  have hdiv : ∀ k ≥ 18, (a0.toNat + 4) / 2 ^ k = a0.toNat / 2 ^ k := by
    intro k hk
    have hpow : 262144 ∣ 2 ^ k := by
      have : 2 ^ k = 2 ^ 18 * 2 ^ (k - 18) := by rw [← Nat.pow_add, Nat.add_sub_of_le hk]
      rw [this]; exact Nat.dvd_mul_right _ _
    obtain ⟨m, hm⟩ := hpow
    have hpos : 0 < m :=
      match Nat.eq_zero_or_pos m with
      | Or.inl h0 => by rw [h0, Nat.mul_zero] at hm; exact absurd hm (Nat.ne_of_gt (Nat.two_pow_pos k))
      | Or.inr hp => hp
    have hrem : a0.toNat % 262144 + 4 < 262144 := by omega
    rw [hm]
    have hrem2 : a0.toNat % (262144 * m) + 4 < 262144 * m := by
      have h1 : (a0.toNat % (262144 * m)) % 262144 = a0.toNat % 262144 := Nat.mod_mul_right_mod _ _ _
      have h2 : a0.toNat % (262144 * m) < 262144 * m := Nat.mod_lt _ (by omega)
      omega
    have hsplit : a0.toNat + 4 = (a0.toNat % (262144 * m) + 4) + (262144 * m) * (a0.toNat / (262144 * m)) := by
      have := Nat.div_add_mod a0.toNat (262144 * m); omega
    rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem2, Nat.zero_add]
  refine ⟨?_, ?_⟩
  · unfold LcrsLoopArg.padOk at hpad ⊢
    apply BitVec.eq_of_toNat_eq
    rw [extractField64_toNat 52 12 (a0 + 4#64) (by decide) (by decide), ha4, hdiv 52 (by decide)]
    have hp := congrArg BitVec.toNat hpad
    rw [extractField64_toNat 52 12 a0 (by decide) (by decide)] at hp
    exact hp
  · unfold LcrsLoopArg.unpack
    congr 1
    · apply BitVec.eq_of_toNat_eq
      dsimp only
      rw [extractField64_toNat 0 18 (a0 + 4#64) (by decide) (by decide), ha4,
          BitVec.toNat_add, extractField64_toNat 0 18 a0 (by decide) (by decide),
          show (4#64 : BitVec 64).toNat = 4 by decide]
      simp only [Nat.pow_zero, Nat.div_one, show 2 ^ 18 = 262144 by decide]
      omega
    · apply BitVec.eq_of_toNat_eq
      dsimp only
      rw [extractField64_toNat 18 18 (a0 + 4#64) (by decide) (by decide),
          extractField64_toNat 18 18 a0 (by decide) (by decide), ha4, hdiv 18 (by decide)]
    · apply BitVec.eq_of_toNat_eq
      dsimp only
      rw [extractField64_toNat 36 16 (a0 + 4#64) (by decide) (by decide),
          extractField64_toNat 36 16 a0 (by decide) (by decide), ha4, hdiv 36 (by decide)]

/-- Local soundness predicate of an LCRS parse-tree node `u`:
`sp = LcrsNodeSpan.unpack w0` satisfies `padOk w0`, `start ≤ end ≤ inputLen`, and assuming
every strictly earlier node `c < u` derives its span slice in `InCfgLang`, node `u` derives
its span slice in `InCfgLang`! -/
def LcrsNodeLocallySound (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (gramBase inputBase nodeBase numRules inputLen u : Nat) : Prop :=
  let w0 := (heap (BitVec.ofNat 64 (nodeBase + u))).1
  let sp := LcrsNodeSpan.unpack w0
  let rules := cfgRulesOfHeap heap gramBase numRules
  let bytes := inputBytesOfHeap heap inputBase inputLen
  LcrsNodeSpan.padOk w0 ∧
  sp.startPos.toNat ≤ sp.endPos.toNat ∧
  sp.endPos.toNat ≤ inputLen ∧
  ((∀ c < u,
      let cw0 := (heap (BitVec.ofNat 64 (nodeBase + c))).1
      let csp := LcrsNodeSpan.unpack cw0
      LcrsNodeSpan.padOk cw0 ∧ csp.startPos.toNat ≤ csp.endPos.toNat ∧ csp.endPos.toNat ≤ inputLen ∧
      InCfgLang rules csp.sym.toNat (sliceBytes bytes csp.startPos.toNat csp.endPos.toNat)) →
    InCfgLang rules sp.sym.toNat (sliceBytes bytes sp.startPos.toNat sp.endPos.toNat))

/-- Strong induction on strict post-order node rank `u < numNodes`:
local soundness of every node `0 .. numNodes - 1` implies every node `u` derives its slice in `InCfgLang`! -/
theorem lcrsNodes_strong_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {gramBase inputBase nodeBase numRules inputLen numNodes : Nat}
    (hall : ∀ u < numNodes, LcrsNodeLocallySound heap gramBase inputBase nodeBase numRules inputLen u) :
    ∀ u < numNodes,
      let w0 := (heap (BitVec.ofNat 64 (nodeBase + u))).1
      let sp := LcrsNodeSpan.unpack w0
      LcrsNodeSpan.padOk w0 ∧ sp.startPos.toNat ≤ sp.endPos.toNat ∧ sp.endPos.toNat ≤ inputLen ∧
      InCfgLang (cfgRulesOfHeap heap gramBase numRules) sp.sym.toNat
        (sliceBytes (inputBytesOfHeap heap inputBase inputLen) sp.startPos.toNat sp.endPos.toNat) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu
    obtain ⟨hpad, hle, hend, hlang⟩ := hall u hu
    exact ⟨hpad, hle, hend, hlang fun c hc => ih c hc (by omega)⟩

set_option maxHeartbeats 600000 in
private theorem wph_checkLcrsLeafSlotW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {u numLeaves inputLen gramBase inputBase nodeBase numRules : W .u64}
    (hu : u.id < n) (hl : numLeaves.id < n) (hi : inputLen.id < n)
    (hg : gramBase.id < n) (hib : inputBase.id < n) (hnb : nodeBase.id < n) (hnr : numRules.id < n)
    (hBound : gVal = true →
      (V gramBase.id).toNat + (V numRules.id).toNat < 2 ^ 64 ∧
      (V inputBase.id).toNat + (V inputLen.id).toNat < 2 ^ 64 ∧
      (V nodeBase.id).toNat + (V numLeaves.id).toNat < 2 ^ 64 ∧
      (V inputLen.id).toNat < 2 ^ 16) :
    SemWPH heap sponge (BookSem lcrsCfgSemBook heap sponge) V g gVal n es
      (checkLcrsLeafSlotW u numLeaves inputLen gramBase inputBase nodeBase numRules)
      (fun _ n' _ =>
        n ≤ n' ∧
        (gVal = true → (V u.id).toNat < (V numLeaves.id).toNat →
          LcrsNodeLocallySound heap (V gramBase.id).toNat (V inputBase.id).toNat
            (V nodeBase.id).toNat (V numRules.id).toNat (V inputLen.id).toNat (V u.id).toNat)) := by
  dsimp only [checkLcrsLeafSlotW, LcrsNodeSpan.unpackW, LcrsNodeLink.unpackW, CfgRuleWord.unpackW]
  sem_wph_vcgen
  refine ⟨by omega, fun hgT huLt => ?_⟩
  obtain ⟨hGbB, hIbB, hNbB, hIlB⟩ := hBound hgT
  have hInB : decide ((V u.id).toNat < (V numLeaves.id).toNat) = true := decide_eq_true huLt
  have hNodeAddr : V nodeBase.id + V u.id = BitVec.ofNat 64 ((V nodeBase.id).toNat + (V u.id).toNat) := by
    rw [← bitvec_ofNat_add, ofNat_toNat_id, ofNat_toNat_id]
  let w0 := (heap (BitVec.ofNat 64 ((V nodeBase.id).toNat + (V u.id).toNat))).1
  let w1 := (heap (BitVec.ofNat 64 ((V nodeBase.id).toNat + (V u.id).toNat))).2
  have hPad : LcrsNodeSpan.padOk w0 := by
    unfold LcrsNodeSpan.padOk; sem_solve [w0]
  let prodId := (LcrsNodeLink.unpack w1).prodId
  have hProdLt : prodId.toNat < (V numRules.id).toNat := by
    sem_solve [prodId, w1, LcrsNodeLink.unpack]
  have hGramAddr : V gramBase.id + prodId = BitVec.ofNat 64 ((V gramBase.id).toNat + prodId.toNat) := by
    rw [← bitvec_ofNat_add, ofNat_toNat_id, ofNat_toNat_id]
  let g0 := (heap (BitVec.ofNat 64 ((V gramBase.id).toNat + prodId.toNat))).1
  have hMemRule : decodeCfgRule g0 ∈ cfgRulesOfHeap heap (V gramBase.id).toNat (V numRules.id).toNat :=
    mem_cfgRulesOfHeap hProdLt
  have hSymEq : (LcrsNodeSpan.unpack w0).sym = (CfgRuleWord.unpack g0).symA := by
    sem_solve [w0, w1, g0, prodId, LcrsNodeSpan.unpack, LcrsNodeLink.unpack, CfgRuleWord.unpack]
  have hKindDisj : (CfgRuleWord.unpack g0).kind = 0#64 ∨ (CfgRuleWord.unpack g0).kind = 2#64 := by
    sem_solve [w0, w1, g0, prodId, LcrsNodeLink.unpack, CfgRuleWord.unpack]
  rcases hKindDisj with hK0 | hK2
  · -- Terminal byte rule `kind = 0`: `endPos = startPos + 1 ≤ inputLen`, `lo ≤ byte ≤ hi`
    have hRule : decodeCfgRule g0 =
        .termByte (CfgRuleWord.unpack g0).symA.toNat (CfgRuleWord.unpack g0).symB.toNat (CfgRuleWord.unpack g0).symC.toNat := by
      simp [decodeCfgRule, hK0]
    rw [hRule] at hMemRule
    have hK0T : decide ((CfgRuleWord.unpack g0).kind = 0#64) = true := decide_eq_true hK0
    have hK2F : decide ((CfgRuleWord.unpack g0).kind = 2#64) = false := by rw [hK0]; decide
    have hSpWf := LcrsNodeSpan.unpack_wf w0
    unfold LcrsNodeSpan.WF at hSpWf
    have hEndEq : (LcrsNodeSpan.unpack w0).endPos = (LcrsNodeSpan.unpack w0).startPos + 1#64 := by
      sem_solve [w0, w1, g0, prodId, LcrsNodeSpan.unpack, LcrsNodeLink.unpack, CfgRuleWord.unpack]
    have hEndLe : (LcrsNodeSpan.unpack w0).endPos.toNat ≤ (V inputLen.id).toNat := by
      sem_solve [w0, w1, g0, prodId, LcrsNodeSpan.unpack, LcrsNodeLink.unpack, CfgRuleWord.unpack]
    have hSp1 : ((LcrsNodeSpan.unpack w0).startPos + 1#64).toNat = (LcrsNodeSpan.unpack w0).startPos.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
    have hStartLt : (LcrsNodeSpan.unpack w0).startPos.toNat < (V inputLen.id).toNat := by
      rw [hEndEq, hSp1] at hEndLe; omega
    have hHalfEq : ((LcrsNodeSpan.unpack w0).startPos >>> 1).toNat = (LcrsNodeSpan.unpack w0).startPos.toNat / 2 := by
      rw [BitVec.toNat_ushiftRight]; rfl
    have hInAddr : V inputBase.id + ((LcrsNodeSpan.unpack w0).startPos >>> 1) =
        BitVec.ofNat 64 ((V inputBase.id).toNat + (LcrsNodeSpan.unpack w0).startPos.toNat / 2) := by
      rw [← bitvec_ofNat_add, ofNat_toNat_id, ← hHalfEq, ofNat_toNat_id]
    let pos := (LcrsNodeSpan.unpack w0).startPos.toNat
    have hByteEq : (if (LcrsNodeSpan.unpack w0).startPos.getLsbD 0 then
          (heap (BitVec.ofNat 64 ((V inputBase.id).toNat + pos / 2))).2
        else (heap (BitVec.ofNat 64 ((V inputBase.id).toNat + pos / 2))).1) =
        inputByteAt heap (V inputBase.id).toNat pos := by
      unfold inputByteAt
      have hbit0 : (LcrsNodeSpan.unpack w0).startPos.getLsbD 0 = decide (pos % 2 = 1) := by
        simp [pos, BitVec.getLsbD, Nat.testBit_zero]
      rw [hbit0]
      by_cases hmod : pos % 2 = 0
      · have hne1 : pos % 2 ≠ 1 := by omega
        simp [hmod, hne1]
      · have heq1 : pos % 2 = 1 := by omega
        simp [hmod, heq1]
    have hByteHi : inputByteAt heap (V inputBase.id).toNat pos >>> 8 = 0#64 := by
      rw [← hByteEq]; dsimp only [pos]; rw [← hInAddr]
      clear hInAddr hByteEq hEndEq hEndLe hSpWf hSp1 hStartLt hHalfEq hMemRule hRule hSymEq hK0T hK2F hPad hProdLt
      sem_solve [w0, w1, g0, prodId, LcrsNodeSpan.unpack, LcrsNodeLink.unpack, CfgRuleWord.unpack]
    have hByteLt : (inputByteAt heap (V inputBase.id).toNat pos).toNat < 256 := by
      have hto : (inputByteAt heap (V inputBase.id).toNat pos >>> 8).toNat = 0 := by rw [hByteHi]; rfl
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hto
      simp only [show 2 ^ 8 = 256 by decide] at hto; omega
    have hLoLe : (CfgRuleWord.unpack g0).symB.toNat ≤ (inputByteAt heap (V inputBase.id).toNat pos).toNat := by
      rw [← hByteEq]; dsimp only [pos, g0]; rw [← hInAddr, ← hGramAddr]
      dsimp only [g0] at hK0; rw [← hGramAddr] at hK0
      clear hInAddr hGramAddr hByteEq hByteHi hByteLt hEndEq hEndLe hSpWf hSp1 hStartLt hHalfEq hMemRule hRule hSymEq hK0T hK2F hPad hProdLt
      sem_solve [w0, w1, prodId, LcrsNodeSpan.unpack, LcrsNodeLink.unpack, CfgRuleWord.unpack]
    have hHiGe : (inputByteAt heap (V inputBase.id).toNat pos).toNat ≤ (CfgRuleWord.unpack g0).symC.toNat := by
      rw [← hByteEq]; dsimp only [pos, g0]; rw [← hInAddr, ← hGramAddr]
      dsimp only [g0] at hK0; rw [← hGramAddr] at hK0
      clear hInAddr hGramAddr hByteEq hByteHi hByteLt hLoLe hEndEq hEndLe hSpWf hSp1 hStartLt hHalfEq hMemRule hRule hSymEq hK0T hK2F hPad hProdLt
      sem_solve [w0, w1, prodId, LcrsNodeSpan.unpack, LcrsNodeLink.unpack, CfgRuleWord.unpack]
    refine ⟨hPad, by rw [hEndEq, hSp1]; exact Nat.le_succ _, hEndLe, fun _ => ?_⟩
    rw [hEndEq, hSp1, hSymEq]
    rw [sliceBytes_single _ pos (by rw [inputBytesOfHeap_length]; exact hStartLt)]
    rw [inputBytesOfHeap_getElem _ _ _ pos hStartLt]
    have hU8 : (UInt8.ofNat (inputByteAt heap (V inputBase.id).toNat pos).toNat).toNat =
        (inputByteAt heap (V inputBase.id).toNat pos).toNat := by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hByteLt]
    exact InCfgLang.termByte hMemRule (by rw [hU8]; exact hLoLe) (by rw [hU8]; exact hHiGe)
  · -- Epsilon rule `kind = 2`: `startPos = endPos ≤ inputLen`
    have hRule : decodeCfgRule g0 = .eps (CfgRuleWord.unpack g0).symA.toNat := by
      simp [decodeCfgRule, hK2]
    rw [hRule] at hMemRule
    have hK0F : decide ((CfgRuleWord.unpack g0).kind = 0#64) = false := by rw [hK2]; decide
    have hK2T : decide ((CfgRuleWord.unpack g0).kind = 2#64) = true := decide_eq_true hK2
    have hEqSE : (LcrsNodeSpan.unpack w0).startPos = (LcrsNodeSpan.unpack w0).endPos := by
      sem_solve [w0, w1, g0, prodId, LcrsNodeSpan.unpack, LcrsNodeLink.unpack, CfgRuleWord.unpack]
    have hEndLe : (LcrsNodeSpan.unpack w0).endPos.toNat ≤ (V inputLen.id).toNat := by
      sem_solve [w0, w1, g0, prodId, LcrsNodeSpan.unpack, LcrsNodeLink.unpack, CfgRuleWord.unpack]
    refine ⟨hPad, by rw [hEqSE]; exact Nat.le_refl _, hEndLe, fun _ => ?_⟩
    rw [hEqSE, sliceBytes_empty, hSymEq]
    exact InCfgLang.eps hMemRule

private theorem bitvec_or_eq_zero_iff (a b : BitVec 64) : a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi ⊢
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      have hi := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi ⊢
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · rintro ⟨rfl, rfl⟩; rfl

set_option maxHeartbeats 600000 in
private theorem wph_checkLcrsInternalSlotW {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    {n : Nat} {es : ESt} {u numNodes gramBase nodeBase numRules : W .u64} {inputBase inputLen : Nat}
    (hu : u.id < n) (hnn : numNodes.id < n) (hg : gramBase.id < n) (hnb : nodeBase.id < n) (hnr : numRules.id < n)
    (hBound : gVal = true →
      (V gramBase.id).toNat + (V numRules.id).toNat < 2 ^ 64 ∧
      (V nodeBase.id).toNat + (V numNodes.id).toNat < 2 ^ 64) :
    SemWPH heap sponge (BookSem lcrsCfgSemBook heap sponge) V g gVal n es
      (checkLcrsInternalSlotW u numNodes gramBase nodeBase numRules)
      (fun _ n' _ =>
        n ≤ n' ∧
        (gVal = true → (V u.id).toNat < (V numNodes.id).toNat →
          ∀ (hPrev : ∀ c < (V u.id).toNat,
              let cw0 := (heap (BitVec.ofNat 64 ((V nodeBase.id).toNat + c))).1
              let csp := LcrsNodeSpan.unpack cw0
              LcrsNodeSpan.padOk cw0 ∧ csp.startPos.toNat ≤ csp.endPos.toNat ∧ csp.endPos.toNat ≤ inputLen),
          LcrsNodeLocallySound heap (V gramBase.id).toNat inputBase
            (V nodeBase.id).toNat (V numRules.id).toNat inputLen (V u.id).toNat)) := by
  dsimp only [checkLcrsInternalSlotW, LcrsNodeLink.unpackW, CfgRuleWord.unpackW]
  sem_wph_vcgen
  refine ⟨by omega, fun hgT huLt hPrev => ?_⟩
  obtain ⟨hGbB, hNbB⟩ := hBound hgT
  have hInB : decide ((V u.id).toNat < (V numNodes.id).toNat) = true := decide_eq_true huLt
  have hNodeAddr : V nodeBase.id + V u.id = BitVec.ofNat 64 ((V nodeBase.id).toNat + (V u.id).toNat) := by
    rw [← bitvec_ofNat_add, ofNat_toNat_id, ofNat_toNat_id]
  let w0 := (heap (BitVec.ofNat 64 ((V nodeBase.id).toNat + (V u.id).toNat))).1
  let w1 := (heap (BitVec.ofNat 64 ((V nodeBase.id).toNat + (V u.id).toNat))).2
  let lk := LcrsNodeLink.unpack w1
  have hProdLt : lk.prodId.toNat < (V numRules.id).toNat := by
    clear hPrev; sem_solve [lk, w1, LcrsNodeLink.unpack]
  have hLeftLt : lk.leftId.toNat < (V u.id).toNat := by
    clear hPrev; sem_solve [lk, w1, LcrsNodeLink.unpack]
  have hRightLt : lk.rightId.toNat < (V u.id).toNat := by
    clear hPrev; sem_solve [lk, w1, LcrsNodeLink.unpack]
  have hGramAddr : V gramBase.id + lk.prodId = BitVec.ofNat 64 ((V gramBase.id).toNat + lk.prodId.toNat) := by
    rw [← bitvec_ofNat_add, ofNat_toNat_id, ofNat_toNat_id]
  have hLAddr : V nodeBase.id + lk.leftId = BitVec.ofNat 64 ((V nodeBase.id).toNat + lk.leftId.toNat) := by
    rw [← bitvec_ofNat_add, ofNat_toNat_id, ofNat_toNat_id]
  have hRAddr : V nodeBase.id + lk.rightId = BitVec.ofNat 64 ((V nodeBase.id).toNat + lk.rightId.toNat) := by
    rw [← bitvec_ofNat_add, ofNat_toNat_id, ofNat_toNat_id]
  let g0 := (heap (BitVec.ofNat 64 ((V gramBase.id).toNat + lk.prodId.toNat))).1
  let lw0 := (heap (BitVec.ofNat 64 ((V nodeBase.id).toNat + lk.leftId.toNat))).1
  let rw0 := (heap (BitVec.ofNat 64 ((V nodeBase.id).toNat + lk.rightId.toNat))).1
  let r := CfgRuleWord.unpack g0
  have hDAll : (((w0 ^^^ ((r.symA ^^^ (extractField64 16 16 w0 <<< 16)) ^^^ (extractField64 32 16 w0 <<< 32))) |||
      (lw0 ^^^ ((r.symB ^^^ (extractField64 16 16 w0 <<< 16)) ^^^ (lk.midPos <<< 32)))) |||
      ((rw0 ^^^ ((r.symC ^^^ (lk.midPos <<< 16)) ^^^ (extractField64 32 16 w0 <<< 32))) |||
      (r.kind ^^^ 1#64))) = 0#64 := by
    clear hPrev; sem_solve [w0, w1, g0, lw0, rw0, lk, r, LcrsNodeLink.unpack, CfgRuleWord.unpack]
  obtain ⟨hD01, hD23⟩ := (bitvec_or_eq_zero_iff _ _).mp hDAll
  obtain ⟨hDS, hDL⟩ := (bitvec_or_eq_zero_iff _ _).mp hD01
  obtain ⟨hDR, hDK⟩ := (bitvec_or_eq_zero_iff _ _).mp hD23
  have hGwf := CfgRuleWord.unpack_wf g0
  unfold CfgRuleWord.WF at hGwf
  have hLwf := LcrsNodeLink.unpack_wf w1
  unfold LcrsNodeLink.WF at hLwf
  have hS16 : (extractField64 16 16 w0).toNat < 2 ^ 16 := extractField64_lt 16 16 w0 (by decide)
  have hE16 : (extractField64 32 16 w0).toNat < 2 ^ 16 := extractField64_lt 32 16 w0 (by decide)
  have hSelfEq : w0 = LcrsNodeSpan.pack { sym := r.symA, startPos := extractField64 16 16 w0, endPos := extractField64 32 16 w0 } :=
    (BitVec.xor_eq_zero_iff.mp hDS).trans
      (lcrsSpan_xor_eq_pack r.symA (extractField64 16 16 w0) (extractField64 32 16 w0) hGwf.1.1.1 hS16 hE16)
  have hLeftEq : lw0 = LcrsNodeSpan.pack { sym := r.symB, startPos := extractField64 16 16 w0, endPos := lk.midPos } :=
    (BitVec.xor_eq_zero_iff.mp hDL).trans
      (lcrsSpan_xor_eq_pack r.symB (extractField64 16 16 w0) lk.midPos hGwf.1.1.2 hS16 hLwf.2)
  have hRightEq : rw0 = LcrsNodeSpan.pack { sym := r.symC, startPos := lk.midPos, endPos := extractField64 32 16 w0 } :=
    (BitVec.xor_eq_zero_iff.mp hDR).trans
      (lcrsSpan_xor_eq_pack r.symC lk.midPos (extractField64 32 16 w0) hGwf.1.2 hLwf.2 hE16)
  have hKind1 : r.kind = 1#64 := BitVec.xor_eq_zero_iff.mp hDK
  have hUnpS : LcrsNodeSpan.unpack w0 = { sym := r.symA, startPos := extractField64 16 16 w0, endPos := extractField64 32 16 w0 } :=
    (congrArg LcrsNodeSpan.unpack hSelfEq).trans (LcrsNodeSpan.unpack_pack _ ⟨⟨hGwf.1.1.1, hS16⟩, hE16⟩)
  have hUnpL : LcrsNodeSpan.unpack lw0 = { sym := r.symB, startPos := extractField64 16 16 w0, endPos := lk.midPos } :=
    (congrArg LcrsNodeSpan.unpack hLeftEq).trans (LcrsNodeSpan.unpack_pack _ ⟨⟨hGwf.1.1.2, hS16⟩, hLwf.2⟩)
  have hUnpR : LcrsNodeSpan.unpack rw0 = { sym := r.symC, startPos := lk.midPos, endPos := extractField64 32 16 w0 } :=
    (congrArg LcrsNodeSpan.unpack hRightEq).trans (LcrsNodeSpan.unpack_pack _ ⟨⟨hGwf.1.2, hLwf.2⟩, hE16⟩)
  have hPrevL := hPrev lk.leftId.toNat hLeftLt
  have hPrevR := hPrev lk.rightId.toNat hRightLt
  change _ ∧ (LcrsNodeSpan.unpack lw0).startPos.toNat ≤ (LcrsNodeSpan.unpack lw0).endPos.toNat ∧ _ at hPrevL
  change _ ∧ (LcrsNodeSpan.unpack rw0).startPos.toNat ≤ (LcrsNodeSpan.unpack rw0).endPos.toNat ∧ _ at hPrevR
  rw [hUnpL] at hPrevL; rw [hUnpR] at hPrevR
  have hMemRule : CfgRule.bin r.symA.toNat r.symB.toNat r.symC.toNat ∈ cfgRulesOfHeap heap (V gramBase.id).toNat (V numRules.id).toNat := by
    have hm := mem_cfgRulesOfHeap (heap := heap) (gramBase := (V gramBase.id).toNat) hProdLt
    have hr : decodeCfgRule g0 = .bin r.symA.toNat r.symB.toNat r.symC.toNat := by simp [decodeCfgRule, r, hKind1]
    rwa [hr] at hm
  refine ⟨by change LcrsNodeSpan.padOk w0; rw [hSelfEq]; exact LcrsNodeSpan.padOk_pack _,
    by change (LcrsNodeSpan.unpack w0).startPos.toNat ≤ (LcrsNodeSpan.unpack w0).endPos.toNat; rw [hUnpS]; exact Nat.le_trans hPrevL.2.1 hPrevR.2.1,
    by change (LcrsNodeSpan.unpack w0).endPos.toNat ≤ inputLen; rw [hUnpS]; exact hPrevR.2.2, fun hChildren => ?_⟩
  have hCL := (hChildren lk.leftId.toNat hLeftLt).2.2.2
  have hCR := (hChildren lk.rightId.toNat hRightLt).2.2.2
  change InCfgLang _ (LcrsNodeSpan.unpack lw0).sym.toNat (sliceBytes _ (LcrsNodeSpan.unpack lw0).startPos.toNat (LcrsNodeSpan.unpack lw0).endPos.toNat) at hCL
  change InCfgLang _ (LcrsNodeSpan.unpack rw0).sym.toNat (sliceBytes _ (LcrsNodeSpan.unpack rw0).startPos.toNat (LcrsNodeSpan.unpack rw0).endPos.toNat) at hCR
  rw [hUnpL] at hCL; rw [hUnpR] at hCR
  change InCfgLang _ (LcrsNodeSpan.unpack w0).sym.toNat (sliceBytes _ (LcrsNodeSpan.unpack w0).startPos.toNat (LcrsNodeSpan.unpack w0).endPos.toNat)
  rw [hUnpS]
  rw [← sliceBytes_concat _ hPrevL.2.1 hPrevR.2.1]
  exact InCfgLang.bin hMemRule hCL hCR

/-- Soundness of Region `3: lcrs_leaf_loop` over all leaf nodes `u ∈ [startIdx, numLeaves)`. -/
theorem lcrsLeafLoop_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} :
    ∀ (rem : Nat) (rec : SRec),
      BookSem lcrsCfgSemBook heap sponge rec →
      rec.region = 3#64 → rec.status = 0#64 →
      LcrsLoopArg.padOk rec.arg0 →
      (LcrsLoopArg.unpack rec.arg0).limitIdx.toNat - (LcrsLoopArg.unpack rec.arg0).nodeIdx.toNat ≤ rem →
      ∀ u, (LcrsLoopArg.unpack rec.arg0).nodeIdx.toNat ≤ u → u < (LcrsLoopArg.unpack rec.arg0).limitIdx.toNat →
        LcrsNodeLocallySound heap (LcrsLoopCtx.unpack rec.arg1).gramBase.toNat (LcrsLoopCtx.unpack rec.arg1).inputBase.toNat
          (LcrsLoopCtx.unpack rec.arg1).nodeBase.toNat (LcrsLoopCtx.unpack rec.arg1).numRules.toNat
          (LcrsLoopArg.unpack rec.arg0).inputLen.toNat u := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro rec hsem hreg hok hpad hrem
    cases hsem with
    | mk _ calls hruns hcalls =>
      obtain ⟨src, hsrc, hsrcReg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
      have hsrcEq : src = lcrsLeafLoopSrc := by
        simp only [lcrsCfgSemBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
        rw [hreg] at hsrcReg
        rcases hsrc with rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (exfalso; exact absurd hsrcReg (by decide))
      subst hsrcEq
      have hWfA := LcrsLoopArg.unpack_wf rec.arg0
      have hWfC := LcrsLoopCtx.unpack_wf rec.arg1
      unfold LcrsLoopArg.WF at hWfA; unfold LcrsLoopCtx.WF at hWfC
      let la := LcrsLoopArg.unpack rec.arg0
      let ctx := LcrsLoopCtx.unpack rec.arg1
      change (la.nodeIdx.toNat < 2 ^ 18 ∧ la.limitIdx.toNat < 2 ^ 18) ∧ la.inputLen.toNat < 2 ^ 16 at hWfA
      change ((ctx.gramBase.toNat < 2 ^ 16 ∧ ctx.inputBase.toNat < 2 ^ 16) ∧ ctx.nodeBase.toNat < 2 ^ 16) ∧ ctx.numRules.toNat < 2 ^ 16 at hWfC
      change la.limitIdx.toNat - la.nodeIdx.toNat ≤ rem at hrem
      change ∀ u, la.nodeIdx.toNat ≤ u → u < la.limitIdx.toNat →
        LcrsNodeLocallySound heap ctx.gramBase.toNat ctx.inputBase.toNat
          ctx.nodeBase.toNat ctx.numRules.toNat la.inputLen.toNat u
      have hspec := SemWPH.of_runsC 3 "lcrs_leaf_loop" 1 0 lcrsLeafLoopProg rec calls hcalls
        hclen rs hret (hst.trans hok) hfilt hlogOk
        (fun _ =>
          (∀ k < 4, la.nodeIdx.toNat + k < la.limitIdx.toNat →
            LcrsNodeLocallySound heap ctx.gramBase.toNat ctx.inputBase.toNat
              ctx.nodeBase.toNat ctx.numRules.toNat la.inputLen.toNat (la.nodeIdx.toNat + k)) ∧
          (la.nodeIdx.toNat + 4 < la.limitIdx.toNat →
            ∃ fIn rv fOut, BookSem lcrsCfgSemBook heap sponge ⟨3#64, rec.arg0 + 4#64, rec.arg1, fIn, rv, fOut, 0#64, []⟩))
        (fun V _ h0 h1 _ => by
          dsimp only [lcrsLeafLoopProg, LcrsLoopArg.unpackW, LcrsLoopCtx.unpackW]
          apply (SemWPH.of_semWP (wp_arg0W .u64 (by omega))).step; intro wA0 _ _ _ ⟨_, _, _, ha0, hva0⟩
          apply (SemWPH.of_semWP (wp_arg1W .u64 (by omega))).step; intro wA1 _ _ _ ⟨_, _, _, ha1, hva1⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wU0 _ _ _ ⟨_, hwU0, _, hvU0⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wLim _ _ _ ⟨_, hwLim, _, hvLim⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wIL _ _ _ ⟨_, hwIL, _, hvIL⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_requireZeroFieldW (by omega) (by decide))).step; intro _ _ _ _ ⟨_, _, _⟩
          rw [sem_pure_bind]; dsimp only
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wGB _ _ _ ⟨_, hwGB, _, hvGB⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wIB _ _ _ ⟨_, hwIB, _, hvIB⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wNB _ _ _ ⟨_, hwNB, _, hvNB⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wNR _ _ _ ⟨_, hwNR, _, hvNR⟩
          rw [sem_pure_bind]; dsimp only
          have hBnd : True → (V wGB.id).toNat + (V wNR.id).toNat < 2 ^ 64 ∧
              (V wIB.id).toNat + (V wIL.id).toNat < 2 ^ 64 ∧
              (V wNB.id).toNat + (V wLim.id).toNat < 2 ^ 64 ∧ (V wIL.id).toNat < 2 ^ 16 := fun _ => by
            have h1' : V wGB.id = ctx.gramBase := by rw [hvGB, hva1, h1]; rfl
            have h2' : V wNR.id = ctx.numRules := by rw [hvNR, hva1, h1]; rfl
            have h3' : V wIB.id = ctx.inputBase := by rw [hvIB, hva1, h1]; rfl
            have h4' : V wIL.id = la.inputLen := by rw [hvIL, hva0, h0]; rfl
            have h5' : V wNB.id = ctx.nodeBase := by rw [hvNB, hva1, h1]; rfl
            have h6' : V wLim.id = la.limitIdx := by rw [hvLim, hva0, h0]; rfl
            rw [h1', h2', h3', h4', h5', h6']; omega
          apply (wph_checkLcrsLeafSlotW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => hBnd trivial)).step
          intro _ _ _ _ ⟨_, hS0⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro wU1 _ _ _ ⟨_, hwU1, _, hvU1⟩
          apply (wph_checkLcrsLeafSlotW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => hBnd trivial)).step
          intro _ _ _ _ ⟨_, hS1⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro wU2 _ _ _ ⟨_, hwU2, _, hvU2⟩
          apply (wph_checkLcrsLeafSlotW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => hBnd trivial)).step
          intro _ _ _ _ ⟨_, hS2⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro wU3 _ _ _ ⟨_, hwU3, _, hvU3⟩
          apply (wph_checkLcrsLeafSlotW (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => hBnd trivial)).step
          intro _ _ _ _ ⟨_, hS3⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro wU4 _ _ _ ⟨_, hwU4, _, hvU4⟩
          apply (SemWPH.of_semWP (wp_ltW (by omega) (by omega))).step; intro wMore _ _ _ ⟨_, hwMore, _, hvMore⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro wNextA0 _ _ _ ⟨_, hwNextA0, _, hvNextA0⟩
          apply (SemWPH.of_semWP (wp_constW 3#64)).step; intro wSelf _ _ _ ⟨_, hwSelf, _, hvSelf⟩
          refine wph_withGuard_bind (by omega) (fun g' _ _ _ _ => ?_)
          refine (wph_callNextW (by omega) (by omega) (by omega) (by sem_wph_carry_bounds)).weaken fun rC _ _ _ ⟨_, _, hCallT, _⟩ => ?_
          refine SemWPH.pure ⟨fun k hk hlt => ?_, fun hlt4 => ?_⟩
          · have hE0 : V wU0.id = la.nodeIdx := by rw [hvU0, hva0, h0]; rfl
            have hEL : V wLim.id = la.limitIdx := by rw [hvLim, hva0, h0]; rfl
            have hEI : V wIL.id = la.inputLen := by rw [hvIL, hva0, h0]; rfl
            have hEGB : V wGB.id = ctx.gramBase := by rw [hvGB, hva1, h1]; rfl
            have hEIB : V wIB.id = ctx.inputBase := by rw [hvIB, hva1, h1]; rfl
            have hENB : V wNB.id = ctx.nodeBase := by rw [hvNB, hva1, h1]; rfl
            have hENR : V wNR.id = ctx.numRules := by rw [hvNR, hva1, h1]; rfl
            have hAdd : ∀ c : Nat, c < 4 → (la.nodeIdx + BitVec.ofNat 64 c).toNat = la.nodeIdx.toNat + c := by
              intro c hc; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            rcases k with _ | _ | _ | _ | k
            · have := hS0 rfl (by rw [hE0, hEL]; omega); simpa only [hE0, hEI, hEGB, hEIB, hENB, hENR, Nat.add_zero] using this
            · have := hS1 rfl (by rw [hvU1, hE0, hEL, hAdd 1 (by decide)]; exact hlt)
              simpa only [hvU1, hE0, hEI, hEGB, hEIB, hENB, hENR, hAdd 1 (by decide)] using this
            · have := hS2 rfl (by rw [hvU2, hE0, hEL, hAdd 2 (by decide)]; exact hlt)
              simpa only [hvU2, hE0, hEI, hEGB, hEIB, hENB, hENR, hAdd 2 (by decide)] using this
            · have := hS3 rfl (by rw [hvU3, hE0, hEL, hAdd 3 (by decide)]; exact hlt)
              simpa only [hvU3, hE0, hEI, hEGB, hEIB, hENB, hENR, hAdd 3 (by decide)] using this
            · omega
          · have hE0 : V wU0.id = la.nodeIdx := by rw [hvU0, hva0, h0]; rfl
            have hEL : V wLim.id = la.limitIdx := by rw [hvLim, hva0, h0]; rfl
            have hAdd4 : (la.nodeIdx + 4#64).toNat = la.nodeIdx.toNat + 4 := by
              rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 by decide, Nat.mod_eq_of_lt (by omega)]
            have hMT : (true && (V wMore.id).getLsbD 0) = true := by
              rw [Bool.true_and, hvMore, maskOf_getLsbD_zero, hvU4, hE0, hEL, hAdd4]; exact decide_eq_true hlt4
            obtain ⟨fIn, fOut, hsub⟩ := hCallT hMT
            rw [hvSelf, hvNextA0, hva0, hva1, h0, h1] at hsub
            exact ⟨fIn, V rC.id, fOut, hsub⟩)
      intro u hge hlt
      by_cases hlt4 : u < la.nodeIdx.toNat + 4
      · have heq : la.nodeIdx.toNat + (u - la.nodeIdx.toNat) = u := by omega
        simpa only [heq] using hspec.1 (u - la.nodeIdx.toNat) (by omega) (by omega)
      · have h4lt : la.nodeIdx.toNat + 4 < la.limitIdx.toNat := by omega
        obtain ⟨fIn, rv, fOut, hsub⟩ := hspec.2 h4lt
        obtain ⟨hpad4, hUnp4⟩ := lcrsLoopArg_add4 rec.arg0 hpad h4lt
        have hAdd4 : (la.nodeIdx + 4#64).toNat = la.nodeIdx.toNat + 4 := by
          rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 by decide, Nat.mod_eq_of_lt (by omega)]
        have hres := ih (la.limitIdx.toNat - (la.nodeIdx.toNat + 4)) (by omega)
          ⟨3#64, rec.arg0 + 4#64, rec.arg1, fIn, rv, fOut, 0#64, []⟩
          hsub rfl rfl hpad4 (by dsimp only; rw [hUnp4]; dsimp only; rw [hAdd4]; exact Nat.le_refl _) u
          (by dsimp only; rw [hUnp4]; dsimp only; rw [hAdd4]; omega) (by dsimp only; rw [hUnp4]; exact hlt)
        dsimp only at hres
        rw [hUnp4] at hres; exact hres

/-- Soundness of Region `4: lcrs_internal_loop` over all internal nodes `u ∈ [startIdx, numNodes)`
(assuming all leaves `< startIdx` already satisfy `LcrsNodeLocallySound`). -/
theorem lcrsInternalLoop_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} :
    ∀ (rem : Nat) (rec : SRec),
      BookSem lcrsCfgSemBook heap sponge rec →
      rec.region = 4#64 → rec.status = 0#64 →
      LcrsLoopArg.padOk rec.arg0 →
      (∀ c < (LcrsLoopArg.unpack rec.arg0).nodeIdx.toNat,
        LcrsNodeLocallySound heap (LcrsLoopCtx.unpack rec.arg1).gramBase.toNat (LcrsLoopCtx.unpack rec.arg1).inputBase.toNat
          (LcrsLoopCtx.unpack rec.arg1).nodeBase.toNat (LcrsLoopCtx.unpack rec.arg1).numRules.toNat
          (LcrsLoopArg.unpack rec.arg0).inputLen.toNat c) →
      (LcrsLoopArg.unpack rec.arg0).limitIdx.toNat - (LcrsLoopArg.unpack rec.arg0).nodeIdx.toNat ≤ rem →
      ∀ u < (LcrsLoopArg.unpack rec.arg0).limitIdx.toNat,
        LcrsNodeLocallySound heap (LcrsLoopCtx.unpack rec.arg1).gramBase.toNat (LcrsLoopCtx.unpack rec.arg1).inputBase.toNat
          (LcrsLoopCtx.unpack rec.arg1).nodeBase.toNat (LcrsLoopCtx.unpack rec.arg1).numRules.toNat
          (LcrsLoopArg.unpack rec.arg0).inputLen.toNat u := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro rec hsem hreg hok hpad hBase hrem
    cases hsem with
    | mk _ calls hruns hcalls =>
      obtain ⟨src, hsrc, hsrcReg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
      have hsrcEq : src = lcrsInternalLoopSrc := by
        simp only [lcrsCfgSemBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
        rw [hreg] at hsrcReg
        rcases hsrc with rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (exfalso; exact absurd hsrcReg (by decide))
      subst hsrcEq
      have hWfA := LcrsLoopArg.unpack_wf rec.arg0
      have hWfC := LcrsLoopCtx.unpack_wf rec.arg1
      unfold LcrsLoopArg.WF at hWfA; unfold LcrsLoopCtx.WF at hWfC
      let la := LcrsLoopArg.unpack rec.arg0
      let ctx := LcrsLoopCtx.unpack rec.arg1
      change (la.nodeIdx.toNat < 2 ^ 18 ∧ la.limitIdx.toNat < 2 ^ 18) ∧ la.inputLen.toNat < 2 ^ 16 at hWfA
      change ((ctx.gramBase.toNat < 2 ^ 16 ∧ ctx.inputBase.toNat < 2 ^ 16) ∧ ctx.nodeBase.toNat < 2 ^ 16) ∧ ctx.numRules.toNat < 2 ^ 16 at hWfC
      change ∀ c < la.nodeIdx.toNat,
        LcrsNodeLocallySound heap ctx.gramBase.toNat ctx.inputBase.toNat
          ctx.nodeBase.toNat ctx.numRules.toNat la.inputLen.toNat c at hBase
      change la.limitIdx.toNat - la.nodeIdx.toNat ≤ rem at hrem
      change ∀ u < la.limitIdx.toNat,
        LcrsNodeLocallySound heap ctx.gramBase.toNat ctx.inputBase.toNat
          ctx.nodeBase.toNat ctx.numRules.toNat la.inputLen.toNat u
      have hspec := SemWPH.of_runsC 4 "lcrs_internal_loop" 1 0 lcrsInternalLoopProg rec calls hcalls
        hclen rs hret (hst.trans hok) hfilt hlogOk
        (fun _ =>
          (∀ k < 4, la.nodeIdx.toNat + k < la.limitIdx.toNat →
            (∀ c < la.nodeIdx.toNat + k,
              let cw0 := (heap (BitVec.ofNat 64 (ctx.nodeBase.toNat + c))).1
              let csp := LcrsNodeSpan.unpack cw0
              LcrsNodeSpan.padOk cw0 ∧ csp.startPos.toNat ≤ csp.endPos.toNat ∧ csp.endPos.toNat ≤ la.inputLen.toNat) →
            LcrsNodeLocallySound heap ctx.gramBase.toNat ctx.inputBase.toNat
              ctx.nodeBase.toNat ctx.numRules.toNat la.inputLen.toNat (la.nodeIdx.toNat + k)) ∧
          (la.nodeIdx.toNat + 4 < la.limitIdx.toNat →
            ∃ fIn rv fOut, BookSem lcrsCfgSemBook heap sponge ⟨4#64, rec.arg0 + 4#64, rec.arg1, fIn, rv, fOut, 0#64, []⟩))
        (fun V _ h0 h1 _ => by
          dsimp only [lcrsInternalLoopProg, LcrsLoopArg.unpackW, LcrsLoopCtx.unpackW]
          apply (SemWPH.of_semWP (wp_arg0W .u64 (by omega))).step; intro wA0 _ _ _ ⟨_, _, _, ha0, hva0⟩
          apply (SemWPH.of_semWP (wp_arg1W .u64 (by omega))).step; intro wA1 _ _ _ ⟨_, _, _, ha1, hva1⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wU0 _ _ _ ⟨_, hwU0, _, hvU0⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wLim _ _ _ ⟨_, hwLim, _, hvLim⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wIL _ _ _ ⟨_, hwIL, _, hvIL⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_requireZeroFieldW (by omega) (by decide))).step; intro _ _ _ _ ⟨_, _, _⟩
          rw [sem_pure_bind]; dsimp only
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wGB _ _ _ ⟨_, hwGB, _, hvGB⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wIB _ _ _ ⟨_, hwIB, _, hvIB⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wNB _ _ _ ⟨_, hwNB, _, hvNB⟩
          rw [sem_bind_assoc]
          apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wNR _ _ _ ⟨_, hwNR, _, hvNR⟩
          rw [sem_pure_bind]; dsimp only
          have hBnd : True → (V wGB.id).toNat + (V wNR.id).toNat < 2 ^ 64 ∧
              (V wNB.id).toNat + (V wLim.id).toNat < 2 ^ 64 := fun _ => by
            have h1' : V wGB.id = ctx.gramBase := by rw [hvGB, hva1, h1]; rfl
            have h2' : V wNR.id = ctx.numRules := by rw [hvNR, hva1, h1]; rfl
            have h5' : V wNB.id = ctx.nodeBase := by rw [hvNB, hva1, h1]; rfl
            have h6' : V wLim.id = la.limitIdx := by rw [hvLim, hva0, h0]; rfl
            rw [h1', h2', h5', h6']; omega
          apply (wph_checkLcrsInternalSlotW (inputBase := ctx.inputBase.toNat) (inputLen := la.inputLen.toNat)
            (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => hBnd trivial)).step
          intro _ _ _ _ ⟨_, hS0⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro wU1 _ _ _ ⟨_, hwU1, _, hvU1⟩
          apply (wph_checkLcrsInternalSlotW (inputBase := ctx.inputBase.toNat) (inputLen := la.inputLen.toNat)
            (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => hBnd trivial)).step
          intro _ _ _ _ ⟨_, hS1⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro wU2 _ _ _ ⟨_, hwU2, _, hvU2⟩
          apply (wph_checkLcrsInternalSlotW (inputBase := ctx.inputBase.toNat) (inputLen := la.inputLen.toNat)
            (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => hBnd trivial)).step
          intro _ _ _ _ ⟨_, hS2⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro wU3 _ _ _ ⟨_, hwU3, _, hvU3⟩
          apply (wph_checkLcrsInternalSlotW (inputBase := ctx.inputBase.toNat) (inputLen := la.inputLen.toNat)
            (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => hBnd trivial)).step
          intro _ _ _ _ ⟨_, hS3⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro wU4 _ _ _ ⟨_, hwU4, _, hvU4⟩
          apply (SemWPH.of_semWP (wp_ltW (by omega) (by omega))).step; intro wMore _ _ _ ⟨_, hwMore, _, hvMore⟩
          apply (SemWPH.of_semWP (wp_addKW (by omega))).step; intro wNextA0 _ _ _ ⟨_, hwNextA0, _, hvNextA0⟩
          apply (SemWPH.of_semWP (wp_constW 4#64)).step; intro wSelf _ _ _ ⟨_, hwSelf, _, hvSelf⟩
          refine wph_withGuard_bind (by omega) (fun g' _ _ _ _ => ?_)
          refine (wph_callNextW (by omega) (by omega) (by omega) (by sem_wph_carry_bounds)).weaken fun rC _ _ _ ⟨_, _, hCallT, _⟩ => ?_
          refine SemWPH.pure ⟨fun k hk hlt hPr => ?_, fun hlt4 => ?_⟩
          · have hE0 : V wU0.id = la.nodeIdx := by rw [hvU0, hva0, h0]; rfl
            have hEL : V wLim.id = la.limitIdx := by rw [hvLim, hva0, h0]; rfl
            have hEGB : V wGB.id = ctx.gramBase := by rw [hvGB, hva1, h1]; rfl
            have hENB : V wNB.id = ctx.nodeBase := by rw [hvNB, hva1, h1]; rfl
            have hENR : V wNR.id = ctx.numRules := by rw [hvNR, hva1, h1]; rfl
            have hAdd : ∀ c : Nat, c < 4 → (la.nodeIdx + BitVec.ofNat 64 c).toNat = la.nodeIdx.toNat + c := by
              intro c hc; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
            rcases k with _ | _ | _ | _ | k
            · have := hS0 rfl (by rw [hE0, hEL]; omega) (by rw [hE0, hENB]; simpa only [Nat.add_zero] using hPr)
              simpa only [hE0, hEGB, hENB, hENR, Nat.add_zero] using this
            · have := hS1 rfl (by rw [hvU1, hE0, hEL, hAdd 1 (by decide)]; exact hlt)
                (by rw [hvU1, hE0, hENB, hAdd 1 (by decide)]; exact hPr)
              simpa only [hvU1, hE0, hEGB, hENB, hENR, hAdd 1 (by decide)] using this
            · have := hS2 rfl (by rw [hvU2, hE0, hEL, hAdd 2 (by decide)]; exact hlt)
                (by rw [hvU2, hE0, hENB, hAdd 2 (by decide)]; exact hPr)
              simpa only [hvU2, hE0, hEGB, hENB, hENR, hAdd 2 (by decide)] using this
            · have := hS3 rfl (by rw [hvU3, hE0, hEL, hAdd 3 (by decide)]; exact hlt)
                (by rw [hvU3, hE0, hENB, hAdd 3 (by decide)]; exact hPr)
              simpa only [hvU3, hE0, hEGB, hENB, hENR, hAdd 3 (by decide)] using this
            · omega
          · have hE0 : V wU0.id = la.nodeIdx := by rw [hvU0, hva0, h0]; rfl
            have hEL : V wLim.id = la.limitIdx := by rw [hvLim, hva0, h0]; rfl
            have hAdd4 : (la.nodeIdx + 4#64).toNat = la.nodeIdx.toNat + 4 := by
              rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 by decide, Nat.mod_eq_of_lt (by omega)]
            have hMT : (true && (V wMore.id).getLsbD 0) = true := by
              rw [Bool.true_and, hvMore, maskOf_getLsbD_zero, hvU4, hE0, hEL, hAdd4]; exact decide_eq_true hlt4
            obtain ⟨fIn, fOut, hsub⟩ := hCallT hMT
            rw [hvSelf, hvNextA0, hva0, hva1, h0, h1] at hsub
            exact ⟨fIn, V rC.id, fOut, hsub⟩)
      -- Advance the prefix invariant by up to 4 nodes (`u0, u0+1, u0+2, u0+3`):
      have hUpTo4 : ∀ c < min (la.nodeIdx.toNat + 4) la.limitIdx.toNat,
          LcrsNodeLocallySound heap ctx.gramBase.toNat ctx.inputBase.toNat
            ctx.nodeBase.toNat ctx.numRules.toNat la.inputLen.toNat c := by
        intro c
        induction c using Nat.strongRecOn with
        | ind c ihc =>
          intro hc
          by_cases hbase : c < la.nodeIdx.toNat
          · exact hBase c hbase
          · have hk : c - la.nodeIdx.toNat < 4 := by omega
            have heq : la.nodeIdx.toNat + (c - la.nodeIdx.toNat) = c := by omega
            have hPr : ∀ d < la.nodeIdx.toNat + (c - la.nodeIdx.toNat),
                let cw0 := (heap (BitVec.ofNat 64 (ctx.nodeBase.toNat + d))).1
                let csp := LcrsNodeSpan.unpack cw0
                LcrsNodeSpan.padOk cw0 ∧ csp.startPos.toNat ≤ csp.endPos.toNat ∧ csp.endPos.toNat ≤ la.inputLen.toNat := by
              intro d hd
              have hdS := ihc d (by omega) (by omega)
              exact ⟨hdS.1, hdS.2.1, hdS.2.2.1⟩
            simpa only [heq] using hspec.1 (c - la.nodeIdx.toNat) hk (by omega) hPr
      by_cases h4lt : la.nodeIdx.toNat + 4 < la.limitIdx.toNat
      · obtain ⟨fIn, rv, fOut, hsub⟩ := hspec.2 h4lt
        obtain ⟨hpad4, hUnp4⟩ := lcrsLoopArg_add4 rec.arg0 hpad h4lt
        have hAdd4 : (la.nodeIdx + 4#64).toNat = la.nodeIdx.toNat + 4 := by
          rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 by decide, Nat.mod_eq_of_lt (by omega)]
        have hres := ih (la.limitIdx.toNat - (la.nodeIdx.toNat + 4)) (by omega)
          ⟨4#64, rec.arg0 + 4#64, rec.arg1, fIn, rv, fOut, 0#64, []⟩
          hsub rfl rfl hpad4
          (by dsimp only; rw [hUnp4]; dsimp only; rw [hAdd4]; intro c hc; exact hUpTo4 c (by omega))
          (by dsimp only; rw [hUnp4]; dsimp only; rw [hAdd4]; exact Nat.le_refl _)
        dsimp only at hres
        rw [hUnp4] at hres; exact hres
      · intro u hu
        exact hUpTo4 u (by omega)

/-- Helper: XOR of non-overlapping shifted fields in `lcrsRootProg` unpacks to `LcrsLoopArg` / `LcrsLoopCtx`. -/
private theorem lcrsRoot_pack_loopArg (u lim il : BitVec 64)
    (hu : u.toNat < 2 ^ 18) (hlim : lim.toNat < 2 ^ 18) (hil : il.toNat < 2 ^ 16) :
    let w := (u ^^^ (lim <<< 18)) ^^^ (il <<< 36)
    LcrsLoopArg.padOk w ∧ LcrsLoopArg.unpack w = { nodeIdx := u, limitIdx := lim, inputLen := il } := by
  have hdisj : ∀ a b : BitVec 64, (∀ i < 64, (a.getLsbD i && b.getLsbD i) = false) → a ^^^ b = a ||| b := by
    intro a b h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' := h i hi; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  have hltBit : ∀ (x : BitVec 64) (w : Nat), x.toNat < 2 ^ w → ∀ j ≥ w, x.getLsbD j = false := by
    intro x w hx j hj
    have hpow : x.toNat < 2 ^ j := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj)
    simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hpow]
  have h1 : u ^^^ (lim <<< 18) = u ||| (lim <<< 18) := by
    apply hdisj; intro i hi
    by_cases h18 : i < 18
    · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, h18, Bool.not_true, Bool.false_and, Bool.and_false]
    · simp only [hltBit u 18 hu i (by omega), Bool.false_and]
  have h2 : (u ||| (lim <<< 18)) ^^^ (il <<< 36) = (u ||| (lim <<< 18)) ||| (il <<< 36) := by
    apply hdisj; intro i hi
    by_cases h36 : i < 36
    · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, h36, Bool.not_true, Bool.false_and, Bool.and_false]
    · have ha : u.getLsbD i = false := hltBit u 18 hu i (by omega)
      have hb : (lim <<< 18).getLsbD i = false := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, show ¬ (i < 18) by omega,
          decide_false, Bool.not_false, hltBit lim 18 hlim (i - 18) (by omega)]
      simp only [BitVec.getLsbD_or, ha, hb, Bool.or_false, Bool.false_and]
  have hpack : LcrsLoopArg.pack { nodeIdx := u, limitIdx := lim, inputLen := il } =
      (u ^^^ (lim <<< 18)) ^^^ (il <<< 36) := by
    rw [h1, h2]
    unfold LcrsLoopArg.pack placeField64
    simp only [↓reduceIte, show (18 : Nat) ≠ 64 by decide, show (18 : Nat) ≠ 0 by decide,
      show (36 : Nat) ≠ 0 by decide,
      and_bitMask64_of_lt (by decide) hu, and_bitMask64_of_lt (by decide) hlim,
      and_bitMask64_of_lt (by decide) hil]
  rw [← hpack]
  exact ⟨LcrsLoopArg.padOk_pack _, LcrsLoopArg.unpack_pack _ ⟨⟨hu, hlim⟩, hil⟩⟩

private theorem lcrsRoot_pack_loopCtx (gb ib nb nr : BitVec 64)
    (hgb : gb.toNat < 2 ^ 16) (hib : ib.toNat < 2 ^ 16) (hnb : nb.toNat < 2 ^ 16) (hnr : nr.toNat < 2 ^ 16) :
    LcrsLoopCtx.unpack ((gb ^^^ (ib <<< 16)) ^^^ ((nb <<< 32) ^^^ (nr <<< 48))) =
      { gramBase := gb, inputBase := ib, nodeBase := nb, numRules := nr } := by
  have hdisj : ∀ a b : BitVec 64, (∀ i < 64, (a.getLsbD i && b.getLsbD i) = false) → a ^^^ b = a ||| b := by
    intro a b h; apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' := h i hi; simp only [BitVec.getLsbD_xor, BitVec.getLsbD_or]
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  have hltBit : ∀ (x : BitVec 64), x.toNat < 2 ^ 16 → ∀ j ≥ 16, x.getLsbD j = false := by
    intro x hx j hj
    have hpow : x.toNat < 2 ^ j := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hj)
    simp [BitVec.getLsbD, Nat.testBit_lt_two_pow hpow]
  have h01 : gb ^^^ (ib <<< 16) = gb ||| (ib <<< 16) := by
    apply hdisj; intro i hi
    by_cases h16 : i < 16
    · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, h16, Bool.not_true, Bool.false_and, Bool.and_false]
    · simp only [hltBit gb hgb i (by omega), Bool.false_and]
  have h23 : (nb <<< 32) ^^^ (nr <<< 48) = (nb <<< 32) ||| (nr <<< 48) := by
    apply hdisj; intro i hi
    by_cases h48 : i < 48
    · simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, h48, Bool.not_true, Bool.false_and, Bool.and_false]
    · have hnb' : (nb <<< 32).getLsbD i = false := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, show ¬ (i < 32) by omega,
          decide_false, Bool.not_false, hltBit nb hnb (i - 32) (by omega)]
      simp only [hnb', Bool.false_and]
  have hall : (gb ||| (ib <<< 16)) ^^^ ((nb <<< 32) ||| (nr <<< 48)) =
      (gb ||| (ib <<< 16)) ||| ((nb <<< 32) ||| (nr <<< 48)) := by
    apply hdisj; intro i hi
    by_cases h32 : i < 32
    · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, h32,
        show i < 48 by omega, Bool.not_true, Bool.false_and, Bool.or_false, Bool.and_false]
    · have ha : gb.getLsbD i = false := hltBit gb hgb i (by omega)
      have hb : (ib <<< 16).getLsbD i = false := by
        simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, show ¬ (i < 16) by omega,
          decide_false, Bool.not_false, hltBit ib hib (i - 16) (by omega)]
      simp only [BitVec.getLsbD_or, ha, hb, Bool.or_false, Bool.false_and]
  have hpack : LcrsLoopCtx.pack { gramBase := gb, inputBase := ib, nodeBase := nb, numRules := nr } =
      (gb ^^^ (ib <<< 16)) ^^^ ((nb <<< 32) ^^^ (nr <<< 48)) := by
    rw [h01, h23, hall]
    unfold LcrsLoopCtx.pack placeField64
    simp only [↓reduceIte, show (16 : Nat) ≠ 64 by decide, show (16 : Nat) ≠ 0 by decide,
      show (32 : Nat) ≠ 0 by decide, show (48 : Nat) ≠ 0 by decide,
      and_bitMask64_of_lt (by decide) hgb, and_bitMask64_of_lt (by decide) hib,
      and_bitMask64_of_lt (by decide) hnb, and_bitMask64_of_lt (by decide) hnr, BitVec.or_assoc]
  rw [← hpack]
  exact LcrsLoopCtx.unpack_pack _ ⟨⟨⟨hgb, hib⟩, hnb⟩, hnr⟩

set_option maxHeartbeats 600000 in
/-- **Main Theorem 2 (`lcrsCfgBook_sound`, `#assert_std_axioms`):**
Any accepted `BookSem lcrsCfgSemBook heap sponge rec` root (`region = 0`, `status = 0`) certifies:
1. The input bytes `inputBytesOfHeap heap inputBase inputLen` belong to `InCfgLang rules startSym
   inputBytes`, for the rules `cfgRulesOfHeap heap gramBase numRules`;
2. The settled 256-bit root at `(heap rec.ret, heap (rec.ret ^^^ 1))` is the `sponge` hash of the cells at
   some `inPtr` and `gramPtr`.

`inPtr` and `gramPtr` are only said to exist. That those cells hold the digests of these bytes and rules is
the contract of the chain regions `lcrs_verify_input` and `lcrs_verify_gram`, which this theorem does not
state; a consumer that reads the root as a commitment to the grammar and the input needs it separately. -/
theorem lcrsCfgBook_sound
    (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (sponge : List (BitVec 64) → Prop)
    (rec : SRec)
    (hsem : BookSem lcrsCfgSemBook heap sponge rec)
    (hreg : rec.region = 0#64)
    (hok : rec.status = 0#64) :
    let m0 := LcrsMeta0.unpack rec.arg0
    let m1 := LcrsMeta1.unpack rec.arg1
    let rules := cfgRulesOfHeap heap m1.gramBase.toNat m0.numRules.toNat
    let bytes := inputBytesOfHeap heap m1.inputBase.toNat m0.inputLen.toNat
    0 < m0.numRules.toNat ∧
    0 < m0.numNodes.toNat ∧
    InCfgLang rules m1.startSym.toNat bytes ∧
    ∃ inPtr gramPtr : BitVec 64, ∃ r : Reply,
      sponge ([ (heap inPtr).1, (heap inPtr).2, (heap (inPtr ^^^ 1#64)).1, (heap (inPtr ^^^ 1#64)).2,
                (heap gramPtr).1, (heap gramPtr).2, (heap (gramPtr ^^^ 1#64)).1, (heap (gramPtr ^^^ 1#64)).2 ] ++ r) ∧
      heap rec.ret = (r.getD 0 0#64, r.getD 1 0#64) ∧
      heap (rec.ret ^^^ 1#64) = (r.getD 2 0#64, r.getD 3 0#64) := by
  cases hsem with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hsrcReg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
    have hsrcEq : src = lcrsRootSrc := by
      simp only [lcrsCfgSemBook, List.mem_cons, List.not_mem_nil, or_false] at hsrc
      rw [hreg] at hsrcReg
      rcases hsrc with rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; exact absurd hsrcReg (by decide))
    subst hsrcEq
    let m0 := LcrsMeta0.unpack rec.arg0
    let m1 := LcrsMeta1.unpack rec.arg1
    let loopCtx := (m1.gramBase ^^^ (m1.inputBase <<< 16)) ^^^ ((m1.nodeBase <<< 32) ^^^ (m0.numRules <<< 48))
    let leafArg0 := (m0.numLeaves <<< 18) ^^^ (m0.inputLen <<< 36)
    let intArg0 := (m0.numLeaves ^^^ (m0.numNodes <<< 18)) ^^^ (m0.inputLen <<< 36)
    have hroot := SemWPH.of_runsC 0 "lcrs_root" 1 0 lcrsRootProg rec calls hcalls hclen rs
      hret (hst.trans hok) hfilt hlogOk
      (fun retPtr =>
        0 < m0.numRules.toNat ∧ 0 < m0.numNodes.toNat ∧ m0.numLeaves.toNat ≤ m0.numNodes.toNat ∧
        (0 < m0.numLeaves.toNat →
          ∃ fIn rv fOut, BookSem lcrsCfgSemBook heap sponge ⟨3#64, leafArg0, loopCtx, fIn, rv, fOut, 0#64, []⟩) ∧
        (m0.numLeaves.toNat < m0.numNodes.toNat →
          ∃ fIn rv fOut, BookSem lcrsCfgSemBook heap sponge ⟨4#64, intArg0, loopCtx, fIn, rv, fOut, 0#64, []⟩) ∧
        (heap (m1.nodeBase + (m0.numNodes - 1#64))).1 = m1.startSym ^^^ (m0.inputLen <<< 32) ∧
        ∃ inPtr gramPtr : BitVec 64, ∃ r : Reply,
          sponge ([ (heap inPtr).1, (heap inPtr).2, (heap (inPtr ^^^ 1#64)).1, (heap (inPtr ^^^ 1#64)).2,
                    (heap gramPtr).1, (heap gramPtr).2, (heap (gramPtr ^^^ 1#64)).1, (heap (gramPtr ^^^ 1#64)).2 ] ++ r) ∧
          heap retPtr = (r.getD 0 0#64, r.getD 1 0#64) ∧
          heap (retPtr ^^^ 1#64) = (r.getD 2 0#64, r.getD 3 0#64))
      (fun V _ h0 h1 _ => by
        dsimp only [lcrsRootProg, LcrsMeta0.unpackW, LcrsMeta1.unpackW]
        sem_wph_vcgen
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · sem_solve [m0, LcrsMeta0.unpack, show (0#64 : BitVec 64).toNat = 0 by decide]
        · sem_solve [m0, LcrsMeta0.unpack, show (0#64 : BitVec 64).toNat = 0 by decide]
        · sem_solve [m0, LcrsMeta0.unpack]
        · sem_solve [m0, m1, leafArg0, loopCtx, LcrsMeta0.unpack, LcrsMeta1.unpack,
            show (0#64 : BitVec 64).toNat = 0 by decide]
          intro hPosL
          obtain ⟨_, _, hLImpl, _⟩ := ‹_ ∧ _ ∧ (_ → ∃ fIn fOut, BookSem lcrsCfgSemBook heap sponge ⟨3#64, _, _, fIn, _, fOut, 0#64, []⟩) ∧ _›
          obtain ⟨fIn, fOut, hL⟩ := hLImpl hPosL
          exact ⟨fIn, _, fOut, hL⟩
        · sem_solve [m0, m1, intArg0, loopCtx, LcrsMeta0.unpack, LcrsMeta1.unpack]
          intro hHasI
          obtain ⟨_, _, hIImpl, _⟩ := ‹_ ∧ _ ∧ (_ → ∃ fIn fOut, BookSem lcrsCfgSemBook heap sponge ⟨4#64, _, _, fIn, _, fOut, 0#64, []⟩) ∧ _›
          obtain ⟨fIn, fOut, hI⟩ := hIImpl hHasI
          exact ⟨fIn, _, fOut, hI⟩
        · sem_solve [m0, m1, LcrsMeta0.unpack, LcrsMeta1.unpack]
        · sem_solve []
          obtain ⟨_, _, _, _, _, hsp⟩ := ‹_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ sponge (_ ++ [_, _, _, _])›
          exact ⟨_, _, _, hsp, rfl, rfl⟩)
    obtain ⟨hNrPos, hNnPos, hNlLe, hLeafCall, hIntCall, hRootSpan, hSponge⟩ := hroot
    have hWf0 := LcrsMeta0.unpack_wf rec.arg0
    have hWf1 := LcrsMeta1.unpack_wf rec.arg1
    unfold LcrsMeta0.WF at hWf0; unfold LcrsMeta1.WF at hWf1
    have hNr16 : m0.numRules.toNat < 2 ^ 16 := Nat.lt_trans hWf0.1.1.1 (by decide)
    have hCtxEq := lcrsRoot_pack_loopCtx m1.gramBase m1.inputBase m1.nodeBase m0.numRules
      hWf1.1.1.2 hWf1.1.2 hWf1.2 hNr16
    have hLeafPack : LcrsLoopArg.padOk leafArg0 ∧
        LcrsLoopArg.unpack leafArg0 = { nodeIdx := 0#64, limitIdx := m0.numLeaves, inputLen := m0.inputLen } := by
      have := lcrsRoot_pack_loopArg 0#64 m0.numLeaves m0.inputLen (by decide) hWf0.1.1.2 hWf0.2
      simpa only [BitVec.zero_xor, leafArg0] using this
    have hIntPack := lcrsRoot_pack_loopArg m0.numLeaves m0.numNodes m0.inputLen hWf0.1.1.2 hWf0.1.2 hWf0.2
    have hLeavesOk : ∀ u < m0.numLeaves.toNat,
        LcrsNodeLocallySound heap m1.gramBase.toNat m1.inputBase.toNat
          m1.nodeBase.toNat m0.numRules.toNat m0.inputLen.toNat u := by
      intro u hu
      obtain ⟨fIn, rv, fOut, hLsem⟩ := hLeafCall (by omega)
      have hres := lcrsLeafLoop_sound m0.numLeaves.toNat ⟨3#64, leafArg0, loopCtx, fIn, rv, fOut, 0#64, []⟩
        hLsem rfl rfl hLeafPack.1 (by rw [hLeafPack.2]; simp) u (by rw [hLeafPack.2]; simp) (by rw [hLeafPack.2]; exact hu)
      rw [hLeafPack.2, hCtxEq] at hres; exact hres
    have hAllOk : ∀ u < m0.numNodes.toNat,
        LcrsNodeLocallySound heap m1.gramBase.toNat m1.inputBase.toNat
          m1.nodeBase.toNat m0.numRules.toNat m0.inputLen.toNat u := by
      by_cases hHasI : m0.numLeaves.toNat < m0.numNodes.toNat
      · obtain ⟨fIn, rv, fOut, hIsem⟩ := hIntCall hHasI
        have hres := lcrsInternalLoop_sound (m0.numNodes.toNat - m0.numLeaves.toNat)
          ⟨4#64, intArg0, loopCtx, fIn, rv, fOut, 0#64, []⟩
          hIsem rfl rfl hIntPack.1
          (by rw [hIntPack.2, hCtxEq]; exact hLeavesOk)
          (by rw [hIntPack.2]; exact Nat.le_refl _)
        rw [hIntPack.2, hCtxEq] at hres; exact hres
      · intro u hu; exact hLeavesOk u (by omega)
    have hRootLang := (lcrsNodes_strong_sound hAllOk (m0.numNodes.toNat - 1) (by omega)).2.2.2
    have hSub1 : m0.numNodes - 1#64 = BitVec.ofNat 64 (m0.numNodes.toNat - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have hlt := m0.numNodes.isLt
      omega
    have hRootAddr : m1.nodeBase + (m0.numNodes - 1#64) = BitVec.ofNat 64 (m1.nodeBase.toNat + (m0.numNodes.toNat - 1)) := by
      rw [hSub1, ← bitvec_ofNat_add, ofNat_toNat_id]
    rw [hRootAddr] at hRootSpan
    have hRootPack : m1.startSym ^^^ (m0.inputLen <<< 32) =
        LcrsNodeSpan.pack { sym := m1.startSym, startPos := 0#64, endPos := m0.inputLen } := by
      have := lcrsSpan_xor_eq_pack m1.startSym 0#64 m0.inputLen hWf1.1.1.1 (by decide) hWf0.2
      simpa only [BitVec.zero_shiftLeft, BitVec.xor_zero] using this
    rw [hRootPack] at hRootSpan
    have hRootUnp : LcrsNodeSpan.unpack (heap (BitVec.ofNat 64 (m1.nodeBase.toNat + (m0.numNodes.toNat - 1)))).1 =
        { sym := m1.startSym, startPos := 0#64, endPos := m0.inputLen } := by
      rw [hRootSpan]; exact LcrsNodeSpan.unpack_pack _ ⟨⟨hWf1.1.1.1, (show (0#64 : BitVec 64).toNat < 2 ^ 16 by decide)⟩, hWf0.2⟩
    rw [hRootUnp] at hRootLang
    dsimp only at hRootLang
    have hFullSlice : sliceBytes (inputBytesOfHeap heap m1.inputBase.toNat m0.inputLen.toNat) 0 m0.inputLen.toNat =
        inputBytesOfHeap heap m1.inputBase.toNat m0.inputLen.toNat := by
      simpa only [inputBytesOfHeap_length] using sliceBytes_full (inputBytesOfHeap heap m1.inputBase.toNat m0.inputLen.toNat)
    rw [show (0#64 : BitVec 64).toNat = 0 by decide, hFullSlice] at hRootLang
    exact ⟨hNrPos, hNnPos, hRootLang, hSponge⟩

/-! ### 2.5 Negative Falsifiability Teeth on `lcrsCfgSemBook` -/

/-- **Negative Tooth (Cyclic LCRS Post-Order Node Rejected):**
An internal LCRS node `u` whose `leftId ≥ u` traps (`status ≠ 0#64`) in `lcrsInternalLoopSrc`! -/
theorem tooth_lcrs_cyclic_postorder_traps
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop)
    (u numNodes inputLen gramBase inputBase nodeBase numRules prodId leftId rightId midPos : Nat)
    (hu : u < numNodes) (hnn : numNodes < 2 ^ 18) (hil : inputLen < 2 ^ 16)
    (hgb : gramBase < 2 ^ 16) (hib : inputBase < 2 ^ 16) (hnb : nodeBase < 2 ^ 16) (hnr : numRules < 2 ^ 16)
    (hpid : prodId < 2 ^ 12) (hlid : leftId < 2 ^ 18) (hrid : rightId < 2 ^ 18) (hmid : midPos < 2 ^ 16)
    (hcyc : u ≤ leftId)
    (hLink : (heap (BitVec.ofNat 64 nodeBase + BitVec.ofNat 64 u)).2 =
      LcrsNodeLink.pack (LcrsNodeLink.mk (BitVec.ofNat 64 prodId) (BitVec.ofNat 64 leftId)
        (BitVec.ofNat 64 rightId) (BitVec.ofNat 64 midPos)))
    (fuelIn : BitVec 64) (rs : List Reply)
    (hLog : ∀ qr ∈ (evalSrc lcrsInternalLoopSrc
        (LcrsLoopArg.pack (LcrsLoopArg.mk (BitVec.ofNat 64 u) (BitVec.ofNat 64 numNodes)
          (BitVec.ofNat 64 inputLen)))
        (LcrsLoopCtx.pack (LcrsLoopCtx.mk (BitVec.ofNat 64 gramBase) (BitVec.ofNat 64 inputBase)
          (BitVec.ofNat 64 nodeBase) (BitVec.ofNat 64 numRules)))
        fuelIn [] rs).log, ReplyOk heap sponge qr) :
    (evalSrc lcrsInternalLoopSrc
      (LcrsLoopArg.pack (LcrsLoopArg.mk (BitVec.ofNat 64 u) (BitVec.ofNat 64 numNodes)
        (BitVec.ofNat 64 inputLen)))
      (LcrsLoopCtx.pack (LcrsLoopCtx.mk (BitVec.ofNat 64 gramBase) (BitVec.ofNat 64 inputBase)
        (BitVec.ofNat 64 nodeBase) (BitVec.ofNat 64 numRules)))
      fuelIn [] rs).status ≠ 0#64 := by
  intro hok
  let a0 := LcrsLoopArg.pack (LcrsLoopArg.mk (BitVec.ofNat 64 u) (BitVec.ofNat 64 numNodes)
    (BitVec.ofNat 64 inputLen))
  let a1 := LcrsLoopCtx.pack (LcrsLoopCtx.mk (BitVec.ofNat 64 gramBase) (BitVec.ofNat 64 inputBase)
    (BitVec.ofNat 64 nodeBase) (BitVec.ofNat 64 numRules))
  have hUnpA : LcrsLoopArg.unpack a0 = LcrsLoopArg.mk (BitVec.ofNat 64 u) (BitVec.ofNat 64 numNodes)
      (BitVec.ofNat 64 inputLen) :=
    LcrsLoopArg.unpack_pack _ ⟨⟨by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : u < 2 ^ 64)]; omega,
      by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : numNodes < 2 ^ 64), hnn]⟩,
      by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inputLen < 2 ^ 64), hil]⟩
  have hUnpC : LcrsLoopCtx.unpack a1 = LcrsLoopCtx.mk (BitVec.ofNat 64 gramBase) (BitVec.ofNat 64 inputBase)
      (BitVec.ofNat 64 nodeBase) (BitVec.ofNat 64 numRules) :=
    LcrsLoopCtx.unpack_pack _ ⟨⟨⟨by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : gramBase < 2 ^ 64), hgb],
      by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inputBase < 2 ^ 64), hib]⟩,
      by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : nodeBase < 2 ^ 64), hnb]⟩,
      by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : numRules < 2 ^ 64), hnr]⟩
  have hUnpL : LcrsNodeLink.unpack (heap (BitVec.ofNat 64 nodeBase + BitVec.ofNat 64 u)).2 =
      LcrsNodeLink.mk (BitVec.ofNat 64 prodId) (BitVec.ofNat 64 leftId)
        (BitVec.ofNat 64 rightId) (BitVec.ofNat 64 midPos) := by
    rw [hLink]
    exact LcrsNodeLink.unpack_pack _ ⟨⟨⟨by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : prodId < 2 ^ 64), hpid],
      by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : leftId < 2 ^ 64), hlid]⟩,
      by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rightId < 2 ^ 64), hrid]⟩,
      by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : midPos < 2 ^ 64), hmid]⟩
  have hLt := SemWPH.of_evalSrc 4 "lcrs_internal_loop" 1 lcrsInternalLoopProg a0 a1 fuelIn rs hok hLog
    (fun _ => leftId < u)
    (fun V _ h0 h1 => by
      dsimp only [lcrsInternalLoopProg, LcrsLoopArg.unpackW, LcrsLoopCtx.unpackW]
      apply (SemWPH.of_semWP (wp_arg0W .u64 (by omega))).step; intro wA0 _ _ _ ⟨_, _, _, ha0, hva0⟩
      apply (SemWPH.of_semWP (wp_arg1W .u64 (by omega))).step; intro wA1 _ _ _ ⟨_, _, _, ha1, hva1⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wU0 _ _ _ ⟨_, hwU0, _, hvU0⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wLim _ _ _ ⟨_, hwLim, _, hvLim⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro _ _ _ _ ⟨_, _, _, _⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_requireZeroFieldW (by omega) (by decide))).step; intro _ _ _ _ ⟨_, _, _⟩
      rw [sem_pure_bind]; dsimp only
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wGB _ _ _ ⟨_, hwGB, _, hvGB⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro _ _ _ _ ⟨_, _, _, _⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wNB _ _ _ ⟨_, hwNB, _, hvNB⟩
      rw [sem_bind_assoc]
      apply (SemWPH.of_semWP (wp_extractFieldW (by omega) (by decide))).step; intro wNR nSlot esSlot _ ⟨_, hwNR, _, hvNR⟩
      rw [sem_pure_bind]; dsimp only
      have hSlot0 : SemWPH heap sponge (fun _ => True) V ⟨2⟩ true nSlot esSlot
          (checkLcrsInternalSlotW wU0 wLim wGB wNB wNR) (fun _ n' _ => n' ≥ 0 ∧ leftId < u) := by
        dsimp only [checkLcrsInternalSlotW, LcrsNodeLink.unpackW, CfgRuleWord.unpackW]
        sem_wph_vcgen
        have hEu : V wU0.id = BitVec.ofNat 64 u := by
          have := congrArg LcrsLoopArg.nodeIdx hUnpA; rw [hvU0, hva0, h0]; simpa [LcrsLoopArg.unpack] using this
        have hElim : V wLim.id = BitVec.ofNat 64 numNodes := by
          have := congrArg LcrsLoopArg.limitIdx hUnpA; rw [hvLim, hva0, h0]; simpa [LcrsLoopArg.unpack] using this
        have hEnb : V wNB.id = BitVec.ofNat 64 nodeBase := by
          have := congrArg LcrsLoopCtx.nodeBase hUnpC; rw [hvNB, hva1, h1]; simpa [LcrsLoopCtx.unpack] using this
        have hInB : (V wU0.id).toNat < (V wLim.id).toNat := by
          rw [hEu, hElim, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hu
        have hLeftEq : extractField64 12 18 (heap (BitVec.ofNat 64 nodeBase + BitVec.ofNat 64 u)).2 =
            BitVec.ofNat 64 leftId := by
          have := congrArg LcrsNodeLink.leftId hUnpL; simpa [LcrsNodeLink.unpack] using this
        have hltBv : (BitVec.ofNat 64 leftId).toNat < (BitVec.ofNat 64 u).toNat := by
          have hDec : decide ((V wU0.id).toNat < (V wLim.id).toNat) = true := decide_eq_true hInB
          clear hLink hUnpA hUnpC hUnpL hLog hok
          sem_solve []
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : leftId < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : u < 2 ^ 64)] at hltBv
        exact ⟨Nat.zero_le _, hltBv⟩
      refine hSlot0.step fun _ _ _ _ ⟨_, hRes⟩ =>
        ⟨fun _ _ _ _ _ _ _ => hRes⟩)
  omega

/-- **Negative Tooth 2 (Malformed Grammar Parse Unprovable):**
If grammar `G` only accepts `'a'` (`97`), the string `"b"` (`[98]`) is NOT in `InCfgLang G 0`,
so no accepted `BookSem lcrsCfgSemBook` run can certify `"b"` under `G`! -/
theorem tooth_lcrs_malformed_parse_unprovable :
    ¬ InCfgLang [.termByte 0 97 97] 0 [UInt8.ofNat 98] := by
  intro h
  generalize hs : [UInt8.ofNat 98] = s at h
  cases h with
  | termByte hmem hlo hhi =>
    simp only [List.mem_singleton] at hmem
    cases hmem
    injection hs with hb
    subst hb
    simp at hhi
  | eps hmem => simp at hmem
  | bin hmem _ _ => simp at hmem

end LcrsCfg

/-! ============================================================================================
## PART 3: `SemDsl` Cold-Arm Branch Outliner Showcase (`inlineBranchBook` vs `outlinedBranchBook`)
============================================================================================ -/

section ColdArmOutliner

/-- Heavy 8-round ARX nonlinear mixing function (pure Lean specification for the cold arm). -/
def coldMixStep (acc val : BitVec 64) : BitVec 64 :=
  let s1 := (acc + val).rotateRight 13 ^^^ 0x9E3779B97F4A7C15#64
  let s2 := (s1 + (val <<< 3)).rotateRight 29 ^^^ (acc + 0xBF58476D1CE4E5B9#64)
  let s3 := (s2 + s1).rotateRight 17 ^^^ (val + 0x94D049BB133111EB#64)
  let s4 := (s3 + s2).rotateRight 31 ^^^ s1
  s4 + s3

/-- Hot-path pure specification (`tag = 0`): cheap 1-row `acc + (val ^ 1)`. -/
def hotStepSpec (acc val : BitVec 64) : BitVec 64 :=
  acc + (val ^^^ 1#64)

/-- Heavy cold-arm `SemM` body (~14 `WordAndRow`s + 2 `consReadW` arena ports):
reads 2 auxiliary arena words at `auxPtr` and applies `coldMixStep` twice. -/
def heavyColdArmBody : SemM (W .u64) := do
  let acc ← arg0W
  let packed ← arg1W -- `val` in low 32 bits, `auxPtr` in high 32 bits
  let mask32 ← constW 0xFFFFFFFF#64
  let val ← (packed &&w mask32)
  let auxPtr ← shrW packed 32
  let (k0, k1) ← consReadW auxPtr.toConsPtr
  let aux1 ← addKW auxPtr 1#64
  let (k2, k3) ← consReadW aux1.toConsPtr
  let v0 ← (val ^w k0)
  let v1 ← (v0 +w k1)
  -- Round 1 (`coldMixStep acc v1`):
  let a1 ← (acc +w v1)
  let r1 ← rotr64W a1 13
  let c1 ← constW 0x9E3779B97F4A7C15#64
  let s1 ← (r1 ^w c1)
  let vsh ← shlW v1 3
  let a2 ← (s1 +w vsh)
  let r2 ← rotr64W a2 29
  let c2 ← constW 0xBF58476D1CE4E5B9#64
  let a2b ← (acc +w c2)
  let s2 ← (r2 ^w a2b)
  let a3 ← (s2 +w s1)
  let r3 ← rotr64W a3 17
  let c3 ← constW 0x94D049BB133111EB#64
  let a3b ← (v1 +w c3)
  let s3 ← (r3 ^w a3b)
  let a4 ← (s3 +w s2)
  let r4 ← rotr64W a4 31
  let s4 ← (r4 ^w s1)
  let m1 ← (s4 +w s3)
  -- Round 2 mixing with `(k2, k3)`:
  let m2 ← (m1 +w k2)
  let m3 ← rotr64W m2 19
  m3 +w k3

/-- Pure specification of `heavyColdArmBody` on `(acc, packed)` and `heap`. -/
def heavyColdArmSpec (heap : BitVec 64 → BitVec 64 × BitVec 64) (acc packed : BitVec 64) : BitVec 64 :=
  let val := lo32 packed
  let auxPtr := hi32 packed
  let (k0, k1) := heap auxPtr
  let (k2, k3) := heap (auxPtr + 1#64)
  let v1 := (val ^^^ k0) + k1
  let m1 := coldMixStep acc v1
  (m1 + k2).rotateRight 19 + k3

/-- **Inline Branch Book (`inlineBranchBook`)**: uses plain `sem_if` inside the hot loop,
committing ALL `heavyColdArmBody` `WordAndRow`s and `2` arena ports across EVERY lane `0 .. N-1`
even when the cold arm is taken `0` times! -/
def inlineBranchLoopProg : SemM (W .u64) := do
  let idx ← arg0W
  let nCount ← arg1W
  let acc ← carryInW 0
  let (tag, packed) ← consReadW idx.toConsPtr
  let z ← constW 0#64
  let isHot ← (tag === z)
  let nextAcc ← sem_if isHot then do
      let mask32 ← constW 0xFFFFFFFF#64
      let val ← (packed &&w mask32)
      let one ← constW 1#64
      let v1 ← (val ^w one)
      acc +w v1
    else do
      let mask32 ← constW 0xFFFFFFFF#64
      let val ← (packed &&w mask32)
      let auxPtr ← shrW packed 32
      let (k0, k1) ← consReadW auxPtr.toConsPtr
      let aux1 ← addKW auxPtr 1#64
      let (k2, k3) ← consReadW aux1.toConsPtr
      let v0 ← (val ^w k0)
      let v1 ← (v0 +w k1)
      let a1 ← (acc +w v1)
      let r1 ← rotr64W a1 13
      let c1 ← constW 0x9E3779B97F4A7C15#64
      let s1 ← (r1 ^w c1)
      let vsh ← shlW v1 3
      let a2 ← (s1 +w vsh)
      let r2 ← rotr64W a2 29
      let c2 ← constW 0xBF58476D1CE4E5B9#64
      let a2b ← (acc +w c2)
      let s2 ← (r2 ^w a2b)
      let a3 ← (s2 +w s1)
      let r3 ← rotr64W a3 17
      let c3 ← constW 0x94D049BB133111EB#64
      let a3b ← (v1 +w c3)
      let s3 ← (r3 ^w a3b)
      let a4 ← (s3 +w s2)
      let r4 ← rotr64W a4 31
      let s4 ← (r4 ^w s1)
      let m1 ← (s4 +w s3)
      let m2 ← (m1 +w k2)
      let m3 ← rotr64W m2 19
      m3 +w k3
  let nextIdx ← addKW idx 1#64
  let more ← (nextIdx <w nCount)
  let selfId ← constW 1#64
  let recRet ← withGuard more (callNextW selfId nextIdx nCount [nextAcc])
  muxW more recRet nextAcc

def inlineBranchRootProg : SemM (W .u64) := do
  let nCount ← arg0W
  let initAcc ← arg1W
  let z ← constW 0#64
  requireLtW z nCount
  let loopId ← constW 1#64
  callW loopId z nCount [initAcc]

def inlineBranchBook : SemBook :=
  (SemBookBuilder.empty "branch_inline")
    |>.addRegion "branch_inline_root" 1 inlineBranchRootProg |>.1
    |>.addRegion "branch_inline_loop" 1 inlineBranchLoopProg 1 |>.1
    |>.toSemBook

/-- **Outlined Cold-Arm Branch Book (`outlinedBranchBook`)**: built via `SemBookBuilder` +
`sem_outline_arm`, factoring `heavyColdArmBody` into Region `2` (`ncarry = 0`, width 8).
When the cold arm is taken `0` times, Region `2` has `0` activations and commits **`0` bits**!
When taken rarely (e.g. `2 / 256` lanes), Region `2` commits only `2` lanes while Region `1`
stays narrow across all `256` lanes! -/
def coldMixArm : OutlinedArm :=
  { regionId := 2, name := "branch_cold_mix", cost := 1, ncarry := 0, body := heavyColdArmBody }

def outlinedBranchLoopProg : SemM (W .u64) := do
  let idx ← arg0W
  let nCount ← arg1W
  let acc ← carryInW 0
  let (tag, packed) ← consReadW idx.toConsPtr
  let z ← constW 0#64
  let isHot ← (tag === z)
  let nextAcc ← sem_if isHot then do
      let mask32 ← constW 0xFFFFFFFF#64
      let val ← (packed &&w mask32)
      let one ← constW 1#64
      let v1 ← (val ^w one)
      acc +w v1
    else
      sem_outline_arm coldMixArm (acc, packed)
  let nextIdx ← addKW idx 1#64
  let more ← (nextIdx <w nCount)
  let selfId ← constW 1#64
  let recRet ← withGuard more (callNextW selfId nextIdx nCount [nextAcc])
  muxW more recRet nextAcc

def outlinedBranchBook : SemBook :=
  (SemBookBuilder.empty "branch_outlined")
    |>.addRegion "branch_outlined_root" 1 inlineBranchRootProg |>.1
    |>.addRegion "branch_outlined_loop" 1 outlinedBranchLoopProg 1 |>.1
    |>.addOutlinedArm coldMixArm
    |>.toSemBook

/-- Pure functional reference fold of the hot/cold branch loop. -/
def branchLoopRef (heap : BitVec 64 → BitVec 64 × BitVec 64) : Nat → Nat → BitVec 64 → BitVec 64
  | 0, _, acc => acc
  | steps + 1, idx, acc =>
    let (tag, packed) := heap (BitVec.ofNat 64 idx)
    let nextAcc := if tag = 0#64 then hotStepSpec acc (lo32 packed) else heavyColdArmSpec heap acc packed
    branchLoopRef heap steps (idx + 1) nextAcc

/-- Callee soundness of `coldMixArm` discharged via `sem_wph_vcgen` + `bookSem_outlined_arm_sound`. -/
theorem coldMixArm_bookSem_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} (rec : SRec)
    (hsem : BookSem outlinedBranchBook heap sponge rec)
    (hreg : rec.region = BitVec.ofNat 64 coldMixArm.regionId)
    (hok : rec.status = 0#64) :
    rec.ret = heavyColdArmSpec heap rec.arg0 rec.arg1 := by
  refine bookSem_outlined_arm_sound outlinedBranchBook heap sponge coldMixArm ?_
    (fun a0 a1 _ ret => ret = heavyColdArmSpec heap a0 a1) ?_ rec hsem hreg hok
  · intro src hsrc hrid
    simp only [outlinedBranchBook, SemBookBuilder.empty, SemBookBuilder.addRegion,
      SemBookBuilder.addOutlinedArm, SemBookBuilder.toSemBook, List.nil_append, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false] at hsrc
    rcases hsrc with rfl | rfl | rfl
    · exact absurd hrid (by decide)
    · exact absurd hrid (by decide)
    · rfl
  · intro a0 a1 fuelIn cs rs hcs hst hlog
    have hcsNil : cs = [] := List.eq_nil_of_length_eq_zero hcs
    subst hcsNil
    exact SemWPH.of_evalSrc 2 "branch_cold_mix" 1 heavyColdArmBody a0 a1 fuelIn rs hst hlog
      (fun ret => ret = heavyColdArmSpec heap a0 a1)
      (fun V _ h0 h1 => by
        dsimp only [heavyColdArmBody]
        sem_wph_vcgen
        simp_all [heavyColdArmSpec, coldMixStep, lo32, hi32])

/-- Soundness of the outlined hot/cold loop (`outlinedBranchBook` Region `1`) using
`wph_outlineCallW` + `coldMixArm_bookSem_sound` (`#assert_std_axioms`)! -/
theorem outlinedBranchLoop_sound {heap : BitVec 64 → BitVec 64 × BitVec 64}
    {sponge : List (BitVec 64) → Prop} :
    ∀ (rem : Nat) (rec : SRec),
      BookSem outlinedBranchBook heap sponge rec →
      rec.region = 1#64 → rec.status = 0#64 →
      rec.arg0.toNat < rec.arg1.toNat → rec.arg1.toNat < 2 ^ 32 →
      rec.arg1.toNat - rec.arg0.toNat ≤ rem →
      rec.ret = branchLoopRef heap (rec.arg1.toNat - rec.arg0.toNat) rec.arg0.toNat (rec.carry.getD 0 0#64) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro rec hsem hreg hok hlt hbound hrem
    cases hsem with
    | mk _ calls hruns hcalls =>
      obtain ⟨src, hsrc, hsrcReg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
      have hsrcEq : src = SemM.regionC 1 "branch_outlined_loop" 1 1 outlinedBranchLoopProg := by
        simp only [outlinedBranchBook, SemBookBuilder.empty, SemBookBuilder.addRegion,
          SemBookBuilder.addOutlinedArm, SemBookBuilder.toSemBook, List.nil_append, List.cons_append,
          List.mem_cons, List.not_mem_nil, or_false] at hsrc
        rw [hreg] at hsrcReg
        rcases hsrc with rfl | rfl | rfl
        · exact absurd hsrcReg (by decide)
        · rfl
        · exact absurd hsrcReg (by decide)
      subst hsrcEq
      let acc := rec.carry.getD 0 0#64
      let cell := heap rec.arg0
      let nextAcc := if cell.1 = 0#64 then hotStepSpec acc (lo32 cell.2) else heavyColdArmSpec heap acc cell.2
      have hstep := SemWPH.of_runsC 1 "branch_outlined_loop" 1 1 outlinedBranchLoopProg rec calls hcalls
        hclen rs hret (hst.trans hok) hfilt hlogOk
        (fun retVal =>
          (rec.arg0.toNat + 1 < rec.arg1.toNat →
            ∃ fIn fOut, BookSem outlinedBranchBook heap sponge
              ⟨1#64, rec.arg0 + 1#64, rec.arg1, fIn, retVal, fOut, 0#64, [nextAcc]⟩) ∧
          (rec.arg0.toNat + 1 = rec.arg1.toNat → retVal = nextAcc))
        (fun V _ h0 h1 hc => by
          have hc0 := hc 0 (by decide)
          dsimp only [outlinedBranchLoopProg]
          sem_wph_vcgen
          have hAdd1 : (rec.arg0 + 1#64).toNat = rec.arg0.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
          refine ⟨fun hMore => ?_, fun hLast => ?_⟩
          · have hMT : decide ((rec.arg0 + 1#64).toNat < rec.arg1.toNat) = true := by
              rw [hAdd1]; exact decide_eq_true hMore
            by_cases htag : (heap rec.arg0).1 = 0#64
            · have hT : decide ((heap rec.arg0).1 = 0#64) = true := decide_eq_true htag
              sem_solve [nextAcc, cell, acc, hotStepSpec, lo32]
            · have hF : decide ((heap rec.arg0).1 = 0#64) = false := decide_eq_false htag
              sem_solve [nextAcc, cell, acc, hotStepSpec, lo32]
              obtain ⟨_, _, ⟨fIn, fOut, hColdSem⟩, _⟩ := ‹_ ∧ _ ∧ (∃ fIn fOut, BookSem outlinedBranchBook heap sponge ⟨BitVec.ofNat 64 coldMixArm.regionId, _, _, fIn, _, fOut, 0#64, []⟩) ∧ _›
              have hEq := coldMixArm_bookSem_sound _ hColdSem rfl rfl
              dsimp only at hEq
              obtain ⟨_, _, ⟨fIn2, fOut2, hRecSem⟩, _⟩ := ‹_ ∧ _ ∧ (∃ fIn fOut, BookSem outlinedBranchBook heap sponge ⟨1#64, _, _, fIn, _, fOut, 0#64, [_]⟩) ∧ _›
              rw [hEq] at hRecSem
              exact ⟨fIn2, fOut2, hRecSem⟩
          · have hMF : decide ((rec.arg0 + 1#64).toNat < rec.arg1.toNat) = false := by
              rw [hAdd1]; exact decide_eq_false (by omega)
            by_cases htag : (heap rec.arg0).1 = 0#64
            · have hT : decide ((heap rec.arg0).1 = 0#64) = true := decide_eq_true htag
              sem_solve [nextAcc, cell, acc, hotStepSpec, lo32]
            · have hF : decide ((heap rec.arg0).1 = 0#64) = false := decide_eq_false htag
              sem_solve [nextAcc, cell, acc, hotStepSpec, lo32]
              obtain ⟨_, _, ⟨fIn, fOut, hColdSem⟩, _⟩ := ‹_ ∧ _ ∧ (∃ fIn fOut, BookSem outlinedBranchBook heap sponge ⟨BitVec.ofNat 64 coldMixArm.regionId, _, _, fIn, _, fOut, 0#64, []⟩) ∧ _›
              exact coldMixArm_bookSem_sound _ hColdSem rfl rfl)
      have hSub : rec.arg1.toNat - rec.arg0.toNat = (rec.arg1.toNat - (rec.arg0.toNat + 1)) + 1 := by omega
      rw [hSub, branchLoopRef]
      rw [ofNat_toNat_id]
      change rec.ret = branchLoopRef heap (rec.arg1.toNat - (rec.arg0.toNat + 1)) (rec.arg0.toNat + 1) nextAcc
      by_cases hMore : rec.arg0.toNat + 1 < rec.arg1.toNat
      · obtain ⟨fIn, fOut, hSubSem⟩ := hstep.1 hMore
        have hAdd1 : (rec.arg0 + 1#64).toNat = rec.arg0.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 by decide, Nat.mod_eq_of_lt (by omega)]
        have hrec := ih (rec.arg1.toNat - (rec.arg0.toNat + 1)) (by omega)
          ⟨1#64, rec.arg0 + 1#64, rec.arg1, fIn, rec.ret, fOut, 0#64, [nextAcc]⟩
          hSubSem rfl rfl (by rw [hAdd1]; exact hMore) hbound (by rw [hAdd1]; exact Nat.le_refl _)
        rw [hAdd1] at hrec; exact hrec
      · have hEqLast : rec.arg0.toNat + 1 = rec.arg1.toNat := by omega
        have hZero : rec.arg1.toNat - (rec.arg0.toNat + 1) = 0 := by omega
        rw [hZero, branchLoopRef]
        exact hstep.2 hEqLast

/-- **End-to-End Outliner Soundness (`outlinedBranchBook_sound`, `#assert_std_axioms`):**
Every accepted `outlinedBranchBook` root computes the exact reference fold `branchLoopRef`! -/
theorem outlinedBranchBook_sound
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (sponge : List (BitVec 64) → Prop) (rec : SRec)
    (hsem : BookSem outlinedBranchBook heap sponge rec)
    (hreg : rec.region = 0#64) (hok : rec.status = 0#64) (hbound : rec.arg0.toNat < 2 ^ 32) :
    0 < rec.arg0.toNat ∧ rec.ret = branchLoopRef heap rec.arg0.toNat 0 rec.arg1 := by
  cases hsem with
  | mk _ calls hruns hcalls =>
    obtain ⟨src, hsrc, hsrcReg, hclen, rs, hret, _, hst, hfilt, hlogOk⟩ := hruns
    have hsrcEq : src = SemM.regionC 0 "branch_outlined_root" 1 0 inlineBranchRootProg := by
      simp only [outlinedBranchBook, SemBookBuilder.empty, SemBookBuilder.addRegion,
        SemBookBuilder.addOutlinedArm, SemBookBuilder.toSemBook, List.nil_append, List.cons_append,
        List.mem_cons, List.not_mem_nil, or_false] at hsrc
      rw [hreg] at hsrcReg
      rcases hsrc with rfl | rfl | rfl
      · rfl
      · exact absurd hsrcReg (by decide)
      · exact absurd hsrcReg (by decide)
    subst hsrcEq
    have hroot := SemWPH.of_runsC 0 "branch_outlined_root" 1 0 inlineBranchRootProg rec calls hcalls
      hclen rs hret (hst.trans hok) hfilt hlogOk
      (fun retVal => 0 < rec.arg0.toNat ∧
        ∃ fIn fOut, BookSem outlinedBranchBook heap sponge ⟨1#64, 0#64, rec.arg0, fIn, retVal, fOut, 0#64, [rec.arg1]⟩)
      (fun V _ h0 h1 _ => by
        dsimp only [inlineBranchRootProg]
        sem_wph_vcgen
        exact ⟨by sem_solve [show (0#64 : BitVec 64).toNat = 0 by decide], by sem_solve []⟩)
    obtain ⟨hPos, fIn, fOut, hLoopSem⟩ := hroot
    have hLoop := outlinedBranchLoop_sound rec.arg0.toNat
      ⟨1#64, 0#64, rec.arg0, fIn, rec.ret, fOut, 0#64, [rec.arg1]⟩
      hLoopSem rfl rfl (by simpa using hPos) hbound (by simp)
    exact ⟨hPos, by simpa using hLoop⟩

end ColdArmOutliner

/-! ## Artifact Emission (`eqsat_cert.sembook`, `lcrs_cfg.sembook`, `branch_inline.sembook`, `branch_outlined.sembook`) -/

def allEqSatCfgSemBooks : List (String × SemBook) :=
  [ ("eqsat_cert.sembook", eqSatBook),
    ("lcrs_cfg.sembook", lcrsCfgSemBook),
    ("branch_inline.sembook", inlineBranchBook),
    ("branch_outlined.sembook", outlinedBranchBook) ]

def emitEqSatAndCfgSemBooks (outDir : String) : IO Unit := do
  IO.FS.createDirAll outDir
  for (fname, book) in allEqSatCfgSemBooks do
    let bytes := encodeSemBook book
    let path := s!"{outDir}/{fname}"
    IO.FS.writeBinFile path bytes
    let totalRows := book.regions.foldl (fun acc r => acc + r.circuit.andRows.length) 0
    IO.println s!"SEMBOOK {path} (name={book.name}, regions={book.regions.length}, totalAndRows={totalRows}, bytes={bytes.size})"
  PanZk.Zkvm.SemVmBookDigest.emitBookDigests outDir allEqSatCfgSemBooks

end PanZk.Zkvm.EqSatAndCfgBooks

#assert_std_axioms
  PanZk.Zkvm.EqSatAndCfgBooks.rtlAlgebraRule_eval_sound
  PanZk.Zkvm.EqSatAndCfgBooks.termEquiv_eval_sound
  PanZk.Zkvm.EqSatAndCfgBooks.decodeTerm_fuel_irrel
  PanZk.Zkvm.EqSatAndCfgBooks.termOf_app
  PanZk.Zkvm.EqSatAndCfgBooks.eqSatBook_costs
  PanZk.Zkvm.EqSatAndCfgBooks.eqSatCheckTerms_wf
  PanZk.Zkvm.EqSatAndCfgBooks.eqStepChain_sound
  PanZk.Zkvm.EqSatAndCfgBooks.eqSatBook_sound
  PanZk.Zkvm.EqSatAndCfgBooks.tooth_eqSat_cyclic_rank_traps
  PanZk.Zkvm.EqSatAndCfgBooks.tooth_eqSat_unsound_rewrite_unprovable
  PanZk.Zkvm.EqSatAndCfgBooks.tooth_eqSatBook_rejects_unsound_claim
  PanZk.Zkvm.EqSatAndCfgBooks.lcrsCfgSemBook_costs
  PanZk.Zkvm.EqSatAndCfgBooks.lcrsNodes_strong_sound
  PanZk.Zkvm.EqSatAndCfgBooks.lcrsLeafLoop_sound
  PanZk.Zkvm.EqSatAndCfgBooks.lcrsInternalLoop_sound
  PanZk.Zkvm.EqSatAndCfgBooks.lcrsCfgBook_sound
  PanZk.Zkvm.EqSatAndCfgBooks.tooth_lcrs_cyclic_postorder_traps
  PanZk.Zkvm.EqSatAndCfgBooks.tooth_lcrs_malformed_parse_unprovable
  PanZk.Zkvm.EqSatAndCfgBooks.coldMixArm_bookSem_sound
  PanZk.Zkvm.EqSatAndCfgBooks.outlinedBranchLoop_sound
  PanZk.Zkvm.EqSatAndCfgBooks.outlinedBranchBook_sound
