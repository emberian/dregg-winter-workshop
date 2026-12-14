import PanZk.Compile.TwistRam
import PanZk.Zkvm.SemDsl
import PanZk.Zkvm.SemVmRefine
import PanZk.ZkLean.SemVmBook
import PanZk.Bushel.PrefixUmem
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.PancakeSemVmWeld` — Verified Pancake `TwistRam` ↔ `sem_vm` (`SemDsl`) ↔ `.zolean` Bus Weld

Connects verified imperative `PanZk/Pancake` (`PanZk.Compile.FStmt` + `PanZk.Compile.TwistRam`)
end-to-end into `sem_vm` (`PanZk.Zkvm.SemDsl`, `PanZk.Zkvm.SemVmRefine`), `PrefixUmem`
(`PanZk.Bushel.PrefixUmem`), and `.zolean` (`PanZk.ZkLean.SemVmBook`) over salted 48-byte
(`384`-bit) `DRGLINK/BUS/v1` commitments:

1. **General `FExp`/`FStmt` → `SemDsl` Compiler (`compileFExp`, `compileFStmt`):**
   * Lowers ANY well-formed `FStmt` (`skip`, `assign`, `store`, `seq`, `ite`, bounded `while`,
     all 64-bit arithmetic/bitwise/shift/comparison ops, static and dynamic loads/stores) into
     pure `SemM` (`SemDsl`) SSA operations emitting explicit `O(1)` `RamEventW` ports
     `(liveW, isWriteW, addrW, valW)` independent of `L.ncells`.
   * Proves `wp_compileFExp` and `wp_compileFStmt` by structural induction: the lowered `SemM`
     program reproduces `TwistRam.texec` bit-for-bit on variables, clock, `ok` flag, and every
     emitted `RamEvent`.
2. **Boundary State Commitments & Salted 48-Byte `DRGLINK/BUS/v1` Reflection (`pancakeWeldProg`):**
   * Reads the private 256-bit `DRGLINK/BUS/v1` salt, the `TwistCo`/`PrefixUmem` boundary roots
     `(preMemRoot, postMemRoot)`, initial clock, and per-site Twist load responses from the
     `sem_vm` arena.
   * Executes `compileFStmt`, traps if `ok = false` (loop bound or clock exhaustion), folds all
     emitted `RamEvent`s into a collision-free `TurboShake12` digest `eventsDigest`, binds
     `(preMemRoot, postMemRoot, progTag, arg0, arg1, outVar0, finalClock, evs)` into
     `pancakeStmtPayload`, reflects `crepSpecExpr crepSpecConstId payload` into its exact
     `PanZk.ZkLean.SemVmBook.exprHash`, computes the exact 48-byte (`6 × u64`) `DRGLINK/BUS/v1`
     `busCommit48` matching `ZoleanBusWitness::commit48`, and pins `(preMemRoot, postMemRoot,
     schema, busCommit48)` in `settledRoot` via `hashAllocW`.
3. **End-to-End Refinement & Soundness (`pancake_semvm_bus_weld_sound`):**
   * Composes `SemM.compiled_region_wp`, `TwistRam.checkRam_of_twistRealizes`,
     `TwistRam.texec_sound_mexec`, `mexec_sound`, `PrefixUmem.blindFrame_root_invariant`, and
     `PanZk.ZkLean.SemVmBook.exprHash_inj` + `HasType.app`:
     if the compiled `SemBook` execution succeeds and `TwistRealizes` holds over the emitted event
     ports, then:
     (a) `Crep.evaluate p.toCrep` transitions `memInit` cleanly to `memFinal`;
     (b) any Hoare/safety theorem `∀ m0 m1, CrepSpec p L amb sIn sOut m0 m1 → SafetyInvariant m1`
         holds on `memFinal`;
     (c) any `.zolean` implication certificate `⊢ P₁ → Q` linked over the 48-byte `DRGLINK/BUS/v1`
         `busCommit48` port satisfies `P₁ = crepSpecExpr crepSpecConstId payload` and derives closed
         kernel inhabitation `HasType ⟨env, []⟩ [] (.app pfImp pfHyp) Q`;
     (d) updating the active `UmemLeaf.rwTwistPage` at `pActive` preserves any disjoint sibling
         subtree `pFrame` (`blindFrame_root_invariant`).
4. **Verified Stateful Systems Kernel (`capRingPushProg`) & Negative Teeth:**
   * Non-toy 8-variable, 16-cell bounded capability ring-buffer mutator with authorization mask
     check, dynamic `Load`/`Store`, and bounded 8-iteration XOR checksum `while` loop, proved
     safe (`capRingPushStep_preserves_safety`) and emitted as canonical `SVB6` `pancakeCapRingBook`.
   * Four negative teeth proving forged RAM loads fail `checkRam`/`TwistRealizes`, tampered
     boundary roots or bus ports alter `busCommit48`/`pancakeSettledRoot`, clock exhaustion traps
     in `evalSrc`, and full/unauthorized requests leave memory untouched.
-/

namespace PanZk.Zkvm.PancakeSemVmWeld

open PanZk.Pancake
open PanZk.Compile
open PanZk.Compile.TwistRam
open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.ZkLean
open PanZk.ZkLean.SemVmBook
open PanZk.Bushel.PrefixUmem
open Dsig.Piop

set_option autoImplicit false

/-! ## 1. Domain Separators, 48-Byte `DRGLINK/BUS/v1` `busCommit48`, & `crepSpecExpr` -/

/-- Full 384-bit (`48`-byte, `6 × u64`) `DRGLINK/BUS/v1` commitment tuple. -/
abbrev Hash384 := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64

/-- Domain tag `"PNKEVTv1"` for rolling `RamEvent` stream hashing. -/
def domPancakeEv : BitVec 64 := 0x504E4B4556547631#64

/-- Domain tag `"PNKBUSv1"` binding `(schema, busCommit48)` into `settled_root`. -/
def domPancakeWeldBus : BitVec 64 := 0x504E4B4255537631#64

/-- Canonical `DRGLINK/BUS/v1` schema `"PROPV1"` matching `ZOLEAN_PROP_BUS_SCHEMA`. -/
def schemaZoleanPropV1 : BitVec 64 := 0x000050524F505631#64

/-- Program tag `"PNKRING1"` for the bounded capability ring-buffer mutator kernel. -/
def progTagCapRingV1 : BitVec 64 := 0x504E4B52494E4731#64

/-- Default `.zolean` predicate constant ID for `CrepSpec : Nat^12 → Prop` in the canonical Hoare environment. -/
def crepSpecConstIdCapRing : Nat := 6

/-- Canonical 4-word record stored at even-aligned arena cell `p` (`cells p` and `p ^^^ 1`). -/
def heapHash (heap : BitVec 64 → BitVec 64 × BitVec 64) (p : BitVec 64) : Hash256 :=
  ((heap p).1, (heap p).2, (heap (p ^^^ 1#64)).1, (heap (p ^^^ 1#64)).2)

/-- Functional 1-block 8-to-4 word sponge relation induced by `H : Sponge64`. -/
def spongeRel (H : Sponge64) (xs : List (BitVec 64)) : Prop :=
  ∃ w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64,
    let out := H (w0, w1, w2, w3, w4, w5, w6, w7)
    xs = [w0, w1, w2, w3, w4, w5, w6, w7, out.1, out.2.1, out.2.2.1, out.2.2.2]

/-- Every logged query/reply in `log` is answered honestly by `(heap, H)`. -/
def LogOk (heap : BitVec 64 → BitVec 64 × BitVec 64) (H : Sponge64)
    (log : List (Query × Reply)) : Prop :=
  ∀ qr ∈ log, ReplyOk heap (spongeRel H) qr

private theorem hash256_ext' {a b : Hash256}
    (h0 : a.1 = b.1) (h1 : a.2.1 = b.2.1) (h2 : a.2.2.1 = b.2.2.1) (h3 : a.2.2.2 = b.2.2.2) :
    a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  subst h0 h1 h2 h3
  rfl

private theorem hash256_proj {a b : Hash256} (h : a = b) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 = b.2.2.2 := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem hash384_eq {a b : Hash384} (h : a = b) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧
    a.2.2.2.1 = b.2.2.2.1 ∧ a.2.2.2.2.1 = b.2.2.2.2.1 ∧ a.2.2.2.2.2 = b.2.2.2.2.2 := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Salted 48-byte (`384`-bit, `6 × u64`) `DRGLINK/BUS/v1` commitment matching
`PanZk.ZkLean.SemVmBook.mkBusPortChainSrc` and `ZoleanBusWitness::commit48` bit-for-bit. -/
def busCommit48 (H : Sponge64) (schema : BitVec 64) (payload salt : Hash256) : Hash384 :=
  let sh := H (domDrgLinkA, domDrgLinkB, schema, salt.1, salt.2.1, salt.2.2.1, salt.2.2.2, 6#64)
  let cLo := hashPair H sh payload
  let cHi := H (domDrgLinkA ^^^ 1#64, schema,
                payload.1 ^^^ salt.1, payload.2.1 ^^^ salt.2.1,
                payload.2.2.1 ^^^ salt.2.2.1, payload.2.2.2 ^^^ salt.2.2.2,
                cLo.1, cLo.2.1)
  (cLo.1, cLo.2.1, cLo.2.2.1, cLo.2.2.2, cHi.1, cHi.2.1)

/-- Collision resistance of 48-byte `DRGLINK/BUS/v1` `busCommit48`. -/
theorem busCommit48_inj {H : Sponge64} (hH : SpongeCollisionFree H)
    {schema₁ schema₂ : BitVec 64} {p₁ s₁ p₂ s₂ : Hash256}
    (heq : busCommit48 H schema₁ p₁ s₁ = busCommit48 H schema₂ p₂ s₂) :
    schema₁ = schema₂ ∧ p₁ = p₂ ∧ s₁ = s₂ := by
  unfold busCommit48 at heq
  obtain ⟨hc0, hc1, hc2, hc3, _, _⟩ := hash384_eq heq
  have hlo : hashPair H
      (H (domDrgLinkA, domDrgLinkB, schema₁, s₁.1, s₁.2.1, s₁.2.2.1, s₁.2.2.2, 6#64)) p₁ =
      hashPair H
      (H (domDrgLinkA, domDrgLinkB, schema₂, s₂.1, s₂.2.1, s₂.2.2.1, s₂.2.2.2, 6#64)) p₂ :=
    hash256_ext' hc0 hc1 hc2 hc3
  obtain ⟨hsh, hp⟩ := hashPair_inj hH hlo
  obtain ⟨_, _, hsc, hs0, hs1, hs2, hs3, _⟩ := block64_eq (hH _ _ hsh)
  exact ⟨hsc, hp, hash256_ext' hs0 hs1 hs2 hs3⟩

/-- Rolling 256-bit `TurboShake12` digest over a `RamEvent` stream from accumulator `acc`. -/
def eventsDigestFrom (H : Sponge64) (acc : Hash256) : List RamEvent → Hash256
  | [] => acc
  | ev :: rest =>
    let acc' := H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2,
                   boolWord ev.live, boolWord ev.isWrite, ev.addr, ev.val)
    eventsDigestFrom H acc' rest

/-- Canonical rolling digest of `evs` bound to `(progTag, arg0, arg1)`. -/
def eventsDigest (H : Sponge64) (progTag arg0 arg1 : BitVec 64) (evs : List RamEvent) : Hash256 :=
  eventsDigestFrom H (domPancakeEv, progTag, arg0, arg1) evs

private theorem boolWord_inj {a b : Bool} (h : boolWord a = boolWord b) : a = b := by
  cases a <;> cases b <;> simp [boolWord] at h ⊢

theorem eventsDigestFrom_inj {H : Sponge64} (hH : SpongeCollisionFree H) :
    ∀ {evs₁ evs₂ : List RamEvent} {acc₁ acc₂ : Hash256},
      evs₁.length = evs₂.length →
      eventsDigestFrom H acc₁ evs₁ = eventsDigestFrom H acc₂ evs₂ →
      acc₁ = acc₂ ∧ evs₁ = evs₂
  | [], [], _, _, _, heq => ⟨heq, rfl⟩
  | e₁ :: r₁, e₂ :: r₂, acc₁, acc₂, hlen, heq => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [eventsDigestFrom] at heq
    obtain ⟨hacc', hr⟩ := eventsDigestFrom_inj hH hlen heq
    obtain ⟨h0, h1, h2, h3, hlive, hwr, haddr, hval⟩ := block64_eq (hH _ _ hacc')
    have hl := boolWord_inj hlive
    have hw := boolWord_inj hwr
    have he : e₁ = e₂ := by
      cases e₁; cases e₂; simp only at hl hw haddr hval; subst hl hw haddr hval; rfl
    exact ⟨hash256_ext' h0 h1 h2 h3, by rw [he, hr]⟩

theorem eventsDigest_inj {H : Sponge64} (hH : SpongeCollisionFree H)
    {t₁ t₂ a0₁ a0₂ a1₁ a1₂ : BitVec 64} {evs₁ evs₂ : List RamEvent}
    (hlen : evs₁.length = evs₂.length)
    (heq : eventsDigest H t₁ a0₁ a1₁ evs₁ = eventsDigest H t₂ a0₂ a1₂ evs₂) :
    t₁ = t₂ ∧ a0₁ = a0₂ ∧ a1₁ = a1₂ ∧ evs₁ = evs₂ := by
  obtain ⟨hinit, hevs⟩ := eventsDigestFrom_inj hH hlen heq
  obtain ⟨_, ht, h0, h1⟩ := hash256_proj hinit
  exact ⟨ht, h0, h1, hevs⟩

/-- IO + event-stream digest binding `(progTag, arg0, arg1, evs, outVar0, finalClock, evs.length)`. -/
def pancakeIoHash (H : Sponge64) (progTag arg0 arg1 outVar0 finalClock : BitVec 64)
    (evs : List RamEvent) : Hash256 :=
  let evD := eventsDigest H progTag arg0 arg1 evs
  H (evD.1, evD.2.1, evD.2.2.1, evD.2.2.2, outVar0, finalClock, 0#64, BitVec.ofNat 64 evs.length)

/-- Full 256-bit transition statement payload binding `(preMemRoot, postMemRoot)` and
`(progTag, arg0, arg1, outVar0, finalClock, evs)`. -/
def pancakeStmtPayload (H : Sponge64) (progTag arg0 arg1 outVar0 finalClock : BitVec 64)
    (preMemRoot postMemRoot : Hash256) (evs : List RamEvent) : Hash256 :=
  let memH := hashPair H preMemRoot postMemRoot
  let ioH := pancakeIoHash H progTag arg0 arg1 outVar0 finalClock evs
  hashPair H memH ioH

/-- Final 256-bit `sem_vm` `settled_root` binding `(preMemRoot, postMemRoot, schema, busCommit48)`. -/
def pancakeSettledRoot (H : Sponge64) (preMemRoot postMemRoot : Hash256)
    (schema : BitVec 64) (c48 : Hash384) : Hash256 :=
  let memH := hashPair H preMemRoot postMemRoot
  let busD := H (domPancakeWeldBus, schema,
                 c48.1, c48.2.1, c48.2.2.1, c48.2.2.2.1, c48.2.2.2.2.1, c48.2.2.2.2.2)
  hashPair H memH busD

theorem pancakeStmtPayload_inj {H : Sponge64} (hH : SpongeCollisionFree H)
    {t₁ t₂ a0₁ a0₂ a1₁ a1₂ out₁ out₂ clk₁ clk₂ : BitVec 64}
    {pre₁ pre₂ post₁ post₂ : Hash256} {evs₁ evs₂ : List RamEvent}
    (hlen : evs₁.length = evs₂.length)
    (heq : pancakeStmtPayload H t₁ a0₁ a1₁ out₁ clk₁ pre₁ post₁ evs₁ =
           pancakeStmtPayload H t₂ a0₂ a1₂ out₂ clk₂ pre₂ post₂ evs₂) :
    pre₁ = pre₂ ∧ post₁ = post₂ ∧ t₁ = t₂ ∧ a0₁ = a0₂ ∧ a1₁ = a1₂ ∧
    out₁ = out₂ ∧ clk₁ = clk₂ ∧ evs₁ = evs₂ := by
  unfold pancakeStmtPayload pancakeIoHash at heq
  obtain ⟨hmem, hio⟩ := hashPair_inj hH heq
  obtain ⟨hpre, hpost⟩ := hashPair_inj hH hmem
  obtain ⟨he0, he1, he2, he3, hout, hclk, _, _⟩ := block64_eq (hH _ _ hio)
  obtain ⟨ht, ha0, ha1, hevs⟩ := eventsDigest_inj hH hlen (hash256_ext' he0 he1 he2 he3)
  exact ⟨hpre, hpost, ht, ha0, ha1, hout, hclk, hevs⟩

theorem pancakeSettledRoot_inj {H : Sponge64} (hH : SpongeCollisionFree H)
    {pre₁ pre₂ post₁ post₂ : Hash256} {sc₁ sc₂ : BitVec 64} {c₁ c₂ : Hash384}
    (heq : pancakeSettledRoot H pre₁ post₁ sc₁ c₁ = pancakeSettledRoot H pre₂ post₂ sc₂ c₂) :
    pre₁ = pre₂ ∧ post₁ = post₂ ∧ sc₁ = sc₂ ∧ c₁ = c₂ := by
  unfold pancakeSettledRoot at heq
  obtain ⟨hmem, hbus⟩ := hashPair_inj hH heq
  obtain ⟨hpre, hpost⟩ := hashPair_inj hH hmem
  obtain ⟨_, hsc, hc0, hc1, hc2, hc3, hc4, hc5⟩ := block64_eq (hH _ _ hbus)
  rcases c₁ with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases c₂ with ⟨b0, b1, b2, b3, b4, b5⟩
  simp only at hc0 hc1 hc2 hc3 hc4 hc5
  subst hc0 hc1 hc2 hc3 hc4 hc5
  exact ⟨hpre, hpost, hsc, rfl⟩

/-- Apply four 64-bit `LitNat` arguments `(w0, w1, w2, w3)` to a `.zolean` kernel expression `e`. -/
def appQuadExpr (e : PanZk.ZkLean.Expr) (w : Hash256) : PanZk.ZkLean.Expr :=
  .app (.app (.app (.app e
    (.lit (.natVal w.1.toNat)))
    (.lit (.natVal w.2.1.toNat)))
    (.lit (.natVal w.2.2.1.toNat)))
    (.lit (.natVal w.2.2.2.toNat))

/-- Reflected `.zolean` kernel transition proposition
`CrepSpec pre0..pre3 post0..post3 payload0..payload3` (`App^12 (Const constId []) ...`),
exposing `preMemRoot` and `postMemRoot` directly to the canonical fixed Hoare preservation theorem
`CapRingSafetyInvariant pre0..pre3 → CrepSpec pre0..pre3 post0..post3 payload0..payload3 → CapRingSafetyInvariant post0..post3`. -/
def crepSpecExpr (constId : Nat) (pre post payload : Hash256) : PanZk.ZkLean.Expr :=
  appQuadExpr (appQuadExpr (appQuadExpr (.const constId []) pre) post) payload

private theorem appQuadExpr_bounded64 {e : PanZk.ZkLean.Expr} (he : exprBounded64 e) (w : Hash256) :
    exprBounded64 (appQuadExpr e w) :=
  ⟨⟨⟨⟨he, w.1.isLt⟩, w.2.1.isLt⟩, w.2.2.1.isLt⟩, w.2.2.2.isLt⟩

theorem crepSpecExpr_bounded64 (constId : Nat) (hId : constId < 2 ^ 64)
    (pre post payload : Hash256) :
    exprBounded64 (crepSpecExpr constId pre post payload) :=
  appQuadExpr_bounded64
    (appQuadExpr_bounded64
      (appQuadExpr_bounded64 (e := .const constId []) ⟨hId, fun _ h => nomatch h⟩ pre) post) payload

/-- Closed-form `TurboShake12` step applying four `LitNat` words `w` to `hCur = exprHash H env e`. -/
def appQuadExprHashDirect (H : Sponge64) (hCur w : Hash256) : Hash256 :=
  let hLit0 := H (domExprNode, 8#64, w.1, 0#64, 0#64, 0#64, 0#64, 0#64)
  let p0 := hashPair H hCur hLit0
  let hApp0 := H (domExprNode, 4#64, p0.1, p0.2.1, p0.2.2.1, p0.2.2.2, 0#64, 0#64)
  let hLit1 := H (domExprNode, 8#64, w.2.1, 0#64, 0#64, 0#64, 0#64, 0#64)
  let p1 := hashPair H hApp0 hLit1
  let hApp1 := H (domExprNode, 4#64, p1.1, p1.2.1, p1.2.2.1, p1.2.2.2, 0#64, 0#64)
  let hLit2 := H (domExprNode, 8#64, w.2.2.1, 0#64, 0#64, 0#64, 0#64, 0#64)
  let p2 := hashPair H hApp1 hLit2
  let hApp2 := H (domExprNode, 4#64, p2.1, p2.2.1, p2.2.2.1, p2.2.2.2, 0#64, 0#64)
  let hLit3 := H (domExprNode, 8#64, w.2.2.2, 0#64, 0#64, 0#64, 0#64, 0#64)
  let p3 := hashPair H hApp2 hLit3
  H (domExprNode, 4#64, p3.1, p3.2.1, p3.2.2.1, p3.2.2.2, 0#64, 0#64)

/-- Direct closed-form `TurboShake12` computation of `exprHash H env (crepSpecExpr constId pre post payload)`
when `isCtorConst env constId = false` (matching `ZoleanWitness::certify_exprs` bit-for-bit). -/
def crepSpecExprHashDirect (H : Sponge64) (constId : BitVec 64)
    (pre post payload : Hash256) : Hash256 :=
  let lu := H (domLvlNode, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)
  let hHead := H (domExprNode, 3#64, constId, 0#64, lu.1, lu.2.1, lu.2.2.1, lu.2.2.2)
  appQuadExprHashDirect H (appQuadExprHashDirect H (appQuadExprHashDirect H hHead pre) post) payload

private theorem appQuadExprHashDirect_eq (H : Sponge64) (env : PanZk.ZkLean.Env)
    (e : PanZk.ZkLean.Expr) (w : Hash256)
    (hfv : e.hasFVar = false) (hl : e.levels = []) (hnf : isCtorNF env e = false)
    (hr : e.bvarRange = 0) :
    (appQuadExpr e w).hasFVar = false ∧
    (appQuadExpr e w).levels = [] ∧
    isCtorNF env (appQuadExpr e w) = false ∧
    (appQuadExpr e w).bvarRange = 0 ∧
    appQuadExprHashDirect H (exprHash H env e) w = exprHash H env (appQuadExpr e w) := by
  have hsumLit : ∀ n : Nat, exprSummaryWord env (.lit (.natVal n)) = 8#64 := fun n => by
    simp [exprSummaryWord, exprTag, PanZk.ZkLean.Expr.hasFVar, PanZk.ZkLean.Expr.levels,
      isCtorNF, PanZk.ZkLean.Expr.bvarRange]
  have hsumApp : ∀ f a : PanZk.ZkLean.Expr,
      f.hasFVar = false → a.hasFVar = false →
      f.levels = [] → a.levels = [] →
      isCtorNF env f = false →
      f.bvarRange = 0 → a.bvarRange = 0 →
      exprSummaryWord env (.app f a) = 4#64 := by
    intro f a hfv1 hfv2 hl1 hl2 hnf1 hr1 hr2
    simp [exprSummaryWord, exprTag, PanZk.ZkLean.Expr.hasFVar, PanZk.ZkLean.Expr.levels,
      isCtorNF, PanZk.ZkLean.Expr.bvarRange, hfv1, hfv2, hl1, hl2, hnf1, hr1, hr2]
  have hlitW : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x => by simp
  refine ⟨by simp [appQuadExpr, PanZk.ZkLean.Expr.hasFVar, hfv],
    by simp [appQuadExpr, PanZk.ZkLean.Expr.levels, hl],
    by simp [appQuadExpr, isCtorNF, hnf],
    by simp [appQuadExpr, PanZk.ZkLean.Expr.bvarRange, hr], ?_⟩
  simp only [appQuadExprHashDirect, appQuadExpr, exprHash, hsumLit, hlitW]
  rw [hsumApp e (.lit (.natVal w.1.toNat)) hfv rfl hl rfl hnf hr rfl]
  rw [hsumApp _ (.lit (.natVal w.2.1.toNat)) (by simp [PanZk.ZkLean.Expr.hasFVar, hfv]) rfl
      (by simp [PanZk.ZkLean.Expr.levels, hl]) rfl (by simp [isCtorNF, hnf])
      (by simp [PanZk.ZkLean.Expr.bvarRange, hr]) rfl]
  rw [hsumApp _ (.lit (.natVal w.2.2.1.toNat)) (by simp [PanZk.ZkLean.Expr.hasFVar, hfv]) rfl
      (by simp [PanZk.ZkLean.Expr.levels, hl]) rfl (by simp [isCtorNF, hnf])
      (by simp [PanZk.ZkLean.Expr.bvarRange, hr]) rfl]
  rw [hsumApp _ (.lit (.natVal w.2.2.2.toNat)) (by simp [PanZk.ZkLean.Expr.hasFVar, hfv]) rfl
      (by simp [PanZk.ZkLean.Expr.levels, hl]) rfl (by simp [isCtorNF, hnf])
      (by simp [PanZk.ZkLean.Expr.bvarRange, hr]) rfl]

theorem crepSpecExprHashDirect_eq_exprHash (H : Sponge64) (env : PanZk.ZkLean.Env)
    (constId : Nat) (hNoCtor : isCtorConst env constId = false)
    (pre post payload : Hash256) :
    crepSpecExprHashDirect H (BitVec.ofNat 64 constId) pre post payload =
      exprHash H env (crepSpecExpr constId pre post payload) := by
  have hsumConst : exprSummaryWord env (.const constId []) = 3#64 := by
    simp [exprSummaryWord, exprTag, PanZk.ZkLean.Expr.hasFVar, PanZk.ZkLean.Expr.levels,
      isCtorNF, hNoCtor, PanZk.ZkLean.Expr.bvarRange]
  have hHeadEq : (let lu := H (domLvlNode, 5#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64)
      H (domExprNode, 3#64, BitVec.ofNat 64 constId, 0#64, lu.1, lu.2.1, lu.2.2.1, lu.2.2.2)) =
      exprHash H env (.const constId []) := by
    simp [exprHash, lvlListHash, hsumConst]
  obtain ⟨hfv1, hl1, hnf1, hr1, heq1⟩ :=
    appQuadExprHashDirect_eq H env (.const constId []) pre rfl rfl (by simp [isCtorNF, hNoCtor]) rfl
  obtain ⟨hfv2, hl2, hnf2, hr2, heq2⟩ :=
    appQuadExprHashDirect_eq H env (appQuadExpr (.const constId []) pre) post hfv1 hl1 hnf1 hr1
  obtain ⟨_, _, _, _, heq3⟩ :=
    appQuadExprHashDirect_eq H env (appQuadExpr (appQuadExpr (.const constId []) pre) post) payload hfv2 hl2 hnf2 hr2
  unfold crepSpecExprHashDirect crepSpecExpr
  dsimp only at hHeadEq ⊢
  rw [hHeadEq, heq1, heq2, heq3]

/-! ## 2. Additional `SemDsl` Primitives & `LogOk` Effect Helpers -/

/-- Arithmetic right shift by `s` bits in `SemM`. -/
def sarW (a : W .u64) (s : UInt8) : SemM (W .u64) :=
  emitW .u64 (.shift a.id (.sar s))

/-- Low 64 bits of unsigned 64×64 multiplication (`SOp.mul`) in `SemM`. -/
def mulLoW (a b : W .u64) : SemM (W .u64) :=
  emitW .u64 (.mul a.id b.id)

/-- Emit a constant `hashPtr` wire (`0#64`, `2#64`, `4#64`, ...). -/
def constHashPtrW (c : BitVec 64) : SemM (W .hashPtr) :=
  emitW .hashPtr (.const c)

/-- Emit a constant `consPtr` wire (`6#64`, `7#64`, ...). -/
def constConsPtrW (c : BitVec 64) : SemM (W .consPtr) :=
  emitW .consPtr (.const c)

private theorem agree_lookup' {V : Nat → BitVec 64} {es es' : ESt} {i : Nat}
    (hext : es.Extends es') (hAg : Agree V es') (hi : i < es.vals.length) :
    es.v i = V i := by
  have hlen : es.vals.length ≤ es'.vals.length := by
    obtain ⟨suf, hsuf⟩ := hext; rw [hsuf, List.length_append]; omega
  rw [hAg i (Nat.lt_of_lt_of_le hi hlen)]
  obtain ⟨suf, hsuf⟩ := hext
  simp only [ESt.v, hsuf, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wp_sarW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a : W .u64} {s : UInt8} (ha : a.id < n) :
    SemWP V g gVal n es (sarW a s) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = (V a.id).sshiftRight (min s.toNat 63)) := ⟨by
  intro hlen _ _ hAg _
  change Agree V (es.push ((ShiftOp.sar s).eval (es.v a.id))) at hAg
  have hext : es.Extends (es.push ((ShiftOp.sar s).eval (es.v a.id))) := ⟨[_], rfl⟩
  have hva := agree_lookup' hext hAg (hlen ▸ ha)
  have hlen' : (es.push ((ShiftOp.sar s).eval (es.v a.id))).vals.length = n + 1 := by
    simp [ESt.push, ESt.pushAll, hlen]
  have hv : V n = (ShiftOp.sar s).eval (es.v a.id) := by
    rw [hAg n (by omega)]
    simp only [ESt.push, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
  rw [hva] at hv
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_mulLoW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (mulLoW a b) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = V a.id * V b.id) := ⟨by
  intro hlen _ _ hAg _
  let es' := estep es (.mul a.id b.id)
  change Agree V es' at hAg
  have hext : es.Extends es' := ⟨[BitVec.ofNat 64 ((es.v a.id).toNat * (es.v b.id).toNat),
    BitVec.ofNat 64 ((es.v a.id).toNat * (es.v b.id).toNat / 2 ^ 64)], rfl⟩
  have hva := agree_lookup' hext hAg (hlen ▸ ha)
  have hvb := agree_lookup' hext hAg (hlen ▸ hb)
  have hlen' : es'.vals.length = n + 2 := by
    simp [es', estep, ESt.pushAll, hlen]
  have hv : V n = BitVec.ofNat 64 ((es.v a.id).toNat * (es.v b.id).toNat) := by
    rw [hAg n (by omega)]
    simp only [es', estep, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
  have hmul : BitVec.ofNat 64 ((V a.id).toNat * (V b.id).toNat) = V a.id * V b.id := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul]
  rw [hva, hvb, hmul] at hv
  exact ⟨by show n < n + 2; omega, by show n < n + 2; omega, rfl, hv⟩⟩

theorem wp_constHashPtrW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (c : BitVec 64) :
    SemWP V g gVal n es (constHashPtrW c) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = c) := ⟨by
  intro hlen _ _ hAg _
  change Agree V (es.push c) at hAg
  have hlen' : (es.push c).vals.length = n + 1 := by simp [ESt.push, ESt.pushAll, hlen]
  have hv : V n = c := by
    rw [hAg n (by omega)]
    simp only [ESt.push, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

theorem wp_constConsPtrW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (c : BitVec 64) :
    SemWP V g gVal n es (constConsPtrW c) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = c) := ⟨by
  intro hlen _ _ hAg _
  change Agree V (es.push c) at hAg
  have hlen' : (es.push c).vals.length = n + 1 := by simp [ESt.push, ESt.pushAll, hlen]
  have hv : V n = c := by
    rw [hAg n (by omega)]
    simp only [ESt.push, ESt.pushAll, ESt.v, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), show n - es.vals.length = 0 by omega]; rfl
  exact ⟨Nat.lt_succ_self n, Nat.lt_succ_self n, rfl, hv⟩⟩

/-- Convert a canonical mask (`0` or `allOnes`) to `boolWord` (`0` or `1`). -/
def maskToBoolWordW (m : W .mask) : SemM (W .u64) := do
  let one ← constW 1#64
  andW ⟨m.id⟩ one

private theorem maskOf_and_one (b : Bool) : maskOf b &&& 1#64 = boolWord b := by
  cases b <;> decide

theorem wp_maskToBoolWordW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    {m : W .mask} {b : Bool} (hm : m.id < n) (hvm : V m.id = maskOf b) :
    SemWP V g gVal n es (maskToBoolWordW m) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = boolWord b) := by
  unfold maskToBoolWordW
  apply (wp_constW 1#64).step; intro one n₁ _ hle ⟨hn₁, hone, hlog₁, hvone⟩
  refine (wp_andW (a := (⟨m.id⟩ : W .u64)) (Nat.lt_of_lt_of_le hm hle) hone).weaken
    fun w n₂ _ _ ⟨hn₂, hw, hlog₂, hvw⟩ => ?_
  refine ⟨Nat.lt_trans hn₁ hn₂, hw, hlog₂.trans hlog₁, ?_⟩
  rw [hvw, hvone]
  change V m.id &&& 1#64 = boolWord b
  rw [hvm, maskOf_and_one]

/-- `LogOk` helper for `hash8W` under `gVal = true`: extracts exact `H (...)` output. -/
theorem wp_hash8W_ok {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64}
    {w0 w1 w2 w3 w4 w5 w6 w7 : W .u64}
    (h0 : w0.id < n) (h1 : w1.id < n) (h2 : w2.id < n) (h3 : w3.id < n)
    (h4 : w4.id < n) (h5 : w5.id < n) (h6 : w6.id < n) (h7 : w7.id < n) :
    SemWP V g true n es (hash8W w0 w1 w2 w3 w4 w5 w6 w7) (fun out n' es' =>
      n < n' ∧ out.1.id < n' ∧ out.2.1.id < n' ∧ out.2.2.1.id < n' ∧ out.2.2.2.id < n' ∧
      (∃ extra, es'.log = es.log ++ extra) ∧
      (LogOk heap H es'.log →
        (V out.1.id, V out.2.1.id, V out.2.2.1.id, V out.2.2.2.id) =
          H (V w0.id, V w1.id, V w2.id, V w3.id, V w4.id, V w5.id, V w6.id, V w7.id))) := by
  refine (wp_hash8W h0 h1 h2 h3 h4 h5 h6 h7).weaken fun out n' es' _ h => ?_
  obtain ⟨hn, ho0, ho1, ho2, ho3, hT, _⟩ := h
  obtain ⟨hlog, hv0, hv1, hv2, hv3⟩ := hT rfl
  refine ⟨hn, ho0, ho1, ho2, ho3, ⟨_, hlog⟩, fun hok => ?_⟩
  have hmem : (.hash [V w0.id, V w1.id, V w2.id, V w3.id, V w4.id, V w5.id, V w6.id, V w7.id], es.reply) ∈ es'.log := by
    rw [hlog]; simp
  have hrep := hok _ hmem
  simp only [ReplyOk, spongeRel] at hrep
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, heq⟩ := hrep
  simp only [List.cons_append, List.nil_append] at heq
  have hcons := List.cons.inj heq
  have h0' := hcons.1
  have hcons := List.cons.inj hcons.2; have h1' := hcons.1
  have hcons := List.cons.inj hcons.2; have h2' := hcons.1
  have hcons := List.cons.inj hcons.2; have h3' := hcons.1
  have hcons := List.cons.inj hcons.2; have h4' := hcons.1
  have hcons := List.cons.inj hcons.2; have h5' := hcons.1
  have hcons := List.cons.inj hcons.2; have h6' := hcons.1
  have hcons := List.cons.inj hcons.2; have h7' := hcons.1
  have hreply : es.reply = [(H (u0, u1, u2, u3, u4, u5, u6, u7)).1,
    (H (u0, u1, u2, u3, u4, u5, u6, u7)).2.1,
    (H (u0, u1, u2, u3, u4, u5, u6, u7)).2.2.1,
    (H (u0, u1, u2, u3, u4, u5, u6, u7)).2.2.2] := hcons.2
  subst h0' h1' h2' h3' h4' h5' h6' h7'
  rw [hv0, hv1, hv2, hv3, hreply]
  rfl

/-- `LogOk` helper for `hashReadW` under `gVal = true`: extracts `heapHash heap (V p.id)`. -/
theorem wp_hashReadW_ok {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64}
    {p : W .hashPtr} (hp : p.id < n) :
    SemWP V g true n es (hashReadW p) (fun out n' es' =>
      n < n' ∧ out.1.id < n' ∧ out.2.1.id < n' ∧ out.2.2.1.id < n' ∧ out.2.2.2.id < n' ∧
      (∃ extra, es'.log = es.log ++ extra) ∧
      (LogOk heap H es'.log →
        (V out.1.id, V out.2.1.id, V out.2.2.1.id, V out.2.2.2.id) = heapHash heap (V p.id))) := by
  refine (wp_hashReadW hp).weaken fun out n' es' _ h => ?_
  obtain ⟨hn, ho0, ho1, ho2, ho3, hT, _⟩ := h
  obtain ⟨r0, r1, hlog, hv0, hv1, hv2, hv3⟩ := hT rfl
  refine ⟨hn, ho0, ho1, ho2, ho3, ⟨_, hlog⟩, fun hok => ?_⟩
  have hr0 : ReplyOk heap (spongeRel H) (.read (V p.id), r0) :=
    hok _ (by rw [hlog]; simp)
  have hr1 : ReplyOk heap (spongeRel H) (.read (V p.id ^^^ 1#64), r1) :=
    hok _ (by rw [hlog]; simp)
  simp only [ReplyOk] at hr0 hr1
  rw [hv0, hv1, hv2, hv3, hr0, hr1]
  rfl

/-- `LogOk` helper for `consReadW` under `gVal = true`: extracts `heap (V p.id)`. -/
theorem wp_consReadW_ok {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64}
    {p : W .consPtr} (hp : p.id < n) :
    SemWP V g true n es (consReadW p) (fun out n' es' =>
      n < n' ∧ out.1.id < n' ∧ out.2.id < n' ∧
      (∃ extra, es'.log = es.log ++ extra) ∧
      (LogOk heap H es'.log →
        V out.1.id = (heap (V p.id)).1 ∧ V out.2.id = (heap (V p.id)).2)) := by
  refine (wp_consReadW hp).weaken fun out n' es' _ h => ?_
  obtain ⟨hn, ho0, ho1, hT, _⟩ := h
  obtain ⟨hlog, hv0, hv1⟩ := hT rfl
  refine ⟨hn, ho0, ho1, ⟨_, hlog⟩, fun hok => ?_⟩
  have hr : ReplyOk heap (spongeRel H) (.read (V p.id), es.reply) :=
    hok _ (by rw [hlog]; simp)
  simp only [ReplyOk] at hr
  rw [hv0, hv1, hr]
  exact ⟨rfl, rfl⟩

/-- `LogOk` helper for `hashAllocW` under `gVal = true`: pins `heapHash heap (V ret.id)`. -/
theorem wp_hashAllocW_ok {V : Nat → BitVec 64} {g : W .mask} {n : Nat} {es : ESt}
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64}
    {v0 v1 v2 v3 : W .u64}
    (h0 : v0.id < n) (h1 : v1.id < n) (h2 : v2.id < n) (h3 : v3.id < n) :
    SemWP V g true n es (hashAllocW v0 v1 v2 v3) (fun ret n' es' =>
      n < n' ∧ ret.id < n' ∧
      (∃ extra, es'.log = es.log ++ extra) ∧
      (LogOk heap H es'.log →
        heapHash heap (V ret.id) = (V v0.id, V v1.id, V v2.id, V v3.id))) := by
  refine (wp_hashAllocW h0 h1 h2 h3).weaken fun ret n' es' _ h => ?_
  obtain ⟨hn, hret, hT, _⟩ := h
  obtain ⟨hlog, hvret⟩ := hT rfl
  refine ⟨hn, hret, ⟨_, hlog⟩, fun hok => ?_⟩
  have hr : ReplyOk heap (spongeRel H) (.alloc [(V v0.id, V v1.id), (V v2.id, V v3.id)], es.reply) :=
    hok _ (by rw [hlog]; simp)
  simp only [ReplyOk] at hr
  obtain ⟨p, hrp, hpcells⟩ := hr
  rw [hvret, hrp]
  have hc0 := hpcells 0 (V v0.id, V v1.id) rfl
  have hc1 := hpcells 1 (V v2.id, V v3.id) rfl
  simp only [BitVec.xor_zero] at hc0
  unfold heapHash
  rw [show [p].getD 0 0#64 = p from rfl, hc0, hc1]

theorem logOk_of_append {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64}
    {l₁ l₂ extra : List (Query × Reply)} (heq : l₂ = l₁ ++ extra)
    (h : LogOk heap H l₂) : LogOk heap H l₁ :=
  fun qr hqr => h qr (heq ▸ List.mem_append_left extra hqr)

/-! ## 3. General Verified `FExp`/`FStmt` → `SemDsl` Compiler (`compileFExp`, `compileFStmt`) -/

/-- Wire-level `RamEvent` emitted by `compileFExp` / `compileFStmt`. -/
structure RamEventW where
  liveW    : W .mask
  isWriteW : W .mask
  addrW    : W .u64
  valW     : W .u64

/-- All wire IDs in a `RamEventW` are `< n`. -/
def RamEventW.AllLt (n : Nat) (ev : RamEventW) : Prop :=
  ev.liveW.id < n ∧ ev.isWriteW.id < n ∧ ev.addrW.id < n ∧ ev.valW.id < n

theorem RamEventW.AllLt.mono {n m : Nat} {ev : RamEventW} (hle : n ≤ m) (h : ev.AllLt n) :
    ev.AllLt m :=
  ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2.1 hle,
   Nat.lt_of_lt_of_le h.2.2.1 hle, Nat.lt_of_lt_of_le h.2.2.2 hle⟩

/-- Valuation `V` on `evW` matches `TwistRam.RamEvent` `ev` bit-for-bit. -/
def RamEventW.Matches (V : Nat → BitVec 64) (evW : RamEventW) (ev : RamEvent) : Prop :=
  V evW.liveW.id = maskOf ev.live ∧
  V evW.isWriteW.id = maskOf ev.isWrite ∧
  V evW.addrW.id = ev.addr ∧
  V evW.valW.id = ev.val

/-- Pairwise match between emitted `RamEventW` wires and `TwistRam.texec`'s `List RamEvent`. -/
inductive EventsMatch (V : Nat → BitVec 64) : List RamEventW → List RamEvent → Prop where
  | nil : EventsMatch V [] []
  | cons {ew : RamEventW} {e : RamEvent} {rws : List RamEventW} {rs : List RamEvent} :
      ew.Matches V e → EventsMatch V rws rs → EventsMatch V (ew :: rws) (e :: rs)

theorem EventsMatch.append {V : Nat → BitVec 64} {aW bW : List RamEventW} {a b : List RamEvent}
    (ha : EventsMatch V aW a) (hb : EventsMatch V bW b) :
    EventsMatch V (aW ++ bW) (a ++ b) := by
  induction ha with
  | nil => exact hb
  | cons hm _ ih => exact EventsMatch.cons hm ih

/-- Wire-level memory-free Pancake state matching `TwistRam.TSt`. -/
structure TStW where
  varsW  : List (W .u64)
  clockW : W .u64
  okW    : W .mask

def TStW.AllLt (n : Nat) (st : TStW) : Prop :=
  (∀ w ∈ st.varsW, w.id < n) ∧ st.clockW.id < n ∧ st.okW.id < n

theorem TStW.AllLt.mono {n m : Nat} {st : TStW} (hle : n ≤ m) (h : st.AllLt n) :
    st.AllLt m :=
  ⟨fun w hw => Nat.lt_of_lt_of_le (h.1 w hw) hle,
   Nat.lt_of_lt_of_le h.2.1 hle, Nat.lt_of_lt_of_le h.2.2 hle⟩

def TStW.Matches (V : Nat → BitVec 64) (stW : TStW) (s : TSt) : Prop :=
  stW.varsW.map (fun w => V w.id) = s.vars ∧
  V stW.clockW.id = s.clock ∧
  V stW.okW.id = maskOf s.ok

/-- Lower any Pancake `Binop` to `SemM`. -/
def binopWW : Binop → W .u64 → W .u64 → SemM (W .u64)
  | .Add, a, b => addW a b
  | .Sub, a, b => subW a b
  | .And, a, b => andW a b
  | .Or,  a, b => orW a b
  | .Xor, a, b => xorW a b

theorem wp_binopWW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (o : Binop) {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (binopWW o a b) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = binopW o (V a.id) (V b.id)) := by
  cases o with
  | Add => exact wp_addW ha hb
  | Sub => exact wp_subW ha hb
  | And => exact wp_andW ha hb
  | Or  => exact wp_orW ha hb
  | Xor => exact wp_xorW ha hb

private theorem slt_iff_xor_msb_ult (a b : BitVec 64) :
    a.slt b = decide ((a ^^^ 0x8000000000000000#64).toNat < (b ^^^ 0x8000000000000000#64).toNat) := by
  have hlt : ∀ x : BitVec 64, (x ^^^ 0x8000000000000000#64).toNat =
      if x.msb then x.toNat - 2 ^ 63 else x.toNat + 2 ^ 63 := by
    intro x
    have hmsb : x.msb = decide (2 ^ 63 ≤ x.toNat) := BitVec.msb_eq_decide (x := x)
    have hx := x.isLt
    have hxor : (x ^^^ 0x8000000000000000#64).toNat = x.toNat ^^^ 2 ^ 63 := by
      simp [BitVec.toNat_xor]
    rw [hxor, hmsb]
    by_cases hge : 2 ^ 63 ≤ x.toNat
    · simp only [hge, decide_true, ↓reduceIte]
      have hsub : x.toNat = (x.toNat - 2 ^ 63) + 2 ^ 63 := by omega
      have hlo : x.toNat - 2 ^ 63 < 2 ^ 63 := by omega
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hi : i = 63
      · subst hi
        have h1 : x.toNat.testBit 63 = true := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : x.toNat / 2 ^ 63 = 1 := by omega
          simp [this]
        have h2 : (x.toNat - 2 ^ 63).testBit 63 = false := Nat.testBit_lt_two_pow hlo
        simp [h1, h2]
      · simp only [Ne.symm hi, decide_false, Bool.bne_false]
        by_cases hlt63 : i < 63
        · have hmod : 2 ^ (i + 1) ∣ 2 ^ 63 := Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨q, hq⟩ := hmod
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hd : 2 ^ i * 2 = 2 ^ (i + 1) := by rw [Nat.pow_succ]
          have hq' : 2 ^ 63 = 2 ^ i * (2 * q) := by rw [hq, ← hd, Nat.mul_assoc]
          have hdiv : x.toNat / 2 ^ i = (x.toNat - 2 ^ 63) / 2 ^ i + 2 * q := by
            have h := Nat.add_mul_div_left (x.toNat - 2 ^ 63) (2 * q) (Nat.two_pow_pos i)
            rw [← hq', ← hsub] at h
            exact h
          have hmodEq : (1 &&& (x.toNat / 2 ^ i)) = (1 &&& ((x.toNat - 2 ^ 63) / 2 ^ i)) := by
            rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]; omega
          rw [hmodEq]
        · have hge64 : 64 ≤ i := by omega
          have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge64
          rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlo : x.toNat < 2 ^ 63 := by omega
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_two_pow]
      by_cases hi : i = 63
      · subst hi
        have h1 : x.toNat.testBit 63 = false := Nat.testBit_lt_two_pow hlo
        have h2 : (x.toNat + 2 ^ 63).testBit 63 = true := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : (x.toNat + 2 ^ 63) / 2 ^ 63 = 1 := by omega
          simp [this]
        simp [h1, h2]
      · simp only [Ne.symm hi, decide_false, Bool.bne_false]
        by_cases hlt63 : i < 63
        · have hmod : 2 ^ (i + 1) ∣ 2 ^ 63 := Nat.pow_dvd_pow 2 (by omega)
          obtain ⟨q, hq⟩ := hmod
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hd : 2 ^ i * 2 = 2 ^ (i + 1) := by rw [Nat.pow_succ]
          have hq' : 2 ^ 63 = 2 ^ i * (2 * q) := by rw [hq, ← hd, Nat.mul_assoc]
          have hdiv : (x.toNat + 2 ^ 63) / 2 ^ i = x.toNat / 2 ^ i + 2 * q := by
            rw [hq']
            exact Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)
          have hmodEq : (1 &&& ((x.toNat + 2 ^ 63) / 2 ^ i)) = (1 &&& (x.toNat / 2 ^ i)) := by
            rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]; omega
          rw [hmodEq]
        · have hge64 : 64 ≤ i := by omega
          have hpow : 2 ^ 64 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge64
          rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  rw [hlt a, hlt b, BitVec.slt_eq_decide]
  have ha := a.isLt
  have hb := b.isLt
  have hInt : ∀ x : BitVec 64,
      x.toInt = if x.msb then (x.toNat : Int) - (2 ^ 64 : Int) else (x.toNat : Int) := by
    intro x
    rw [BitVec.toInt_eq_msb_cond]
    cases x.msb <;> simp
  rw [hInt a, hInt b]
  have haM : a.msb = decide (2 ^ 63 ≤ a.toNat) := BitVec.msb_eq_decide (x := a)
  have hbM : b.msb = decide (2 ^ 63 ≤ b.toNat) := BitVec.msb_eq_decide (x := b)
  cases hma : a.msb <;> cases hmb : b.msb <;> rw [hma] at haM <;> rw [hmb] at hbM
  · have h1 : a.toNat < 2 ^ 63 := Nat.lt_of_not_ge (of_decide_eq_false haM.symm)
    have h2 : b.toNat < 2 ^ 63 := Nat.lt_of_not_ge (of_decide_eq_false hbM.symm)
    simp only [Bool.false_eq_true, ↓reduceIte]; apply decide_eq_decide.mpr; omega
  · have h1 : a.toNat < 2 ^ 63 := Nat.lt_of_not_ge (of_decide_eq_false haM.symm)
    have h2 : 2 ^ 63 ≤ b.toNat := of_decide_eq_true hbM.symm
    simp only [Bool.false_eq_true, ↓reduceIte]; apply decide_eq_decide.mpr; omega
  · have h1 : 2 ^ 63 ≤ a.toNat := of_decide_eq_true haM.symm
    have h2 : b.toNat < 2 ^ 63 := Nat.lt_of_not_ge (of_decide_eq_false hbM.symm)
    simp only [Bool.false_eq_true, ↓reduceIte]; apply decide_eq_decide.mpr; omega
  · have h1 : 2 ^ 63 ≤ a.toNat := of_decide_eq_true haM.symm
    have h2 : 2 ^ 63 ≤ b.toNat := of_decide_eq_true hbM.symm
    simp only [↓reduceIte]; apply decide_eq_decide.mpr; omega

/-- Lower any Pancake `Cmp` into a canonical mask `W .mask`. -/
def cmpMaskW : Cmp → W .u64 → W .u64 → SemM (W .mask)
  | .Equal, a, b => a === b
  | .NotEqual, a, b => do let d ← a ^w b; neZeroW d
  | .Lower, a, b => a <w b
  | .NotLower, a, b => do let m ← a <w b; ~w m
  | .Less, a, b => do
    let msb ← constW 0x8000000000000000#64
    let a' ← a ^w msb
    let b' ← b ^w msb
    a' <w b'
  | .NotLess, a, b => do
    let msb ← constW 0x8000000000000000#64
    let a' ← a ^w msb
    let b' ← b ^w msb
    let m ← a' <w b'
    ~w m
  | .Test, a, b => do let x ← a &&w b; isZeroW x
  | .NotTest, a, b => do let x ← a &&w b; neZeroW x

/-- Lower any Pancake `Cmp` into a canonical `0/1` `W .u64` (`boolWord (wordCmp c a b)`). -/
def cmpWW (c : Cmp) (a b : W .u64) : SemM (W .u64) := do
  let m ← cmpMaskW c a b
  maskToBoolWordW m

private theorem not_maskOf' (b : Bool) : ~~~(maskOf b) = maskOf (!b) := by
  cases b <;> decide

theorem wp_cmpMaskW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (c : Cmp) {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (cmpMaskW c a b) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = maskOf (wordCmp c (V a.id) (V b.id))) := by
  cases c with
  | Equal =>
    refine (wp_eqW ha hb).weaken fun w n' _ _ ⟨hn, hw, hl, hv⟩ => ?_
    refine ⟨hn, hw, hl, ?_⟩
    rw [hv]
    by_cases h : V a.id = V b.id
    · simp [wordCmp, h]
    · have hbeq : (V a.id == V b.id) = false := beq_false_of_ne h
      simp [wordCmp, h, hbeq]
  | NotEqual =>
    unfold cmpMaskW
    apply (wp_xorW ha hb).step; intro d n₁ _ _ ⟨hn₁, hd, hl₁, hvd⟩
    refine (wp_neZeroW hd).weaken fun w n₂ _ _ ⟨hn₂, hw, hl₂, hvw⟩ => ?_
    refine ⟨Nat.lt_trans hn₁ hn₂, hw, hl₂.trans hl₁, ?_⟩
    rw [hvw, hvd]
    by_cases h : V a.id = V b.id
    · simp [wordCmp, h]
    · have hnz : V a.id ^^^ V b.id ≠ 0#64 := fun hz => h (BitVec.xor_eq_zero_iff.1 hz)
      have hne : (V a.id != V b.id) = true := by simp [bne, h]
      simp [wordCmp, hnz, hne]
  | Lower =>
    refine (wp_ltW ha hb).weaken fun w n' _ _ ⟨hn, hw, hl, hv⟩ => ?_
    refine ⟨hn, hw, hl, ?_⟩; rw [hv]; rfl
  | NotLower =>
    unfold cmpMaskW
    apply (wp_ltW ha hb).step; intro m n₁ _ _ ⟨hn₁, hm, hl₁, hvm⟩
    refine (wp_notW hm).weaken fun w n₂ _ _ ⟨hn₂, hw, hl₂, hvw⟩ => ?_
    refine ⟨Nat.lt_trans hn₁ hn₂, hw, hl₂.trans hl₁, ?_⟩
    rw [hvw, hvm, not_maskOf']; rfl
  | Less =>
    unfold cmpMaskW
    apply (wp_constW 0x8000000000000000#64).step; intro msb n₁ _ hle₁ ⟨hn₁, hmsb, hl₁, hvmsb⟩
    apply (wp_xorW (Nat.lt_of_lt_of_le ha hle₁) hmsb).step; intro a' n₂ _ hle₂ ⟨hn₂, ha', hl₂, hva'⟩
    apply (wp_xorW (Nat.lt_of_lt_of_le hb (Nat.le_trans hle₁ hle₂)) (Nat.lt_of_lt_of_le hmsb hle₂)).step
    intro b' n₃ _ hle₃ ⟨hn₃, hb', hl₃, hvb'⟩
    refine (wp_ltW (Nat.lt_of_lt_of_le ha' hle₃) hb').weaken fun w n₄ _ _ ⟨hn₄, hw, hl₄, hvw⟩ => ?_
    refine ⟨Nat.lt_trans hn₁ (Nat.lt_trans hn₂ (Nat.lt_trans hn₃ hn₄)), hw,
      hl₄.trans (hl₃.trans (hl₂.trans hl₁)), ?_⟩
    rw [hvw, hva', hvb', hvmsb, ← slt_iff_xor_msb_ult]; rfl
  | NotLess =>
    unfold cmpMaskW
    apply (wp_constW 0x8000000000000000#64).step; intro msb n₁ _ hle₁ ⟨hn₁, hmsb, hl₁, hvmsb⟩
    apply (wp_xorW (Nat.lt_of_lt_of_le ha hle₁) hmsb).step; intro a' n₂ _ hle₂ ⟨hn₂, ha', hl₂, hva'⟩
    apply (wp_xorW (Nat.lt_of_lt_of_le hb (Nat.le_trans hle₁ hle₂)) (Nat.lt_of_lt_of_le hmsb hle₂)).step
    intro b' n₃ _ hle₃ ⟨hn₃, hb', hl₃, hvb'⟩
    apply (wp_ltW (Nat.lt_of_lt_of_le ha' hle₃) hb').step; intro m n₄ _ _ ⟨hn₄, hm, hl₄, hvm⟩
    refine (wp_notW hm).weaken fun w n₅ _ _ ⟨hn₅, hw, hl₅, hvw⟩ => ?_
    refine ⟨Nat.lt_trans hn₁ (Nat.lt_trans hn₂ (Nat.lt_trans hn₃ (Nat.lt_trans hn₄ hn₅))), hw,
      hl₅.trans (hl₄.trans (hl₃.trans (hl₂.trans hl₁))), ?_⟩
    rw [hvw, hvm, hva', hvb', hvmsb, ← slt_iff_xor_msb_ult, not_maskOf']; rfl
  | Test =>
    unfold cmpMaskW
    apply (wp_andW ha hb).step; intro x n₁ _ _ ⟨hn₁, hx, hl₁, hvx⟩
    refine (wp_isZeroW hx).weaken fun w n₂ _ _ ⟨hn₂, hw, hl₂, hvw⟩ => ?_
    refine ⟨Nat.lt_trans hn₁ hn₂, hw, hl₂.trans hl₁, ?_⟩
    rw [hvw, hvx]
    by_cases h : (V a.id &&& V b.id) = 0#64
    · simp [wordCmp, h]
    · have hbeq : ((V a.id &&& V b.id) == 0#64) = false := beq_false_of_ne h
      simp [wordCmp, h, hbeq]
  | NotTest =>
    unfold cmpMaskW
    apply (wp_andW ha hb).step; intro x n₁ _ _ ⟨hn₁, hx, hl₁, hvx⟩
    refine (wp_neZeroW hx).weaken fun w n₂ _ _ ⟨hn₂, hw, hl₂, hvw⟩ => ?_
    refine ⟨Nat.lt_trans hn₁ hn₂, hw, hl₂.trans hl₁, ?_⟩
    rw [hvw, hvx]
    by_cases h : (V a.id &&& V b.id) = 0#64
    · simp [wordCmp, h]
    · have hne : ((V a.id &&& V b.id) != 0#64) = true := by simp [bne, h]
      simp [wordCmp, h, hne]

theorem wp_cmpWW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (c : Cmp) {a b : W .u64} (ha : a.id < n) (hb : b.id < n) :
    SemWP V g gVal n es (cmpWW c a b) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = boolWord (wordCmp c (V a.id) (V b.id))) := by
  unfold cmpWW
  apply (wp_cmpMaskW c ha hb).step; intro m n₁ _ _ ⟨hn₁, hm, hl₁, hvm⟩
  refine (wp_maskToBoolWordW hm hvm).weaken fun w n₂ _ _ ⟨hn₂, hw, hl₂, hvw⟩ => ?_
  exact ⟨Nat.lt_trans hn₁ hn₂, hw, hl₂.trans hl₁, hvw⟩

/-- Lower any Pancake `Shift` (with `k < 64`) to `SemM`. -/
def shiftWW : Shift → W .u64 → Nat → SemM (W .u64)
  | .Lsl, a, k => shlW a (UInt8.ofNat k)
  | .Lsr, a, k => shrW a (UInt8.ofNat k)
  | .Asr, a, k => sarW a (UInt8.ofNat k)
  | .Ror, a, k => rotr64W a (UInt8.ofNat k)

theorem wp_shiftWW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}
    (sh : Shift) {a : W .u64} {k : Nat} (ha : a.id < n) (hk : k < 64) :
    SemWP V g gVal n es (shiftWW sh a k) (fun w n' es' =>
      n < n' ∧ w.id < n' ∧ es'.log = es.log ∧ V w.id = shiftW sh (V a.id) k) := by
  have hu8 : (UInt8.ofNat k).toNat = k := Dsig.Compiler.SlabKeccak.u8_toNat_ofNat k (by omega)
  cases sh with
  | Lsl =>
    refine (wp_shlW ha).weaken fun w n' _ _ ⟨hn, hw, hl, hv⟩ => ?_
    refine ⟨hn, hw, hl, ?_⟩
    rw [hv, hu8]; simp [shiftW]
  | Lsr =>
    refine (wp_shrW ha).weaken fun w n' _ _ ⟨hn, hw, hl, hv⟩ => ?_
    refine ⟨hn, hw, hl, ?_⟩
    rw [hv, hu8]; simp [shiftW]
  | Asr =>
    refine (wp_sarW ha).weaken fun w n' _ _ ⟨hn, hw, hl, hv⟩ => ?_
    refine ⟨hn, hw, hl, ?_⟩
    rw [hv, hu8, Nat.min_eq_left (by omega)]; rfl
  | Ror =>
    refine (wp_rotr64W ha).weaken fun w n' _ _ ⟨hn, hw, hl, hv⟩ => ?_
    refine ⟨hn, hw, hl, ?_⟩
    rw [hv, hu8, Nat.mod_eq_of_lt hk]; rfl

/-- Compile any `FExp` into pure `SemM` SSA operations emitting `RamEventW`s matching `texecE`. -/
def compileFExp (respsW : List (W .u64)) (enW : W .mask) (off : Nat) (stW : TStW) :
    FExp → SemM (W .u64 × List RamEventW)
  | .const w => do
    let c ← constW w
    return (c, [])
  | .var i =>
    match stW.varsW[i]? with
    | some v => pure (v, [])
    | none => do
      let z ← constW 0#64
      return (z, [])
  | .load a => do
    let (addrW, evsA) ← compileFExp respsW enW off stW a
    let isWr ← falseW
    let respW := respsW.getD (off + a.loads) ⟨0⟩
    return (respW, evsA ++ [⟨enW, isWr, addrW, respW⟩])
  | .op o a b => do
    let (va, ea) ← compileFExp respsW enW off stW a
    let (vb, eb) ← compileFExp respsW enW (off + a.loads) stW b
    let v ← binopWW o va vb
    return (v, ea ++ eb)
  | .mul a b => do
    let (va, ea) ← compileFExp respsW enW off stW a
    let (vb, eb) ← compileFExp respsW enW (off + a.loads) stW b
    let v ← mulLoW va vb
    return (v, ea ++ eb)
  | .cmp c a b => do
    let (va, ea) ← compileFExp respsW enW off stW a
    let (vb, eb) ← compileFExp respsW enW (off + a.loads) stW b
    let v ← cmpWW c va vb
    return (v, ea ++ eb)
  | .shift sh a k => do
    let (va, ea) ← compileFExp respsW enW off stW a
    let v ← shiftWW sh va k
    return (v, ea)

/-- **Structural WP Soundness of `compileFExp` (`wp_compileFExp`):**
`compileFExp` performs zero arena/hash effects (`es'.log = es.log`), preserves all wire bounds,
and evaluates to the EXACT value and `RamEvent` list of `TwistRam.texecE`! -/
theorem wp_compileFExp {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    (respsW : List (W .u64)) (resps : Nat → Word)
    (hRespsVal : ∀ k, k < respsW.length → V (respsW.getD k ⟨0⟩).id = resps k)
    (enW : W .mask) (en : Bool) (stW : TStW) (s : TSt) (nv : Nat)
    (hEnVal : V enW.id = maskOf en) (hStVal : stW.Matches V s) (hVarsLen : s.vars.length = nv) :
    ∀ (e : FExp) (off n : Nat) (es : ESt),
      e.WF ⟨nv, 0, 0⟩ →
      off + e.loads ≤ respsW.length →
      (∀ r ∈ respsW, r.id < n) →
      enW.id < n →
      stW.AllLt n →
      SemWP V g gVal n es (compileFExp respsW enW off stW e) (fun res n' es' =>
        n ≤ n' ∧
        res.1.id < n' ∧
        (∀ ev ∈ res.2, ev.AllLt n') ∧
        es'.log = es.log ∧
        V res.1.id = (texecE resps en off s e).1 ∧
        EventsMatch V res.2 (texecE resps en off s e).2)
  | .const w, off, n, es, _, _, _, _, _ => by
    unfold compileFExp
    apply (wp_constW w).step; intro c n' _ _ ⟨hn, hc, hlog, hvc⟩
    exact SemWP.pure fun _ _ _ => ⟨Nat.le_of_lt hn, hc, (fun _ h => nomatch h), hlog, hvc, EventsMatch.nil⟩
  | .var i, off, n, es, hwf, _, _, _, hstLt => by
    unfold compileFExp
    have hlenW : stW.varsW.length = nv := by
      have := congrArg List.length hStVal.1; simp only [List.length_map] at this; omega
    have hi : i < stW.varsW.length := by rw [hlenW]; exact hwf
    simp only [List.getElem?_eq_getElem hi]
    refine SemWP.pure fun _ _ _ => ?_
    have hmem : stW.varsW[i] ∈ stW.varsW := List.getElem_mem hi
    have hval : V (stW.varsW[i]).id = s.vars.getD i 0 := by
      have hi' : i < s.vars.length := by omega
      have hmap := congrArg (fun l => l.getD i 0) hStVal.1
      simpa [List.getD_eq_getElem?_getD, hi, hi'] using hmap
    exact ⟨Nat.le_refl n, hstLt.1 _ hmem, (fun _ h => nomatch h), rfl, hval, EventsMatch.nil⟩
  | .load a, off, n, es, hwf, hbound, hRLt, hEnLt, hstLt => by
    unfold compileFExp
    simp only [FExp.loads] at hbound
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      a off n es hwf (by omega) hRLt hEnLt hstLt).step
    intro ⟨addrW, evsA⟩ n₁ es₁ hle₁ ⟨_, haddrLt, hevsALt, hlog₁, hvAddr, hevsAMatch⟩
    dsimp only at haddrLt hevsALt hvAddr hevsAMatch
    apply (wp_falseW (V := V) (g := g) (gVal := gVal) (n := n₁) (es := es₁)).step
    intro isWr n₂ es₂ hle₂ ⟨_, hisWrLt, hlog₂, hvisWr⟩
    refine SemWP.pure fun _ _ _ => ?_
    have hidx : off + a.loads < respsW.length := by omega
    have hle12 : n ≤ n₂ := Nat.le_trans hle₁ hle₂
    have hgetEq : respsW.getD (off + a.loads) ⟨0⟩ = respsW[off + a.loads] := by
      simp [List.getD_eq_getElem?_getD, hidx]
    have hrespLt : (respsW.getD (off + a.loads) ⟨0⟩).id < n₂ := by
      rw [hgetEq]; exact Nat.lt_of_lt_of_le (hRLt _ (List.getElem_mem hidx)) hle12
    have hrespVal : V (respsW.getD (off + a.loads) ⟨0⟩).id = resps (off + a.loads) :=
      hRespsVal (off + a.loads) hidx
    refine ⟨hle12, hrespLt, ?_, hlog₂.trans hlog₁, hrespVal, ?_⟩
    · intro ev hev
      rcases List.mem_append.mp hev with h1 | h2
      · exact (hevsALt ev h1).mono hle₂
      · simp only [List.mem_singleton] at h2; subst h2
        exact ⟨Nat.lt_of_lt_of_le hEnLt hle12, hisWrLt, Nat.lt_of_lt_of_le haddrLt hle₂, hrespLt⟩
    · exact EventsMatch.append hevsAMatch
        (EventsMatch.cons ⟨hEnVal, hvisWr, hvAddr, hrespVal⟩ EventsMatch.nil)
  | .op o a b, off, n, es, hwf, hbound, hRLt, hEnLt, hstLt => by
    unfold compileFExp
    simp only [FExp.loads] at hbound
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      a off n es hwf.1 (by omega) hRLt hEnLt hstLt).step
    intro ⟨va, ea⟩ n₁ es₁ hle₁ ⟨_, hvaLt, heaLt, hlog₁, hvaVal, heaMatch⟩
    dsimp only at hvaLt heaLt hvaVal heaMatch
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      b (off + a.loads) n₁ es₁ hwf.2 (by omega)
      (fun r hr => Nat.lt_of_lt_of_le (hRLt r hr) hle₁)
      (Nat.lt_of_lt_of_le hEnLt hle₁) (hstLt.mono hle₁)).step
    intro ⟨vb, eb⟩ n₂ es₂ hle₂ ⟨_, hvbLt, hebLt, hlog₂, hvbVal, hebMatch⟩
    dsimp only at hvbLt hebLt hvbVal hebMatch
    apply (wp_binopWW o (Nat.lt_of_lt_of_le hvaLt hle₂) hvbLt).step
    intro v n₃ es₃ hle₃ ⟨_, hvLt, hlog₃, hvVal⟩
    refine SemWP.pure fun _ _ _ => ?_
    refine ⟨Nat.le_trans hle₁ (Nat.le_trans hle₂ hle₃), hvLt, ?_,
      hlog₃.trans (hlog₂.trans hlog₁), by simp [texecE, hvVal, hvaVal, hvbVal],
      EventsMatch.append heaMatch hebMatch⟩
    intro ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact (heaLt ev h1).mono (Nat.le_trans hle₂ hle₃)
    · exact (hebLt ev h2).mono hle₃
  | .mul a b, off, n, es, hwf, hbound, hRLt, hEnLt, hstLt => by
    unfold compileFExp
    simp only [FExp.loads] at hbound
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      a off n es hwf.1 (by omega) hRLt hEnLt hstLt).step
    intro ⟨va, ea⟩ n₁ es₁ hle₁ ⟨_, hvaLt, heaLt, hlog₁, hvaVal, heaMatch⟩
    dsimp only at hvaLt heaLt hvaVal heaMatch
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      b (off + a.loads) n₁ es₁ hwf.2 (by omega)
      (fun r hr => Nat.lt_of_lt_of_le (hRLt r hr) hle₁)
      (Nat.lt_of_lt_of_le hEnLt hle₁) (hstLt.mono hle₁)).step
    intro ⟨vb, eb⟩ n₂ es₂ hle₂ ⟨_, hvbLt, hebLt, hlog₂, hvbVal, hebMatch⟩
    dsimp only at hvbLt hebLt hvbVal hebMatch
    apply (wp_mulLoW (Nat.lt_of_lt_of_le hvaLt hle₂) hvbLt).step
    intro v n₃ es₃ hle₃ ⟨_, hvLt, hlog₃, hvVal⟩
    refine SemWP.pure fun _ _ _ => ?_
    refine ⟨Nat.le_trans hle₁ (Nat.le_trans hle₂ hle₃), hvLt, ?_,
      hlog₃.trans (hlog₂.trans hlog₁), by simp [texecE, hvVal, hvaVal, hvbVal],
      EventsMatch.append heaMatch hebMatch⟩
    intro ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact (heaLt ev h1).mono (Nat.le_trans hle₂ hle₃)
    · exact (hebLt ev h2).mono hle₃
  | .cmp c a b, off, n, es, hwf, hbound, hRLt, hEnLt, hstLt => by
    unfold compileFExp
    simp only [FExp.loads] at hbound
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      a off n es hwf.1 (by omega) hRLt hEnLt hstLt).step
    intro ⟨va, ea⟩ n₁ es₁ hle₁ ⟨_, hvaLt, heaLt, hlog₁, hvaVal, heaMatch⟩
    dsimp only at hvaLt heaLt hvaVal heaMatch
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      b (off + a.loads) n₁ es₁ hwf.2 (by omega)
      (fun r hr => Nat.lt_of_lt_of_le (hRLt r hr) hle₁)
      (Nat.lt_of_lt_of_le hEnLt hle₁) (hstLt.mono hle₁)).step
    intro ⟨vb, eb⟩ n₂ es₂ hle₂ ⟨_, hvbLt, hebLt, hlog₂, hvbVal, hebMatch⟩
    dsimp only at hvbLt hebLt hvbVal hebMatch
    apply (wp_cmpWW c (Nat.lt_of_lt_of_le hvaLt hle₂) hvbLt).step
    intro v n₃ es₃ hle₃ ⟨_, hvLt, hlog₃, hvVal⟩
    refine SemWP.pure fun _ _ _ => ?_
    refine ⟨Nat.le_trans hle₁ (Nat.le_trans hle₂ hle₃), hvLt, ?_,
      hlog₃.trans (hlog₂.trans hlog₁), by simp [texecE, hvVal, hvaVal, hvbVal],
      EventsMatch.append heaMatch hebMatch⟩
    intro ev hev
    rcases List.mem_append.mp hev with h1 | h2
    · exact (heaLt ev h1).mono (Nat.le_trans hle₂ hle₃)
    · exact (hebLt ev h2).mono hle₃
  | .shift sh a k, off, n, es, hwf, hbound, hRLt, hEnLt, hstLt => by
    unfold compileFExp
    simp only [FExp.loads] at hbound
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      a off n es hwf.2 hbound hRLt hEnLt hstLt).step
    intro ⟨va, ea⟩ n₁ es₁ hle₁ ⟨_, hvaLt, heaLt, hlog₁, hvaVal, heaMatch⟩
    dsimp only at hvaLt heaLt hvaVal heaMatch
    apply (wp_shiftWW sh hvaLt hwf.1).step
    intro v n₂ es₂ hle₂ ⟨_, hvLt, hlog₂, hvVal⟩
    refine SemWP.pure fun _ _ _ => ?_
    refine ⟨Nat.le_trans hle₁ hle₂, hvLt, fun ev hev => (heaLt ev hev).mono hle₂,
      hlog₂.trans hlog₁, by simp [texecE, hvVal, hvaVal], heaMatch⟩

/-- Bounded loop lowering matching `TwistRam.tloop` step-for-step. -/
def compileFLoop (respsW : List (W .u64)) (c : FExp)
    (compileBody : W .mask → Nat → TStW → SemM (TStW × List RamEventW)) (bEvs : Nat) :
    Nat → W .mask → Nat → TStW → SemM (TStW × List RamEventW)
  | 0, enW, off, stW => do
    let (cv, evsC) ← compileFExp respsW enW off stW c
    let cZero ← isZeroW cv
    let notEn ← ~w enW
    let okStep ← notEn ||w cZero
    let ok' ← stW.okW &&w okStep
    return ({ stW with okW := ok' }, evsC)
  | bound + 1, enW, off, stW => do
    let (cv, evsC) ← compileFExp respsW enW off stW c
    let cNz ← neZeroW cv
    let liveW ← enW &&w cNz
    let notLive ← ~w liveW
    let clkNz ← neZeroW stW.clockW
    let clkOk ← notLive ||w clkNz
    let ok1 ← stW.okW &&w clkOk
    let clkDec ← subKW stW.clockW 1#64
    let clk1 ← muxW liveW clkDec stW.clockW
    let st1 : TStW := { stW with okW := ok1, clockW := clk1 }
    let (stB, evsB) ← compileBody liveW (off + c.loads) st1
    let (stR, evsR) ← compileFLoop respsW c compileBody bEvs bound liveW (off + c.loads + bEvs) stB
    return (stR, evsC ++ evsB ++ evsR)

/-- Compile any `FStmt` into pure `SemM` SSA operations emitting `RamEventW`s matching `texec`. -/
def compileFStmt (respsW : List (W .u64)) :
    FStmt → W .mask → Nat → TStW → SemM (TStW × List RamEventW)
  | .skip, _, _, stW => pure (stW, [])
  | .assign i e, enW, off, stW => do
    let (valW, evsE) ← compileFExp respsW enW off stW e
    match stW.varsW[i]? with
    | some oldW =>
      let updW ← muxW enW valW oldW
      return ({ stW with varsW := stW.varsW.set i updW }, evsE)
    | none =>
      return (stW, evsE)
  | .store a v, enW, off, stW => do
    let (addrW, evsA) ← compileFExp respsW enW off stW a
    let (valW, evsV) ← compileFExp respsW enW (off + a.loads) stW v
    let isWr ← trueW
    return (stW, evsA ++ evsV ++ [⟨enW, isWr, addrW, valW⟩])
  | .seq a b, enW, off, stW => do
    let (stA, evsA) ← compileFStmt respsW a enW off stW
    let (stB, evsB) ← compileFStmt respsW b enW (off + a.ramEvents) stA
    return (stB, evsA ++ evsB)
  | .ite c t e, enW, off, stW => do
    let (cv, evsC) ← compileFExp respsW enW off stW c
    let cNz ← neZeroW cv
    let notNz ← ~w cNz
    let enT ← enW &&w cNz
    let enE ← enW &&w notNz
    let (stT, evsT) ← compileFStmt respsW t enT (off + c.loads) stW
    let (stE, evsE) ← compileFStmt respsW e enE (off + c.loads + t.ramEvents) stT
    return (stE, evsC ++ evsT ++ evsE)
  | .while bound c b, enW, off, stW =>
    compileFLoop respsW c (compileFStmt respsW b) b.ramEvents bound enW off stW

private theorem maskOf_and (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by
  cases a <;> cases b <;> decide

private theorem maskOf_or (a b : Bool) : maskOf a ||| maskOf b = maskOf (a || b) := by
  cases a <;> cases b <;> decide

private theorem maskOf_getLsbD_zero' (b : Bool) : (maskOf b).getLsbD 0 = b := by
  cases b <;> decide

private theorem map_set_eq_set_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (x : α), (xs.set i x).map f = (xs.map f).set i (f x)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, x => by simp [map_set_eq_set_map f xs i x]

private theorem list_mem_set {α : Type} :
    ∀ (xs : List α) (i : Nat) (x y : α), y ∈ xs.set i x → y = x ∨ y ∈ xs
  | [], _, _, _, h => nomatch h
  | a :: xs, 0, x, y, h => by
    simp only [List.set_cons_zero, List.mem_cons] at h
    rcases h with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem a hy)
  | a :: xs, i + 1, x, y, h => by
    simp only [List.set_cons_succ, List.mem_cons] at h
    rcases h with rfl | hy
    · exact Or.inr List.mem_cons_self
    · rcases list_mem_set xs i x y hy with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem a hmem)

private theorem decide_ne_eq_bne (a b : BitVec 64) : decide (a ≠ b) = (a != b) := by
  by_cases h : a = b <;> simp [bne, h]

private theorem wp_compileFLoop {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    (respsW : List (W .u64)) (resps : Nat → Word)
    (hRespsVal : ∀ k, k < respsW.length → V (respsW.getD k ⟨0⟩).id = resps k)
    (c : FExp) (nv bEvs : Nat) (hcWf : c.WF ⟨nv, 0, 0⟩)
    (compileBody : W .mask → Nat → TStW → SemM (TStW × List RamEventW))
    (body : Bool → Nat → TSt → TSt × List RamEvent)
    (hBodyLen : ∀ en off s, (body en off s).1.vars.length = s.vars.length)
    (hBodyWP : ∀ (enW : W .mask) (en : Bool) (off n : Nat) (es : ESt) (stW : TStW) (s : TSt),
      off + bEvs ≤ respsW.length →
      V enW.id = maskOf en →
      stW.Matches V s →
      s.vars.length = nv →
      (∀ r ∈ respsW, r.id < n) →
      enW.id < n →
      stW.AllLt n →
      SemWP V g gVal n es (compileBody enW off stW) (fun res n' es' =>
        n ≤ n' ∧
        res.1.AllLt n' ∧
        (∀ ev ∈ res.2, ev.AllLt n') ∧
        es'.log = es.log ∧
        res.1.Matches V (body en off s).1 ∧
        EventsMatch V res.2 (body en off s).2)) :
    ∀ (bound : Nat) (enW : W .mask) (en : Bool) (off n : Nat) (es : ESt) (stW : TStW) (s : TSt),
      off + (bound * (c.loads + bEvs) + c.loads) ≤ respsW.length →
      V enW.id = maskOf en →
      stW.Matches V s →
      s.vars.length = nv →
      (∀ r ∈ respsW, r.id < n) →
      enW.id < n →
      stW.AllLt n →
      SemWP V g gVal n es (compileFLoop respsW c compileBody bEvs bound enW off stW) (fun res n' es' =>
        n ≤ n' ∧
        res.1.AllLt n' ∧
        (∀ ev ∈ res.2, ev.AllLt n') ∧
        es'.log = es.log ∧
        res.1.Matches V (tloop resps c body bEvs bound en off s).1 ∧
        EventsMatch V res.2 (tloop resps c body bEvs bound en off s).2)
  | 0, enW, en, off, n, es, stW, s, hbound, hEnVal, hStVal, hVarsLen, hRLt, hEnLt, hstLt => by
    unfold compileFLoop
    simp only [Nat.zero_mul, Nat.zero_add] at hbound
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      c off n es hcWf hbound hRLt hEnLt hstLt).step
    intro ⟨cv, evsC⟩ n₁ es₁ hle₁ ⟨_, hcvLt, hevsCLt, hlog₁, hcvVal, hevsCMatch⟩
    dsimp only at hcvLt hevsCLt hcvVal hevsCMatch
    apply (wp_isZeroW hcvLt).step; intro cZero n₂ _ hle₂ ⟨_, hcZeroLt, hlog₂, hvcZero⟩
    apply (wp_notW (Nat.lt_of_lt_of_le hEnLt (Nat.le_trans hle₁ hle₂))).step
    intro notEn n₃ _ hle₃ ⟨_, hnotEnLt, hlog₃, hvnotEn⟩
    apply (wp_orW hnotEnLt (Nat.lt_of_lt_of_le hcZeroLt hle₃)).step
    intro okStep n₄ _ hle₄ ⟨_, hokStepLt, hlog₄, hvokStep⟩
    apply (wp_andW (Nat.lt_of_lt_of_le hstLt.2.2 (Nat.le_trans hle₁ (Nat.le_trans hle₂ (Nat.le_trans hle₃ hle₄)))) hokStepLt).step
    intro ok' n₅ _ hle₅ ⟨_, hok'Lt, hlog₅, hvok'⟩
    refine SemWP.pure fun _ _ _ => ?_
    have hle15 : n ≤ n₅ := Nat.le_trans hle₁ (Nat.le_trans hle₂ (Nat.le_trans hle₃ (Nat.le_trans hle₄ hle₅)))
    have hle25 : n₁ ≤ n₅ := Nat.le_trans hle₂ (Nat.le_trans hle₃ (Nat.le_trans hle₄ hle₅))
    refine ⟨hle15, ⟨fun w hw => Nat.lt_of_lt_of_le (hstLt.1 w hw) hle15,
      Nat.lt_of_lt_of_le hstLt.2.1 hle15, hok'Lt⟩,
      fun ev hev => (hevsCLt ev hev).mono hle25,
      hlog₅.trans (hlog₄.trans (hlog₃.trans (hlog₂.trans hlog₁))), ?_, hevsCMatch⟩
    refine ⟨hStVal.1, hStVal.2.1, ?_⟩
    rw [hvok', hStVal.2.2, hvokStep, hvnotEn, hEnVal, not_maskOf', hvcZero, hcvVal,
        maskOf_or, maskOf_and]
    have hcz : decide ((texecE resps en off s c).1 = 0#64) = ((texecE resps en off s c).1 == 0) := by
      by_cases h : (texecE resps en off s c).1 = 0#64 <;> simp [h]
    rw [hcz]; rfl
  | bound + 1, enW, en, off, n, es, stW, s, hbound, hEnVal, hStVal, hVarsLen, hRLt, hEnLt, hstLt => by
    unfold compileFLoop
    have hstepBound : (bound + 1) * (c.loads + bEvs) + c.loads =
        c.loads + bEvs + (bound * (c.loads + bEvs) + c.loads) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      c off n es hcWf (by omega) hRLt hEnLt hstLt).step
    intro ⟨cv, evsC⟩ n₁ es₁ hle₁ ⟨_, hcvLt, hevsCLt, hlog₁, hcvVal, hevsCMatch⟩
    dsimp only at hcvLt hevsCLt hcvVal hevsCMatch
    apply (wp_neZeroW hcvLt).step; intro cNz n₂ _ hle₂ ⟨_, hcNzLt, hlog₂, hvcNz⟩
    apply (wp_andW (Nat.lt_of_lt_of_le hEnLt (Nat.le_trans hle₁ hle₂)) hcNzLt).step
    intro liveW n₃ _ hle₃ ⟨_, hliveLt, hlog₃, hvlive⟩
    apply (wp_notW hliveLt).step; intro notLive n₄ _ hle₄ ⟨_, hnotLiveLt, hlog₄, hvnotLive⟩
    have hle14 : n ≤ n₄ := Nat.le_trans hle₁ (Nat.le_trans hle₂ (Nat.le_trans hle₃ hle₄))
    apply (wp_neZeroW (Nat.lt_of_lt_of_le hstLt.2.1 hle14)).step
    intro clkNz n₅ _ hle₅ ⟨_, hclkNzLt, hlog₅, hvclkNz⟩
    apply (wp_orW (Nat.lt_of_lt_of_le hnotLiveLt hle₅) hclkNzLt).step
    intro clkOk n₆ _ hle₆ ⟨_, hclkOkLt, hlog₆, hvclkOk⟩
    have hle16 : n ≤ n₆ := Nat.le_trans hle14 (Nat.le_trans hle₅ hle₆)
    apply (wp_andW (Nat.lt_of_lt_of_le hstLt.2.2 hle16) hclkOkLt).step
    intro ok1 n₇ _ hle₇ ⟨_, hok1Lt, hlog₇, hvok1⟩
    have hle17 : n ≤ n₇ := Nat.le_trans hle16 hle₇
    apply (wp_subKW (k := 1#64) (Nat.lt_of_lt_of_le hstLt.2.1 hle17)).step
    intro clkDec n₈ _ hle₈ ⟨_, hclkDecLt, hlog₈, hvclkDec⟩
    have hle18 : n ≤ n₈ := Nat.le_trans hle17 hle₈
    have hle38 : n₃ ≤ n₈ := Nat.le_trans hle₄ (Nat.le_trans hle₅ (Nat.le_trans hle₆ (Nat.le_trans hle₇ hle₈)))
    apply (wp_muxW (Nat.lt_of_lt_of_le hliveLt hle38) hclkDecLt (Nat.lt_of_lt_of_le hstLt.2.1 hle18)).step
    intro clk1 n₉ es₉ hle₉ ⟨_, hclk1Lt, hlog₉, hvclk1⟩
    have hle19 : n ≤ n₉ := Nat.le_trans hle18 hle₉
    have hle39 : n₃ ≤ n₉ := Nat.le_trans hle38 hle₉
    let live : Bool := en && (texecE resps en off s c).1 != 0
    let s1 : TSt :=
      { s with
        ok := s.ok && (!live || s.clock != 0)
        clock := if live then s.clock - 1 else s.clock }
    have hliveVal' : V liveW.id = maskOf live := by
      rw [hvlive, hEnVal, hvcNz, hcvVal, decide_ne_eq_bne, maskOf_and]; rfl
    have hst1Match : ({ stW with okW := ok1, clockW := clk1 } : TStW).Matches V s1 := by
      refine ⟨hStVal.1, ?_, ?_⟩
      · rw [hvclk1, hliveVal', maskOf_getLsbD_zero', hvclkDec, hStVal.2.1]; rfl
      · rw [hvok1, hStVal.2.2, hvclkOk, hvnotLive, hliveVal', not_maskOf', hvclkNz, hStVal.2.1,
            decide_ne_eq_bne, maskOf_or, maskOf_and]; rfl
    have hst1Lt : ({ stW with okW := ok1, clockW := clk1 } : TStW).AllLt n₉ :=
      ⟨fun w hw => Nat.lt_of_lt_of_le (hstLt.1 w hw) hle19, hclk1Lt,
       Nat.lt_of_lt_of_le hok1Lt (Nat.le_trans hle₈ hle₉)⟩
    apply (hBodyWP liveW live (off + c.loads) n₉ es₉ { stW with okW := ok1, clockW := clk1 } s1
      (by omega) hliveVal' hst1Match hVarsLen
      (fun r hr => Nat.lt_of_lt_of_le (hRLt r hr) hle19)
      (Nat.lt_of_lt_of_le hliveLt hle39) hst1Lt).step
    intro ⟨stB, evsB⟩ n₁₀ es₁₀ hle₁₀ ⟨_, hstBLt, hevsBLt, hlog₁₀, hstBMatch, hevsBMatch⟩
    dsimp only at hstBLt hevsBLt hstBMatch hevsBMatch
    have hle1_10 : n ≤ n₁₀ := Nat.le_trans hle19 hle₁₀
    have hle3_10 : n₃ ≤ n₁₀ := Nat.le_trans hle39 hle₁₀
    apply (wp_compileFLoop respsW resps hRespsVal c nv bEvs hcWf compileBody body hBodyLen hBodyWP
      bound liveW live (off + c.loads + bEvs) n₁₀ es₁₀ stB (body live (off + c.loads) s1).1
      (by omega) hliveVal' hstBMatch (by rw [hBodyLen]; exact hVarsLen)
      (fun r hr => Nat.lt_of_lt_of_le (hRLt r hr) hle1_10)
      (Nat.lt_of_lt_of_le hliveLt hle3_10) hstBLt).step
    intro ⟨stR, evsR⟩ n₁₁ es₁₁ hle₁₁ ⟨_, hstRLt, hevsRLt, hlog₁₁, hstRMatch, hevsRMatch⟩
    dsimp only at hstRLt hevsRLt hstRMatch hevsRMatch
    refine SemWP.pure fun _ _ _ => ?_
    have hlogAll : es₁₁.log = es.log :=
      hlog₁₁.trans (hlog₁₀.trans (hlog₉.trans (hlog₈.trans (hlog₇.trans
        (hlog₆.trans (hlog₅.trans (hlog₄.trans (hlog₃.trans (hlog₂.trans hlog₁)))))))))
    have hleC : n₁ ≤ n₁₁ := Nat.le_trans hle₂ (Nat.le_trans hle₃ (Nat.le_trans hle₄
      (Nat.le_trans hle₅ (Nat.le_trans hle₆ (Nat.le_trans hle₇ (Nat.le_trans hle₈
        (Nat.le_trans hle₉ (Nat.le_trans hle₁₀ hle₁₁))))))))
    refine ⟨Nat.le_trans hle1_10 hle₁₁, hstRLt, ?_, hlogAll, hstRMatch, ?_⟩
    · intro ev hev
      rcases List.mem_append.mp hev with hcb | hr
      · rcases List.mem_append.mp hcb with hc | hb
        · exact (hevsCLt ev hc).mono hleC
        · exact (hevsBLt ev hb).mono hle₁₁
      · exact hevsRLt ev hr
    · exact EventsMatch.append (EventsMatch.append hevsCMatch hevsBMatch) hevsRMatch

/-- **Structural WP Soundness of `compileFStmt` (`wp_compileFStmt`):**
For EVERY well-formed `p : FStmt`, `compileFStmt` performs zero arena/hash effects (`es'.log = es.log`)
and reproduces `TwistRam.texec` bit-for-bit on `(vars, clock, ok)` and the entire emitted `RamEvent`
stream! -/
theorem wp_compileFStmt {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool}
    (respsW : List (W .u64)) (resps : Nat → Word)
    (hRespsVal : ∀ k, k < respsW.length → V (respsW.getD k ⟨0⟩).id = resps k) (nv : Nat) :
    ∀ (p : FStmt) (enW : W .mask) (en : Bool) (off n : Nat) (es : ESt) (stW : TStW) (s : TSt),
      p.WF ⟨nv, 0, 0⟩ →
      off + p.ramEvents ≤ respsW.length →
      V enW.id = maskOf en →
      stW.Matches V s →
      s.vars.length = nv →
      (∀ r ∈ respsW, r.id < n) →
      enW.id < n →
      stW.AllLt n →
      SemWP V g gVal n es (compileFStmt respsW p enW off stW) (fun res n' es' =>
        n ≤ n' ∧
        res.1.AllLt n' ∧
        (∀ ev ∈ res.2, ev.AllLt n') ∧
        es'.log = es.log ∧
        res.1.Matches V (texec resps p en off s).1 ∧
        EventsMatch V res.2 (texec resps p en off s).2)
  | .skip, _, _, _, n, _, _, _, _, _, _, hStVal, _, _, _, hstLt => by
    unfold compileFStmt
    exact SemWP.pure fun _ _ _ => ⟨Nat.le_refl n, hstLt, (fun _ h => nomatch h), rfl, hStVal, EventsMatch.nil⟩
  | .assign i e, enW, en, off, n, es, stW, s, hwf, hbound, hEnVal, hStVal, hVarsLen, hRLt, hEnLt, hstLt => by
    unfold compileFStmt
    simp only [FStmt.ramEvents] at hbound
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      e off n es hwf.2 hbound hRLt hEnLt hstLt).step
    intro ⟨valW, evsE⟩ n₁ es₁ hle₁ ⟨_, hvalLt, hevsELt, hlog₁, hvalVal, hevsEMatch⟩
    dsimp only at hvalLt hevsELt hvalVal hevsEMatch
    have hlenW : stW.varsW.length = nv := by
      have := congrArg List.length hStVal.1; simp only [List.length_map] at this; omega
    have hi : i < stW.varsW.length := by rw [hlenW]; exact hwf.1
    simp only [List.getElem?_eq_getElem hi]
    have holdLt : (stW.varsW[i]).id < n₁ := Nat.lt_of_lt_of_le (hstLt.1 _ (List.getElem_mem hi)) hle₁
    apply (wp_muxW (Nat.lt_of_lt_of_le hEnLt hle₁) hvalLt holdLt).step
    intro updW n₂ _ hle₂ ⟨_, hupdLt, hlog₂, hvupd⟩
    refine SemWP.pure fun _ _ _ => ?_
    have hle12 : n ≤ n₂ := Nat.le_trans hle₁ hle₂
    refine ⟨hle12, ?_, fun ev hev => (hevsELt ev hev).mono hle₂, hlog₂.trans hlog₁, ?_, hevsEMatch⟩
    · refine ⟨fun w hw => ?_, Nat.lt_of_lt_of_le hstLt.2.1 hle12, Nat.lt_of_lt_of_le hstLt.2.2 hle12⟩
      rcases list_mem_set stW.varsW i updW w hw with rfl | hmem
      · exact hupdLt
      · exact Nat.lt_of_lt_of_le (hstLt.1 w hmem) hle12
    · refine ⟨?_, hStVal.2.1, hStVal.2.2⟩
      rw [map_set_eq_set_map, hStVal.1, hvupd, hEnVal, maskOf_getLsbD_zero', hvalVal]
      cases en with
      | true => simp [texec]
      | false =>
        simp only [texec, Bool.false_eq_true, ↓reduceIte]
        have hiS : i < s.vars.length := by omega
        have holdVal : V (stW.varsW[i]).id = s.vars[i] := by
          have hmap := congrArg (fun l => l.getD i 0) hStVal.1
          simpa [List.getD_eq_getElem?_getD, hi, hiS] using hmap
        rw [holdVal]
        apply List.ext_getElem (by simp)
        intro j hj1 hj2
        by_cases hji : j = i
        · subst hji; simp
        · simp
  | .store a v, enW, en, off, n, es, stW, s, hwf, hbound, hEnVal, hStVal, hVarsLen, hRLt, hEnLt, hstLt => by
    unfold compileFStmt
    simp only [FStmt.ramEvents] at hbound
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      a off n es hwf.1 (by omega) hRLt hEnLt hstLt).step
    intro ⟨addrW, evsA⟩ n₁ es₁ hle₁ ⟨_, haddrLt, hevsALt, hlog₁, haddrVal, hevsAMatch⟩
    dsimp only at haddrLt hevsALt haddrVal hevsAMatch
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      v (off + a.loads) n₁ es₁ hwf.2 (by omega)
      (fun r hr => Nat.lt_of_lt_of_le (hRLt r hr) hle₁)
      (Nat.lt_of_lt_of_le hEnLt hle₁) (hstLt.mono hle₁)).step
    intro ⟨valW, evsV⟩ n₂ es₂ hle₂ ⟨_, hvalLt, hevsVLt, hlog₂, hvalVal, hevsVMatch⟩
    dsimp only at hvalLt hevsVLt hvalVal hevsVMatch
    apply (wp_trueW (V := V) (g := g) (gVal := gVal) (n := n₂) (es := es₂)).step
    intro isWr n₃ _ hle₃ ⟨_, hisWrLt, hlog₃, hvisWr⟩
    refine SemWP.pure fun _ _ _ => ?_
    have hle13 : n ≤ n₃ := Nat.le_trans hle₁ (Nat.le_trans hle₂ hle₃)
    refine ⟨hle13, hstLt.mono hle13, ?_, hlog₃.trans (hlog₂.trans hlog₁), hStVal, ?_⟩
    · intro ev hev
      rcases List.mem_append.mp hev with hav | hlast
      · rcases List.mem_append.mp hav with ha | hv
        · exact (hevsALt ev ha).mono (Nat.le_trans hle₂ hle₃)
        · exact (hevsVLt ev hv).mono hle₃
      · simp only [List.mem_singleton] at hlast; subst hlast
        exact ⟨Nat.lt_of_lt_of_le hEnLt hle13, hisWrLt,
          Nat.lt_of_lt_of_le haddrLt (Nat.le_trans hle₂ hle₃), Nat.lt_of_lt_of_le hvalLt hle₃⟩
    · exact EventsMatch.append (EventsMatch.append hevsAMatch hevsVMatch)
        (EventsMatch.cons ⟨hEnVal, hvisWr, haddrVal, hvalVal⟩ EventsMatch.nil)
  | .seq a b, enW, en, off, n, es, stW, s, hwf, hbound, hEnVal, hStVal, hVarsLen, hRLt, hEnLt, hstLt => by
    unfold compileFStmt
    simp only [FStmt.ramEvents] at hbound
    apply (wp_compileFStmt respsW resps hRespsVal nv a enW en off n es stW s
      hwf.1 (by omega) hEnVal hStVal hVarsLen hRLt hEnLt hstLt).step
    intro ⟨stA, evsA⟩ n₁ es₁ hle₁ ⟨_, hstALt, hevsALt, hlog₁, hstAMatch, hevsAMatch⟩
    dsimp only at hstALt hevsALt hstAMatch hevsAMatch
    apply (wp_compileFStmt respsW resps hRespsVal nv b enW en (off + a.ramEvents) n₁ es₁ stA
      (texec resps a en off s).1 hwf.2 (by omega) hEnVal hstAMatch
      (by rw [texec_vars_length]; exact hVarsLen)
      (fun r hr => Nat.lt_of_lt_of_le (hRLt r hr) hle₁)
      (Nat.lt_of_lt_of_le hEnLt hle₁) hstALt).step
    intro ⟨stB, evsB⟩ n₂ es₂ hle₂ ⟨_, hstBLt, hevsBLt, hlog₂, hstBMatch, hevsBMatch⟩
    dsimp only at hstBLt hevsBLt hstBMatch hevsBMatch
    refine SemWP.pure fun _ _ _ => ?_
    refine ⟨Nat.le_trans hle₁ hle₂, hstBLt, ?_, hlog₂.trans hlog₁, hstBMatch,
      EventsMatch.append hevsAMatch hevsBMatch⟩
    intro ev hev
    rcases List.mem_append.mp hev with ha | hb
    · exact (hevsALt ev ha).mono hle₂
    · exact hevsBLt ev hb
  | .ite c t e, enW, en, off, n, es, stW, s, hwf, hbound, hEnVal, hStVal, hVarsLen, hRLt, hEnLt, hstLt => by
    unfold compileFStmt
    simp only [FStmt.ramEvents] at hbound
    apply (wp_compileFExp respsW resps hRespsVal enW en stW s nv hEnVal hStVal hVarsLen
      c off n es hwf.1 (by omega) hRLt hEnLt hstLt).step
    intro ⟨cv, evsC⟩ n₁ es₁ hle₁ ⟨_, hcvLt, hevsCLt, hlog₁, hcvVal, hevsCMatch⟩
    dsimp only at hcvLt hevsCLt hcvVal hevsCMatch
    apply (wp_neZeroW hcvLt).step; intro cNz n₂ _ hle₂ ⟨_, hcNzLt, hlog₂, hvcNz⟩
    apply (wp_notW hcNzLt).step; intro notNz n₃ _ hle₃ ⟨_, hnotNzLt, hlog₃, hvnotNz⟩
    have hle13 : n ≤ n₃ := Nat.le_trans hle₁ (Nat.le_trans hle₂ hle₃)
    apply (wp_andW (Nat.lt_of_lt_of_le hEnLt hle13) (Nat.lt_of_lt_of_le hcNzLt hle₃)).step
    intro enT n₄ _ hle₄ ⟨_, henTLt, hlog₄, hvenT⟩
    have hle14 : n ≤ n₄ := Nat.le_trans hle13 hle₄
    apply (wp_andW (Nat.lt_of_lt_of_le hEnLt hle14) (Nat.lt_of_lt_of_le hnotNzLt hle₄)).step
    intro enE n₅ es₅ hle₅ ⟨_, henELt, hlog₅, hvenE⟩
    have hle15 : n ≤ n₅ := Nat.le_trans hle14 hle₅
    let nz : Bool := (texecE resps en off s c).1 != 0
    have hEnTVal : V enT.id = maskOf (en && nz) := by
      dsimp only [nz]; rw [hvenT, hEnVal, hvcNz, hcvVal, decide_ne_eq_bne, maskOf_and]; rfl
    have hEnEVal : V enE.id = maskOf (en && !nz) := by
      dsimp only [nz]; rw [hvenE, hEnVal, hvnotNz, hvcNz, hcvVal, decide_ne_eq_bne, not_maskOf', maskOf_and]; rfl
    apply (wp_compileFStmt respsW resps hRespsVal nv t enT (en && nz) (off + c.loads) n₅ es₅ stW s
      hwf.2.1 (by omega) hEnTVal hStVal hVarsLen
      (fun r hr => Nat.lt_of_lt_of_le (hRLt r hr) hle15)
      (Nat.lt_of_lt_of_le henTLt hle₅) (hstLt.mono hle15)).step
    intro ⟨stT, evsT⟩ n₆ es₆ hle₆ ⟨_, hstTLt, hevsTLt, hlog₆, hstTMatch, hevsTMatch⟩
    dsimp only at hstTLt hevsTLt hstTMatch hevsTMatch
    have hle16 : n ≤ n₆ := Nat.le_trans hle15 hle₆
    apply (wp_compileFStmt respsW resps hRespsVal nv e enE (en && !nz)
      (off + c.loads + t.ramEvents) n₆ es₆ stT (texec resps t (en && nz) (off + c.loads) s).1
      hwf.2.2 (by omega) hEnEVal hstTMatch (by rw [texec_vars_length]; exact hVarsLen)
      (fun r hr => Nat.lt_of_lt_of_le (hRLt r hr) hle16)
      (Nat.lt_of_lt_of_le henELt hle₆) hstTLt).step
    intro ⟨stE, evsE⟩ n₇ es₇ hle₇ ⟨_, hstELt, hevsELt, hlog₇, hstEMatch, hevsEMatch⟩
    dsimp only at hstELt hevsELt hstEMatch hevsEMatch
    refine SemWP.pure fun _ _ _ => ?_
    have hlogAll : es₇.log = es.log :=
      hlog₇.trans (hlog₆.trans (hlog₅.trans (hlog₄.trans (hlog₃.trans (hlog₂.trans hlog₁)))))
    have hleC : n₁ ≤ n₇ := Nat.le_trans hle₂ (Nat.le_trans hle₃ (Nat.le_trans hle₄
      (Nat.le_trans hle₅ (Nat.le_trans hle₆ hle₇))))
    refine ⟨Nat.le_trans hle16 hle₇, hstELt, ?_, hlogAll, hstEMatch,
      EventsMatch.append (EventsMatch.append hevsCMatch hevsTMatch) hevsEMatch⟩
    intro ev hev
    rcases List.mem_append.mp hev with hct | he
    · rcases List.mem_append.mp hct with hc | ht
      · exact (hevsCLt ev hc).mono hleC
      · exact (hevsTLt ev ht).mono hle₇
    · exact hevsELt ev he
  | .while bound c b, enW, en, off, n, es, stW, s, hwf, hbound, hEnVal, hStVal, hVarsLen, hRLt, hEnLt, hstLt => by
    unfold compileFStmt
    simp only [FStmt.ramEvents] at hbound
    exact wp_compileFLoop respsW resps hRespsVal c nv b.ramEvents hwf.1
      (compileFStmt respsW b) (texec resps b) (fun en' off' s' => texec_vars_length resps b en' off' s')
      (fun enW' en' off' n' es' stW' s' hb' hE' hS' hV' hR' hEL' hSL' =>
        wp_compileFStmt respsW resps hRespsVal nv b enW' en' off' n' es' stW' s'
          hwf.2 hb' hE' hS' hV' hR' hEL' hSL')
      bound enW en off n es stW s hbound hEnVal hStVal hVarsLen hRLt hEnLt hstLt

/-! ## 4. In-Circuit Arena Witness Loading, Event Hashing, Reflection, & `busCommit48` -/

/-- Read `count` Twist load-response words from arena cells `baseCell, baseCell + 1, ...`. -/
def readRespsFromW (baseCell : Nat) : Nat → SemM (List (W .u64))
  | 0 => pure []
  | k + 1 => do
    let rest ← readRespsFromW baseCell k
    let ptr ← constConsPtrW (BitVec.ofNat 64 (baseCell + k))
    let (respW, _) ← consReadW ptr
    return rest ++ [respW]

theorem wp_readRespsFromW {V : Nat → BitVec 64} {g : W .mask}
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64} (baseCell : Nat) :
    ∀ (count n : Nat) (es : ESt),
      SemWP V g true n es (readRespsFromW baseCell count) (fun rs n' es' =>
        n ≤ n' ∧
        rs.length = count ∧
        (∀ r ∈ rs, r.id < n') ∧
        (∃ extra, es'.log = es.log ++ extra) ∧
        (LogOk heap H es'.log →
          ∀ k, k < count → V (rs.getD k ⟨0⟩).id = (heap (BitVec.ofNat 64 (baseCell + k))).1))
  | 0, n, es =>
    SemWP.pure fun _ _ _ => ⟨Nat.le_refl n, rfl, (fun _ h => nomatch h), ⟨[], (List.append_nil _).symm⟩,
      fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | k + 1, n, es => by
    unfold readRespsFromW
    apply (wp_readRespsFromW (V := V) (g := g) (heap := heap) (H := H) baseCell k n es).step
    intro rest n₁ es₁ hle₁ ⟨_, hlenR, hltR, ⟨ex₁, hlog₁⟩, hvalR⟩
    apply (wp_constConsPtrW (BitVec.ofNat 64 (baseCell + k))).step
    intro ptr n₂ es₂ hle₂ ⟨_, hptrLt, hlog₂, hvptr⟩
    apply (wp_consReadW_ok (heap := heap) (H := H) hptrLt).step
    intro ⟨respW, _⟩ n₃ es₃ hle₃ ⟨_, hrespLt, _, ⟨ex₃, hlog₃⟩, hvalLast⟩
    dsimp only at hrespLt hvalLast
    refine SemWP.pure fun _ _ _ => ?_
    have hlogAll : ∃ ex, es₃.log = es.log ++ ex :=
      ⟨ex₁ ++ ex₃, by rw [hlog₃, hlog₂, hlog₁, List.append_assoc]⟩
    refine ⟨Nat.le_trans hle₁ (Nat.le_trans hle₂ hle₃), by simp [hlenR], ?_, hlogAll, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact Nat.lt_of_lt_of_le (hltR r h1) (Nat.le_trans hle₂ hle₃)
      · simp only [List.mem_singleton] at h2; subst h2; exact hrespLt
    · intro hok j hj
      by_cases hlt : j < k
      · have hok₁ : LogOk heap H es₁.log :=
          logOk_of_append (extra := ex₃) (by rw [hlog₃, hlog₂]) hok
        have hget : (rest ++ [respW]).getD j ⟨0⟩ = rest.getD j ⟨0⟩ := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < rest.length)]
        rw [hget]
        exact hvalR hok₁ j hlt
      · have hjeq : j = k := by omega
        subst j
        have hget : (rest ++ [respW]).getD k ⟨0⟩ = respW := by
          simp [List.getD_eq_getElem?_getD, hlenR]
        rw [hget, (hvalLast hok).1, hvptr]

/-- 4-wire tuple representing a 256-bit hash inside `SemM`. -/
abbrev Hash256W := W .u64 × W .u64 × W .u64 × W .u64

/-- 6-wire tuple representing a 48-byte `DRGLINK/BUS/v1` commitment inside `SemM`. -/
abbrev Hash384W := W .u64 × W .u64 × W .u64 × W .u64 × W .u64 × W .u64

def hash256AllLt (n : Nat) (h : Hash256W) : Prop :=
  h.1.id < n ∧ h.2.1.id < n ∧ h.2.2.1.id < n ∧ h.2.2.2.id < n

def hash256Val (V : Nat → BitVec 64) (h : Hash256W) : Hash256 :=
  (V h.1.id, V h.2.1.id, V h.2.2.1.id, V h.2.2.2.id)

def hash384AllLt (n : Nat) (h : Hash384W) : Prop :=
  h.1.id < n ∧ h.2.1.id < n ∧ h.2.2.1.id < n ∧
  h.2.2.2.1.id < n ∧ h.2.2.2.2.1.id < n ∧ h.2.2.2.2.2.id < n

def hash384Val (V : Nat → BitVec 64) (h : Hash384W) : Hash384 :=
  (V h.1.id, V h.2.1.id, V h.2.2.1.id, V h.2.2.2.1.id, V h.2.2.2.2.1.id, V h.2.2.2.2.2.id)

/-- Fold emitted `RamEventW` stream into rolling `TurboShake12` digest `eventsDigestFrom`. -/
def foldEventsHashW (acc : Hash256W) : List RamEventW → SemM Hash256W
  | [] => pure acc
  | ev :: rest => do
    let liveBit ← maskToBoolWordW ev.liveW
    let wrBit ← maskToBoolWordW ev.isWriteW
    let acc' ← hash8W acc.1 acc.2.1 acc.2.2.1 acc.2.2.2 liveBit wrBit ev.addrW ev.valW
    foldEventsHashW acc' rest

theorem wp_foldEventsHashW {V : Nat → BitVec 64} {g : W .mask}
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64}
    {evsW : List RamEventW} {evs : List RamEvent}
    (hMatch : EventsMatch V evsW evs) :
    ∀ (acc : Hash256W) (n : Nat) (es : ESt),
      hash256AllLt n acc →
      (∀ ev ∈ evsW, ev.AllLt n) →
      SemWP V g true n es (foldEventsHashW acc evsW) (fun out n' es' =>
        n ≤ n' ∧
        hash256AllLt n' out ∧
        (∃ extra, es'.log = es.log ++ extra) ∧
        (LogOk heap H es'.log → hash256Val V out = eventsDigestFrom H (hash256Val V acc) evs)) := by
  induction hMatch with
  | nil =>
    intro acc n es haccLt _
    exact SemWP.pure fun _ _ _ =>
      ⟨Nat.le_refl n, haccLt, ⟨[], (List.append_nil _).symm⟩, fun _ => rfl⟩
  | @cons ew e _ _ hm _ ih =>
    intro acc n es haccLt hevLt
    unfold foldEventsHashW
    have hev0 := hevLt ew List.mem_cons_self
    apply (wp_maskToBoolWordW hev0.1 hm.1).step
    intro liveBit n₁ es₁ hle₁ ⟨_, hliveLt, hlog₁, hvlive⟩
    apply (wp_maskToBoolWordW (Nat.lt_of_lt_of_le hev0.2.1 hle₁) hm.2.1).step
    intro wrBit n₂ es₂ hle₂ ⟨_, hwrLt, hlog₂, hvwr⟩
    have hle12 : n ≤ n₂ := Nat.le_trans hle₁ hle₂
    apply (wp_hash8W_ok (heap := heap) (H := H)
      (Nat.lt_of_lt_of_le haccLt.1 hle12) (Nat.lt_of_lt_of_le haccLt.2.1 hle12)
      (Nat.lt_of_lt_of_le haccLt.2.2.1 hle12) (Nat.lt_of_lt_of_le haccLt.2.2.2 hle12)
      (Nat.lt_of_lt_of_le hliveLt hle₂) hwrLt
      (Nat.lt_of_lt_of_le hev0.2.2.1 hle12) (Nat.lt_of_lt_of_le hev0.2.2.2 hle12)).step
    intro acc' n₃ es₃ hle₃ ⟨_, ha0, ha1, ha2, ha3, ⟨ex₃, hlog₃⟩, hvalAcc'⟩
    have hle13 : n ≤ n₃ := Nat.le_trans hle12 hle₃
    refine (ih acc' n₃ es₃ ⟨ha0, ha1, ha2, ha3⟩
      (fun ev hev => (hevLt ev (List.mem_cons_of_mem _ hev)).mono hle13)).weaken
      fun out n₄ es₄ hle₄ ⟨_, houtLt, ⟨ex₄, hlog₄⟩, hvalOut⟩ => ?_
    refine ⟨Nat.le_trans hle13 hle₄, houtLt,
      ⟨ex₃ ++ ex₄, by rw [hlog₄, hlog₃, hlog₂, hlog₁, List.append_assoc]⟩, fun hok => ?_⟩
    have hok₃ : LogOk heap H es₃.log := logOk_of_append hlog₄ hok
    have hstep : hash256Val V acc' = H ((hash256Val V acc).1, (hash256Val V acc).2.1,
        (hash256Val V acc).2.2.1, (hash256Val V acc).2.2.2,
        boolWord e.live, boolWord e.isWrite, e.addr, e.val) := by
      unfold hash256Val
      rw [hvalAcc' hok₃, hvlive, hvwr, hm.2.2.1, hm.2.2.2]
    rw [hvalOut hok, hstep]
    rfl

/-- Apply four `LitNat` wires `w` to expression hash `hCur` in-circuit (`12` `hash8W` calls). -/
def reflectAppQuadHashW (hCur w : Hash256W) : SemM Hash256W := do
  let z ← constW 0#64
  let dExp ← constW domExprNode
  let k4 ← constW 4#64
  let k8 ← constW 8#64
  let hLit0 ← hash8W dExp k8 w.1 z z z z z
  let p0 ← hash8W hCur.1 hCur.2.1 hCur.2.2.1 hCur.2.2.2 hLit0.1 hLit0.2.1 hLit0.2.2.1 hLit0.2.2.2
  let hApp0 ← hash8W dExp k4 p0.1 p0.2.1 p0.2.2.1 p0.2.2.2 z z
  let hLit1 ← hash8W dExp k8 w.2.1 z z z z z
  let p1 ← hash8W hApp0.1 hApp0.2.1 hApp0.2.2.1 hApp0.2.2.2 hLit1.1 hLit1.2.1 hLit1.2.2.1 hLit1.2.2.2
  let hApp1 ← hash8W dExp k4 p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 z z
  let hLit2 ← hash8W dExp k8 w.2.2.1 z z z z z
  let p2 ← hash8W hApp1.1 hApp1.2.1 hApp1.2.2.1 hApp1.2.2.2 hLit2.1 hLit2.2.1 hLit2.2.2.1 hLit2.2.2.2
  let hApp2 ← hash8W dExp k4 p2.1 p2.2.1 p2.2.2.1 p2.2.2.2 z z
  let hLit3 ← hash8W dExp k8 w.2.2.2 z z z z z
  let p3 ← hash8W hApp2.1 hApp2.2.1 hApp2.2.2.1 hApp2.2.2.2 hLit3.1 hLit3.2.1 hLit3.2.2.1 hLit3.2.2.2
  hash8W dExp k4 p3.1 p3.2.1 p3.2.2.1 p3.2.2.2 z z

theorem wp_reflectAppQuadHashW {V : Nat → BitVec 64} {g : W .mask}
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64}
    {hCur w : Hash256W} {n : Nat} {es : ESt}
    (hcur : hash256AllLt n hCur) (hw : hash256AllLt n w) :
    SemWP V g true n es (reflectAppQuadHashW hCur w) (fun out n' es' =>
      n ≤ n' ∧
      hash256AllLt n' out ∧
      (∃ extra, es'.log = es.log ++ extra) ∧
      (LogOk heap H es'.log → hash256Val V out = appQuadExprHashDirect H (hash256Val V hCur) (hash256Val V w))) := by
  obtain ⟨hc0, hc1, hc2, hc3⟩ := hcur
  obtain ⟨hw0, hw1, hw2, hw3⟩ := hw
  unfold reflectAppQuadHashW
  apply (wp_constW 0#64).step; intro z _ _ hle0 ⟨_, _, hl0, hvz⟩
  apply (wp_constW domExprNode).step; intro dExp _ _ hle1 ⟨_, _, hl1, hvdExp⟩
  apply (wp_constW 4#64).step; intro k4 _ _ hle2 ⟨_, _, hl2, hvk4⟩
  apply (wp_constW 8#64).step; intro k8 _ _ hle3 ⟨_, _, hl3, hvk8⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro hLit0 _ _ hle10 ⟨_, _, _, _, _, ⟨exL0, hlogL0⟩, hvL0⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro p0 _ _ hle11 ⟨_, _, _, _, _, ⟨exP0, hlogP0⟩, hvP0⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro hApp0 _ _ hle12 ⟨_, _, _, _, _, ⟨exA0, hlogA0⟩, hvA0⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro hLit1 _ _ hle13 ⟨_, _, _, _, _, ⟨exL1, hlogL1⟩, hvL1⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro p1 _ _ hle14 ⟨_, _, _, _, _, ⟨exP1, hlogP1⟩, hvP1⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro hApp1 _ _ hle15 ⟨_, _, _, _, _, ⟨exA1, hlogA1⟩, hvA1⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro hLit2 _ _ hle16 ⟨_, _, _, _, _, ⟨exL2, hlogL2⟩, hvL2⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro p2 _ _ hle17 ⟨_, _, _, _, _, ⟨exP2, hlogP2⟩, hvP2⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro hApp2 _ _ hle18 ⟨_, _, _, _, _, ⟨exA2, hlogA2⟩, hvA2⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro hLit3 _ _ hle19 ⟨_, _, _, _, _, ⟨exL3, hlogL3⟩, hvL3⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro p3 _ _ hle20 ⟨_, _, _, _, _, ⟨exP3, hlogP3⟩, hvP3⟩
  refine (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).weaken
    fun out _ _ hle21 ⟨_, ho0, ho1, ho2, ho3, ⟨exOut, hlogOut⟩, hvOut⟩ => ?_
  have hL_p3 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogOut hok
  have hL_l3 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogP3 (hL_p3 hok)
  have hL_a2 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogL3 (hL_l3 hok)
  have hL_p2 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogA2 (hL_a2 hok)
  have hL_l2 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogP2 (hL_p2 hok)
  have hL_a1 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogL2 (hL_l2 hok)
  have hL_p1 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogA1 (hL_a1 hok)
  have hL_l1 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogP1 (hL_p1 hok)
  have hL_a0 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogL1 (hL_l1 hok)
  have hL_p0 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogA0 (hL_a0 hok)
  have hL_l0 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogP0 (hL_p0 hok)
  refine ⟨by omega, ⟨ho0, ho1, ho2, ho3⟩,
    ⟨exL0 ++ exP0 ++ exA0 ++ exL1 ++ exP1 ++ exA1 ++ exL2 ++ exP2 ++ exA2 ++ exL3 ++ exP3 ++ exOut,
     by rw [hlogOut, hlogP3, hlogL3, hlogA2, hlogP2, hlogL2, hlogA1, hlogP1, hlogL1, hlogA0,
            hlogP0, hlogL0, hl3, hl2, hl1, hl0]
        simp [List.append_assoc]⟩, fun hok => ?_⟩
  have eL0 := hvL0 (hL_l0 hok)
  have eP0 := hvP0 (hL_p0 hok)
  have eA0 := hvA0 (hL_a0 hok)
  have eL1 := hvL1 (hL_l1 hok)
  have eP1 := hvP1 (hL_p1 hok)
  have eA1 := hvA1 (hL_a1 hok)
  have eL2 := hvL2 (hL_l2 hok)
  have eP2 := hvP2 (hL_p2 hok)
  have eA2 := hvA2 (hL_a2 hok)
  have eL3 := hvL3 (hL_l3 hok)
  have eP3 := hvP3 (hL_p3 hok)
  have eOut := hvOut hok
  unfold hash256Val appQuadExprHashDirect hashPair at *
  simp only [hvz, hvdExp, hvk4, hvk8] at eL0 eP0 eA0 eL1 eP1 eA1 eL2 eP2 eA2 eL3 eP3 eOut
  obtain ⟨l00, l01, l02, l03⟩ := hash256_proj eL0
  dsimp only at l00 l01 l02 l03
  rw [l00, l01, l02, l03] at eP0
  obtain ⟨p00, p01, p02, p03⟩ := hash256_proj eP0
  dsimp only at p00 p01 p02 p03
  rw [p00, p01, p02, p03] at eA0
  obtain ⟨a00, a01, a02, a03⟩ := hash256_proj eA0
  obtain ⟨l10, l11, l12, l13⟩ := hash256_proj eL1
  dsimp only at a00 a01 a02 a03 l10 l11 l12 l13
  rw [a00, a01, a02, a03, l10, l11, l12, l13] at eP1
  obtain ⟨p10, p11, p12, p13⟩ := hash256_proj eP1
  dsimp only at p10 p11 p12 p13
  rw [p10, p11, p12, p13] at eA1
  obtain ⟨a10, a11, a12, a13⟩ := hash256_proj eA1
  obtain ⟨l20, l21, l22, l23⟩ := hash256_proj eL2
  dsimp only at a10 a11 a12 a13 l20 l21 l22 l23
  rw [a10, a11, a12, a13, l20, l21, l22, l23] at eP2
  obtain ⟨p20, p21, p22, p23⟩ := hash256_proj eP2
  dsimp only at p20 p21 p22 p23
  rw [p20, p21, p22, p23] at eA2
  obtain ⟨a20, a21, a22, a23⟩ := hash256_proj eA2
  obtain ⟨l30, l31, l32, l33⟩ := hash256_proj eL3
  dsimp only at a20 a21 a22 a23 l30 l31 l32 l33
  rw [a20, a21, a22, a23, l30, l31, l32, l33] at eP3
  obtain ⟨p30, p31, p32, p33⟩ := hash256_proj eP3
  dsimp only at p30 p31 p32 p33
  rw [p30, p31, p32, p33] at eOut
  exact eOut

/-- Compute `exprHash H env (crepSpecExpr constId pre post payload)` directly in-circuit (`38` `hash8W` calls). -/
def reflectCrepSpecHashW (constId : BitVec 64) (pre post payload : Hash256W) : SemM Hash256W := do
  let z ← constW 0#64
  let dLvl ← constW domLvlNode
  let k5 ← constW 5#64
  let lu ← hash8W dLvl k5 z z z z z z
  let dExp ← constW domExprNode
  let k3 ← constW 3#64
  let cIdW ← constW constId
  let hHead ← hash8W dExp k3 cIdW z lu.1 lu.2.1 lu.2.2.1 lu.2.2.2
  let c1 ← reflectAppQuadHashW hHead pre
  let c2 ← reflectAppQuadHashW c1 post
  reflectAppQuadHashW c2 payload

theorem wp_reflectCrepSpecHashW {V : Nat → BitVec 64} {g : W .mask}
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64}
    (constId : BitVec 64) {pre post payload : Hash256W} {n : Nat} {es : ESt}
    (hpre : hash256AllLt n pre) (hpost : hash256AllLt n post) (hw : hash256AllLt n payload) :
    SemWP V g true n es (reflectCrepSpecHashW constId pre post payload) (fun out n' es' =>
      n ≤ n' ∧
      hash256AllLt n' out ∧
      (∃ extra, es'.log = es.log ++ extra) ∧
      (LogOk heap H es'.log →
        hash256Val V out =
          crepSpecExprHashDirect H constId (hash256Val V pre) (hash256Val V post) (hash256Val V payload))) := by
  obtain ⟨hpr0, hpr1, hpr2, hpr3⟩ := hpre
  obtain ⟨hpo0, hpo1, hpo2, hpo3⟩ := hpost
  obtain ⟨hw0, hw1, hw2, hw3⟩ := hw
  unfold reflectCrepSpecHashW
  apply (wp_constW 0#64).step; intro z _ _ hle0 ⟨_, _, hl0, hvz⟩
  apply (wp_constW domLvlNode).step; intro dLvl _ _ hle1 ⟨_, _, hl1, hvdLvl⟩
  apply (wp_constW 5#64).step; intro k5 _ _ hle2 ⟨_, _, hl2, hvk5⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro lu _ _ hle3 ⟨_, _, _, _, _, ⟨exLu, hlogLu⟩, hvlu⟩
  apply (wp_constW domExprNode).step; intro dExp _ _ hle4 ⟨_, _, hl3, hvdExp⟩
  apply (wp_constW 3#64).step; intro k3 _ _ hle5 ⟨_, _, hl4, hvk3⟩
  apply (wp_constW constId).step; intro cIdW _ _ hle8 ⟨_, _, hl7, hvcId⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro hHead _ _ hle9 ⟨_, hd0, hd1, hd2, hd3, ⟨exHead, hlogHead⟩, hvHead⟩
  apply (wp_reflectAppQuadHashW (heap := heap) (H := H)
    ⟨hd0, hd1, hd2, hd3⟩ ⟨by omega, by omega, by omega, by omega⟩).step
  intro c1 _ _ hleC1 ⟨_, hc1Lt, ⟨exC1, hlogC1⟩, hvC1⟩
  apply (wp_reflectAppQuadHashW (heap := heap) (H := H)
    hc1Lt ⟨by omega, by omega, by omega, by omega⟩).step
  intro c2 _ _ hleC2 ⟨_, hc2Lt, ⟨exC2, hlogC2⟩, hvC2⟩
  refine (wp_reflectAppQuadHashW (heap := heap) (H := H)
    hc2Lt ⟨by omega, by omega, by omega, by omega⟩).weaken
    fun out _ _ hleC3 ⟨_, hoLt, ⟨exC3, hlogC3⟩, hvC3⟩ => ?_
  have hL_c2 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogC3 hok
  have hL_c1 : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogC2 (hL_c2 hok)
  have hL_hd : ∀ hok : LogOk heap H _, _ := fun hok => logOk_of_append hlogC1 (hL_c1 hok)
  have hL_lu : ∀ hok : LogOk heap H _, _ := fun hok =>
    logOk_of_append (extra := exHead) (by rw [hlogHead, hl7, hl4, hl3]) (hL_hd hok)
  refine ⟨by omega, hoLt,
    ⟨exLu ++ exHead ++ exC1 ++ exC2 ++ exC3,
     by rw [hlogC3, hlogC2, hlogC1, hlogHead, hl7, hl4, hl3, hlogLu, hl2, hl1, hl0]
        simp [List.append_assoc]⟩, fun hok => ?_⟩
  have eLu := hvlu (hL_lu hok)
  have eHd := hvHead (hL_hd hok)
  have e1 := hvC1 (hL_c1 hok)
  have e2 := hvC2 (hL_c2 hok)
  have e3 := hvC3 hok
  unfold crepSpecExprHashDirect
  rw [e3, e2, e1]
  unfold hash256Val at eLu eHd
  simp only [hvz, hvdLvl, hvk5, hvdExp, hvk3, hvcId] at eLu eHd
  obtain ⟨lu0, lu1, lu2, lu3⟩ := hash256_proj eLu
  dsimp only at lu0 lu1 lu2 lu3
  rw [lu0, lu1, lu2, lu3] at eHd
  change appQuadExprHashDirect H (appQuadExprHashDirect H (appQuadExprHashDirect H (hash256Val V hHead) _) _) _ = _
  rw [show hash256Val V hHead = _ from eHd]

/-- Compute salted 48-byte `DRGLINK/BUS/v1` `busCommit48` directly in-circuit (`3` `hash8W` calls). -/
def busCommit48W (schema : BitVec 64) (payload salt : Hash256W) : SemM Hash384W := do
  let dA ← constW domDrgLinkA
  let dA1 ← constW (domDrgLinkA ^^^ 1#64)
  let dB ← constW domDrgLinkB
  let schW ← constW schema
  let sixW ← constW 6#64
  let sh ← hash8W dA dB schW salt.1 salt.2.1 salt.2.2.1 salt.2.2.2 sixW
  let cLo ← hash8W sh.1 sh.2.1 sh.2.2.1 sh.2.2.2 payload.1 payload.2.1 payload.2.2.1 payload.2.2.2
  let ws0 ← payload.1 ^w salt.1
  let ws1 ← payload.2.1 ^w salt.2.1
  let ws2 ← payload.2.2.1 ^w salt.2.2.1
  let ws3 ← payload.2.2.2 ^w salt.2.2.2
  let cHi ← hash8W dA1 schW ws0 ws1 ws2 ws3 cLo.1 cLo.2.1
  return (cLo.1, cLo.2.1, cLo.2.2.1, cLo.2.2.2, cHi.1, cHi.2.1)

theorem wp_busCommit48W {V : Nat → BitVec 64} {g : W .mask}
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64}
    (schema : BitVec 64) {payload salt : Hash256W} {n : Nat} {es : ESt}
    (hp : hash256AllLt n payload) (hs : hash256AllLt n salt) :
    SemWP V g true n es (busCommit48W schema payload salt) (fun out n' es' =>
      n ≤ n' ∧
      hash384AllLt n' out ∧
      (∃ extra, es'.log = es.log ++ extra) ∧
      (LogOk heap H es'.log → hash384Val V out = busCommit48 H schema (hash256Val V payload) (hash256Val V salt))) := by
  obtain ⟨hp0, hp1, hp2, hp3⟩ := hp
  obtain ⟨hs0, hs1, hs2, hs3⟩ := hs
  unfold busCommit48W
  apply (wp_constW domDrgLinkA).step; intro dA _ _ hle0 ⟨_, _, hl0, hvdA⟩
  apply (wp_constW (domDrgLinkA ^^^ 1#64)).step; intro dA1 _ _ hle1 ⟨_, _, hl1, hvdA1⟩
  apply (wp_constW domDrgLinkB).step; intro dB _ _ hle2 ⟨_, _, hl2, hvdB⟩
  apply (wp_constW schema).step; intro schW _ _ hle3 ⟨_, _, hl3, hvsch⟩
  apply (wp_constW 6#64).step; intro sixW _ _ hle4 ⟨_, _, hl4, hvsix⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro sh _ _ hle5 ⟨_, _, _, _, _, ⟨exSh, hlogSh⟩, hvsh⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro cLo _ esLo hle6 ⟨_, hc0, hc1, hc2, hc3, ⟨exLo, hlogLo⟩, hvcLo⟩
  apply (wp_xorW (by omega) (by omega)).step; intro ws0 _ _ hle7 ⟨_, _, hl5, hvws0⟩
  apply (wp_xorW (by omega) (by omega)).step; intro ws1 _ _ hle8 ⟨_, _, hl6, hvws1⟩
  apply (wp_xorW (by omega) (by omega)).step; intro ws2 _ _ hle9 ⟨_, _, hl7, hvws2⟩
  apply (wp_xorW (by omega) (by omega)).step; intro ws3 _ _ hle10 ⟨_, _, hl8, hvws3⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro cHi _ esHi hle11 ⟨_, hhi0, hhi1, _, _, ⟨exHi, hlogHi⟩, hvcHi⟩
  refine SemWP.pure fun _ _ _ => ?_
  have hL_lo : LogOk heap H esHi.log → LogOk heap H esLo.log := fun hok =>
    logOk_of_append (extra := exHi) (by rw [hlogHi, hl8, hl7, hl6, hl5]) hok
  have hL_sh : LogOk heap H esHi.log → LogOk heap H _ := fun hok => logOk_of_append hlogLo (hL_lo hok)
  refine ⟨by omega, ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, hhi0, hhi1⟩,
    ⟨exSh ++ exLo ++ exHi, by
      rw [hlogHi, hl8, hl7, hl6, hl5, hlogLo, hlogSh, hl4, hl3, hl2, hl1, hl0]
      simp [List.append_assoc]⟩, fun hok => ?_⟩
  have eSh := hvsh (hL_sh hok)
  have eLo := hvcLo (hL_lo hok)
  have eHi := hvcHi hok
  unfold hash384Val hash256Val busCommit48 hashPair at *
  simp only [hvdA, hvdA1, hvdB, hvsch, hvsix, hvws0, hvws1, hvws2, hvws3] at eSh eLo eHi
  obtain ⟨sh0, sh1, sh2, sh3⟩ := hash256_proj eSh
  dsimp only at sh0 sh1 sh2 sh3
  rw [sh0, sh1, sh2, sh3] at eLo
  obtain ⟨lo0, lo1, lo2, lo3⟩ := hash256_proj eLo
  dsimp only at lo0 lo1 lo2 lo3
  rw [lo0, lo1] at eHi
  obtain ⟨hi0, hi1, _, _⟩ := hash256_proj eHi
  dsimp only at hi0 hi1
  rw [lo0, lo1, lo2, lo3, hi0, hi1]

/-! ## 5. Complete Welded `SemM` Region & `SemBook` (`pancakeWeldProg`, `pancakeWeldBook`) -/

/-- Build initial Pancake `nv` variable wires (`v0 := arg0`, `v1 := arg1`, `v2..v_{nv-1} := 0`). -/
def initVarsW (nv : Nat) (a0 a1 z : W .u64) : List (W .u64) :=
  (List.range nv).map fun i => if i == 0 then a0 else if i == 1 then a1 else z

/-- Pure initial Pancake variable vector corresponding to `initVarsW`. -/
def initVars (nv : Nat) (a0 a1 : Word) : List Word :=
  (List.range nv).map fun i => if i == 0 then a0 else if i == 1 then a1 else 0#64

theorem initVars_length (nv : Nat) (a0 a1 : Word) : (initVars nv a0 a1).length = nv := by
  simp [initVars]

theorem initVarsW_matches {V : Nat → BitVec 64} (nv : Nat) {a0 a1 z : W .u64}
    (hz : V z.id = 0#64) :
    (initVarsW nv a0 a1 z).map (fun w => V w.id) = initVars nv (V a0.id) (V a1.id) := by
  simp only [initVarsW, initVars, List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases h0 : i = 0
  · subst h0; rfl
  · by_cases h1 : i = 1
    · subst h1; rfl
    · simp [h0, h1, hz]

theorem initVarsW_allLt (nv : Nat) {a0 a1 z : W .u64} {n : Nat}
    (ha0 : a0.id < n) (ha1 : a1.id < n) (hz : z.id < n) :
    ∀ w ∈ initVarsW nv a0 a1 z, w.id < n := by
  intro w hw
  simp only [initVarsW, List.mem_map] at hw
  obtain ⟨i, _, rfl⟩ := hw
  split
  · exact ha0
  · split
    · exact ha1
    · exact hz

/-- **Complete Welded Pancake `SemM` Region (`pancakeWeldProg`):**
1. Reads `busSalt` (`ptr 0`), `preMemRoot` (`ptr 2`), `postMemRoot` (`ptr 4`), `initClock` (`ptr 6`),
   and `p.ramEvents` Twist load responses (`ptr 7 .. 7 + E - 1`) from the `sem_vm` arena.
2. Runs `compileFStmt` on `p : FStmt` from `(arg0, arg1, 0, ..., 0)` and `initClock`, trapping
   via `requireW stOut.okW` if any loop bound or clock was exhausted.
3. Folds all emitted `RamEventW`s into `eventsDigest`, binds `(preMemRoot, postMemRoot, progTag,
   arg0, arg1, outVar0, finalClock, evs)` into `pancakeStmtPayload`, reflects `crepSpecExpr` into
   its exact `.zolean` `exprHash`, computes the 48-byte `DRGLINK/BUS/v1` `busCommit48`, and pins
   `(preMemRoot, postMemRoot, schema, busCommit48)` in `settledRoot` via `hashAllocW`. -/
def pancakeWeldProg (nv : Nat) (p : FStmt) (progTag schema : BitVec 64)
    (crepSpecConstId : Nat) : SemM (W .hashPtr) := do
  let a0 ← arg0W .u64
  let a1 ← arg1W .u64
  let z ← constW 0#64
  let trueMask ← trueW
  -- 1. Read private DRGLINK/BUS/v1 salt, pre/post Twist/PrefixUmem roots, initial clock & responses:
  let saltPtr ← constHashPtrW 0#64
  let saltW ← hashReadW saltPtr
  let prePtr ← constHashPtrW 2#64
  let preMemW ← hashReadW prePtr
  let postPtr ← constHashPtrW 4#64
  let postMemW ← hashReadW postPtr
  let clkPtr ← constConsPtrW 6#64
  let (initClkW, _) ← consReadW clkPtr
  let respsW ← readRespsFromW 7 p.ramEvents
  -- 2. Execute verified Pancake FStmt lowering and trap unless `ok = true`:
  let stInW : TStW := ⟨initVarsW nv a0 a1 z, initClkW, trueMask⟩
  let (stOutW, evsW) ← compileFStmt respsW p trueMask 0 stInW
  requireW stOutW.okW
  let outVar0W := stOutW.varsW.getD 0 z
  -- 3. Hash emitted RamEvent stream & build canonical transition statement payload:
  let dEv ← constW domPancakeEv
  let pTagW ← constW progTag
  let evAcc ← foldEventsHashW (dEv, pTagW, a0, a1) evsW
  let evCntW ← constW (BitVec.ofNat 64 p.ramEvents)
  let ioHash ← hash8W evAcc.1 evAcc.2.1 evAcc.2.2.1 evAcc.2.2.2 outVar0W stOutW.clockW z evCntW
  let memHash ← hash8W preMemW.1 preMemW.2.1 preMemW.2.2.1 preMemW.2.2.2
                       postMemW.1 postMemW.2.1 postMemW.2.2.1 postMemW.2.2.2
  let payloadW ← hash8W memHash.1 memHash.2.1 memHash.2.2.1 memHash.2.2.2
                        ioHash.1 ioHash.2.1 ioHash.2.2.1 ioHash.2.2.2
  -- 4. Reflect `crepSpecExpr crepSpecConstId preMemRoot postMemRoot payload` into exact `.zolean` `exprHash`:
  let ehW ← reflectCrepSpecHashW (BitVec.ofNat 64 crepSpecConstId) preMemW postMemW payloadW
  -- 5. Compute salted 48-byte `DRGLINK/BUS/v1` `busCommit48` and pin in `settled_root`:
  let c48W ← busCommit48W schema ehW saltW
  let dBus ← constW domPancakeWeldBus
  let schW ← constW schema
  let busDigest ← hash8W dBus schW c48W.1 c48W.2.1 c48W.2.2.1 c48W.2.2.2.1 c48W.2.2.2.2.1 c48W.2.2.2.2.2
  let settledW ← hash8W memHash.1 memHash.2.1 memHash.2.2.1 memHash.2.2.2
                        busDigest.1 busDigest.2.1 busDigest.2.2.1 busDigest.2.2.2
  hashAllocW settledW.1 settledW.2.1 settledW.2.2.1 settledW.2.2.2

/-- Compiled `SemSrc` region (`regionId = 0`, `cost = 2`, 0 carried inputs) for `p : FStmt`. -/
def pancakeWeldSrc (name : String) (nv : Nat) (p : FStmt) (progTag schema : BitVec 64)
    (crepSpecConstId : Nat) : SemSrc :=
  SemM.region 0 name 2 (pancakeWeldProg nv p progTag schema crepSpecConstId)

/-- Complete `SemBook` hosting `pancakeWeldSrc` under `TurboShake12` + `ArenaHashPtr`. -/
def pancakeWeldBook (name : String) (nv : Nat) (p : FStmt) (progTag schema : BitVec 64)
    (crepSpecConstId : Nat) : SemBook where
  name     := name
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs     := [pancakeWeldSrc name nv p progTag schema crepSpecConstId]

/-- Functional specification extracted from a non-trapping `pancakeWeldProg` run under `(heap, H)`. -/
def PancakeWeldRunSpec (nv : Nat) (p : FStmt) (progTag schema : BitVec 64)
    (crepSpecConstId : Nat) (heap : BitVec 64 → BitVec 64 × BitVec 64) (H : Sponge64)
    (a0 a1 retPtr : BitVec 64) : Prop :=
  let salt := heapHash heap 0#64
  let preMemRoot := heapHash heap 2#64
  let postMemRoot := heapHash heap 4#64
  let initClock := (heap 6#64).1
  let resps : Nat → Word := fun k => (heap (BitVec.ofNat 64 (7 + k))).1
  let sIn : TSt := ⟨initVars nv a0 a1, initClock, true⟩
  let run := texec resps p true 0 sIn
  let outVar0 := run.1.vars.getD 0 0#64
  let payload := pancakeStmtPayload H progTag a0 a1 outVar0 run.1.clock preMemRoot postMemRoot run.2
  let eh := crepSpecExprHashDirect H (BitVec.ofNat 64 crepSpecConstId) preMemRoot postMemRoot payload
  let c48 := busCommit48 H schema eh salt
  run.1.ok = true ∧
  heapHash heap retPtr = pancakeSettledRoot H preMemRoot postMemRoot schema c48

private theorem texecE_congr (r₁ r₂ : Nat → Word) (en : Bool) (off : Nat) (s : TSt) (e : FExp)
    (hr : ∀ k, off ≤ k → k < off + e.loads → r₁ k = r₂ k) :
    texecE r₁ en off s e = texecE r₂ en off s e := by
  induction e generalizing off with
  | const _ | var _ => rfl
  | load a ih =>
    simp only [FExp.loads] at hr
    simp only [texecE, ih off (fun k h1 h2 => hr k h1 (by omega)), hr (off + a.loads) (by omega) (by omega)]
  | op o a b iha ihb | mul a b iha ihb | cmp o a b iha ihb =>
    simp only [FExp.loads] at hr
    simp only [texecE, iha off (fun k h1 h2 => hr k h1 (by omega)),
      ihb (off + a.loads) (fun k h1 h2 => hr k (by omega) (by omega))]
  | shift sh a k ih =>
    simp only [FExp.loads] at hr
    simp only [texecE, ih off hr]

private theorem tloop_congr (r₁ r₂ : Nat → Word) (c : FExp) (b : FStmt)
    (hb : ∀ en off s, (∀ k, off ≤ k → k < off + b.ramEvents → r₁ k = r₂ k) →
      texec r₁ b en off s = texec r₂ b en off s) :
    ∀ (n : Nat) (en : Bool) (off : Nat) (s : TSt),
      (∀ k, off ≤ k → k < off + (n * (c.loads + b.ramEvents) + c.loads) → r₁ k = r₂ k) →
      tloop r₁ c (texec r₁ b) b.ramEvents n en off s =
      tloop r₂ c (texec r₂ b) b.ramEvents n en off s
  | 0, en, off, s, hr => by
    simp only [Nat.zero_mul, Nat.zero_add] at hr
    simp only [tloop, texecE_congr r₁ r₂ en off s c hr]
  | n + 1, en, off, s, hr => by
    have hstep : (n + 1) * (c.loads + b.ramEvents) + c.loads =
        c.loads + b.ramEvents + (n * (c.loads + b.ramEvents) + c.loads) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    simp only [tloop, texecE_congr r₁ r₂ en off s c (fun k h1 h2 => hr k h1 (by omega)),
      hb _ (off + c.loads) _ (fun k h1 h2 => hr k (by omega) (by omega)),
      tloop_congr r₁ r₂ c b hb n _ (off + c.loads + b.ramEvents) _ (fun k h1 h2 => hr k (by omega) (by omega))]

private theorem texec_congr (r₁ r₂ : Nat → Word) :
    ∀ (p : FStmt) (en : Bool) (off : Nat) (s : TSt),
      (∀ k, off ≤ k → k < off + p.ramEvents → r₁ k = r₂ k) →
      texec r₁ p en off s = texec r₂ p en off s
  | .skip, _, _, _, _ => rfl
  | .assign _ e, en, off, s, hr => by
    simp only [FStmt.ramEvents] at hr
    simp only [texec, texecE_congr r₁ r₂ en off s e hr]
  | .store a v, en, off, s, hr => by
    simp only [FStmt.ramEvents] at hr
    simp only [texec, texecE_congr r₁ r₂ en off s a (fun k h1 h2 => hr k h1 (by omega)),
      texecE_congr r₁ r₂ en (off + a.loads) s v (fun k h1 h2 => hr k (by omega) (by omega))]
  | .seq a b, en, off, s, hr => by
    simp only [FStmt.ramEvents] at hr
    simp only [texec, texec_congr r₁ r₂ a en off s (fun k h1 h2 => hr k h1 (by omega)),
      texec_congr r₁ r₂ b en (off + a.ramEvents) _ (fun k h1 h2 => hr k (by omega) (by omega))]
  | .ite c t e, en, off, s, hr => by
    simp only [FStmt.ramEvents] at hr
    simp only [texec, texecE_congr r₁ r₂ en off s c (fun k h1 h2 => hr k h1 (by omega)),
      texec_congr r₁ r₂ t _ (off + c.loads) s (fun k h1 h2 => hr k (by omega) (by omega)),
      texec_congr r₁ r₂ e _ (off + c.loads + t.ramEvents) _ (fun k h1 h2 => hr k (by omega) (by omega))]
  | .while bound c b, en, off, s, hr => by
    simp only [FStmt.ramEvents] at hr
    exact tloop_congr r₁ r₂ c b (fun en' off' s' hr' => texec_congr r₁ r₂ b en' off' s' hr') bound en off s hr

/-- **Master WP Theorem for `pancakeWeldProg` (`pancakeWeldProg_wp`):**
Every non-trapping execution of `pancakeWeldProg` over any well-formed `FStmt` with `LogOk heap H`
satisfies `PancakeWeldRunSpec`! -/
theorem pancakeWeldProg_wp (nv : Nat) (p : FStmt) (progTag schema : BitVec 64)
    (crepSpecConstId : Nat) (hwf : p.WF ⟨nv, 0, 0⟩)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (H : Sponge64)
    (V : Nat → BitVec 64) (es₁ : ESt) (a0 a1 : BitVec 64)
    (h0 : V 0 = a0) (h1 : V 1 = a1) :
    SemWP V ⟨2⟩ true 3 es₁ (pancakeWeldProg nv p progTag schema crepSpecConstId)
      (fun retW _ esF =>
        LogOk heap H esF.log →
        PancakeWeldRunSpec nv p progTag schema crepSpecConstId heap H a0 a1 (V retW.id)) := by
  unfold pancakeWeldProg
  apply (wp_arg0W .u64 (by decide)).step; intro wa0 _ _ _ ⟨hn1, hes1, _, hwa0, hva0⟩
  subst hn1; subst hes1
  apply (wp_arg1W .u64 (by decide)).step; intro wa1 _ _ _ ⟨hn2, hes2, _, hwa1, hva1⟩
  subst hn2; subst hes2
  apply (wp_constW 0#64).step; intro z _ _ hleZ ⟨_, hzLt, hlZ, hvz⟩
  apply (wp_trueW (V := V) (g := ⟨2⟩) (gVal := true)).step; intro trueMask _ _ hleTM ⟨_, htmLt, hlTM, hvtm⟩
  apply (wp_constHashPtrW 0#64).step; intro saltPtr _ _ hleSP ⟨_, hspLt, hlSP, hvsp⟩
  apply (wp_hashReadW_ok (heap := heap) (H := H) hspLt).step
  intro saltW _ _ hleS ⟨_, hs0, hs1, hs2, hs3, ⟨exSalt, hlogSalt⟩, hvsalt⟩
  apply (wp_constHashPtrW 2#64).step; intro prePtr _ _ hlePP ⟨_, hppLt, hlPP, hvpp⟩
  apply (wp_hashReadW_ok (heap := heap) (H := H) hppLt).step
  intro preMemW _ _ hlePre ⟨_, hpre0, hpre1, hpre2, hpre3, ⟨exPre, hlogPre⟩, hvpre⟩
  apply (wp_constHashPtrW 4#64).step; intro postPtr _ _ hlePoP ⟨_, hpopLt, hlPoP, hvpop⟩
  apply (wp_hashReadW_ok (heap := heap) (H := H) hpopLt).step
  intro postMemW _ _ hlePost ⟨_, hpost0, hpost1, hpost2, hpost3, ⟨exPost, hlogPost⟩, hvpost⟩
  apply (wp_constConsPtrW 6#64).step; intro clkPtr _ _ hleCP ⟨_, hcpLt, hlCP, hvcp⟩
  apply (wp_consReadW_ok (heap := heap) (H := H) hcpLt).step
  intro ⟨initClkW, _⟩ _ _ hleClk ⟨_, hclkLt, _, ⟨exClk, hlogClk⟩, hvclk⟩
  dsimp only at hclkLt hvclk
  apply (wp_readRespsFromW (heap := heap) (H := H) 7 p.ramEvents _ _).step
  intro respsW nR esR hleR ⟨_, hrespsLen, hrespsLt, ⟨exR, hlogR⟩, hvresps⟩
  let resps : Nat → Word := fun k => (heap (BitVec.ofNat 64 (7 + k))).1
  let sIn : TSt := ⟨initVars nv a0 a1, (heap 6#64).1, true⟩
  let respsActual : Nat → Word := fun k => V (respsW.getD k ⟨0⟩).id
  let sInActual : TSt := ⟨initVars nv a0 a1, V initClkW.id, true⟩
  have hstInMatch : (⟨initVarsW nv wa0 wa1 z, initClkW, trueMask⟩ : TStW).Matches V sInActual := by
    refine ⟨?_, rfl, hvtm⟩
    have hm := initVarsW_matches (V := V) nv (a0 := wa0) (a1 := wa1) (z := z) hvz
    rw [hva0, h0, hva1, h1] at hm
    exact hm
  have hstInLt : (⟨initVarsW nv wa0 wa1 z, initClkW, trueMask⟩ : TStW).AllLt nR :=
    ⟨initVarsW_allLt nv (by omega) (by omega) (by omega), by dsimp only; omega, by dsimp only; omega⟩
  apply (wp_compileFStmt respsW respsActual (fun _ _ => rfl) nv p trueMask true 0 nR esR
    ⟨initVarsW nv wa0 wa1 z, initClkW, trueMask⟩ sInActual hwf (by omega) hvtm hstInMatch
    (initVars_length nv a0 a1) hrespsLt (by omega) hstInLt).step
  intro ⟨stOutW, evsW⟩ nOut esOut hleOut ⟨_, hstOutLt, hevsOutLt, hlogOut, hstOutMatch, hevsOutMatch⟩
  dsimp only at hstOutLt hevsOutLt hstOutMatch hevsOutMatch
  apply (wp_requireW hstOutLt.2.2).step; intro _ nReq esReq hleReq ⟨_, hlogReq, hreqOk⟩
  apply (wp_constW domPancakeEv).step; intro dEv nDEv _ hleDEv ⟨_, hdEvLt, hlDEv, hvdEv⟩
  apply (wp_constW progTag).step; intro pTagW nPTag _ hlePTag ⟨_, hpTagLt, hlPTag, hvpTag⟩
  have hevAccLt : hash256AllLt nPTag (dEv, pTagW, wa0, wa1) :=
    ⟨by dsimp only; omega, hpTagLt, by dsimp only; omega, by dsimp only; omega⟩
  apply (wp_foldEventsHashW (heap := heap) (H := H) hevsOutMatch
    (dEv, pTagW, wa0, wa1) _ _ hevAccLt (fun e he => (hevsOutLt e he).mono (by omega))).step
  intro evAcc _ _ hleEv ⟨_, hevAccOutLt, ⟨exEv, hlogEv⟩, hvevAcc⟩
  obtain ⟨hev0, hev1, hev2, hev3⟩ := hevAccOutLt
  apply (wp_constW (BitVec.ofNat 64 p.ramEvents)).step; intro evCntW nEvCnt _ hleEvCnt ⟨_, hevCntLt, hlEvCnt, hvevCnt⟩
  have houtVar0Lt : (stOutW.varsW.getD 0 z).id < nEvCnt := by
    cases hv : stOutW.varsW with
    | nil => simp; omega
    | cons w0 _ =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      have := hstOutLt.1 w0 (by rw [hv]; exact List.mem_cons_self)
      omega
  have hstOutClkLt : stOutW.clockW.id < nOut := hstOutLt.2.1
  apply (wp_hash8W_ok (heap := heap) (H := H)
    (by omega) (by omega) (by omega) (by omega)
    houtVar0Lt (by omega) (by omega) hevCntLt).step
  intro ioHash _ _ hleIo ⟨_, hio0, hio1, hio2, hio3, ⟨exIo, hlogIo⟩, hvIo⟩
  apply (wp_hash8W_ok (heap := heap) (H := H)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro memHash _ _ hleMem ⟨_, hm0, hm1, hm2, hm3, ⟨exMem, hlogMem⟩, hvMem⟩
  apply (wp_hash8W_ok (heap := heap) (H := H)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)).step
  intro payloadW _ _ hlePay ⟨_, hp0, hp1, hp2, hp3, ⟨exPay, hlogPay⟩, hvPay⟩
  apply (wp_reflectCrepSpecHashW (heap := heap) (H := H) (BitVec.ofNat 64 crepSpecConstId)
    ⟨by omega, by omega, by omega, by omega⟩
    ⟨by omega, by omega, by omega, by omega⟩
    ⟨hp0, hp1, hp2, hp3⟩).step
  intro ehW _ _ hleEh ⟨_, hehLt, ⟨exEh, hlogEh⟩, hvEh⟩
  apply (wp_busCommit48W (heap := heap) (H := H) schema hehLt
    ⟨by omega, by omega, by omega, by omega⟩).step
  intro c48W _ _ hleC48 ⟨_, hc48Lt, ⟨exC48, hlogC48⟩, hvC48⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ := hc48Lt
  apply (wp_constW domPancakeWeldBus).step; intro dBus _ _ hleDBus ⟨_, hdBusLt, hlDBus, hvdBus⟩
  apply (wp_constW schema).step; intro schW _ _ hleSch ⟨_, hschLt, hlSch, hvSch⟩
  apply (wp_hash8W_ok (heap := heap) (H := H)
    (by omega) hschLt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step
  intro busDigest _ _ hleBD ⟨_, hbd0, hbd1, hbd2, hbd3, ⟨exBD, hlogBD⟩, hvBD⟩
  apply (wp_hash8W_ok (heap := heap) (H := H)
    (by omega) (by omega) (by omega) (by omega)
    hbd0 hbd1 hbd2 hbd3).step
  intro settledW _ _ hleSet ⟨_, hset0, hset1, hset2, hset3, ⟨exSet, hlogSet⟩, hvSet⟩
  refine (wp_hashAllocW_ok (heap := heap) (H := H) hset0 hset1 hset2 hset3).weaken
    fun retW _ esF _ ⟨_, _, ⟨exAl, hlogAl⟩, hvAl⟩ => fun hokF => ?_
  -- Propagate `LogOk` backwards across every append-only log extension:
  have hokSet := logOk_of_append hlogAl hokF
  have hokBD := logOk_of_append hlogSet hokSet
  have hokC48 := logOk_of_append (extra := exBD) (by rw [hlogBD, hlSch, hlDBus]) hokBD
  have hokEh := logOk_of_append hlogC48 hokC48
  have hokPay := logOk_of_append hlogEh hokEh
  have hokMem := logOk_of_append hlogPay hokPay
  have hokIo := logOk_of_append hlogMem hokMem
  have hokEv := logOk_of_append (extra := exIo) (by rw [hlogIo, hlEvCnt]) hokIo
  have hokR := logOk_of_append (extra := exEv) (by rw [hlogEv, hlPTag, hlDEv, hlogReq, hlogOut]) hokEv
  have hokClk := logOk_of_append hlogR hokR
  have hokPost := logOk_of_append (extra := exClk) (by rw [hlogClk, hlCP]) hokClk
  have hokPre := logOk_of_append (extra := exPost) (by rw [hlogPost, hlPoP]) hokPost
  have hokSalt := logOk_of_append (extra := exPre) (by rw [hlogPre, hlPP]) hokPre
  -- Relate `respsActual` and `sInActual` to `resps` and `sIn` under `hokR`/`hokClk`:
  have hClkEq : V initClkW.id = (heap 6#64).1 := by
    rw [(hvclk hokClk).1, hvcp]
  have hsInEq : sInActual = sIn := by
    simp [sInActual, sIn, hClkEq]
  have hRespsAgree : ∀ k, k < p.ramEvents → respsActual k = resps k := fun k hk => hvresps hokR k hk
  have hRunEq : texec respsActual p true 0 sInActual = texec resps p true 0 sIn := by
    rw [hsInEq]
    exact texec_congr respsActual resps p true 0 sIn (fun k _ hk => hRespsAgree k (by omega))
  -- Extract `ok = true`, `outVar0`, and `finalClock`:
  have hOkTrue : (texec resps p true 0 sIn).1.ok = true := by
    have hb := hreqOk rfl
    rw [hstOutMatch.2.2, hRunEq, maskOf_getLsbD_zero'] at hb
    exact hb
  have hOutVar0 : V (stOutW.varsW.getD 0 z).id = (texec resps p true 0 sIn).1.vars.getD 0 0#64 := by
    have hvars := hstOutMatch.1
    rw [hRunEq] at hvars
    cases hv : stOutW.varsW with
    | nil => rw [hv] at hvars; simp [← hvars, hvz]
    | cons w0 ws => rw [hv] at hvars; simp [← hvars]
  have hOutClk : V stOutW.clockW.id = (texec resps p true 0 sIn).1.clock := by
    rw [hstOutMatch.2.1, hRunEq]
  -- Chain every hash equality cleanly to `pancakeSettledRoot`:
  have hSaltEq : hash256Val V saltW = heapHash heap 0#64 := by
    unfold hash256Val; rw [hvsalt hokSalt, hvsp]
  have hPreEq : hash256Val V preMemW = heapHash heap 2#64 := by
    unfold hash256Val; rw [hvpre hokPre, hvpp]
  have hPostEq : hash256Val V postMemW = heapHash heap 4#64 := by
    unfold hash256Val; rw [hvpost hokPost, hvpop]
  have hEvEq : hash256Val V evAcc = eventsDigest H progTag a0 a1 (texec resps p true 0 sIn).2 := by
    rw [hvevAcc hokEv, hRunEq]
    unfold hash256Val eventsDigest
    rw [hvdEv, hvpTag, hva0, h0, hva1, h1]
  have hEvLen : (texec resps p true 0 sIn).2.length = p.ramEvents := texec_length resps p true 0 sIn
  have hIoEq : hash256Val V ioHash = pancakeIoHash H progTag a0 a1
      ((texec resps p true 0 sIn).1.vars.getD 0 0#64) (texec resps p true 0 sIn).1.clock
      (texec resps p true 0 sIn).2 := by
    unfold hash256Val pancakeIoHash
    obtain ⟨e0, e1, e2, e3⟩ := hash256_proj hEvEq
    dsimp only [hash256Val] at e0 e1 e2 e3
    rw [hvIo hokIo, hOutVar0, hOutClk, hvz, hvevCnt, ← hEvLen, e0, e1, e2, e3]
  have hMemEq : hash256Val V memHash = hashPair H (heapHash heap 2#64) (heapHash heap 4#64) := by
    unfold hash256Val hashPair
    obtain ⟨p0, p1, p2, p3⟩ := hash256_proj hPreEq
    obtain ⟨q0, q1, q2, q3⟩ := hash256_proj hPostEq
    dsimp only [hash256Val] at p0 p1 p2 p3 q0 q1 q2 q3
    rw [hvMem hokMem, p0, p1, p2, p3, q0, q1, q2, q3]
  have hPayEq : hash256Val V payloadW = pancakeStmtPayload H progTag a0 a1
      ((texec resps p true 0 sIn).1.vars.getD 0 0#64) (texec resps p true 0 sIn).1.clock
      (heapHash heap 2#64) (heapHash heap 4#64) (texec resps p true 0 sIn).2 := by
    unfold hash256Val pancakeStmtPayload hashPair
    obtain ⟨m0, m1, m2, m3⟩ := hash256_proj hMemEq
    obtain ⟨i0, i1, i2, i3⟩ := hash256_proj hIoEq
    dsimp only [hash256Val] at m0 m1 m2 m3 i0 i1 i2 i3
    rw [hvPay hokPay, m0, m1, m2, m3, i0, i1, i2, i3]; rfl
  have hEhEq : hash256Val V ehW = crepSpecExprHashDirect H (BitVec.ofNat 64 crepSpecConstId)
      (heapHash heap 2#64) (heapHash heap 4#64)
      (pancakeStmtPayload H progTag a0 a1
        ((texec resps p true 0 sIn).1.vars.getD 0 0#64) (texec resps p true 0 sIn).1.clock
        (heapHash heap 2#64) (heapHash heap 4#64) (texec resps p true 0 sIn).2) := by
    rw [hvEh hokEh, hPreEq, hPostEq, hPayEq]
  have hC48Eq : hash384Val V c48W = busCommit48 H schema (hash256Val V ehW) (heapHash heap 0#64) := by
    rw [hvC48 hokC48, hSaltEq]
  have hBDEq : hash256Val V busDigest = H (domPancakeWeldBus, schema,
      (hash384Val V c48W).1, (hash384Val V c48W).2.1, (hash384Val V c48W).2.2.1,
      (hash384Val V c48W).2.2.2.1, (hash384Val V c48W).2.2.2.2.1, (hash384Val V c48W).2.2.2.2.2) := by
    unfold hash256Val hash384Val
    rw [hvBD hokBD, hvdBus, hvSch]
  have hSetEq : hash256Val V settledW = pancakeSettledRoot H (heapHash heap 2#64) (heapHash heap 4#64)
      schema (hash384Val V c48W) := by
    unfold hash256Val pancakeSettledRoot hashPair
    obtain ⟨m0, m1, m2, m3⟩ := hash256_proj hMemEq
    obtain ⟨b0, b1, b2, b3⟩ := hash256_proj hBDEq
    dsimp only [hash256Val] at m0 m1 m2 m3 b0 b1 b2 b3
    rw [hvSet hokSet, m0, m1, m2, m3, b0, b1, b2, b3]; rfl
  refine ⟨hOkTrue, ?_⟩
  rw [hvAl hokF]
  change hash256Val V settledW = _
  rw [hSetEq, hC48Eq, hEhEq]

/-! ## 6. End-to-End Refinement & Soundness (`pancake_semvm_bus_weld_sound`) -/

/-- Semantic `Crep.evaluate` transition predicate linking `memInit` to `memFinal`. -/
def CrepSpec (p : FStmt) (L : Layout) (amb : CrepState) (sIn sOut : TSt)
    (memInit memFinal : List Word) : Prop :=
  memFinal.length = L.ncells ∧
  Crep.evaluate p.toCrep ((withMem { sIn with ok := true } memInit).toCrep amb L.base) =
    .ok (none, (withMem { sOut with ok := true } memFinal).toCrep amb L.base)

/-- **End-to-End Refinement & Soundness of the Pancake ↔ `sem_vm` ↔ `TwistRam` ↔ `PrefixUmem` ↔ `.zolean` Weld
(`pancake_semvm_bus_weld_sound`):**

Suppose:
1. The compiled `SemBook` (`pancakeWeldSrc`) satisfies its `WordCircuit` on an enabled lane
   (`w wEn = allOnes`, `status = 0`) with honest `(heap, H)` effect replies (`LogOk`, `SpongeCollisionFree H`);
2. `TwistRealizes L.base memInit evs tr inc` holds over the emitted `RamEvent` stream `evs`;
3. `preTree` has an atomic `UmemLeaf.rwTwistPage logWords prePageCommit` at `pActive`, updated to
   `postPageCommit` yielding `postTree`, with any disjoint sibling subtree `pFrame` (`Frameable`);
4. Any semantic Hoare/safety theorem `hSafety : ∀ m0 m1, CrepSpec p L amb sIn sOut m0 m1 → SafetyInvariant m1`
   holds for `p`;
5. A `.zolean` implication certificate `hImpCert : HasType ⟨env, []⟩ [] pfImp (.forallE P₁ Q)` links
   across the 48-byte `DRGLINK/BUS/v1` commitment (`busCommit48`) pinned inside `settledRoot`.

Then:
* `Crep.evaluate p.toCrep` transitions `memInit` cleanly to `memFinal` (`CrepSpec`);
* `SafetyInvariant memFinal` holds on `memFinal`;
* `settledRoot` cryptographically commits `(preMemRoot, postMemRoot, schema, busCommit48)`;
* `P₁ = crepSpecExpr crepSpecConstId payload`, `salt₁ = salt`, AND any kernel reflection witness
  `pfHyp : HasType ⟨env, []⟩ [] pfHyp (crepSpecExpr crepSpecConstId payload)` yields closed kernel
  inhabitation `HasType ⟨env, []⟩ [] (.app pfImp pfHyp) Q`;
* Blinding `pFrame` preserves exact `PrefixUmem` roots before AND after the transition. -/
theorem pancake_semvm_bus_weld_sound
    (name : String) (L : Layout) (amb : CrepState) (p : FStmt)
    (progTag schema : BitVec 64) (crepSpecConstId : Nat)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (H : Sponge64) (hH : SpongeCollisionFree H)
    (env : PanZk.ZkLean.Env) (hNoCtor : isCtorConst env crepSpecConstId = false)
    (hConstIdLt : crepSpecConstId < 2 ^ 64)
    (hwf : p.WF L) (hmemLt : L.ncells < 2 ^ 61)
    -- Compiled SemBook satisfaction:
    (w : Nat → BitVec 64)
    (hsat : (SemReg.compile (pancakeWeldSrc name L.nvars p progTag schema crepSpecConstId)).circuit.Sat w)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (SemReg.compile (pancakeWeldSrc name L.nvars p progTag schema crepSpecConstId)).statusWord = 0#64)
    (hLogOk : LogOk heap H
      ((SemReg.compile (pancakeWeldSrc name L.nvars p progTag schema crepSpecConstId)).effects.filterMap (portQR w)))
    -- Twist RAM consistency over the emitted event stream:
    (memInit : List Word) (hmemLen : memInit.length = L.ncells)
    (tr : Nat → Twist.Cycle Word) (inc : Nat → Word)
    (hTwist : TwistRealizes L.base memInit
      (texec (fun k => (heap (BitVec.ofNat 64 (7 + k))).1) p true 0
        ⟨initVars L.nvars (w wArg0) (w wArg1), (heap 6#64).1, true⟩).2 tr inc)
    -- PrefixUmem atomic rwTwistPage framing:
    (H_umem : UmemHash) (preTree postTree : UmemTree) (pActive pFrame : BitPrefix)
    (logWords : Nat) (prePageCommit postPageCommit : Dsig.Digest50)
    (hFrame : Frameable preTree pActive pFrame)
    (hPreLeaf : preTree.getAt pActive = some (.leaf (.rwTwistPage logWords prePageCommit)))
    (hUmemStep : preTree.setAt pActive (.leaf (.rwTwistPage logWords postPageCommit)) = some postTree)
    -- Semantic Hoare / safety invariant theorem:
    (SafetyInvariant : List Word → Prop)
    (hSafety : ∀ m0 m1,
      CrepSpec p L amb
        ⟨initVars L.nvars (w wArg0) (w wArg1), (heap 6#64).1, true⟩
        (texec (fun k => (heap (BitVec.ofNat 64 (7 + k))).1) p true 0
          ⟨initVars L.nvars (w wArg0) (w wArg1), (heap 6#64).1, true⟩).1
        m0 m1 →
      SafetyInvariant m1)
    -- Linked `.zolean` Hoare certificate across 48-byte `DRGLINK/BUS/v1`:
    (P₁ Q pfImp : PanZk.ZkLean.Expr) (salt₁ : Hash256)
    (hbP₁ : exprBounded64 P₁) (hClosedQ : Q.bvarRange = 0)
    (hImpCert : PanZk.ZkLean.HasType ⟨env, []⟩ [] pfImp (.forallE P₁ Q))
    (hBusLink :
      let resps : Nat → Word := fun k => (heap (BitVec.ofNat 64 (7 + k))).1
      let sIn : TSt := ⟨initVars L.nvars (w wArg0) (w wArg1), (heap 6#64).1, true⟩
      let run := texec resps p true 0 sIn
      let payload := pancakeStmtPayload H progTag (w wArg0) (w wArg1)
        (run.1.vars.getD 0 0#64) run.1.clock (heapHash heap 2#64) (heapHash heap 4#64) run.2
      busCommit48 H schema (exprHash H env P₁) salt₁ =
        busCommit48 H schema
          (crepSpecExprHashDirect H (BitVec.ofNat 64 crepSpecConstId) (heapHash heap 2#64) (heapHash heap 4#64) payload)
          (heapHash heap 0#64)) :
    let resps : Nat → Word := fun k => (heap (BitVec.ofNat 64 (7 + k))).1
    let sIn : TSt := ⟨initVars L.nvars (w wArg0) (w wArg1), (heap 6#64).1, true⟩
    let run := texec resps p true 0 sIn
    let payload := pancakeStmtPayload H progTag (w wArg0) (w wArg1)
      (run.1.vars.getD 0 0#64) run.1.clock (heapHash heap 2#64) (heapHash heap 4#64) run.2
    let c48 := busCommit48 H schema
      (exprHash H env (crepSpecExpr crepSpecConstId (heapHash heap 2#64) (heapHash heap 4#64) payload))
      (heapHash heap 0#64)
    (∃ memFinal : List Word,
      CrepSpec p L amb sIn run.1 memInit memFinal ∧
      MemMatches memFinal (Twist.memAt (fun k => memInit.getD k 0) tr p.ramEvents) ∧
      SafetyInvariant memFinal) ∧
    heapHash heap (w (SemReg.compile (pancakeWeldSrc name L.nvars p progTag schema crepSpecConstId)).ret0Word) =
      pancakeSettledRoot H (heapHash heap 2#64) (heapHash heap 4#64) schema c48 ∧
    (P₁ = crepSpecExpr crepSpecConstId (heapHash heap 2#64) (heapHash heap 4#64) payload ∧
      salt₁ = heapHash heap 0#64) ∧
    (∀ pfHyp,
      PanZk.ZkLean.HasType ⟨env, []⟩ [] pfHyp
        (crepSpecExpr crepSpecConstId (heapHash heap 2#64) (heapHash heap 4#64) payload) →
      PanZk.ZkLean.HasType ⟨env, []⟩ [] (.app pfImp pfHyp) Q) ∧
    (∃ tBlind tBlind' : UmemTree,
      preTree.blindAt H_umem pFrame = some tBlind ∧
      tBlind.root H_umem = preTree.root H_umem ∧
      tBlind.getAt pActive = some (.leaf (.rwTwistPage logWords prePageCommit)) ∧
      tBlind.setAt pActive (.leaf (.rwTwistPage logWords postPageCommit)) = some tBlind' ∧
      postTree.blindAt H_umem pFrame = some tBlind' ∧
      tBlind'.root H_umem = postTree.root H_umem) := by
  have hwf0 := (wf_ignore_mem L p).mp hwf
  have hSpec := (SemM.compiled_region_wp 0 name 2 (by decide) (by decide)
    (pancakeWeldProg L.nvars p progTag schema crepSpecConstId) w hsat hen hok
    (fun ret log =>
      LogOk heap H log →
      PancakeWeldRunSpec L.nvars p progTag schema crepSpecConstId heap H (w wArg0) (w wArg1) ret)
    (fun V es₁ h0 h1 _ =>
      pancakeWeldProg_wp L.nvars p progTag schema crepSpecConstId hwf0 heap H V es₁ (w wArg0) (w wArg1) h0 h1)).2 hLogOk
  obtain ⟨hokRun, hSettled⟩ := hSpec
  -- 1. TwistRam -> mexec -> Crep.evaluate + SafetyInvariant:
  have ⟨hcheckOk, hmemMatches⟩ := checkRam_of_twistRealizes (by omega) hTwist
  let resps : Nat → Word := fun k => (heap (BitVec.ofNat 64 (7 + k))).1
  let sIn : TSt := ⟨initVars L.nvars (w wArg0) (w wArg1), (heap 6#64).1, true⟩
  let run := texec resps p true 0 sIn
  let memFinal := (checkRam L.base memInit run.2).1
  have hmexec := texec_sound_mexec L resps p true 0 sIn memInit hcheckOk
  have hCrep := mexec_sound L amb p (withMem sIn memInit) hwf
    ⟨initVars_length L.nvars (w wArg0) (w wArg1), hmemLen⟩ (by rw [hmexec]; exact hokRun)
  rw [hmexec] at hCrep
  have hmemFinalLen : memFinal.length = L.ncells := by
    rw [checkRam_length]; exact hmemLen
  have hCrepSpec : CrepSpec p L amb sIn run.1 memInit memFinal := by
    refine ⟨hmemFinalLen, ?_⟩
    have hsInEq : ({ sIn with ok := true } : TSt) = sIn := rfl
    have hrunEq : ({ run.1 with ok := true } : TSt) = run.1 := by
      cases hr : run.1 with | mk vs clk ok =>
        have hok' : ok = true := by
          have h1 : run.1.ok = true := hokRun
          rw [hr] at h1
          exact h1
        subst hok'; rfl
    rw [hsInEq, hrunEq]
    exact hCrep
  have hSafe : SafetyInvariant memFinal := hSafety memInit memFinal hCrepSpec
  -- 2. Direct exprHash equality & DRGLINK/BUS/v1 busCommit48 linking:
  let payload := pancakeStmtPayload H progTag (w wArg0) (w wArg1)
    (run.1.vars.getD 0 0#64) run.1.clock (heapHash heap 2#64) (heapHash heap 4#64) run.2
  have hEhEq : crepSpecExprHashDirect H (BitVec.ofNat 64 crepSpecConstId)
      (heapHash heap 2#64) (heapHash heap 4#64) payload =
      exprHash H env (crepSpecExpr crepSpecConstId (heapHash heap 2#64) (heapHash heap 4#64) payload) :=
    crepSpecExprHashDirect_eq_exprHash H env crepSpecConstId hNoCtor (heapHash heap 2#64) (heapHash heap 4#64) payload
  have hSettled' : heapHash heap (w (SemReg.compile (pancakeWeldSrc name L.nvars p progTag schema crepSpecConstId)).ret0Word) =
      pancakeSettledRoot H (heapHash heap 2#64) (heapHash heap 4#64) schema
        (busCommit48 H schema
          (exprHash H env (crepSpecExpr crepSpecConstId (heapHash heap 2#64) (heapHash heap 4#64) payload))
          (heapHash heap 0#64)) := by
    rw [← hEhEq]
    exact hSettled
  have hBusLink' : busCommit48 H schema (exprHash H env P₁) salt₁ =
      busCommit48 H schema
        (exprHash H env (crepSpecExpr crepSpecConstId (heapHash heap 2#64) (heapHash heap 4#64) payload))
        (heapHash heap 0#64) := by
    rw [← hEhEq]; exact hBusLink
  obtain ⟨_, hExprHashEq, hSaltEq⟩ := busCommit48_inj hH hBusLink'
  have hP₁Eq : P₁ = crepSpecExpr crepSpecConstId (heapHash heap 2#64) (heapHash heap 4#64) payload :=
    exprHash_inj hH env hbP₁
      (crepSpecExpr_bounded64 crepSpecConstId hConstIdLt (heapHash heap 2#64) (heapHash heap 4#64) payload)
      hExprHashEq
  -- 3. PrefixUmem blind-frame invariance:
  obtain ⟨tBlind, tBlind', hb1, hb2, hb3, hb4, hb5, hb6⟩ :=
    blindFrame_root_invariant H_umem preTree postTree (.leaf (.rwTwistPage logWords postPageCommit))
      pActive pFrame hFrame hUmemStep
  refine ⟨⟨memFinal, hCrepSpec, by simpa [texec_length] using hmemMatches, hSafe⟩,
    hSettled', ⟨hP₁Eq, hSaltEq⟩, ?_,
    ⟨tBlind, tBlind', hb1, hb2, hb3.trans hPreLeaf, hb4, hb5, hb6⟩⟩
  intro pfHyp hHyp
  rw [hP₁Eq] at hImpCert
  have happ := PanZk.ZkLean.HasType.app hImpCert hHyp
  have hinst : PanZk.ZkLean.Expr.inst1 Q pfHyp = Q :=
    PanZk.ZkLean.Expr.instAt_of_range_le Q 0 pfHyp (by omega)
  rw [hinst] at happ
  exact happ

/-! ## 7. Verified Stateful Systems Kernel: Bounded Capability Ring-Buffer Mutator (`capRingPushProg`) -/

/-- Canonical 16-cell RAM layout (`8` local registers, `16` 64-bit cells at `base = 0`):
* Cell `0` (`addr 0`): `head` (`0 ≤ head < 8`)
* Cell `1` (`addr 8`): `count` (`0 ≤ count ≤ 8`)
* Cell `2` (`addr 16`): `capEpoch` (monotonic audit epoch)
* Cell `3` (`addr 24`): `checksum` (`XOR_{i=0..7} slots[i]`)
* Cells `4..11` (`addr 32..88`): `slots[0..7]` (8-entry capability ring buffer)
* Cell `12` (`addr 96`): `permMask` (allowed capability bitmask)
* Cells `13..15` (`addr 104..120`): reserved audit words (untouched) -/
def capRingLayout : Layout := ⟨8, 16, 0#64⟩

/-- Non-toy stateful Pancake systems kernel (`capRingPushProg : FStmt`):
* Inputs: `v0 = newCapWord`, `v1 = reqMask`.
* Loads `head`, `count`, `epoch`, `perm`, `checksum`, and `slots[0..7]` from Twist RAM and enforces
  `CapRingSafe` (`head < 8 ∧ count ≤ 8 ∧ checksum == XOR_{i=0..7} slots[i]`) via a 0-bound loop trap
  (`.while 0 preUnsafeExp .skip`), so any unsafe pre-state unconditionally sets `ok = false` and
  traps inside `pancakeWeldProg`.
* If `count < 8` AND `(perm & reqMask) == reqMask`:
  - Dynamically computes `slotAddr = 32 + (((head + count) & 7) << 3)` and stores `newCapWord`;
  - Increments and stores `count` (`addr 8`) and `epoch` (`addr 16`);
  - Runs an 8-iteration bounded `while` loop scanning `slots[0..7]` via dynamic loads to
    recompute the exact XOR ring checksum and stores it at `addr 24`;
  - Sets `v0 := (1 << 32) | newCount` (accepted).
* Otherwise refuses mutation (`v0 := 0`), leaving all RAM cells untouched. -/
def capRingPushProg : FStmt :=
  let loadHeader : FStmt :=
    .seq (.assign 2 (.load (.const 0#64)))
      (.seq (.assign 3 (.load (.const 8#64)))
        (.seq (.assign 4 (.load (.const 16#64)))
          (.seq (.assign 5 (.load (.const 96#64)))
            (.assign 6 (.load (.const 24#64))))))
  let preChecksumExp : FExp :=
    .op .Xor (.load (.const 32#64))
      (.op .Xor (.load (.const 40#64))
        (.op .Xor (.load (.const 48#64))
          (.op .Xor (.load (.const 56#64))
            (.op .Xor (.load (.const 64#64))
              (.op .Xor (.load (.const 72#64))
                (.op .Xor (.load (.const 80#64))
                  (.load (.const 88#64))))))))
  let preUnsafeExp : FExp :=
    .op .Or (.cmp .NotLower (.var 2) (.const 8#64))
      (.op .Or (.cmp .Lower (.const 8#64) (.var 3))
        (.cmp .NotEqual (.var 6) (.var 7)))
  let enforcePreSafe : FStmt :=
    .seq (.assign 7 preChecksumExp)
      (.while 0 preUnsafeExp .skip)
  let condExp : FExp :=
    .op .And
      (.cmp .Lower (.var 3) (.const 8#64))
      (.cmp .Equal (.op .And (.var 5) (.var 1)) (.var 1))
  let slotAddrExp : FExp :=
    .op .Add (.const 32#64)
      (.shift (.Lsl) (.op .And (.op .Add (.var 2) (.var 3)) (.const 7#64)) 3)
  let checksumLoop : FStmt :=
    .seq (.assign 6 (.const 0#64))
      (.seq (.assign 7 (.const 0#64))
        (.while 8 (.cmp .Lower (.var 6) (.const 8#64))
          (.seq
            (.assign 7 (.op .Xor (.var 7)
              (.load (.op .Add (.const 32#64) (.shift .Lsl (.var 6) 3)))))
            (.assign 6 (.op .Add (.var 6) (.const 1#64))))))
  let acceptBranch : FStmt :=
    .seq (.store slotAddrExp (.var 0))
      (.seq (.assign 3 (.op .Add (.var 3) (.const 1#64)))
        (.seq (.store (.const 8#64) (.var 3))
          (.seq (.assign 4 (.op .Add (.var 4) (.const 1#64)))
            (.seq (.store (.const 16#64) (.var 4))
              (.seq checksumLoop
                (.seq (.store (.const 24#64) (.var 7))
                  (.assign 0 (.op .Or (.const 0x100000000#64) (.var 3)))))))))
  let refuseBranch : FStmt :=
    .assign 0 (.const 0#64)
  .seq loadHeader (.seq enforcePreSafe (.ite condExp acceptBranch refuseBranch))

theorem capRingPushProg_wf : capRingPushProg.WF capRingLayout := by
  simp [capRingPushProg, capRingLayout, FStmt.WF, FExp.WF]

theorem capRingPushProg_ramEvents : capRingPushProg.ramEvents = 25 := by
  decide

/-- Pure 8-slot capability ring XOR checksum over cells `4..11`. -/
def capRingChecksum (mem : List Word) : Word :=
  mem.getD 4 0 ^^^ mem.getD 5 0 ^^^ mem.getD 6 0 ^^^ mem.getD 7 0 ^^^
  mem.getD 8 0 ^^^ mem.getD 9 0 ^^^ mem.getD 10 0 ^^^ mem.getD 11 0

/-- Hoare safety invariant for the 16-cell bounded capability ring buffer:
* exact 16-cell image;
* `head < 8` and `count ≤ 8` (no buffer overflow);
* `mem[3]` equals the exact XOR checksum of `slots[0..7]`. -/
def CapRingSafe (mem : List Word) : Prop :=
  mem.length = 16 ∧
  (mem.getD 0 0).toNat < 8 ∧
  (mem.getD 1 0).toNat ≤ 8 ∧
  mem.getD 3 0 = capRingChecksum mem

/-- Pure functional post-state specification of `capRingPushProg`. -/
def capRingPushStep (newCap reqMask : Word) (mem : List Word) : List Word × Word :=
  let head := mem.getD 0 0
  let count := mem.getD 1 0
  let epoch := mem.getD 2 0
  let perm := mem.getD 12 0
  if count.toNat < 8 ∧ (perm &&& reqMask) = reqMask then
    let slotIdx := ((head + count) &&& 7#64).toNat
    let m1 := mem.set (4 + slotIdx) newCap
    let m2 := m1.set 1 (count + 1#64)
    let m3 := m2.set 2 (epoch + 1#64)
    let chk := capRingChecksum m3
    let m4 := m3.set 3 chk
    (m4, 0x100000000#64 ||| (count + 1#64))
  else
    (mem, 0#64)

private theorem set_getD_eq {xs : List Word} {i : Nat} {v : Word} (hi : i < xs.length) :
    (xs.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem set_getD_ne {xs : List Word} {i j : Nat} {v : Word} (hne : j ≠ i) :
    (xs.set i v).getD j 0 = xs.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

/-- **Hoare Safety Preservation Theorem (`capRingPushStep_preserves_safety`):**
For EVERY safe 16-cell memory state `mem`, `capRingPushStep` preserves `CapRingSafe` (never
overflows `count ≤ 8`, preserves `head < 8`, preserves exact XOR checksum integrity) AND advances
`epoch` monotonically (`memFinal[2] = mem[2] + 1` on accept, `memFinal = mem` on refuse). -/
theorem capRingPushStep_preserves_safety (newCap reqMask : Word) (mem : List Word)
    (hSafe : CapRingSafe mem) :
    let res := capRingPushStep newCap reqMask mem
    CapRingSafe res.1 ∧
    ((res.2 ≠ 0#64 ∧ res.1.getD 1 0 = mem.getD 1 0 + 1#64 ∧ res.1.getD 2 0 = mem.getD 2 0 + 1#64) ∨
     (res.2 = 0#64 ∧ res.1 = mem)) := by
  obtain ⟨hlen, hhead, hcnt, hchk⟩ := hSafe
  dsimp only [capRingPushStep]
  split
  · rename_i hcond
    have h7 : (7#64 : BitVec 64).toNat = 7 := by decide
    have hslotLt : ((mem.getD 0 0 + mem.getD 1 0) &&& 7#64).toNat < 8 := by
      rw [BitVec.toNat_and, h7]
      have : ((mem.getD 0 0 + mem.getD 1 0).toNat &&& 7) ≤ 7 := Nat.and_le_right
      omega
    let idx := 4 + ((mem.getD 0 0 + mem.getD 1 0) &&& 7#64).toNat
    have hidxGe4 : 4 ≤ idx := Nat.le_add_right 4 _
    have hidxLt12 : idx < 12 := by omega
    let m1 := mem.set idx newCap
    let m2 := m1.set 1 (mem.getD 1 0 + 1#64)
    let m3 := m2.set 2 (mem.getD 2 0 + 1#64)
    let m4 := m3.set 3 (capRingChecksum m3)
    have hm1Len : m1.length = 16 := by simp [m1, hlen]
    have hm2Len : m2.length = 16 := by simp [m2, hm1Len]
    have hm3Len : m3.length = 16 := by simp [m3, hm2Len]
    have hm4Len : m4.length = 16 := by simp [m4, hm3Len]
    have hhead4 : m4.getD 0 0 = mem.getD 0 0 := by
      simp only [m4, m3, m2, m1]
      rw [set_getD_ne (by decide), set_getD_ne (by decide), set_getD_ne (by decide), set_getD_ne (by omega)]
    have hcnt4 : m4.getD 1 0 = mem.getD 1 0 + 1#64 := by
      simp only [m4, m3, m2]
      rw [set_getD_ne (by decide), set_getD_ne (by decide), set_getD_eq (by omega)]
    have hepoch4 : m4.getD 2 0 = mem.getD 2 0 + 1#64 := by
      simp only [m4, m3]
      rw [set_getD_ne (by decide), set_getD_eq (by omega)]
    have hchk4 : m4.getD 3 0 = capRingChecksum m4 := by
      have h3 : m4.getD 3 0 = capRingChecksum m3 := set_getD_eq (by omega)
      have hslot : ∀ j, 4 ≤ j → m4.getD j 0 = m3.getD j 0 := fun j hj =>
        set_getD_ne (by omega)
      rw [h3]
      unfold capRingChecksum
      rw [hslot 4 (by decide), hslot 5 (by decide), hslot 6 (by decide), hslot 7 (by decide),
          hslot 8 (by decide), hslot 9 (by decide), hslot 10 (by decide), hslot 11 (by decide)]
    have hcntLe : (m4.getD 1 0).toNat ≤ 8 := by
      rw [hcnt4, BitVec.toNat_add]
      have h1 : (mem.getD 1 0).toNat < 8 := hcond.1
      have hone : (1#64 : BitVec 64).toNat = 1 := by decide
      rw [hone]; omega
    have hretNz : (0x100000000#64 ||| (mem.getD 1 0 + 1#64)) ≠ 0#64 := by
      intro hz
      have hb := congrArg (fun x => x.getLsbD 32) hz
      simp at hb
    exact ⟨⟨hm4Len, by rw [hhead4]; exact hhead, hcntLe, hchk4⟩,
      Or.inl ⟨hretNz, hcnt4, hepoch4⟩⟩
  · exact ⟨⟨hlen, hhead, hcnt, hchk⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Canonical `SemSrc` region for `capRingPushProg` (`regionId = 0`, `cost = 2`). -/
def pancakeCapRingSrc : SemSrc :=
  pancakeWeldSrc "pancake_cap_ring" capRingLayout.nvars capRingPushProg
    progTagCapRingV1 schemaZoleanPropV1 crepSpecConstIdCapRing

/-- Complete `SemBook` hosting `pancakeCapRingSrc` (`TurboShake12` + `ArenaHashPtr`). -/
def pancakeCapRingBook : SemBook :=
  pancakeWeldBook "pancake_cap_ring" capRingLayout.nvars capRingPushProg
    progTagCapRingV1 schemaZoleanPropV1 crepSpecConstIdCapRing

/-- Canonical Lean-emitted `SVB6` bytes of `pancakeCapRingBook`. -/
def pancakeCapRingSemBook : ByteArray :=
  encodeSemBook pancakeCapRingBook

/-- Emit `pancake_cap_ring.sembook` and print its circuit & effect statistics. -/
def emitPancakeCapRingSemBook (outPath : String) : IO Unit := do
  let bytes := pancakeCapRingSemBook
  IO.FS.writeBinFile outPath bytes
  for r in pancakeCapRingBook.regions do
    IO.println s!"pancake_cap_ring region {r.src.name}: words={r.circuit.numWords} andRows={r.circuit.andRows.length} effects={r.effects.length} bytes={bytes.size}"

/-! ## 8. Negative Teeth (Forged RAM Load, Mismatched Bus Port, Clock Exhaustion, Refused Mutation) -/

/-- Sample valid initial 16-cell capability ring memory (`head = 1`, `count = 2`, `epoch = 5`,
`slots[0] = 0x11`, `slots[1] = 0x22`, `checksum = 0x33`, `permMask = 0xFF`). -/
def sampleCapRingMem : List Word :=
  [1#64, 2#64, 5#64, 0x33#64,
   0x11#64, 0x22#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
   0xFF#64, 0#64, 0#64, 0#64]

/-- **Negative Tooth 1 (`tooth_pancake_weld_forged_ram_load_rejected`):**
Forging `permMask` (supplying `0xFF` when cell `12` actually holds `0x00`) lets the memory-free
`texec` accept and emit a live load event `(live = true, isWrite = false, addr = 96, val = 0xFF)`,
which is **unconditionally rejected** by `checkRam` AND admits NO consistent `TwistRealizes` trace! -/
theorem tooth_pancake_weld_forged_ram_load_rejected :
    let unauthMem : List Word := sampleCapRingMem.set 12 0#64
    let forgedResps : Nat → Word := fun k =>
      if k == 0 then 1#64
      else if k == 1 then 2#64
      else if k == 2 then 5#64
      else if k == 3 then 0xFF#64
      else if k == 4 then 0x33#64
      else if k == 5 then 0x11#64
      else if k == 6 then 0x22#64
      else 0#64
    let sIn : TSt := ⟨initVars 8 0xCAFE#64 0x0F#64, 16#64, true⟩
    let run := texec forgedResps capRingPushProg true 0 sIn
    run.1.ok = true ∧
    (checkRam 0#64 unauthMem run.2).2 = false ∧
    ∀ tr inc, ¬ TwistRealizes 0#64 unauthMem run.2 tr inc := by
  refine ⟨by decide, by decide, fun tr inc hTw => ?_⟩
  have hck := (checkRam_of_twistRealizes (by decide) hTw).1
  have hfalse : (checkRam 0#64 (sampleCapRingMem.set 12 0#64)
      (texec (fun k => if k == 0 then 1#64 else if k == 1 then 2#64 else if k == 2 then 5#64 else if k == 3 then 0xFF#64 else if k == 4 then 0x33#64 else if k == 5 then 0x11#64 else if k == 6 then 0x22#64 else 0#64)
        capRingPushProg true 0 ⟨initVars 8 0xCAFE#64 0x0F#64, 16#64, true⟩).2).2 = false := by
    decide
  rw [hfalse] at hck
  cases hck

/-- **Negative Tooth 2 (`tooth_pancake_weld_mismatched_bus_port_rejected`):**
Under `SpongeCollisionFree H`, mutating `postMemRoot`, `schema`, or the linked payload strictly
changes `pancakeSettledRoot` and cannot match the honest 48-byte `DRGLINK/BUS/v1` `busCommit48`! -/
theorem tooth_pancake_weld_mismatched_bus_port_rejected {H : Sponge64} (hH : SpongeCollisionFree H)
    (pre post₁ post₂ : Hash256) (sc₁ sc₂ : BitVec 64) (p₁ p₂ s₁ s₂ : Hash256)
    (hDiff : post₁ ≠ post₂ ∨ sc₁ ≠ sc₂ ∨ p₁ ≠ p₂) :
    pancakeSettledRoot H pre post₁ sc₁ (busCommit48 H sc₁ p₁ s₁) ≠
      pancakeSettledRoot H pre post₂ sc₂ (busCommit48 H sc₂ p₂ s₂) := by
  intro heq
  obtain ⟨_, hpost, hsc, hc48⟩ := pancakeSettledRoot_inj hH heq
  obtain ⟨_, hp, _⟩ := busCommit48_inj hH hc48
  rcases hDiff with h1 | h2 | h3
  · exact h1 hpost
  · exact h2 hsc
  · exact h3 hp

/-- **Negative Tooth 3 (`tooth_pancake_weld_insufficient_clock_traps`):**
Executing `capRingPushProg` with an insufficient Pancake clock (`clock = 2` for an 8-iteration
checksum loop) makes `texec` set `ok = false` AND makes `evalSrc pancakeCapRingSrc` unconditionally
fail (`status ≠ 0#64`) under any honest `(heap, H)`! -/
theorem tooth_pancake_weld_insufficient_clock_traps (heap : BitVec 64 → BitVec 64 × BitVec 64)
    (H : Sponge64) (fuelIn : BitVec 64) (rs : List Reply)
    (hClk : (heap 6#64).1 = 2#64)
    (hR0 : (heap 7#64).1 = 1#64) (hR1 : (heap 8#64).1 = 2#64)
    (hR2 : (heap 9#64).1 = 5#64) (hR3 : (heap 10#64).1 = 0xFF#64)
    (hLog : LogOk heap H (evalSrc pancakeCapRingSrc 0xCAFE#64 0x0F#64 fuelIn [] rs).log) :
    (evalSrc pancakeCapRingSrc 0xCAFE#64 0x0F#64 fuelIn [] rs).status ≠ 0#64 := by
  intro hst
  have hwf0 := (wf_ignore_mem capRingLayout capRingPushProg).mp capRingPushProg_wf
  have hSpec := (SemM.evalSrc_wp 0 "pancake_cap_ring" 2
    (pancakeWeldProg capRingLayout.nvars capRingPushProg progTagCapRingV1 schemaZoleanPropV1 crepSpecConstIdCapRing)
    0xCAFE#64 0x0F#64 fuelIn rs
    (fun ret log => LogOk heap H log →
      PancakeWeldRunSpec capRingLayout.nvars capRingPushProg progTagCapRingV1 schemaZoleanPropV1
        crepSpecConstIdCapRing heap H 0xCAFE#64 0x0F#64 ret)
    (fun V es₁ h0 h1 _ =>
      pancakeWeldProg_wp capRingLayout.nvars capRingPushProg progTagCapRingV1 schemaZoleanPropV1
        crepSpecConstIdCapRing hwf0 heap H V es₁ 0xCAFE#64 0x0F#64 h0 h1) hst).2 hLog
  have hokTrue := hSpec.1
  dsimp only [capRingLayout] at hokTrue
  rw [hClk] at hokTrue
  have hrespsEq : ∀ k, 0 ≤ k → k < 0 + capRingPushProg.ramEvents →
      (heap (BitVec.ofNat 64 (7 + k))).1 =
        (if k == 0 then 1#64 else if k == 1 then 2#64 else if k == 2 then 5#64 else if k == 3 then 0xFF#64 else (heap (BitVec.ofNat 64 (7 + k))).1) := by
    intro k _ _
    cases k with
    | zero => simpa using hR0
    | succ k => cases k with
      | zero => simpa using hR1
      | succ k => cases k with
        | zero => simpa using hR2
        | succ k => cases k with
          | zero => simpa using hR3
          | succ k => rfl
  have hFalse : (texec (fun k => if k == 0 then 1#64 else if k == 1 then 2#64 else if k == 2 then 5#64 else if k == 3 then 0xFF#64 else (heap (BitVec.ofNat 64 (7 + k))).1)
      capRingPushProg true 0 ⟨initVars 8 0xCAFE#64 0x0F#64, 2#64, true⟩).1.ok = false := by
    simp [capRingPushProg, initVars, texec, texecE, tloop, FStmt.ramEvents, FExp.loads,
      binopW, shiftW, wordCmp, boolWord, Bool.and_false]
  rw [texec_congr _ _ capRingPushProg true 0 _ hrespsEq, hFalse] at hokTrue
  cases hokTrue

/-- **Negative Tooth 4 (`tooth_pancake_weld_full_ring_refuses_mutation`):**
When the capability ring is full (`count = 8`) or unauthorized (`perm = 0`, `reqMask = 0x0F`),
`capRingPushProg` accepts cleanly under `mexec` with `ok = true`, sets `v0 = 0`, and leaves
every single cell of the 16-cell memory completely unchanged! -/
theorem tooth_pancake_weld_full_ring_refuses_mutation :
    let fullMem : List Word := sampleCapRingMem.set 1 8#64
    let unauthMem : List Word := sampleCapRingMem.set 12 0#64
    let mFull := mexec capRingLayout capRingPushProg true ⟨initVars 8 0xCAFE#64 0x0F#64, fullMem, 16#64, true⟩
    let mUnauth := mexec capRingLayout capRingPushProg true ⟨initVars 8 0xCAFE#64 0x0F#64, unauthMem, 16#64, true⟩
    mFull.ok = true ∧ mFull.vars.getD 0 0 = 0#64 ∧ mFull.mem = fullMem ∧
    mUnauth.ok = true ∧ mUnauth.vars.getD 0 0 = 0#64 ∧ mUnauth.mem = unauthMem := by
  decide

/-- Positive golden execution check: pushing `0xCAFE` into `sampleCapRingMem` (`head = 1`, `count = 2`,
`epoch = 5`, `permMask = 0xFF`) writes slot `3` (cell `7`), increments `count` to `3` and `epoch`
to `6`, updates `checksum` to `0x11 ^^^ 0x22 ^^^ 0xCAFE = 0xCACD`, sets `v0 = 0x100000003`, and
matches `capRingPushStep` bit-for-bit! -/
theorem capRingPush_honest_golden_matches_step :
    let mOut := mexec capRingLayout capRingPushProg true
      ⟨initVars 8 0xCAFE#64 0x0F#64, sampleCapRingMem, 16#64, true⟩
    let step := capRingPushStep 0xCAFE#64 0x0F#64 sampleCapRingMem
    mOut.ok = true ∧ mOut.mem = step.1 ∧ mOut.vars.getD 0 0 = step.2 ∧
    mOut.mem.getD 7 0 = 0xCAFE#64 ∧ mOut.mem.getD 3 0 = 0xCACD#64 := by
  decide

/-- **Negative Tooth 5 (`tooth_pancake_weld_unsafe_prestate_traps`):**
Unsafe initial states violating `CapRingSafe` — `head = 8` (`¬ head < 8`), `count = 9` (`¬ count ≤ 8`),
or a corrupted XOR checksum (`mem[3] ≠ capRingChecksum mem`) — unconditionally fail `mexec`
(`ok = false`)! -/
theorem tooth_pancake_weld_unsafe_prestate_traps :
    let badHeadMem : List Word := sampleCapRingMem.set 0 8#64
    let badCountMem : List Word := sampleCapRingMem.set 1 9#64
    let badChkMem : List Word := sampleCapRingMem.set 3 0xDEAD#64
    (mexec capRingLayout capRingPushProg true ⟨initVars 8 0xCAFE#64 0x0F#64, badHeadMem, 16#64, true⟩).ok = false ∧
    (mexec capRingLayout capRingPushProg true ⟨initVars 8 0xCAFE#64 0x0F#64, badCountMem, 16#64, true⟩).ok = false ∧
    (mexec capRingLayout capRingPushProg true ⟨initVars 8 0xCAFE#64 0x0F#64, badChkMem, 16#64, true⟩).ok = false := by
  decide

end PanZk.Zkvm.PancakeSemVmWeld

#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.busCommit48_inj
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.eventsDigest_inj
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.pancakeStmtPayload_inj
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.pancakeSettledRoot_inj
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.crepSpecExprHashDirect_eq_exprHash
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.wp_compileFExp
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.wp_compileFStmt
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.pancakeWeldProg_wp
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.pancake_semvm_bus_weld_sound
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.capRingPushStep_preserves_safety
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.tooth_pancake_weld_forged_ram_load_rejected
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.tooth_pancake_weld_mismatched_bus_port_rejected
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.tooth_pancake_weld_insufficient_clock_traps
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.tooth_pancake_weld_full_ring_refuses_mutation
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.capRingPush_honest_golden_matches_step
#assert_std_axioms PanZk.Zkvm.PancakeSemVmWeld.tooth_pancake_weld_unsafe_prestate_traps
