import PanZk.Compile.TwistRam
import PanZk.Zkvm.SemDsl
import PanZk.Zkvm.SemVmRefine
import PanZk.Zkvm.SemVmTwistBookLinks
import PanZk.ZkLean.SemVmBookSoundBase
import PanZk.Bushel.PrefixUmem
import Dsig.Tactics.KernelDecide
import Dsig.Tactics.StdAxioms

/-!
# `PanZk.Zkvm.PancakeSemVmWeld`: a Pancake program run on a committed page, as one `sem_vm` region

`p : FStmt` (a loop-bounded Pancake fragment, `PanZk.Compile`) becomes one region of a `SemBook` that
holds the program's memory in a Twist port of its own table and exports `CrepSpec` over a salted
48-byte `DRGLINK/BUS/v1` commitment.

* `compileFExp`, `compileFStmt` lower any well-formed `FStmt` to `SemM`, with every `RamEvent` a tuple
  of wires `(live, isWrite, addr, val)`; `wp_compileFStmt`: the lowered program is `TwistRam.texec`.
* `storeImageW`, `ramEventsW`, `loadImageW` write the page into the port, run the events against it and
  read it back. `wp_ramEventsW`: the events run the port as `checkRam` runs the page. A load's word is
  the arena's, and the region traps when it is not the port's.
* `pageRoot`: the salted digest of a page. The region hashes the page before and the page after.
* `pancakeWeldProg_wp`: a run that does not trap is `PancakeWeldRunSpec`.
* `pancake_semvm_bus_weld_sound`: from a table that satisfies the region's circuit and the Twist
  argument of its port, `Crep.evaluate p.toCrep` took the page behind the root before to the page behind the
  root after, or two of the listed blocks collide. The hash is assumed collision-free on those
  blocks alone.
* `capRingPushProg`: a 16-cell capability ring with an authorization mask, dynamic loads and stores and a
  checksum loop; `pancakeCapRingBook` is its book.
* `tooth_pancake_weld_forged_ram_load_rejected`: a push authorized by a false load of the permission word,
  which the program alone accepts, is refused by the region.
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

/-- Final 256-bit `sem_vm` `settled_root` binding `(preMemRoot, postMemRoot, schema, busCommit48)`. -/
def pancakeSettledRoot (H : Sponge64) (preMemRoot postMemRoot : Hash256)
    (schema : BitVec 64) (c48 : Hash384) : Hash256 :=
  let memH := hashPair H preMemRoot postMemRoot
  let busD := H (domPancakeWeldBus, schema,
                 c48.1, c48.2.1, c48.2.2.1, c48.2.2.2.1, c48.2.2.2.2.1, c48.2.2.2.2.2)
  hashPair H memH busD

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
  have hmem : (.hash [V w0.id, V w1.id, V w2.id, V w3.id, V w4.id, V w5.id, V w6.id, V w7.id] 4, es.reply) ∈ es'.log := by
    rw [hlog]; simp
  have hrep := (hok _ hmem).2
  simp only [spongeRel] at hrep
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

/-- A read takes its value from the reply slot selected by the
expression's load count, after all loads in its address. -/
theorem load_event_matches {V : Nat → BitVec 64} {enW wr : W .mask} {addr : W .u64}
    {live : Bool} {a : Word} {ws : List (W .u64)} {resps : Nat → Word}
    (hen : V enW.id = maskOf live) (hr : V wr.id = maskOf false) (ha : V addr.id = a)
    (values : ∀ j, j < ws.length → V (ws.getD j ⟨0⟩).id = resps j) (j : Nat) (hj : j < ws.length) :
    RamEventW.Matches V ⟨enW, wr, addr, ws.getD j ⟨0⟩⟩ ⟨live, false, a, resps j⟩ :=
  ⟨hen, hr, ha, values j hj⟩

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

/-- Structural WP Soundness of `compileFExp`:
`compileFExp` performs zero arena/hash effects (`es'.log = es.log`), preserves all wire bounds,
and evaluates to the exact value and `RamEvent` list of `TwistRam.texecE`. -/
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
        (EventsMatch.cons (load_event_matches hEnVal hvisWr hvAddr hRespsVal _ hidx) EventsMatch.nil)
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

/-- Structural WP Soundness of `compileFStmt`:
For every well-formed `p : FStmt`, `compileFStmt` performs zero arena/hash effects (`es'.log = es.log`)
and reproduces `TwistRam.texec` bit-for-bit on `(vars, clock, ok)` and the entire emitted `RamEvent`
stream. -/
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

/-! ## 4. Hashes in the region: reflection of `crepSpecExpr`, and `busCommit48` -/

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

/-! ## 5. The page: a memory port that holds the program's cells

The book keeps the page in one Twist port of its own region (`SemVmTwist`): it writes the image it
was given into the port, runs the program's `RamEvent`s against the port, and reads every cell back.
The words the port returns are the memory's (`SemVmTwist.twist_table_sound`), whatever the port held
before the lane, so the lemmas below start from any state of the walk. -/

open PanZk.Zkvm.SemVmTwist (Mem WSt walk wstep setMem walk_cons_some)
open PanZk.Zkvm.SemVmTwistBooks (alignUp)

theorem walk_append (P : TwistPort) : ∀ (a b : List (Query × Reply)) (s s' : WSt),
    walk P s (a ++ b) = some s' → ∃ m, walk P s a = some m ∧ walk P m b = some s'
  | [], _, s, _, h => ⟨s, rfl, h⟩
  | qr :: a, b, s, s', h => by
    simp only [List.cons_append, walk] at h ⊢
    cases hw : wstep P s qr with
    | none => rw [hw] at h; cases h
    | some s₁ => rw [hw] at h; exact walk_append P a b s₁ s' h

/-- A read of the port that ran, then its write: the word read is the memory's, and the word
written replaces it. Whatever access was open before is gone. -/
theorem walk_access {P : TwistPort} {cell : Nat} {a v : BitVec 64} {r r' : Reply} {s s' : WSt}
    (h : walk P s [(.twistRd P cell a, r), (.twistWr cell v, r')] = some s') :
    r.getD 0 0#64 = s.mem (a.toNat % 2 ^ P.logK) ∧
      s' = ⟨setMem s.mem (a.toNat % 2 ^ P.logK) v, none⟩ := by
  by_cases hr : r = [s.mem (a.toNat % 2 ^ P.logK)]
  · subst hr
    simp [walk, wstep] at h
    exact ⟨rfl, h.symm⟩
  · simp [walk, wstep, hr] at h

/-- The write alone, when no access is open, changes nothing. -/
theorem walk_lone_write {P : TwistPort} {cell : Nat} {v : BitVec 64} {r : Reply} {s s' : WSt}
    (ho : s.opened = none) (h : walk P s [(.twistWr cell v, r)] = some s') : s' = s := by
  simp [walk, wstep, ho] at h
  exact h.symm

/-- Write the words `ws` at the addresses `i, i + 1, ..`, one access each from slot `i`. -/
def storeImageW (P : TwistPort) (cell : Nat → Nat) : Nat → List (W .u64) → SemM Unit
  | _, [] => pure ()
  | i, w :: ws => do
    let a ← constW (BitVec.ofNat 64 i)
    let _ ← twistRdW P (cell i) a
    twistWrW (cell i) w
    storeImageW P cell (i + 1) ws

theorem ofNat_addr {k i : Nat} (hk : k ≤ 63) (hi : i < 2 ^ k) : (BitVec.ofNat 64 i).toNat % 2 ^ k = i := by
  have h : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hk
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt hi]

theorem wp_storeImageW {V : Nat → BitVec 64} {g : W .mask} (P : TwistPort) (hk : P.logK ≤ 63) (cell : Nat → Nat) :
    ∀ (ws : List (W .u64)) (i n : Nat) (es : ESt), i + ws.length ≤ 2 ^ P.logK → (∀ w ∈ ws, w.id < n) →
      SemWP V g true n es (storeImageW P cell i ws) (fun _ n' es' =>
        n ≤ n' ∧ ∃ extra, es'.log = es.log ++ extra ∧ ∀ s s', walk P s extra = some s' →
          (ws ≠ [] ∨ s.opened = none → s'.opened = none) ∧
          (∀ x, x < i → s'.mem x = s.mem x) ∧
          ∀ j, j < ws.length → s'.mem (i + j) = V (ws.getD j ⟨0⟩).id)
  | [], i, n, es, _, _ => SemWP.pure fun _ _ _ => by
    refine ⟨Nat.le_refl n, [], (List.append_nil _).symm, fun s s' h => ?_⟩
    cases h
    exact ⟨fun h => h.resolve_left (fun h => h rfl), fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | w :: ws, i, n, es, hlen, hlt => by
    simp only [List.length_cons] at hlen
    unfold storeImageW
    apply (wp_constW (BitVec.ofNat 64 i)).step; intro a n₁ es₁ hle₁ ⟨_, haLt, hlog₁, hva⟩
    apply (wp_twistRdW haLt).step; intro rv n₂ es₂ hle₂ ⟨_, _, hrd, _⟩
    obtain ⟨hlog₂, _⟩ := hrd rfl
    have hwLt : w.id < n₂ := Nat.lt_of_lt_of_le (hlt w List.mem_cons_self) (Nat.le_trans hle₁ hle₂)
    apply (wp_twistWrW hwLt).step; intro _ n₃ es₃ _ ⟨hn₃, hlog₃⟩
    subst hn₃
    refine (wp_storeImageW P hk cell ws (i + 1) n₃ es₃ (by omega)
      (fun u hu => Nat.lt_of_lt_of_le (hlt u (List.mem_cons_of_mem _ hu)) (Nat.le_trans hle₁ hle₂))).weaken
      fun _ n₄ es₄ hle₄ ⟨_, ex, hlog₄, hex⟩ => ?_
    refine ⟨by omega, [(.twistRd P (cell i) (V a.id), es₁.reply), (.twistWr (cell i) (V w.id), es₂.reply)] ++ ex,
      by rw [hlog₄, hlog₃, hlog₂, hlog₁]; simp, fun s s' h => ?_⟩
    obtain ⟨m, hm, hrest⟩ := walk_append P _ _ _ _ h
    obtain ⟨_, hmEq⟩ := walk_access hm
    rw [hva, ofNat_addr hk (by omega : i < 2 ^ P.logK)] at hmEq
    obtain ⟨ho, hkeep, hnew⟩ := hex m s' hrest
    refine ⟨fun _ => ho (Or.inr (by rw [hmEq])), fun x hx => ?_, fun j hj => ?_⟩
    · rw [hkeep x (by omega), hmEq]
      show (if x = i then _ else _) = _
      rw [ite_eq_right (by omega)]
    · cases j with
      | zero =>
        rw [Nat.add_zero, hkeep i (by omega), hmEq]
        show (if i = i then _ else _) = _
        rw [ite_eq_left rfl]; rfl
      | succ j =>
        have := hnew j (by simpa using hj)
        rw [show i + (j + 1) = i + 1 + j by omega, this]; rfl

/-- The addresses past a page of `2 ^ k` cells, and the ones that are not a cell's: the bits of an
address that are zero for a cell of the page. -/
def pageMask (k : Nat) : BitVec 64 := ~~~(BitVec.ofNat 64 (2 ^ k - 1) <<< 3)

theorem cell_of_pageMask {k : Nat} (hk : k ≤ 60) {a : BitVec 64} (h : a &&& pageMask k = 0#64) :
    (a >>> 3).toNat < 2 ^ k ∧ a = cellAddr 0#64 (a >>> 3).toNat := by
  have hbit : ∀ i, i < 64 → (i < 3 ∨ 3 + k ≤ i) → a.getLsbD i = false := by
    intro i hi hc
    have hb := congrArg (fun x => x.getLsbD i) h
    have hm : (pageMask k).getLsbD i = true := by
      unfold pageMask
      rw [BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
      rcases hc with hc | hc
      · simp [hi, hc]
      · have : ¬ (i - 3 < k) := by omega
        simp [hi, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, this]
    simpa [BitVec.getLsbD_and, hm] using hb
  have hlt : (a >>> 3).toNat < 2 ^ k := by
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    show (a >>> 3).getLsbD i = false
    rw [BitVec.getLsbD_ushiftRight]
    by_cases h64 : 3 + i < 64
    · exact hbit _ h64 (Or.inr (by omega))
    · exact BitVec.getLsbD_of_ge _ _ (by omega)
  refine ⟨hlt, ?_⟩
  have h8 : a.toNat % 8 = 0 := by
    have : a.toNat % 2 ^ 3 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hi : i < 3
      · have := hbit i (by omega) (Or.inl hi)
        simp only [BitVec.getLsbD] at this
        simp [hi, this]
      · simp [hi]
    simpa using this
  apply BitVec.eq_of_toNat_eq
  have hs : (a >>> 3).toNat = a.toNat / 8 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hp : 2 ^ k ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) hk
  have ha := a.isLt
  simp only [cellAddr, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hs]
  omega

theorem getD_set_self {xs : List Word} {i : Nat} {v : Word} (hi : i < xs.length) : (xs.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_set_other {xs : List Word} {i j : Nat} {v : Word} (hne : j ≠ i) : (xs.set i v).getD j 0 = xs.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

/-- One `RamEvent` as the access of `cell`. Under the event's `live` mask: the address is a cell of
the page, and a load's word is the word the port returned. The write stores the event's word, which
for a load is the word that was there. -/
def ramEventW (P : TwistPort) (cell : Nat) (ev : RamEventW) : SemM Unit :=
  withGuard ev.liveW do
    let idx ← shrW ev.addrW 3
    let rv ← twistRdW P cell idx
    twistWrW cell ev.valW
    let m ← constW (pageMask P.logK)
    let off ← andW ev.addrW m
    let inPage ← isZeroW off
    let same ← (rv === ev.valW)
    let served ← (ev.isWriteW ||w same)
    let ok ← (inPage &&w served)
    requireW ok

/-- The port's memory holds the page `mem`. -/
def Holds (k : Nat) (mem : List Word) (M : Mem) : Prop := mem.length = 2 ^ k ∧ MemMatches mem M

theorem wp_ramEventW {V : Nat → BitVec 64} {g : W .mask} (P : TwistPort) (hk : P.logK ≤ 60) (cell : Nat)
    {n : Nat} {es : ESt} {evW : RamEventW} {ev : RamEvent} (hm : evW.Matches V ev) (hlt : evW.AllLt n) :
    SemWP V g true n es (ramEventW P cell evW) (fun _ n' es' =>
      n ≤ n' ∧ ∃ extra, es'.log = es.log ++ extra ∧ ∀ s s', walk P s extra = some s' → s.opened = none →
        s'.opened = none ∧ ∀ mem, Holds P.logK mem s.mem →
          (stepRam 0#64 mem ev).2 = true ∧ Holds P.logK (stepRam 0#64 mem ev).1 s'.mem) := by
  obtain ⟨hvl, hvw, hva, hvv⟩ := hm
  obtain ⟨hl, hw, ha, hv⟩ := hlt
  unfold ramEventW
  apply wp_withGuard_tail hl
  intro g' n₀ es₀ hn₀ hg' hlog₀
  have hgv : (true && (V evW.liveW.id).getLsbD 0) = ev.live := by
    rw [hvl]; cases ev.live <;> decide
  rw [hgv]
  apply (wp_shrW (by omega : evW.addrW.id < n₀)).step; intro idx n₁ es₁ hle₁ ⟨_, hidx, hlog₁, hvi⟩
  apply (wp_twistRdW hidx).step; intro rv n₂ es₂ hle₂ ⟨_, hrvLt, hon, hoff⟩
  apply (wp_twistWrW (by omega : evW.valW.id < n₂)).step; intro _ n₃ es₃ _ ⟨hn₃, hlog₃⟩
  subst hn₃
  apply (wp_constW (pageMask P.logK)).step; intro m n₄ es₄ hle₄ ⟨_, hmLt, hlog₄, hvm⟩
  apply (wp_andW (by omega : evW.addrW.id < n₄) hmLt).step; intro off n₅ es₅ hle₅ ⟨_, hoLt, hlog₅, hvo⟩
  apply (wp_isZeroW hoLt).step; intro inPage n₆ es₆ hle₆ ⟨_, hipLt, hlog₆, hvip⟩
  apply (wp_eqW (by omega : rv.id < n₆) (by omega : evW.valW.id < n₆)).step
  intro same n₇ es₇ hle₇ ⟨_, hsLt, hlog₇, hvs⟩
  apply (wp_orW (by omega : evW.isWriteW.id < n₇) hsLt).step; intro served n₈ es₈ hle₈ ⟨_, hsvLt, hlog₈, hvsv⟩
  apply (wp_andW (by omega : inPage.id < n₈) hsvLt).step; intro ok n₉ es₉ hle₉ ⟨_, hokLt, hlog₉, hvok⟩
  refine (wp_requireW hokLt).weaken fun _ n₁₀ es₁₀ hle₁₀ ⟨_, hlog₁₀, hreq⟩ => ?_
  refine ⟨by omega, ?_⟩
  have hlogs : es₁₀.log = es₂.log ++ [(.twistWr cell (V evW.valW.id), es₂.reply)] := by
    rw [hlog₁₀, hlog₉, hlog₈, hlog₇, hlog₆, hlog₅, hlog₄, hlog₃]
  cases hlive : ev.live with
  | false =>
    obtain ⟨hlog₂, _⟩ := hoff hlive
    refine ⟨[(.twistWr cell (V evW.valW.id), es₂.reply)], by rw [hlogs, hlog₂, hlog₁, hlog₀], fun s s' h ho => ?_⟩
    have := walk_lone_write ho h
    subst this
    refine ⟨ho, fun mem hM => ?_⟩
    simp only [stepRam, hlive, Bool.not_false, ↓reduceIte]
    exact ⟨trivial, hM⟩
  | true =>
    obtain ⟨hlog₂, hvrv⟩ := hon hlive
    have hchk := hreq hlive
    rw [hvok, BitVec.getLsbD_and, Bool.and_eq_true, hvip, hvsv, BitVec.getLsbD_or, hvw, hvs, hvv] at hchk
    obtain ⟨hpg, hsv⟩ := hchk
    have hpage : V evW.addrW.id &&& pageMask P.logK = 0#64 := by
      rw [hvo, hvm] at hpg
      by_cases hz : V evW.addrW.id &&& pageMask P.logK = 0#64
      · exact hz
      · simp [hz, maskOf] at hpg
    rw [hva] at hpage
    obtain ⟨hcell, hcAddr⟩ := cell_of_pageMask hk hpage
    have hidxV : V idx.id = ev.addr >>> 3 := by rw [hvi, hva]; rfl
    refine ⟨[(.twistRd P cell (V idx.id), es₁.reply), (.twistWr cell (V evW.valW.id), es₂.reply)],
      by rw [hlogs, hlog₂, hlog₁, hlog₀]; simp, fun s s' h _ => ?_⟩
    obtain ⟨hrd, hs'⟩ := walk_access h
    rw [hidxV, Nat.mod_eq_of_lt hcell] at hrd hs'
    rw [hvv] at hs'
    subst hs'
    refine ⟨rfl, fun mem ⟨hlen, hM⟩ => ?_⟩
    have hklt : (ev.addr >>> 3).toNat < mem.length := by rw [hlen]; exact hcell
    have h61 : mem.length < 2 ^ 61 := by
      rw [hlen]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hload := selLoad_cellAddr mem 0#64 _ h61 hklt
    have hstore := selStore_cellAddr mem 0#64 ev.val _ h61 hklt
    rw [← hcAddr] at hload hstore
    cases hwr : ev.isWrite with
    | true =>
      simp only [stepRam, hlive, hwr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hload, hstore]
      refine ⟨trivial, by rw [List.length_set]; exact hlen, fun x hx => ?_⟩
      rw [List.length_set] at hx
      show _ = (if x = _ then ev.val else s.mem x)
      by_cases hxe : x = (ev.addr >>> 3).toNat
      · subst hxe
        rw [ite_eq_left rfl]; exact getD_set_self hx
      · rw [ite_eq_right hxe, ← hM x hx]; exact getD_set_other hxe
    | false =>
      have hsame : V rv.id = ev.val := by
        rw [hwr] at hsv
        by_cases hz : V rv.id = ev.val
        · exact hz
        · simp [hz, maskOf] at hsv
      have hval : mem.getD (ev.addr >>> 3).toNat 0 = ev.val := by
        rw [hM _ hklt, ← hrd, ← hvrv]; exact hsame
      simp only [stepRam, hlive, hwr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hload]
      refine ⟨by rw [hval]; exact beq_self_eq_true _, hlen, fun x hx => ?_⟩
      show _ = (if x = _ then ev.val else s.mem x)
      by_cases hxe : x = (ev.addr >>> 3).toNat
      · subst hxe; rw [ite_eq_left rfl]; exact hval
      · rw [ite_eq_right hxe]; exact hM x hx

/-- The events in order, one access each from slot `slot`. -/
def ramEventsW (P : TwistPort) (cell : Nat → Nat) : Nat → List RamEventW → SemM Unit
  | _, [] => pure ()
  | slot, ev :: rest => do
    ramEventW P (cell slot) ev
    ramEventsW P cell (slot + 1) rest

/-- **The events run the port as `checkRam` runs the page**: every load that ran returned the word
last written at its address. -/
theorem wp_ramEventsW {V : Nat → BitVec 64} {g : W .mask} (P : TwistPort) (hk : P.logK ≤ 60) (cell : Nat → Nat)
    {evsW : List RamEventW} {evs : List RamEvent} (hm : EventsMatch V evsW evs) :
    ∀ (slot n : Nat) (es : ESt), (∀ ev ∈ evsW, ev.AllLt n) →
      SemWP V g true n es (ramEventsW P cell slot evsW) (fun _ n' es' =>
        n ≤ n' ∧ ∃ extra, es'.log = es.log ++ extra ∧ ∀ s s', walk P s extra = some s' → s.opened = none →
          s'.opened = none ∧ ∀ mem, Holds P.logK mem s.mem →
            (checkRam 0#64 mem evs).2 = true ∧ Holds P.logK (checkRam 0#64 mem evs).1 s'.mem) := by
  induction hm with
  | nil =>
    intro slot n es _
    refine SemWP.pure fun _ _ _ => ⟨Nat.le_refl n, [], (List.append_nil _).symm, fun s s' h ho => ?_⟩
    cases h
    exact ⟨ho, fun mem hM => ⟨rfl, hM⟩⟩
  | @cons ew e _ _ hm₀ _ ih =>
    intro slot n es hlt
    unfold ramEventsW
    apply (wp_ramEventW P hk (cell slot) hm₀ (hlt ew List.mem_cons_self)).step
    intro _ n₁ es₁ _ ⟨hle₁, ex₁, hlog₁, h₁⟩
    refine (ih (slot + 1) n₁ es₁ fun ev hev => (hlt ev (List.mem_cons_of_mem _ hev)).mono hle₁).weaken
      fun _ n₂ es₂ _ ⟨hle₂, ex₂, hlog₂, h₂⟩ => ?_
    refine ⟨Nat.le_trans hle₁ hle₂, ex₁ ++ ex₂, by rw [hlog₂, hlog₁, List.append_assoc], fun s s' h ho => ?_⟩
    obtain ⟨m, hm₁, hm₂⟩ := walk_append P _ _ _ _ h
    obtain ⟨hom, hstep⟩ := h₁ s m hm₁ ho
    obtain ⟨hos, hrest⟩ := h₂ m s' hm₂ hom
    refine ⟨hos, fun mem hM => ?_⟩
    obtain ⟨hok₁, hM₁⟩ := hstep mem hM
    obtain ⟨hok₂, hM₂⟩ := hrest _ hM₁
    simp only [checkRam]
    exact ⟨by rw [hok₁, hok₂]; rfl, hM₂⟩

/-- Read the cells `i, i + 1, .., i + count - 1` back, one access each from slot `slot`. -/
def loadImageW (P : TwistPort) (cell : Nat → Nat) : Nat → Nat → Nat → SemM (List (W .u64))
  | _, _, 0 => pure []
  | slot, i, count + 1 => do
    let a ← constW (BitVec.ofNat 64 i)
    let rv ← twistRdW P (cell slot) a
    twistWrW (cell slot) rv
    let rest ← loadImageW P cell (slot + 1) (i + 1) count
    pure (rv :: rest)

theorem wp_loadImageW {V : Nat → BitVec 64} {g : W .mask} (P : TwistPort) (hk : P.logK ≤ 63) (cell : Nat → Nat) :
    ∀ (count slot i n : Nat) (es : ESt), i + count ≤ 2 ^ P.logK →
      SemWP V g true n es (loadImageW P cell slot i count) (fun out n' es' =>
        n ≤ n' ∧ out.length = count ∧ (∀ w ∈ out, w.id < n') ∧
        ∃ extra, es'.log = es.log ++ extra ∧ ∀ s s', walk P s extra = some s' →
          ∀ j, j < count → V (out.getD j ⟨0⟩).id = s.mem (i + j))
  | 0, slot, i, n, es, _ => SemWP.pure fun _ _ _ =>
    ⟨Nat.le_refl n, rfl, (fun _ h => nomatch h), [], (List.append_nil _).symm,
      fun _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | count + 1, slot, i, n, es, hlen => by
    unfold loadImageW
    apply (wp_constW (BitVec.ofNat 64 i)).step; intro a n₁ es₁ hle₁ ⟨_, haLt, hlog₁, hva⟩
    apply (wp_twistRdW haLt).step; intro rv n₂ es₂ hle₂ ⟨_, hrvLt, hrd, _⟩
    obtain ⟨hlog₂, hvrv⟩ := hrd rfl
    apply (wp_twistWrW hrvLt).step; intro _ n₃ es₃ _ ⟨hn₃, hlog₃⟩
    subst hn₃
    apply (wp_loadImageW P hk cell count (slot + 1) (i + 1) n₃ es₃ (by omega)).step
    intro rest n₄ es₄ hle₄ ⟨_, hrl, hrlt, ex, hlog₄, hex⟩
    refine SemWP.pure fun _ _ _ => ⟨by omega, by simp [hrl], ?_,
      [(.twistRd P (cell slot) (V a.id), es₁.reply), (.twistWr (cell slot) (V rv.id), es₂.reply)] ++ ex,
      by rw [hlog₄, hlog₃, hlog₂, hlog₁]; simp, fun s s' h j hj => ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · omega
      · exact hrlt w hw
    · obtain ⟨m, hm, hrest⟩ := walk_append P _ _ _ _ h
      obtain ⟨hr, hmEq⟩ := walk_access hm
      rw [hva, ofNat_addr hk (by omega : i < 2 ^ P.logK)] at hr hmEq
      cases j with
      | zero => show V rv.id = _; rw [hvrv, hr]; rfl
      | succ j =>
        have hj' := hex m s' hrest j (by omega)
        show V (rest.getD j ⟨0⟩).id = _
        rw [hj', hmEq, show i + (j + 1) = i + 1 + j by omega]
        show (if i + 1 + j = i then _ else _) = _
        by_cases he : i + 1 + j = i
        · omega
        · rw [ite_eq_right he]

/-- The unused slots of the port's block: accesses that do not run. -/
def padSlotsW (P : TwistPort) (cell : Nat → Nat) (off : W .mask) (z : W .u64) : Nat → Nat → SemM Unit
  | _, 0 => pure ()
  | slot, count + 1 => do
    let rv ← withGuard off (twistRdW P (cell slot) z)
    twistWrW (cell slot) rv
    padSlotsW P cell off z (slot + 1) count

theorem wp_padSlotsW {V : Nat → BitVec 64} {g : W .mask} (P : TwistPort) (cell : Nat → Nat) {off : W .mask} {z : W .u64} :
    ∀ (count slot n : Nat) (es : ESt), off.id < n → z.id < n → V off.id = 0#64 →
      SemWP V g true n es (padSlotsW P cell off z slot count) (fun _ n' es' =>
        n ≤ n' ∧ ∃ extra, es'.log = es.log ++ extra)
  | 0, slot, n, es, _, _, _ => SemWP.pure fun _ _ _ => ⟨Nat.le_refl n, [], (List.append_nil _).symm⟩
  | count + 1, slot, n, es, ho, hz, hv => by
    unfold padSlotsW
    apply wp_withGuard_bind ho
    intro g' n₀ es₀ hn₀ _ hlog₀
    refine (wp_twistRdW (by omega : z.id < n₀)).weaken fun rv n₁ es₁ hle₁ ⟨_, hrv, _, hoff⟩ => ?_
    obtain ⟨hlog₁, _⟩ := hoff (by rw [hv]; decide)
    apply (wp_twistWrW hrv).step; intro _ n₂ es₂ _ ⟨hn₂, hlog₂⟩
    subst hn₂
    refine (wp_padSlotsW P cell count (slot + 1) n₂ es₂ (by omega) (by omega) hv).weaken
      fun _ n₃ es₃ _ ⟨hle₃, ex, hlog₃⟩ => ⟨by omega, _ :: ex, by rw [hlog₃, hlog₂, hlog₁, hlog₀, List.append_assoc]; rfl⟩

/-! ## 6. Salted page roots, and the page and responses read from the arena -/

/-- Domain tag `"PNKPAGE1"` of a page's root. -/
def domPancakePage : BitVec 64 := 0x504E4B5041474531#64

/-- The words absorbed four at a time, the last block filled up with zeros. -/
def pageAbsorb (H : Sponge64) : Hash256 → List Word → Hash256
  | acc, [] => acc
  | acc, [a] => H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, a, 0#64, 0#64, 0#64)
  | acc, [a, b] => H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, a, b, 0#64, 0#64)
  | acc, [a, b, c] => H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, a, b, c, 0#64)
  | acc, a :: b :: c :: d :: rest =>
    pageAbsorb H (H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, a, b, c, d)) rest

/-- The blocks `pageAbsorb` hashes. -/
def pageAbsorbBlocks (H : Sponge64) : Hash256 → List Word → List Block64
  | _, [] => []
  | acc, [a] => [(acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, a, 0#64, 0#64, 0#64)]
  | acc, [a, b] => [(acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, a, b, 0#64, 0#64)]
  | acc, [a, b, c] => [(acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, a, b, c, 0#64)]
  | acc, a :: b :: c :: d :: rest =>
    (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, a, b, c, d) ::
      pageAbsorbBlocks H (H (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2, a, b, c, d)) rest

def pageHeader (salt : Hash256) (len : Nat) : Block64 :=
  (domPancakePage, BitVec.ofNat 64 len, 0#64, 0#64, salt.1, salt.2.1, salt.2.2.1, salt.2.2.2)

/-- The root of a page: its salt and length, then its words. The salt hides the words. -/
def pageRoot (H : Sponge64) (salt : Hash256) (mem : List Word) : Hash256 :=
  pageAbsorb H (H (pageHeader salt mem.length)) mem

def pageRootBlocks (H : Sponge64) (salt : Hash256) (mem : List Word) : List Block64 :=
  pageHeader salt mem.length :: pageAbsorbBlocks H (H (pageHeader salt mem.length)) mem

theorem pageAbsorb_inj_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) :
    ∀ {xs ys : List Word} {acc₁ acc₂ : Hash256}, xs.length = ys.length →
      (∀ b ∈ pageAbsorbBlocks H acc₁ xs, Q b) → (∀ b ∈ pageAbsorbBlocks H acc₂ ys, Q b) →
      pageAbsorb H acc₁ xs = pageAbsorb H acc₂ ys → acc₁ = acc₂ ∧ xs = ys
  | [], [], _, _, _, _, _, h => ⟨h, rfl⟩
  | [a], [a'], _, _, _, h₁, h₂, h => by
    obtain ⟨h0, h1, h2, h3, h4, _⟩ := block64_eq (hH _ _ (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self) h)
    exact ⟨hash256_ext' h0 h1 h2 h3, by rw [show a = a' from h4]⟩
  | [a, b], [a', b'], _, _, _, h₁, h₂, h => by
    obtain ⟨h0, h1, h2, h3, h4, h5, _⟩ := block64_eq (hH _ _ (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self) h)
    exact ⟨hash256_ext' h0 h1 h2 h3, by rw [show a = a' from h4, show b = b' from h5]⟩
  | [a, b, c], [a', b', c'], _, _, _, h₁, h₂, h => by
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, _⟩ :=
      block64_eq (hH _ _ (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self) h)
    exact ⟨hash256_ext' h0 h1 h2 h3, by rw [show a = a' from h4, show b = b' from h5, show c = c' from h6]⟩
  | a :: b :: c :: d :: xs, a' :: b' :: c' :: d' :: ys, _, _, hl, h₁, h₂, h => by
    simp only [List.length_cons] at hl
    simp only [pageAbsorb] at h
    obtain ⟨hacc, hrest⟩ := pageAbsorb_inj_on hH (by omega)
      (fun x hx => h₁ x (List.mem_cons_of_mem _ hx)) (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ :=
      block64_eq (hH _ _ (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self) hacc)
    exact ⟨hash256_ext' h0 h1 h2 h3, by
      rw [show a = a' from h4, show b = b' from h5, show c = c' from h6, show d = d' from h7, hrest]⟩

/-- **A root names one page**: two pages of one length with one root, and no collision among the
blocks hashed for the two, are the same page under the same salt. -/
theorem pageRoot_inj_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q) {s₁ s₂ : Hash256}
    {m₁ m₂ : List Word} (hl : m₁.length = m₂.length)
    (h₁ : ∀ b ∈ pageRootBlocks H s₁ m₁, Q b) (h₂ : ∀ b ∈ pageRootBlocks H s₂ m₂, Q b)
    (h : pageRoot H s₁ m₁ = pageRoot H s₂ m₂) : s₁ = s₂ ∧ m₁ = m₂ := by
  obtain ⟨hhd, hm⟩ := pageAbsorb_inj_on hH hl
    (fun x hx => h₁ x (List.mem_cons_of_mem _ hx)) (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) h
  obtain ⟨_, _, _, _, h4, h5, h6, h7⟩ :=
    block64_eq (hH _ _ (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self) hhd)
  exact ⟨hash256_ext' h4 h5 h6 h7, hm⟩

/-- `pageAbsorb` in the region. -/
def pageAbsorbW (z : W .u64) : Hash256W → List (W .u64) → SemM Hash256W
  | acc, [] => pure acc
  | acc, [a] => hash8W acc.1 acc.2.1 acc.2.2.1 acc.2.2.2 a z z z
  | acc, [a, b] => hash8W acc.1 acc.2.1 acc.2.2.1 acc.2.2.2 a b z z
  | acc, [a, b, c] => hash8W acc.1 acc.2.1 acc.2.2.1 acc.2.2.2 a b c z
  | acc, a :: b :: c :: d :: rest => do
    let acc' ← hash8W acc.1 acc.2.1 acc.2.2.1 acc.2.2.2 a b c d
    pageAbsorbW z acc' rest

theorem wp_pageAbsorbW {V : Nat → BitVec 64} {g : W .mask}
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64} {z : W .u64} (hvz : V z.id = 0#64) :
    ∀ (ws : List (W .u64)) (acc : Hash256W) (n : Nat) (es : ESt), z.id < n → hash256AllLt n acc →
      (∀ w ∈ ws, w.id < n) →
      SemWP V g true n es (pageAbsorbW z acc ws) (fun out n' es' =>
        n ≤ n' ∧ hash256AllLt n' out ∧ (∃ extra, es'.log = es.log ++ extra) ∧
        (LogOk heap H es'.log → hash256Val V out = pageAbsorb H (hash256Val V acc) (ws.map fun w => V w.id)))
  | [], acc, n, es, _, ha, _ => SemWP.pure fun _ _ _ =>
    ⟨Nat.le_refl n, ha, ⟨[], (List.append_nil _).symm⟩, fun _ => rfl⟩
  | [a], acc, n, es, hz, ⟨h0, h1, h2, h3⟩, hw => by
    have ha := hw a (by simp)
    refine (wp_hash8W_ok (heap := heap) (H := H) h0 h1 h2 h3 ha hz hz hz).weaken
      fun out n' es' _ ⟨hn, o0, o1, o2, o3, hlog, hv⟩ => ⟨by omega, ⟨o0, o1, o2, o3⟩, hlog, fun hok => ?_⟩
    have := hv hok
    rw [hvz] at this
    exact this
  | [a, b], acc, n, es, hz, ⟨h0, h1, h2, h3⟩, hw => by
    have ha := hw a (by simp)
    have hb := hw b (by simp)
    refine (wp_hash8W_ok (heap := heap) (H := H) h0 h1 h2 h3 ha hb hz hz).weaken
      fun out n' es' _ ⟨hn, o0, o1, o2, o3, hlog, hv⟩ => ⟨by omega, ⟨o0, o1, o2, o3⟩, hlog, fun hok => ?_⟩
    have := hv hok
    rw [hvz] at this
    exact this
  | [a, b, c], acc, n, es, hz, ⟨h0, h1, h2, h3⟩, hw => by
    have ha := hw a (by simp)
    have hb := hw b (by simp)
    have hc := hw c (by simp)
    refine (wp_hash8W_ok (heap := heap) (H := H) h0 h1 h2 h3 ha hb hc hz).weaken
      fun out n' es' _ ⟨hn, o0, o1, o2, o3, hlog, hv⟩ => ⟨by omega, ⟨o0, o1, o2, o3⟩, hlog, fun hok => ?_⟩
    have := hv hok
    rw [hvz] at this
    exact this
  | a :: b :: c :: d :: rest, acc, n, es, hz, ⟨h0, h1, h2, h3⟩, hw => by
    unfold pageAbsorbW
    apply (wp_hash8W_ok (heap := heap) (H := H) h0 h1 h2 h3 (hw a (by simp)) (hw b (by simp))
      (hw c (by simp)) (hw d (by simp))).step
    intro acc' n₁ es₁ hle₁ ⟨_, o0, o1, o2, o3, ⟨ex₁, hlog₁⟩, hv₁⟩
    refine (wp_pageAbsorbW (heap := heap) (H := H) hvz rest acc' n₁ es₁ (by omega) ⟨o0, o1, o2, o3⟩
      (fun w h => Nat.lt_of_lt_of_le (hw w (by simp [h])) hle₁)).weaken
      fun out n₂ es₂ _ ⟨hle₂, hout, ⟨ex₂, hlog₂⟩, hv₂⟩ =>
        ⟨by omega, hout, ⟨ex₁ ++ ex₂, by rw [hlog₂, hlog₁, List.append_assoc]⟩, fun hok => ?_⟩
    rw [hv₂ hok, show hash256Val V acc' = _ from hv₁ (logOk_of_append hlog₂ hok)]
    rfl

/-- `pageRoot` in the region. -/
def pageRootW (z : W .u64) (salt : Hash256W) (ws : List (W .u64)) : SemM Hash256W := do
  let d ← constW domPancakePage
  let l ← constW (BitVec.ofNat 64 ws.length)
  let hd ← hash8W d l z z salt.1 salt.2.1 salt.2.2.1 salt.2.2.2
  pageAbsorbW z hd ws

theorem wp_pageRootW {V : Nat → BitVec 64} {g : W .mask}
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64} {z : W .u64} (hvz : V z.id = 0#64)
    {salt : Hash256W} {ws : List (W .u64)} {n : Nat} {es : ESt} (hz : z.id < n) (hs : hash256AllLt n salt)
    (hw : ∀ w ∈ ws, w.id < n) :
    SemWP V g true n es (pageRootW z salt ws) (fun out n' es' =>
      n ≤ n' ∧ hash256AllLt n' out ∧ (∃ extra, es'.log = es.log ++ extra) ∧
      (LogOk heap H es'.log → hash256Val V out = pageRoot H (hash256Val V salt) (ws.map fun w => V w.id))) := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  unfold pageRootW
  apply (wp_constW domPancakePage).step; intro d n₁ es₁ hle₁ ⟨_, hd, hlog₁, hvd⟩
  apply (wp_constW (BitVec.ofNat 64 ws.length)).step; intro l n₂ es₂ hle₂ ⟨_, hl, hlog₂, hvl⟩
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega : d.id < n₂) hl (by omega : z.id < n₂) (by omega : z.id < n₂)
    (by omega) (by omega) (by omega) (by omega)).step
  intro hd n₃ es₃ hle₃ ⟨_, o0, o1, o2, o3, ⟨ex₃, hlog₃⟩, hv₃⟩
  refine (wp_pageAbsorbW (heap := heap) (H := H) hvz ws hd n₃ es₃ (by omega) ⟨o0, o1, o2, o3⟩
    (fun w h => Nat.lt_of_lt_of_le (hw w h) (by omega))).weaken
    fun out n₄ es₄ _ ⟨hle₄, hout, ⟨ex₄, hlog₄⟩, hv₄⟩ =>
      ⟨by omega, hout, ⟨ex₃ ++ ex₄, by rw [hlog₄, hlog₃, hlog₂, hlog₁, List.append_assoc]⟩, fun hok => ?_⟩
  have hhd := hv₃ (logOk_of_append hlog₄ hok)
  rw [hvd, hvl, hvz] at hhd
  rw [hv₄ hok, show hash256Val V hd = _ from hhd]
  unfold pageRoot pageHeader hash256Val
  rw [List.length_map]

/-- Word `k` of a run of words stored two to a cell from cell `base`. -/
def arenaWord (heap : BitVec 64 → BitVec 64 × BitVec 64) (base k : Nat) : Word :=
  let c := heap (BitVec.ofNat 64 (base + k / 2))
  if k % 2 = 0 then c.1 else c.2

/-- The first `n` words of the run. -/
def arenaWords (heap : BitVec 64 → BitVec 64 × BitVec 64) (base n : Nat) : List Word :=
  (List.range n).map (arenaWord heap base)

theorem arenaWords_getD (heap : BitVec 64 → BitVec 64 × BitVec 64) (base n k : Nat) (hk : k < n) :
    (arenaWords heap base n).getD k 0 = arenaWord heap base k := by
  simp [arenaWords, List.getD_eq_getElem?_getD, hk]

/-- Read the words of `cells` arena cells from cell `base`, both words of each. -/
def readWordsW (base : Nat) : Nat → SemM (List (W .u64))
  | 0 => pure []
  | k + 1 => do
    let rest ← readWordsW base k
    let ptr ← constConsPtrW (BitVec.ofNat 64 (base + k))
    let c ← consReadW ptr
    return rest ++ [c.1, c.2]

theorem wp_readWordsW {V : Nat → BitVec 64} {g : W .mask}
    {heap : BitVec 64 → BitVec 64 × BitVec 64} {H : Sponge64} (base : Nat) :
    ∀ (count n : Nat) (es : ESt),
      SemWP V g true n es (readWordsW base count) (fun rs n' es' =>
        n ≤ n' ∧ rs.length = 2 * count ∧ (∀ r ∈ rs, r.id < n') ∧ (∃ extra, es'.log = es.log ++ extra) ∧
        (LogOk heap H es'.log → ∀ k, k < 2 * count → V (rs.getD k ⟨0⟩).id = arenaWord heap base k))
  | 0, n, es => SemWP.pure fun _ _ _ => ⟨Nat.le_refl n, rfl, (fun _ h => nomatch h), ⟨[], (List.append_nil _).symm⟩,
      fun _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | k + 1, n, es => by
    unfold readWordsW
    apply (wp_readWordsW (V := V) (g := g) (heap := heap) (H := H) base k n es).step
    intro rest n₁ es₁ hle₁ ⟨_, hlen, hlt, ⟨ex₁, hlog₁⟩, hv₁⟩
    apply (wp_constConsPtrW (BitVec.ofNat 64 (base + k))).step
    intro ptr n₂ es₂ hle₂ ⟨_, hptr, hlog₂, hvp⟩
    apply (wp_consReadW_ok (heap := heap) (H := H) hptr).step
    intro c n₃ es₃ hle₃ ⟨_, hc0, hc1, ⟨ex₃, hlog₃⟩, hv₃⟩
    refine SemWP.pure fun _ _ _ => ⟨by omega, by simp [hlen]; omega, fun r hr => ?_,
      ⟨ex₁ ++ ex₃, by rw [hlog₃, hlog₂, hlog₁, List.append_assoc]⟩, fun hok j hj => ?_⟩
    · rcases List.mem_append.mp hr with h | h
      · exact Nat.lt_of_lt_of_le (hlt r h) (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hc0
        · exact hc1
    · obtain ⟨h0, h1⟩ := hv₃ hok
      rw [hvp] at h0 h1
      by_cases hjk : j < 2 * k
      · rw [← hv₁ (logOk_of_append (extra := ex₃) (by rw [hlog₃, hlog₂]) hok) j hjk]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < rest.length)]
      · rcases (by omega : j = 2 * k ∨ j = 2 * k + 1) with rfl | rfl
        · have hg : (rest ++ [c.1, c.2]).getD (2 * k) ⟨0⟩ = c.1 := by
            simp [List.getD_eq_getElem?_getD, hlen]
          rw [hg, h0]
          simp [arenaWord, Nat.mul_div_cancel_left k (by decide : 0 < 2)]
        · have hg : (rest ++ [c.1, c.2]).getD (2 * k + 1) ⟨0⟩ = c.2 := by
            simp [List.getD_eq_getElem?_getD, hlen]
          rw [hg, h1]
          simp [arenaWord, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega]

/-- Words of the lane set aside: nothing is computed and nothing asked. -/
theorem wp_reserveW {V : Nat → BitVec 64} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt} (k : Nat) :
    SemWP V g gVal n es (reserveW k) (fun _ n' es' => n' = n ∧ es' = es) :=
  ⟨fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

/-! ## 7. The welded region and its book (`pancakeWeldProg`, `pancakeWeldBook`) -/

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

/-- Domain tag `"PNKSTMT1"` of the statement's inputs and outputs. -/
def domPancakeStmt : BitVec 64 := 0x504E4B53544D5431#64

/-- Digest of the call: the program, its arguments, its first variable and clock at the end, and the
clock it started with. -/
def pancakeIoHash (H : Sponge64) (progTag arg0 arg1 outVar0 initClock finalClock : BitVec 64) : Hash256 :=
  H (domPancakeStmt, progTag, arg0, arg1, outVar0, initClock, finalClock, 0#64)

/-- The statement payload: the page's roots before and after, and the call. -/
def pancakeStmtPayload (H : Sponge64) (progTag arg0 arg1 outVar0 initClock finalClock : BitVec 64)
    (preMemRoot postMemRoot : Hash256) : Hash256 :=
  hashPair H (hashPair H preMemRoot postMemRoot) (pancakeIoHash H progTag arg0 arg1 outVar0 initClock finalClock)

/-- Access slots of a page of `n` cells under `e` events: a power of two that holds `n` writes, the
events and `n` reads. -/
def weldSlots (n e : Nat) : Nat := 2 ^ (Nat.log2 (2 * n + e - 1) + 1)

/-- The first word of the port's block. The region's first free word is `7`. -/
def weldBase (slots : Nat) : Nat := alignUp 7 (4 * slots)

/-- The cell of an access slot. -/
def weldCell (slots slot : Nat) : Nat := weldBase slots + 4 * slot

/-- The welded region of `p` over a page of `2 ^ P.logK` cells held in the port `P`.

1. Arena cells `0`, `2` and `4` hold three 256-bit salts (the bus commitment's, the roots' before and
   after), cell `6` the clock, then the page two words to a cell, then the words `p`'s loads take.
2. `compileFStmt` lowers `p`, which emits its `RamEvent`s.
3. The page is written to the port, the events run against it, and the page is read back. A load
   whose word is not the port's traps, as does an address outside the page.
4. The roots of the two pages, the statement payload, `crepSpecExpr`'s hash and the 48-byte
   `DRGLINK/BUS/v1` commitment are hashed into `settledRoot`. -/
def pancakeWeldProg (P : TwistPort) (nv : Nat) (p : FStmt) (progTag schema : BitVec 64)
    (crepSpecConstId : Nat) : SemM (W .hashPtr) := do
  let n := 2 ^ P.logK
  let slots := weldSlots n p.ramEvents
  let cell := weldCell slots
  reserveW (weldBase slots + 4 * slots - 7)
  let a0 ← arg0W .u64
  let a1 ← arg1W .u64
  let z ← constW 0#64
  let trueMask ← trueW
  let offMask ← falseW
  let saltPtr ← constHashPtrW 0#64
  let saltW ← hashReadW saltPtr
  let prePtr ← constHashPtrW 2#64
  let preSaltW ← hashReadW prePtr
  let postPtr ← constHashPtrW 4#64
  let postSaltW ← hashReadW postPtr
  let clkPtr ← constConsPtrW 6#64
  let clkW ← consReadW clkPtr
  let imageW ← readWordsW 7 (n / 2)
  let respsW ← readWordsW (7 + n / 2) ((p.ramEvents + 1) / 2)
  let out ← compileFStmt respsW p trueMask 0 ⟨initVarsW nv a0 a1 z, clkW.1, trueMask⟩
  storeImageW P cell 0 imageW
  ramEventsW P cell n out.2
  let finalW ← loadImageW P cell (n + p.ramEvents) 0 n
  padSlotsW P cell offMask z (2 * n + p.ramEvents) (slots - (2 * n + p.ramEvents))
  requireW out.1.okW
  let preMemW ← pageRootW z preSaltW imageW
  let postMemW ← pageRootW z postSaltW finalW
  let dStmt ← constW domPancakeStmt
  let pTagW ← constW progTag
  let ioHash ← hash8W dStmt pTagW a0 a1 (out.1.varsW.getD 0 z) clkW.1 out.1.clockW z
  let memHash ← hash8W preMemW.1 preMemW.2.1 preMemW.2.2.1 preMemW.2.2.2
                       postMemW.1 postMemW.2.1 postMemW.2.2.1 postMemW.2.2.2
  let payloadW ← hash8W memHash.1 memHash.2.1 memHash.2.2.1 memHash.2.2.2
                        ioHash.1 ioHash.2.1 ioHash.2.2.1 ioHash.2.2.2
  let ehW ← reflectCrepSpecHashW (BitVec.ofNat 64 crepSpecConstId) preMemW postMemW payloadW
  let c48W ← busCommit48W schema ehW saltW
  let dBus ← constW domPancakeWeldBus
  let schW ← constW schema
  let busDigest ← hash8W dBus schW c48W.1 c48W.2.1 c48W.2.2.1 c48W.2.2.2.1 c48W.2.2.2.2.1 c48W.2.2.2.2.2
  let settledW ← hash8W memHash.1 memHash.2.1 memHash.2.2.1 memHash.2.2.2
                        busDigest.1 busDigest.2.1 busDigest.2.2.1 busDigest.2.2.2
  hashAllocW settledW.1 settledW.2.1 settledW.2.2.1 settledW.2.2.2

/-- Compiled `SemSrc` region (`regionId = 0`, `cost = 2`, 0 carried inputs) for `p : FStmt`. -/
def pancakeWeldSrc (name : String) (P : TwistPort) (nv : Nat) (p : FStmt) (progTag schema : BitVec 64)
    (crepSpecConstId : Nat) : SemSrc :=
  SemM.region 0 name 2 (pancakeWeldProg P nv p progTag schema crepSpecConstId)

/-- Complete `SemBook` hosting `pancakeWeldSrc` under `TurboShake12` + `ArenaHashPtr`. -/
def pancakeWeldBook (name : String) (P : TwistPort) (nv : Nat) (p : FStmt) (progTag schema : BitVec 64)
    (crepSpecConstId : Nat) : SemBook where
  name     := name
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs     := [pancakeWeldSrc name P nv p progTag schema crepSpecConstId]

/-! ### What the arena holds, and the run it determines -/

section Run

variable (P : TwistPort) (nv : Nat) (p : FStmt) (H : Sponge64) (progTag : BitVec 64)
  (heap : BitVec 64 → BitVec 64 × BitVec 64) (a0 a1 : BitVec 64)

/-- The page before the call. -/
def weldPage : List Word := arenaWords heap 7 (2 ^ P.logK)

/-- The word load `k` takes. -/
def weldResps (k : Nat) : Word := arenaWord heap (7 + 2 ^ P.logK / 2) k

/-- The state `p` starts from. -/
def weldIn : TSt := ⟨initVars nv a0 a1, (heap 6#64).1, true⟩

/-- `p`'s run on the words its loads took: its state at the end and its RAM events. -/
def weldRun : TSt × List RamEvent := texec (weldResps P heap) p true 0 (weldIn nv heap a0 a1)

/-- The page after the call: the events run against the page. -/
def weldPageAfter : List Word := (checkRam 0#64 (weldPage P heap) (weldRun P nv p heap a0 a1).2).1

def weldPreRoot : Hash256 := pageRoot H (heapHash heap 2#64) (weldPage P heap)

def weldPostRoot : Hash256 := pageRoot H (heapHash heap 4#64) (weldPageAfter P nv p heap a0 a1)

def weldPayload : Hash256 :=
  pancakeStmtPayload H progTag a0 a1 ((weldRun P nv p heap a0 a1).1.vars.getD 0 0#64) (heap 6#64).1
    (weldRun P nv p heap a0 a1).1.clock (weldPreRoot P H heap) (weldPostRoot P nv p H heap a0 a1)

end Run

/-- What a run of the region that did not trap says: the program ended inside its clock and loop
bounds, every load took the page's word, and the record returned commits to the page before, the
page after and the statement. -/
def PancakeWeldRunSpec (P : TwistPort) (nv : Nat) (p : FStmt) (progTag schema : BitVec 64)
    (crepSpecConstId : Nat) (heap : BitVec 64 → BitVec 64 × BitVec 64) (H : Sponge64)
    (a0 a1 retPtr : BitVec 64) : Prop :=
  (weldRun P nv p heap a0 a1).1.ok = true ∧
  (checkRam 0#64 (weldPage P heap) (weldRun P nv p heap a0 a1).2).2 = true ∧
  heapHash heap retPtr = pancakeSettledRoot H (weldPreRoot P H heap) (weldPostRoot P nv p H heap a0 a1) schema
    (busCommit48 H schema
      (crepSpecExprHashDirect H (BitVec.ofNat 64 crepSpecConstId) (weldPreRoot P H heap)
        (weldPostRoot P nv p H heap a0 a1) (weldPayload P nv p H progTag heap a0 a1))
      (heapHash heap 0#64))

theorem map_val_eq {V : Nat → BitVec 64} {ws : List (W .u64)} {xs : List Word} (hl : ws.length = xs.length)
    (h : ∀ j, j < ws.length → V (ws.getD j ⟨0⟩).id = xs.getD j 0) : (ws.map fun w => V w.id) = xs := by
  refine List.ext_getElem (by simpa using hl) fun j h₁ h₂ => ?_
  have hj : j < ws.length := by simpa using h₁
  have := h j hj
  simpa [List.getD_eq_getElem?_getD, hj, h₂] using this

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

/-- **The region's run.** If the replies are the arena's and the sponge's (`LogOk`) and the port's
accesses are one run of a memory (`walk`), from any state of it, the run is `PancakeWeldRunSpec`. -/
theorem pancakeWeldProg_wp (P : TwistPort) (h1K : 1 ≤ P.logK) (hK : P.logK ≤ 60) (nv : Nat) (p : FStmt)
    (progTag schema : BitVec 64) (crepSpecConstId : Nat) (hwf : p.WF ⟨nv, 0, 0⟩)
    (heap : BitVec 64 → BitVec 64 × BitVec 64) (H : Sponge64)
    (V : Nat → BitVec 64) (es₁ : ESt) (a0 a1 : BitVec 64) (h0 : V 0 = a0) (h1 : V 1 = a1) :
    SemWP V ⟨2⟩ true 3 es₁ (pancakeWeldProg P nv p progTag schema crepSpecConstId)
      (fun retW _ esF => LogOk heap H esF.log → (∃ s s', walk P s esF.log = some s') →
        PancakeWeldRunSpec P nv p progTag schema crepSpecConstId heap H a0 a1 (V retW.id)) := by
  have heven : 2 * (2 ^ P.logK / 2) = 2 ^ P.logK := by
    obtain ⟨k, hk⟩ : ∃ k, P.logK = k + 1 := ⟨P.logK - 1, by omega⟩
    rw [hk, Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ P.logK := Nat.two_pow_pos _
  unfold pancakeWeldProg
  dsimp only
  apply (wp_reserveW _).step; intro _ _ _ _ ⟨hn0, hes0⟩
  subst hn0; subst hes0
  apply (wp_arg0W .u64 (by decide)).step; intro wa0 _ _ _ ⟨hn1, hes1, _, hwa0, hva0⟩
  subst hn1; subst hes1
  apply (wp_arg1W .u64 (by decide)).step; intro wa1 _ _ _ ⟨hn2, hes2, _, hwa1, hva1⟩
  subst hn2; subst hes2
  apply (wp_constW 0#64).step; intro z _ _ hleZ ⟨_, hzLt, hlZ, hvz⟩
  apply (wp_trueW (V := V) (g := ⟨2⟩) (gVal := true)).step; intro trueMask _ _ hleTM ⟨_, htmLt, hlTM, hvtm⟩
  apply (wp_falseW (V := V) (g := ⟨2⟩) (gVal := true)).step; intro offMask _ _ hleOM ⟨_, homLt, hlOM, hvom⟩
  apply (wp_constHashPtrW 0#64).step; intro saltPtr _ _ hleSP ⟨_, hspLt, hlSP, hvsp⟩
  apply (wp_hashReadW_ok (heap := heap) (H := H) hspLt).step
  intro saltW _ _ hleS ⟨_, hs0, hs1, hs2, hs3, ⟨exSalt, hlogSalt⟩, hvsalt⟩
  apply (wp_constHashPtrW 2#64).step; intro prePtr _ _ hlePP ⟨_, hppLt, hlPP, hvpp⟩
  apply (wp_hashReadW_ok (heap := heap) (H := H) hppLt).step
  intro preSaltW _ _ hlePre ⟨_, hps0, hps1, hps2, hps3, ⟨exPre, hlogPre⟩, hvpre⟩
  apply (wp_constHashPtrW 4#64).step; intro postPtr _ _ hlePoP ⟨_, hpopLt, hlPoP, hvpop⟩
  apply (wp_hashReadW_ok (heap := heap) (H := H) hpopLt).step
  intro postSaltW _ _ hlePost ⟨_, hqs0, hqs1, hqs2, hqs3, ⟨exPost, hlogPost⟩, hvpost⟩
  apply (wp_constConsPtrW 6#64).step; intro clkPtr _ _ hleCP ⟨_, hcpLt, hlCP, hvcp⟩
  apply (wp_consReadW_ok (heap := heap) (H := H) hcpLt).step
  intro clkW _ _ hleClk ⟨_, hclkLt, _, ⟨exClk, hlogClk⟩, hvclk⟩
  apply (wp_readWordsW (heap := heap) (H := H) 7 (2 ^ P.logK / 2) _ _).step
  intro imageW _ _ hleI ⟨_, hiLen, hiLt, ⟨exI, hlogI⟩, hvI⟩
  apply (wp_readWordsW (heap := heap) (H := H) (7 + 2 ^ P.logK / 2) ((p.ramEvents + 1) / 2) _ _).step
  intro respsW nR esR hleR ⟨_, hrLen, hrLt, ⟨exR, hlogR⟩, hvR⟩
  rw [heven] at hiLen hvI
  let respsActual : Nat → Word := fun k => V (respsW.getD k ⟨0⟩).id
  let sInActual : TSt := ⟨initVars nv a0 a1, V clkW.1.id, true⟩
  have hstInMatch : (⟨initVarsW nv wa0 wa1 z, clkW.1, trueMask⟩ : TStW).Matches V sInActual := by
    refine ⟨?_, rfl, hvtm⟩
    have hm := initVarsW_matches (V := V) nv (a0 := wa0) (a1 := wa1) (z := z) hvz
    rw [hva0, h0, hva1, h1] at hm
    exact hm
  have hstInLt : (⟨initVarsW nv wa0 wa1 z, clkW.1, trueMask⟩ : TStW).AllLt nR :=
    ⟨initVarsW_allLt nv (by omega) (by omega) (by omega), by dsimp only; omega, by dsimp only; omega⟩
  apply (wp_compileFStmt respsW respsActual (fun _ _ => rfl) nv p trueMask true 0 nR esR
    ⟨initVarsW nv wa0 wa1 z, clkW.1, trueMask⟩ sInActual hwf (by omega) hvtm hstInMatch
    (initVars_length nv a0 a1) hrLt (by omega) hstInLt).step
  intro out nOut esOut hleOut ⟨_, hstOutLt, hevsOutLt, hlogOut, hstOutMatch, hevsOutMatch⟩
  apply (wp_storeImageW P (by omega) _ imageW 0 nOut esOut (by omega)
    (fun w hw => Nat.lt_of_lt_of_le (hiLt w hw) (by omega))).step
  intro _ nSt esSt hleSt ⟨_, exSt, hlogSt, hSt⟩
  apply (wp_ramEventsW P hK _ hevsOutMatch (2 ^ P.logK) nSt esSt (fun e he => (hevsOutLt e he).mono hleSt)).step
  intro _ nEv esEv hleEv ⟨_, exEv, hlogEv, hEv⟩
  apply (wp_loadImageW P (by omega) _ (2 ^ P.logK) (2 ^ P.logK + p.ramEvents) 0 nEv esEv (by omega)).step
  intro finalW nLd esLd hleLd ⟨_, hfLen, hfLt, exLd, hlogLd, hLd⟩
  apply (wp_padSlotsW P _ _ _ nLd esLd (by omega) (by omega) hvom).step
  intro _ nPad esPad hlePad ⟨_, exPad, hlogPad⟩
  apply (wp_requireW (by have := hstOutLt.2.2; omega : out.1.okW.id < nPad)).step
  intro _ nReq esReq hleReq ⟨_, hlogReq, hreqOk⟩
  apply (wp_pageRootW (heap := heap) (H := H) hvz (salt := preSaltW) (ws := imageW) (by omega : z.id < nReq)
    ⟨by omega, by omega, by omega, by omega⟩ (fun w hw => Nat.lt_of_lt_of_le (hiLt w hw) (by omega))).step
  intro preMemW _ _ hlePr ⟨_, ⟨hpre0, hpre1, hpre2, hpre3⟩, ⟨exPr, hlogPr⟩, hvPr⟩
  apply (wp_pageRootW (heap := heap) (H := H) hvz (salt := postSaltW) (ws := finalW) (by omega)
    ⟨by omega, by omega, by omega, by omega⟩ (fun w hw => Nat.lt_of_lt_of_le (hfLt w hw) (by omega))).step
  intro postMemW _ _ hlePo ⟨_, ⟨hpost0, hpost1, hpost2, hpost3⟩, ⟨exPo, hlogPo⟩, hvPo⟩
  apply (wp_constW domPancakeStmt).step; intro dStmt _ _ hleDS ⟨_, hdsLt, hlDS, hvDS⟩
  apply (wp_constW progTag).step; intro pTagW nPTag _ hlePTag ⟨_, hpTagLt, hlPTag, hvpTag⟩
  have houtVar0Lt : (out.1.varsW.getD 0 z).id < nPTag := by
    cases hv : out.1.varsW with
    | nil => simp; omega
    | cons w0 _ =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
      have := hstOutLt.1 w0 (by rw [hv]; exact List.mem_cons_self)
      omega
  have hstOutClkLt : out.1.clockW.id < nOut := hstOutLt.2.1
  apply (wp_hash8W_ok (heap := heap) (H := H) (by omega) hpTagLt (by omega) (by omega)
    houtVar0Lt (by omega) (by omega) (by omega)).step
  intro ioHash _ _ hleIo ⟨_, hio0, hio1, hio2, hio3, ⟨exIo, hlogIo⟩, hvIo⟩
  apply (wp_hash8W_ok (heap := heap) (H := H)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step
  intro memHash _ _ hleMem ⟨_, hm0, hm1, hm2, hm3, ⟨exMem, hlogMem⟩, hvMem⟩
  apply (wp_hash8W_ok (heap := heap) (H := H)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step
  intro payloadW _ _ hlePay ⟨_, hp0, hp1, hp2, hp3, ⟨exPay, hlogPay⟩, hvPay⟩
  apply (wp_reflectCrepSpecHashW (heap := heap) (H := H) (BitVec.ofNat 64 crepSpecConstId)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩ ⟨hp0, hp1, hp2, hp3⟩).step
  intro ehW _ _ hleEh ⟨_, hehLt, ⟨exEh, hlogEh⟩, hvEh⟩
  apply (wp_busCommit48W (heap := heap) (H := H) schema hehLt ⟨by omega, by omega, by omega, by omega⟩).step
  intro c48W _ _ hleC48 ⟨_, hc48Lt, ⟨exC48, hlogC48⟩, hvC48⟩
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ := hc48Lt
  apply (wp_constW domPancakeWeldBus).step; intro dBus _ _ hleDBus ⟨_, hdBusLt, hlDBus, hvdBus⟩
  apply (wp_constW schema).step; intro schW _ _ hleSch ⟨_, hschLt, hlSch, hvSch⟩
  apply (wp_hash8W_ok (heap := heap) (H := H)
    (by omega) hschLt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).step
  intro busDigest _ _ hleBD ⟨_, hbd0, hbd1, hbd2, hbd3, ⟨exBD, hlogBD⟩, hvBD⟩
  apply (wp_hash8W_ok (heap := heap) (H := H)
    (by omega) (by omega) (by omega) (by omega) hbd0 hbd1 hbd2 hbd3).step
  intro settledW _ _ hleSet ⟨_, hset0, hset1, hset2, hset3, ⟨exSet, hlogSet⟩, hvSet⟩
  refine (wp_hashAllocW_ok (heap := heap) (H := H) hset0 hset1 hset2 hset3).weaken
    fun retW _ esF _ ⟨_, _, ⟨exAl, hlogAl⟩, hvAl⟩ => fun hokF ⟨sA, sZ, hwalk⟩ => ?_
  -- The log of every step is a prefix of the last one's.
  have hokSet := logOk_of_append hlogAl hokF
  have hokBD := logOk_of_append hlogSet hokSet
  have hokC48 := logOk_of_append (extra := exBD) (by rw [hlogBD, hlSch, hlDBus]) hokBD
  have hokEh := logOk_of_append hlogC48 hokC48
  have hokPay := logOk_of_append hlogEh hokEh
  have hokMem := logOk_of_append hlogPay hokPay
  have hokIo := logOk_of_append hlogMem hokMem
  have hokPo := logOk_of_append (extra := exIo) (by rw [hlogIo, hlPTag, hlDS]) hokIo
  have hokPr := logOk_of_append hlogPo hokPo
  have hokR : LogOk heap H esR.log := logOk_of_append (extra := exSt ++ exEv ++ exLd ++ exPad ++ exPr)
    (by rw [hlogPr, hlogReq, hlogPad, hlogLd, hlogEv, hlogSt, hlogOut]; simp [List.append_assoc]) hokPr
  have hokI := logOk_of_append hlogR hokR
  have hokClk := logOk_of_append hlogI hokI
  have hokPost := logOk_of_append (extra := exClk) (by rw [hlogClk, hlCP]) hokClk
  have hokPre := logOk_of_append (extra := exPost) (by rw [hlogPost, hlPoP]) hokPost
  have hokSalt := logOk_of_append (extra := exPre) (by rw [hlogPre, hlPP]) hokPre
  -- The run on the arena's words.
  have hRunEq : texec respsActual p true 0 sInActual = weldRun P nv p heap a0 a1 := by
    have hs : sInActual = weldIn nv heap a0 a1 := by
      simp only [sInActual, weldIn, (hvclk hokClk).1, hvcp]
    rw [hs]
    exact texec_congr _ _ p true 0 _ (fun k _ hk => hvR hokR k (by omega))
  rw [hRunEq] at hstOutMatch hevsOutMatch hEv
  -- The port's part of the log is one run of the page.
  obtain ⟨tail, hlogF⟩ : ∃ tail, esF.log = esR.log ++ (exSt ++ (exEv ++ (exLd ++ tail))) :=
    ⟨exPad ++ exPr ++ exPo ++ exIo ++ exMem ++ exPay ++ exEh ++ exC48 ++ exBD ++ exSet ++ exAl, by
      rw [hlogAl, hlogSet, hlogBD, hlSch, hlDBus, hlogC48, hlogEh, hlogPay, hlogMem, hlogIo, hlPTag, hlDS, hlogPo,
        hlogPr, hlogReq, hlogPad, hlogLd, hlogEv, hlogSt, hlogOut]
      simp only [List.append_assoc]⟩
  rw [hlogF] at hwalk
  obtain ⟨s₀, _, hw₀⟩ := walk_append P _ _ _ _ hwalk
  obtain ⟨s₁, hw₁, hw₁'⟩ := walk_append P _ _ _ _ hw₀
  obtain ⟨s₂, hw₂, hw₂'⟩ := walk_append P _ _ _ _ hw₁'
  obtain ⟨s₃, hw₃, _⟩ := walk_append P _ _ _ _ hw₂'
  obtain ⟨ho₁, _, hmem₁⟩ := hSt s₀ s₁ hw₁
  have hpageLen : (weldPage P heap).length = 2 ^ P.logK := by simp [weldPage, arenaWords]
  have hHolds : Holds P.logK (weldPage P heap) s₁.mem := by
    refine ⟨hpageLen, fun x hx => ?_⟩
    rw [hpageLen] at hx
    have := hmem₁ x (by omega)
    rw [Nat.zero_add] at this
    rw [this, hvI hokI x hx]
    exact arenaWords_getD heap 7 _ x hx
  have hne : imageW ≠ [] := fun h => by rw [h] at hiLen; simp at hiLen; omega
  obtain ⟨_, hrun⟩ := hEv s₁ s₂ hw₂ (ho₁ (Or.inl hne))
  obtain ⟨hchk, hafterLen, hafter⟩ := hrun _ hHolds
  have hImg : (imageW.map fun w => V w.id) = weldPage P heap :=
    map_val_eq (by rw [hiLen, hpageLen]) fun j hj => by
      rw [hvI hokI j (by omega)]; exact (arenaWords_getD heap 7 _ j (by omega)).symm
  have hFin : (finalW.map fun w => V w.id) = weldPageAfter P nv p heap a0 a1 := by
    refine map_val_eq (by rw [hfLen]; exact hafterLen.symm) fun j hj => ?_
    have := hLd s₂ s₃ hw₃ j (by omega)
    rw [Nat.zero_add] at this
    rw [this]
    exact (hafter j (by rw [hafterLen]; omega)).symm
  have hOkTrue : (weldRun P nv p heap a0 a1).1.ok = true := by
    have hb := hreqOk rfl
    rw [hstOutMatch.2.2, maskOf_getLsbD_zero'] at hb
    exact hb
  have hOutVar0 : V (out.1.varsW.getD 0 z).id = (weldRun P nv p heap a0 a1).1.vars.getD 0 0#64 := by
    have hvars := hstOutMatch.1
    cases hv : out.1.varsW with
    | nil => rw [hv] at hvars; simp [← hvars, hvz]
    | cons w0 ws => rw [hv] at hvars; simp [← hvars]
  -- Every hash, up to the record returned.
  have hSaltEq : hash256Val V saltW = heapHash heap 0#64 := by
    unfold hash256Val; rw [hvsalt hokSalt, hvsp]
  have hPreEq : hash256Val V preMemW = weldPreRoot P H heap := by
    have hs : hash256Val V preSaltW = heapHash heap 2#64 := by unfold hash256Val; rw [hvpre hokPre, hvpp]
    rw [hvPr hokPr, hs, hImg]; rfl
  have hPostEq : hash256Val V postMemW = weldPostRoot P nv p H heap a0 a1 := by
    have hs : hash256Val V postSaltW = heapHash heap 4#64 := by unfold hash256Val; rw [hvpost hokPost, hvpop]
    rw [hvPo hokPo, hs, hFin]; rfl
  have hIoEq : hash256Val V ioHash = pancakeIoHash H progTag a0 a1
      ((weldRun P nv p heap a0 a1).1.vars.getD 0 0#64) (heap 6#64).1 (weldRun P nv p heap a0 a1).1.clock := by
    unfold hash256Val pancakeIoHash
    rw [hvIo hokIo, hOutVar0, hstOutMatch.2.1, hvz, hvDS, hvpTag, hva0, h0, hva1, h1, (hvclk hokClk).1, hvcp]
  have hMemEq : hash256Val V memHash = hashPair H (weldPreRoot P H heap) (weldPostRoot P nv p H heap a0 a1) := by
    rw [← hPreEq, ← hPostEq]; exact hvMem hokMem
  have hPayEq : hash256Val V payloadW = weldPayload P nv p H progTag heap a0 a1 := by
    unfold weldPayload pancakeStmtPayload
    rw [← hMemEq, ← hIoEq]; exact hvPay hokPay
  have hEhEq := hvEh hokEh
  rw [hPreEq, hPostEq, hPayEq] at hEhEq
  have hC48Eq := hvC48 hokC48
  rw [hEhEq, hSaltEq] at hC48Eq
  have hBDEq : hash256Val V busDigest = H (domPancakeWeldBus, schema,
      (hash384Val V c48W).1, (hash384Val V c48W).2.1, (hash384Val V c48W).2.2.1,
      (hash384Val V c48W).2.2.2.1, (hash384Val V c48W).2.2.2.2.1, (hash384Val V c48W).2.2.2.2.2) := by
    unfold hash256Val hash384Val
    rw [hvBD hokBD, hvdBus, hvSch]
  refine ⟨hOkTrue, hchk, ?_⟩
  rw [hvAl hokF, ← hC48Eq]
  unfold pancakeSettledRoot
  dsimp only
  rw [← hMemEq, ← hBDEq]
  exact hvSet hokSet

/-! ## 8. Soundness (`pancake_semvm_bus_weld_sound`) -/

open PanZk.ZkLean.SemVmBookSound (exprHashBlocks exprHash_inj_on)
open PanZk.Zkvm.SemVmTwist (Mem WSt walk TwistFact LanesRun zeroMem twist_table_sound twistWF)

/-- `Crep.evaluate` takes `p` from the page `memInit` to the page `memFinal`. -/
def CrepSpec (p : FStmt) (L : Layout) (amb : CrepState) (sIn sOut : TSt)
    (memInit memFinal : List Word) : Prop :=
  memFinal.length = L.ncells ∧
  Crep.evaluate p.toCrep ((withMem { sIn with ok := true } memInit).toCrep amb L.base) =
    .ok (none, (withMem { sOut with ok := true } memFinal).toCrep amb L.base)

/-- Every lane of a table that runs the port is a run of it from some memory. -/
theorem lane_of_lanesRun {P : TwistPort} {effs : List Effect} : ∀ {ws : List (Nat → BitVec 64)} {M M' : Mem},
    LanesRun P effs M ws M' → ∀ w ∈ ws, ∃ s s', walk P s (effs.filterMap (portQR w)) = some s'
  | w :: _, M, _, ⟨M₁, hw, hrest⟩, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨⟨M, none⟩, ⟨M₁, none⟩, hw⟩
    · exact lane_of_lanesRun hrest v hv

/-- The blocks `pancakeSettledRoot` hashes. -/
def settledRootBlocks (H : Sponge64) (pre post : Hash256) (schema : BitVec 64) (c : Hash384) : List Block64 :=
  let bus : Block64 := (domPancakeWeldBus, schema, c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2)
  [hashPairBlock pre post, bus, hashPairBlock (H (hashPairBlock pre post)) (H bus)]

theorem pancakeSettledRoot_inj_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q)
    {pre₁ pre₂ post₁ post₂ : Hash256} {sc₁ sc₂ : BitVec 64} {c₁ c₂ : Hash384}
    (h₁ : ∀ b ∈ settledRootBlocks H pre₁ post₁ sc₁ c₁, Q b) (h₂ : ∀ b ∈ settledRootBlocks H pre₂ post₂ sc₂ c₂, Q b)
    (h : pancakeSettledRoot H pre₁ post₁ sc₁ c₁ = pancakeSettledRoot H pre₂ post₂ sc₂ c₂) :
    pre₁ = pre₂ ∧ post₁ = post₂ ∧ sc₁ = sc₂ ∧ c₁ = c₂ := by
  have t : ∀ {α : Type} {a b c : α}, c ∈ [a, b, c] := fun {_ _ _ _} =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have m : ∀ {α : Type} {a b c : α}, b ∈ [a, b, c] := fun {_ _ _ _} => List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨hm, hb⟩ := hH.hashPair_inj (h₁ _ t) (h₂ _ t) h
  obtain ⟨hpre, hpost⟩ := hH.hashPair_inj (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self) hm
  obtain ⟨_, hsc, h0, h1, h2, h3, h4, h5⟩ := block64_eq (hH _ _ (h₁ _ m) (h₂ _ m) hb)
  exact ⟨hpre, hpost, hsc, Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5))))⟩

theorem busCommit48_inj_on {H : Sponge64} {Q : Block64 → Prop} (hH : SpongeInjOn H Q)
    {sc₁ sc₂ : BitVec 64} {w₁ s₁ w₂ s₂ : Hash256}
    (h₁ : ∀ b ∈ drglinkBusCommit48Blocks H sc₁ w₁ s₁, Q b) (h₂ : ∀ b ∈ drglinkBusCommit48Blocks H sc₂ w₂ s₂, Q b)
    (h : busCommit48 H sc₁ w₁ s₁ = busCommit48 H sc₂ w₂ s₂) : sc₁ = sc₂ ∧ w₁ = w₂ ∧ s₁ = s₂ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hash384_eq h
  refine drglinkBusCommit48_inj_on hH h₁ h₂ ?_
  unfold drglinkBusCommit48
  rw [Digest48.mk.injEq]
  exact ⟨hash256_ext' h0 h1 h2 h3, h4, h5⟩

section Sound

variable (name : String) (P : TwistPort) (L : Layout) (p : FStmt) (progTag schema : BitVec 64) (crepSpecConstId : Nat)
  (heap : BitVec 64 → BitVec 64 × BitVec 64) (H : Sponge64) (env : PanZk.ZkLean.Env)

/-- The proposition a lane of the welded region exports: `CrepSpec` of its two roots and payload. -/
def weldExpr (a0 a1 : BitVec 64) : PanZk.ZkLean.Expr :=
  crepSpecExpr crepSpecConstId (weldPreRoot P H heap) (weldPostRoot P L.nvars p H heap a0 a1)
    (weldPayload P L.nvars p H progTag heap a0 a1)

/-- The blocks hashed for the public values `(pre, post, c)` with the linked proposition `P₁`, and for
the lane's own. -/
def weldBlocks (a0 a1 : BitVec 64) (pre post : Hash256) (P₁ : PanZk.ZkLean.Expr) (salt₁ : Hash256) : List Block64 :=
  let E := weldExpr P L p progTag crepSpecConstId heap H a0 a1
  settledRootBlocks H pre post schema (busCommit48 H schema (exprHash H env P₁) salt₁) ++
  settledRootBlocks H (weldPreRoot P H heap) (weldPostRoot P L.nvars p H heap a0 a1) schema
    (busCommit48 H schema (exprHash H env E) (heapHash heap 0#64)) ++
  drglinkBusCommit48Blocks H schema (exprHash H env P₁) salt₁ ++
  drglinkBusCommit48Blocks H schema (exprHash H env E) (heapHash heap 0#64) ++
  exprHashBlocks H env P₁ ++ exprHashBlocks H env E

/-- **Soundness of the welded region.** A receiver holds the public values: the page roots `pre` and
`post`, and a `.zolean` proof of `P₁ → G` whose import port is a 48-byte commitment. It has checked that
the returned record is `pancakeSettledRoot` of them (`hRoot`). The hiding proof gives a table `ws` of
the region that satisfies its circuit, with the Twist argument of its port (`TwistFact`), an
enabled lane `w` that did not trap, and replies that are the arena's and the sponge's (`LogOk`).
Nothing is assumed about the words the loads took.

Then `p` ran under `Crep.evaluate` from the page `memInit` to the page `memFinal`, so every property
`hSafety` proves of such runs holds of `memFinal`; the lane's record commits to the salted roots of
these two pages; and, unless two of the blocks listed in `weldBlocks` collide, `pre` and `post` are
those roots, `P₁` is the lane's own `CrepSpec` proposition, and a proof of it gives one of `G`. In a
`PrefixUmem` that holds the page at `pActive`, the update from `pre` to `post` leaves every disjoint
subtree as it was. -/
theorem pancake_semvm_bus_weld_sound (amb : CrepState)
    (h1K : 1 ≤ P.logK) (hK : P.logK ≤ 60) (hbase : L.base = 0#64) (hcells : L.ncells = 2 ^ P.logK)
    (hNoCtor : isCtorConst env crepSpecConstId = false) (hConstIdLt : crepSpecConstId < 2 ^ 64) (hwf : p.WF L)
    -- The committed table of the region, and the lane:
    (ws : List (Nat → BitVec 64)) (w : Nat → BitVec 64) (hw : w ∈ ws)
    (hsat : ∀ v ∈ ws, (compile (pancakeWeldSrc name P L.nvars p progTag schema crepSpecConstId)).circuit.Sat v)
    (hTwistWf : twistWF (compile (pancakeWeldSrc name P L.nvars p progTag schema crepSpecConstId)).effects = true)
    (hTwist : TwistFact P (pancakeWeldSrc name P L.nvars p progTag schema crepSpecConstId) ws)
    (hen : w wEn = BitVec.allOnes 64)
    (hok : w (compile (pancakeWeldSrc name P L.nvars p progTag schema crepSpecConstId)).statusWord = 0#64)
    (hLogOk : LogOk heap H
      ((compile (pancakeWeldSrc name P L.nvars p progTag schema crepSpecConstId)).effects.filterMap (portQR w)))
    -- The receiver's public values and the linked `.zolean` proof:
    (pre post : Hash256) (P₁ G pfImp : PanZk.ZkLean.Expr) (salt₁ : Hash256)
    (hRoot : heapHash heap (w (compile (pancakeWeldSrc name P L.nvars p progTag schema crepSpecConstId)).ret0Word) =
      pancakeSettledRoot H pre post schema (busCommit48 H schema (exprHash H env P₁) salt₁))
    (hbP₁ : exprBounded64 P₁) (hClosedG : G.bvarRange = 0)
    (hImpCert : PanZk.ZkLean.HasType ⟨env, []⟩ [] pfImp (.forallE P₁ G))
    -- What is proved of `p`:
    (SafetyInvariant : List Word → Prop)
    (hSafety : ∀ m0 m1, CrepSpec p L amb (weldIn L.nvars heap (w wArg0) (w wArg1))
      (weldRun P L.nvars p heap (w wArg0) (w wArg1)).1 m0 m1 → SafetyInvariant m1)
    -- The page inside a `PrefixUmem`:
    (H_umem : UmemHash) (pageCommit : Hash256 → Dsig.Digest50) (preTree postTree : UmemTree)
    (pActive pFrame : BitPrefix) (hFrame : Frameable preTree pActive pFrame)
    (hPreLeaf : preTree.getAt pActive = some (.leaf (.rwTwistPage P.logK (pageCommit pre))))
    (hUmemStep : preTree.setAt pActive (.leaf (.rwTwistPage P.logK (pageCommit post))) = some postTree) :
    (∃ memInit memFinal : List Word, memInit.length = L.ncells ∧
      CrepSpec p L amb (weldIn L.nvars heap (w wArg0) (w wArg1))
        (weldRun P L.nvars p heap (w wArg0) (w wArg1)).1 memInit memFinal ∧
      SafetyInvariant memFinal ∧
      (CollisionAmong H (· ∈ weldBlocks P L p progTag schema crepSpecConstId heap H env (w wArg0) (w wArg1)
          pre post P₁ salt₁) ∨
        (pre = pageRoot H (heapHash heap 2#64) memInit ∧ post = pageRoot H (heapHash heap 4#64) memFinal ∧
          P₁ = weldExpr P L p progTag crepSpecConstId heap H (w wArg0) (w wArg1) ∧ salt₁ = heapHash heap 0#64 ∧
          ∀ pfHyp, PanZk.ZkLean.HasType ⟨env, []⟩ [] pfHyp
              (weldExpr P L p progTag crepSpecConstId heap H (w wArg0) (w wArg1)) →
            PanZk.ZkLean.HasType ⟨env, []⟩ [] (.app pfImp pfHyp) G))) ∧
    (∃ tBlind tBlind' : UmemTree,
      preTree.blindAt H_umem pFrame = some tBlind ∧ tBlind.root H_umem = preTree.root H_umem ∧
      tBlind.getAt pActive = some (.leaf (.rwTwistPage P.logK (pageCommit pre))) ∧
      tBlind.setAt pActive (.leaf (.rwTwistPage P.logK (pageCommit post))) = some tBlind' ∧
      postTree.blindAt H_umem pFrame = some tBlind' ∧ tBlind'.root H_umem = postTree.root H_umem) := by
  have hwf0 := (wf_ignore_mem L p).mp hwf
  have hcost : (pancakeWeldSrc name P L.nvars p progTag schema crepSpecConstId).cost = 2 :=
    congrArg SemSrc.cost (semRegion_no_slots 0 name 2 _).1
  -- The port's accesses in this lane are a run of a memory.
  obtain ⟨M', hlanes, _⟩ := twist_table_sound P (by omega) _ (by rw [hcost]; decide) (by rw [hcost]; decide) ws hsat hTwistWf hTwist
  have hwalk := lane_of_lanesRun hlanes w hw
  obtain ⟨hokRun, hchk, hSettled⟩ := (SemM.compiled_region_wp 0 name 2 (by decide) (by decide)
    (pancakeWeldProg P L.nvars p progTag schema crepSpecConstId) w (hsat w hw) hen hok
    (fun ret log => LogOk heap H log → (∃ s s', walk P s log = some s') →
      PancakeWeldRunSpec P L.nvars p progTag schema crepSpecConstId heap H (w wArg0) (w wArg1) ret)
    (fun V es₁ h0 h1 _ => pancakeWeldProg_wp P h1K hK L.nvars p progTag schema crepSpecConstId hwf0 heap H V es₁
      (w wArg0) (w wArg1) h0 h1)).2 hLogOk hwalk
  have hpageLen : (weldPage P heap).length = L.ncells := by rw [hcells]; simp [weldPage, arenaWords]
  -- `p` ran on the page.
  have hmexec := texec_sound_mexec L (weldResps P heap) p true 0 (weldIn L.nvars heap (w wArg0) (w wArg1))
    (weldPage P heap) (by rw [hbase]; exact hchk)
  have hCrep := mexec_sound L amb p (withMem (weldIn L.nvars heap (w wArg0) (w wArg1)) (weldPage P heap)) hwf
    ⟨initVars_length L.nvars (w wArg0) (w wArg1), hpageLen⟩ (by rw [hmexec]; exact hokRun)
  rw [hmexec, hbase] at hCrep
  have hCrepSpec : CrepSpec p L amb (weldIn L.nvars heap (w wArg0) (w wArg1))
      (weldRun P L.nvars p heap (w wArg0) (w wArg1)).1 (weldPage P heap)
      (weldPageAfter P L.nvars p heap (w wArg0) (w wArg1)) := by
    refine ⟨by unfold weldPageAfter; rw [checkRam_length]; exact hpageLen, ?_⟩
    have hrunEq : ({ (weldRun P L.nvars p heap (w wArg0) (w wArg1)).1 with ok := true } : TSt) =
        (weldRun P L.nvars p heap (w wArg0) (w wArg1)).1 := by
      cases hr : (weldRun P L.nvars p heap (w wArg0) (w wArg1)).1 with
      | mk vs clk ok => rw [hr] at hokRun; subst hokRun; rfl
    rw [hrunEq, hbase]
    exact hCrep
  refine ⟨⟨_, _, hpageLen, hCrepSpec, hSafety _ _ hCrepSpec, ?_⟩, ?_⟩
  · rcases collisionAmong_or_injOn H (· ∈ weldBlocks P L p progTag schema crepSpecConstId heap H env (w wArg0)
      (w wArg1) pre post P₁ salt₁) with hcol | hinj
    · exact Or.inl hcol
    refine Or.inr ?_
    have hQ : ∀ b, (((((b ∈ settledRootBlocks H pre post schema (busCommit48 H schema (exprHash H env P₁) salt₁) ∨
        b ∈ settledRootBlocks H (weldPreRoot P H heap) (weldPostRoot P L.nvars p H heap (w wArg0) (w wArg1)) schema
          (busCommit48 H schema (exprHash H env (weldExpr P L p progTag crepSpecConstId heap H (w wArg0) (w wArg1)))
            (heapHash heap 0#64))) ∨
        b ∈ drglinkBusCommit48Blocks H schema (exprHash H env P₁) salt₁) ∨
        b ∈ drglinkBusCommit48Blocks H schema
          (exprHash H env (weldExpr P L p progTag crepSpecConstId heap H (w wArg0) (w wArg1))) (heapHash heap 0#64)) ∨
        b ∈ exprHashBlocks H env P₁) ∨
        b ∈ exprHashBlocks H env (weldExpr P L p progTag crepSpecConstId heap H (w wArg0) (w wArg1))) → b ∈ weldBlocks P L p progTag schema crepSpecConstId heap H env (w wArg0) (w wArg1) pre post P₁ salt₁ :=
      fun b h => by unfold weldBlocks; simpa only [List.mem_append] using h
    have hE : crepSpecExprHashDirect H (BitVec.ofNat 64 crepSpecConstId) (weldPreRoot P H heap)
        (weldPostRoot P L.nvars p H heap (w wArg0) (w wArg1)) (weldPayload P L.nvars p H progTag heap (w wArg0) (w wArg1)) =
        exprHash H env (weldExpr P L p progTag crepSpecConstId heap H (w wArg0) (w wArg1)) :=
      crepSpecExprHashDirect_eq_exprHash H env crepSpecConstId hNoCtor _ _ _
    rw [hE] at hSettled
    obtain ⟨hpre, hpost, _, hc⟩ := pancakeSettledRoot_inj_on hinj
      (fun b hb => hQ b (.inl (.inl (.inl (.inl (.inl hb)))))) (fun b hb => hQ b (.inl (.inl (.inl (.inl (.inr hb))))))
      (hRoot.symm.trans hSettled)
    obtain ⟨_, heq, hsalt⟩ := busCommit48_inj_on hinj (fun b hb => hQ b (.inl (.inl (.inl (.inr hb)))))
      (fun b hb => hQ b (.inl (.inl (.inr hb)))) hc
    have hP₁ : P₁ = weldExpr P L p progTag crepSpecConstId heap H (w wArg0) (w wArg1) :=
      exprHash_inj_on hinj env (fun b hb => hQ b (.inl (.inr hb))) (fun b hb => hQ b (.inr hb)) hbP₁
        (crepSpecExpr_bounded64 crepSpecConstId hConstIdLt _ _ _) heq
    refine ⟨hpre, hpost, hP₁, hsalt, fun pfHyp hHyp => ?_⟩
    have happ := PanZk.ZkLean.HasType.app hImpCert (hP₁ ▸ hHyp)
    have hinst : PanZk.ZkLean.Expr.inst1 G pfHyp = G := PanZk.ZkLean.Expr.instAt_of_range_le G 0 pfHyp (by omega)
    rwa [hinst] at happ
  · obtain ⟨tBlind, tBlind', hb1, hb2, hb3, hb4, hb5, hb6⟩ :=
      blindFrame_root_invariant H_umem preTree postTree (.leaf (.rwTwistPage P.logK (pageCommit post)))
        pActive pFrame hFrame hUmemStep
    exact ⟨tBlind, tBlind', hb1, hb2, hb3.trans hPreLeaf, hb4, hb5, hb6⟩

end Sound

/-! ## 9. A bounded capability ring (`capRingPushProg`) -/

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

/-- A ring before the first push: nothing in it, and `perm` for the callers that may push. -/
def capRingEmpty (perm : Word) : List Word := List.replicate 12 0#64 ++ [perm, 0#64, 0#64, 0#64]

theorem capRingEmpty_safe (perm : Word) : CapRingSafe (capRingEmpty perm) := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [capRingEmpty, capRingChecksum, List.replicate]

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

/-- Hoare Safety Preservation Theorem:
For every safe 16-cell memory state `mem`, `capRingPushStep` preserves `CapRingSafe` (never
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
      rw [getD_set_other (by decide), getD_set_other (by decide), getD_set_other (by decide), getD_set_other (by omega)]
    have hcnt4 : m4.getD 1 0 = mem.getD 1 0 + 1#64 := by
      simp only [m4, m3, m2]
      rw [getD_set_other (by decide), getD_set_other (by decide), getD_set_self (by omega)]
    have hepoch4 : m4.getD 2 0 = mem.getD 2 0 + 1#64 := by
      simp only [m4, m3]
      rw [getD_set_other (by decide), getD_set_self (by omega)]
    have hchk4 : m4.getD 3 0 = capRingChecksum m4 := by
      have h3 : m4.getD 3 0 = capRingChecksum m3 := getD_set_self (by omega)
      have hslot : ∀ j, 4 ≤ j → m4.getD j 0 = m3.getD j 0 := fun j hj =>
        getD_set_other (by omega)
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

/-- **The ring is safe for good**: after any pushes by anybody, from the empty one on, no slot is past the end and the checksum is that of the slots. -/
theorem capRing_reached_safe (perm : Word) (pushes : List (Word × Word)) :
    CapRingSafe (pushes.foldl (fun mem p => (capRingPushStep p.1 p.2 mem).1) (capRingEmpty perm)) := by
  have run : ∀ (l : List (Word × Word)) (mem : List Word), CapRingSafe mem →
      CapRingSafe (l.foldl (fun mem p => (capRingPushStep p.1 p.2 mem).1) mem) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons p l ih => exact fun mem h => ih _ (capRingPushStep_preserves_safety p.1 p.2 mem h).1
  exact run pushes _ (capRingEmpty_safe perm)

/-- The ring's page: one port of sixteen words. -/
def capRingPort : TwistPort := ⟨0, [5]⟩

/-- Canonical `SemSrc` region for `capRingPushProg` (`regionId = 0`, `cost = 2`). -/
def pancakeCapRingSrc : SemSrc :=
  pancakeWeldSrc "pancake_cap_ring" capRingPort capRingLayout.nvars capRingPushProg
    progTagCapRingV1 schemaZoleanPropV1 crepSpecConstIdCapRing

/-- Complete `SemBook` hosting `pancakeCapRingSrc` (`TurboShake12` + `ArenaHashPtr`). -/
def pancakeCapRingBook : SemBook :=
  pancakeWeldBook "pancake_cap_ring" capRingPort capRingLayout.nvars capRingPushProg
    progTagCapRingV1 schemaZoleanPropV1 crepSpecConstIdCapRing

/-- The region's memory accesses are bracketed. -/
theorem pancakeCapRing_twistWf : twistWF (compile pancakeCapRingSrc).effects = true :=
  PanZk.Zkvm.SemVmTwist.twistWF_of_ops _ (by kernel_decide)

/-- Canonical Lean-emitted `SVB6` bytes of `pancakeCapRingBook`. -/
def pancakeCapRingSemBook : ByteArray :=
  encodeSemBook pancakeCapRingBook

/-- Emit `pancake_cap_ring.sembook` and print its circuit & effect statistics. -/
def emitPancakeCapRingSemBook (outPath : String) : IO Unit := do
  let bytes := pancakeCapRingSemBook
  IO.FS.writeBinFile outPath bytes
  for r in pancakeCapRingBook.regions do
    IO.println s!"pancake_cap_ring region {r.src.name}: words={r.circuit.numWords} andRows={r.circuit.andRows.length} effects={r.effects.length} bytes={bytes.size}"

/-! ## 10. Runs the weld refuses, and one it accepts -/

/-- Sample valid initial 16-cell capability ring memory (`head = 1`, `count = 2`, `epoch = 5`,
`slots[0] = 0x11`, `slots[1] = 0x22`, `checksum = 0x33`, `permMask = 0xFF`). -/
def sampleCapRingMem : List Word :=
  [1#64, 2#64, 5#64, 0x33#64,
   0x11#64, 0x22#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
   0xFF#64, 0#64, 0#64, 0#64]

/-- An arena that holds the words `ws`, two to a cell. -/
def arenaHeap (ws : List Word) (c : BitVec 64) : BitVec 64 × BitVec 64 := (ws.getD (2 * c.toNat) 0, ws.getD (2 * c.toNat + 1) 0)

/-- The arena the ring's region reads: three salts, the clock, the page and the words its loads take. -/
def capRingArena (clock : Word) (page resps : List Word) : List Word :=
  List.replicate 12 0#64 ++ [clock, 0#64] ++ page ++ resps

/-- The words the ring's loads take on `sampleCapRingMem` when `0xCAFE` is pushed. -/
def sampleResps : List Word :=
  [1#64, 2#64, 5#64, 0xFF#64, 0x33#64, 0x11#64, 0x22#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
   0#64, 0#64, 0#64, 0x11#64, 0x22#64, 0#64, 0xCAFE#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]

/-- The region does not end without a trap on this arena: whatever the replies, either one of them
is not the arena's or the sponge's, or the port's accesses are no run of a memory. -/
def Refused (heap : BitVec 64 → BitVec 64 × BitVec 64) : Prop :=
  ∀ (H : Sponge64) (fuelIn : BitVec 64) (rs : List Reply),
    let out := evalSrc pancakeCapRingSrc 0xCAFE#64 0x0F#64 fuelIn [] rs
    LogOk heap H out.log → (∃ s s', walk capRingPort s out.log = some s') → out.status ≠ 0#64

theorem refused_of {heap : BitVec 64 → BitVec 64 × BitVec 64}
    (h : ((weldRun capRingPort 8 capRingPushProg heap 0xCAFE#64 0x0F#64).1.ok &&
      (checkRam 0#64 (weldPage capRingPort heap) (weldRun capRingPort 8 capRingPushProg heap 0xCAFE#64 0x0F#64).2).2) = false) :
    Refused heap := by
  intro H fuelIn rs out hLog hWalk hst
  have hspec := (SemM.evalSrc_wp 0 "pancake_cap_ring" 2
    (pancakeWeldProg capRingPort capRingLayout.nvars capRingPushProg progTagCapRingV1 schemaZoleanPropV1 crepSpecConstIdCapRing)
    0xCAFE#64 0x0F#64 fuelIn rs
    (fun ret log => LogOk heap H log → (∃ s s', walk capRingPort s log = some s') →
      PancakeWeldRunSpec capRingPort capRingLayout.nvars capRingPushProg progTagCapRingV1 schemaZoleanPropV1
        crepSpecConstIdCapRing heap H 0xCAFE#64 0x0F#64 ret)
    (fun V es₁ h0 h1 _ => pancakeWeldProg_wp capRingPort (by decide) (by decide) capRingLayout.nvars capRingPushProg
      progTagCapRingV1 schemaZoleanPropV1 crepSpecConstIdCapRing
      ((wf_ignore_mem capRingLayout capRingPushProg).mp capRingPushProg_wf) heap H V es₁ 0xCAFE#64 0x0F#64 h0 h1) hst).2
    hLog hWalk
  have h1 : (weldRun capRingPort 8 capRingPushProg heap 0xCAFE#64 0x0F#64).1.ok = true := hspec.1
  have h2 : (checkRam 0#64 (weldPage capRingPort heap) (weldRun capRingPort 8 capRingPushProg heap 0xCAFE#64 0x0F#64).2).2 = true :=
    hspec.2.1
  rw [h1, h2] at h
  cases h

/-- **A false load.** The page's `permMask` is `0`, so the push is not authorized; the arena hands the
load the word `0xFF`. The program alone accepts (`ok = true`, the capability is pushed), and the
region refuses: the port returns `0` for that cell. -/
theorem tooth_pancake_weld_forged_ram_load_rejected :
    let heap := arenaHeap (capRingArena 16#64 (sampleCapRingMem.set 12 0#64) sampleResps)
    ((weldRun capRingPort 8 capRingPushProg heap 0xCAFE#64 0x0F#64).1.ok = true ∧
      (weldRun capRingPort 8 capRingPushProg heap 0xCAFE#64 0x0F#64).1.vars.getD 0 0 = 0x100000003#64) ∧
    Refused heap :=
  ⟨by kernel_decide, refused_of (by kernel_decide)⟩

/-- **A clock too short** for the eight steps of the checksum loop. -/
theorem tooth_pancake_weld_insufficient_clock_traps :
    Refused (arenaHeap (capRingArena 2#64 sampleCapRingMem sampleResps)) := refused_of (by kernel_decide)

/-- The same arena with clock `16` and the page's own words is a run of the program that ends well,
every load the page's, at the page `capRingPushStep` gives. -/
theorem capRing_honest_arena_runs :
    let heap := arenaHeap (capRingArena 16#64 sampleCapRingMem sampleResps)
    (weldRun capRingPort 8 capRingPushProg heap 0xCAFE#64 0x0F#64).1.ok = true ∧
    (checkRam 0#64 (weldPage capRingPort heap) (weldRun capRingPort 8 capRingPushProg heap 0xCAFE#64 0x0F#64).2).2 = true ∧
    weldPageAfter capRingPort 8 capRingPushProg heap 0xCAFE#64 0x0F#64 =
      (capRingPushStep 0xCAFE#64 0x0F#64 sampleCapRingMem).1 := by
  kernel_decide

/-- **A full ring, or no authorization.**
When the capability ring is full (`count = 8`) or unauthorized (`perm = 0`, `reqMask = 0x0F`),
`capRingPushProg` accepts cleanly under `mexec` with `ok = true`, sets `v0 = 0`, and leaves
every single cell of the 16-cell memory completely unchanged. -/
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
matches `capRingPushStep` bit-for-bit. -/
theorem capRingPush_honest_golden_matches_step :
    let mOut := mexec capRingLayout capRingPushProg true
      ⟨initVars 8 0xCAFE#64 0x0F#64, sampleCapRingMem, 16#64, true⟩
    let step := capRingPushStep 0xCAFE#64 0x0F#64 sampleCapRingMem
    mOut.ok = true ∧ mOut.mem = step.1 ∧ mOut.vars.getD 0 0 = step.2 ∧
    mOut.mem.getD 7 0 = 0xCAFE#64 ∧ mOut.mem.getD 3 0 = 0xCACD#64 := by
  decide

/-- **An unsafe page before the call.**
Unsafe initial states violating `CapRingSafe` — `head = 8` (`¬ head < 8`), `count = 9` (`¬ count ≤ 8`),
or a corrupted XOR checksum (`mem[3] ≠ capRingChecksum mem`) — unconditionally fail `mexec`
(`ok = false`). -/
theorem tooth_pancake_weld_unsafe_prestate_traps :
    let badHeadMem : List Word := sampleCapRingMem.set 0 8#64
    let badCountMem : List Word := sampleCapRingMem.set 1 9#64
    let badChkMem : List Word := sampleCapRingMem.set 3 0xDEAD#64
    (mexec capRingLayout capRingPushProg true ⟨initVars 8 0xCAFE#64 0x0F#64, badHeadMem, 16#64, true⟩).ok = false ∧
    (mexec capRingLayout capRingPushProg true ⟨initVars 8 0xCAFE#64 0x0F#64, badCountMem, 16#64, true⟩).ok = false ∧
    (mexec capRingLayout capRingPushProg true ⟨initVars 8 0xCAFE#64 0x0F#64, badChkMem, 16#64, true⟩).ok = false := by
  decide

#assert_std_axioms pageRoot_inj_on pancakeSettledRoot_inj_on busCommit48_inj_on crepSpecExprHashDirect_eq_exprHash
  wp_compileFExp wp_compileFStmt wp_storeImageW wp_ramEventsW wp_loadImageW pancakeWeldProg_wp
  pancake_semvm_bus_weld_sound pancakeCapRing_twistWf capRingPushStep_preserves_safety
  tooth_pancake_weld_forged_ram_load_rejected tooth_pancake_weld_insufficient_clock_traps capRing_honest_arena_runs
  tooth_pancake_weld_full_ring_refuses_mutation capRingPush_honest_golden_matches_step
  tooth_pancake_weld_unsafe_prestate_traps

end PanZk.Zkvm.PancakeSemVmWeld
