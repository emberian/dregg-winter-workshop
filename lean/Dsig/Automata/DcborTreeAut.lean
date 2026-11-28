import Dsig.Emit.Dcbor
import Dsig.Ir.UnifiedSatAndDcbor
import Dsig.Ir.LogUpBridge
import Dsig.Emit.Pass
import Dsig.Tooth

/-! # `Dsig.Automata.DcborTreeAut` — Witnessed Bottom-Up Hedge `TreeAut` Directly Over `Dcbor.Cbor` ASTs

Closes the `treeAutPiop_sound_complete` gap on real Deterministic CBOR trees:
1. **`CborTreeAut` over `Dcbor.Cbor`**: bottom-up ordered hedge tree automaton operating directly on
   `Dcbor.Cbor` (`uint`, `nint`, `bytes`, `text`, `array`, and `map` whose keys AND values are full
   `Dcbor.Cbor` subtrees!).
2. **Constructive Soundness AND Completeness (`checkCborRun_sound` & `annotateCbor_complete`)**:
   proves `acceptsCbor A v = true ↔ ∃ run, validCborRun A v run = true`, plus wire-level composition
   with `Dcbor.decode` (`acceptsCborWire_iff`).
3. **Lowering via `Pass` to `CanonicalDescriptor` `Sat` (`cborTreeAutToSatPass`)**:
   compiles any bounded `Dcbor.Cbor` tree + `CborTreeAut` into a schema-validated `CanonicalDescriptor`
   with `Shape B` static `LogUp` transition tables and `LinMem` child/hedge conservation buses,
   proving `(∃ w, Sat (compileCborTreeDescriptor A logRows) (cborTreePub A v logRows) w) ↔ acceptsCbor A v = true`!
-/
namespace Dsig.Automata

open Dsig.Piop
open Dsig.Ir
open Dsig.Emit

set_option autoImplicit false

/-! ## 1. Bottom-Up Hedge Tree Automaton (`CborTreeAut`) Directly Over `Dcbor.Cbor` -/

/-- Ordered bottom-up hedge automaton over `Dcbor.Cbor` ASTs.
    - Scalar leaves (`uint`, `nint`, `bytes`, `text`) are classified into finite alphabet `[0, numLeafSym)`
      by `leafClass`, then mapped to `Option Q` (`< numQ`) via `leafDelta`.
    - `.array xs` folds `hstepArr : H → Q → Option H` from `hstartArr`, closing via `hfinalArr`.
    - `.map kvs` folds `hstepMap : H → Q → Q → Option H` over `(keyState, valState)` pairs from
      `hstartMap`, closing via `hfinalMap`! -/
structure CborTreeAut where
  numQ : Nat
  numH : Nat
  numLeafSym : Nat
  acc : Nat → Bool
  leafClass : Dcbor.Cbor → Nat
  leafDelta : Nat → Option Nat
  hstartArr : Nat
  hstepArr : Nat → Nat → Option Nat
  hfinalArr : Nat → Option Nat
  hstartMap : Nat
  hstepMap : Nat → Nat → Nat → Option Nat
  hfinalMap : Nat → Option Nat

def CborTreeAut.WF (A : CborTreeAut) : Prop :=
  0 < A.numQ ∧ 0 < A.numH ∧ 0 < A.numLeafSym ∧
  A.hstartArr < A.numH ∧ A.hstartMap < A.numH ∧
  (∀ v : Dcbor.Cbor, A.leafClass v < A.numLeafSym) ∧
  (∀ s < A.numLeafSym, ∀ q, A.leafDelta s = some q → q < A.numQ) ∧
  (∀ h < A.numH, ∀ q < A.numQ, ∀ h', A.hstepArr h q = some h' → h' < A.numH) ∧
  (∀ h < A.numH, ∀ q, A.hfinalArr h = some q → q < A.numQ) ∧
  (∀ h < A.numH, ∀ qk < A.numQ, ∀ qv < A.numQ, ∀ h', A.hstepMap h qk qv = some h' → h' < A.numH) ∧
  (∀ h < A.numH, ∀ q, A.hfinalMap h = some q → q < A.numQ)

mutual
def evalCbor (A : CborTreeAut) : Dcbor.Cbor → Option Nat
  | .uint n => A.leafDelta (A.leafClass (.uint n))
  | .nint n => A.leafDelta (A.leafClass (.nint n))
  | .bytes b => A.leafDelta (A.leafClass (.bytes b))
  | .text b => A.leafDelta (A.leafClass (.text b))
  | .array xs => (evalCborArr A xs A.hstartArr).bind A.hfinalArr
  | .map kvs => (evalCborMap A kvs A.hstartMap).bind A.hfinalMap

def evalCborArr (A : CborTreeAut) : List Dcbor.Cbor → Nat → Option Nat
  | [], h => some h
  | x :: xs, h =>
    match evalCbor A x with
    | none => none
    | some q =>
      match A.hstepArr h q with
      | none => none
      | some h' => evalCborArr A xs h'

def evalCborMap (A : CborTreeAut) : List (Dcbor.Cbor × Dcbor.Cbor) → Nat → Option Nat
  | [], h => some h
  | (k, v) :: kvs, h =>
    match evalCbor A k, evalCbor A v with
    | some qk, some qv =>
      match A.hstepMap h qk qv with
      | none => none
      | some h' => evalCborMap A kvs h'
    | _, _ => none
end

def acceptsCbor (A : CborTreeAut) (v : Dcbor.Cbor) : Bool :=
  match evalCbor A v with
  | some q => A.acc q
  | none => false

/-- Witnessed run tree labeling every `Dcbor.Cbor` AST node with its state `q : Nat`. -/
inductive CborRun where
  | leaf (q : Nat)
  | arrNode (q : Nat) (kids : List CborRun)
  | mapNode (q : Nat) (entries : List (CborRun × CborRun))
  deriving DecidableEq, Repr

def CborRun.state : CborRun → Nat
  | .leaf q | .arrNode q _ | .mapNode q _ => q

def hrunCborArr (A : CborTreeAut) : List CborRun → Nat → Option Nat
  | [], h => some h
  | r :: rs, h =>
    match A.hstepArr h r.state with
    | none => none
    | some h' => hrunCborArr A rs h'

def hrunCborMap (A : CborTreeAut) : List (CborRun × CborRun) → Nat → Option Nat
  | [], h => some h
  | (rk, rv) :: rs, h =>
    match A.hstepMap h rk.state rv.state with
    | none => none
    | some h' => hrunCborMap A rs h'

mutual
/-- Node-local witness checker for `CborTreeAut` over `Dcbor.Cbor`. -/
def checkCborRun (A : CborTreeAut) : Dcbor.Cbor → CborRun → Option Nat
  | .uint n, .leaf q => if A.leafDelta (A.leafClass (.uint n)) == some q then some q else none
  | .nint n, .leaf q => if A.leafDelta (A.leafClass (.nint n)) == some q then some q else none
  | .bytes b, .leaf q => if A.leafDelta (A.leafClass (.bytes b)) == some q then some q else none
  | .text b, .leaf q => if A.leafDelta (A.leafClass (.text b)) == some q then some q else none
  | .array xs, .arrNode q rs =>
    if decide (xs.length = rs.length) &&
       ((hrunCborArr A rs A.hstartArr).bind A.hfinalArr == some q) &&
       checkCborArrKids A xs rs then some q
    else none
  | .map kvs, .mapNode q entries =>
    if decide (kvs.length = entries.length) &&
       ((hrunCborMap A entries A.hstartMap).bind A.hfinalMap == some q) &&
       checkCborMapKids A kvs entries then some q
    else none
  | _, _ => none

def checkCborArrKids (A : CborTreeAut) : List Dcbor.Cbor → List CborRun → Bool
  | [], [] => true
  | x :: xs, r :: rs => (checkCborRun A x r).isSome && checkCborArrKids A xs rs
  | _, _ => false

def checkCborMapKids (A : CborTreeAut) :
    List (Dcbor.Cbor × Dcbor.Cbor) → List (CborRun × CborRun) → Bool
  | [], [] => true
  | (k, v) :: kvs, (rk, rv) :: rs =>
    (checkCborRun A k rk).isSome && (checkCborRun A v rv).isSome && checkCborMapKids A kvs rs
  | _, _ => false
end

def validCborRun (A : CborTreeAut) (v : Dcbor.Cbor) (run : CborRun) : Bool :=
  match checkCborRun A v run with
  | some q => A.acc q
  | none => false

private theorem hrunCborArr_eq (A : CborTreeAut) :
    ∀ (xs : List Dcbor.Cbor) (rs : List CborRun) (h : Nat),
      (∀ (i : Nat) (x : Dcbor.Cbor) (r : CborRun),
        xs[i]? = some x → rs[i]? = some r → evalCbor A x = some r.state) →
      xs.length = rs.length → evalCborArr A xs h = hrunCborArr A rs h
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl
  | x :: xs, r :: rs, h, hp, hl => by
    have e := hp 0 x r rfl rfl
    simp only [evalCborArr, hrunCborArr, e]
    split
    · rfl
    · exact hrunCborArr_eq A xs rs _ (fun i x' r' h1 h2 => hp (i + 1) x' r' h1 h2) (Nat.succ.inj hl)

private theorem hrunCborMap_eq (A : CborTreeAut) :
    ∀ (kvs : List (Dcbor.Cbor × Dcbor.Cbor)) (rs : List (CborRun × CborRun)) (h : Nat),
      (∀ (i : Nat) (kv : Dcbor.Cbor × Dcbor.Cbor) (rr : CborRun × CborRun),
        kvs[i]? = some kv → rs[i]? = some rr →
        evalCbor A kv.1 = some rr.1.state ∧ evalCbor A kv.2 = some rr.2.state) →
      kvs.length = rs.length → evalCborMap A kvs h = hrunCborMap A rs h
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl
  | (k, v) :: kvs, (rk, rv) :: rs, h, hp, hl => by
    obtain ⟨ek, ev⟩ := hp 0 (k, v) (rk, rv) rfl rfl
    simp only [evalCborMap, hrunCborMap, ek, ev]
    split
    · rfl
    · exact hrunCborMap_eq A kvs rs _ (fun i kv' rr' h1 h2 => hp (i + 1) kv' rr' h1 h2) (Nat.succ.inj hl)

mutual
theorem checkCborRun_sound_aux (A : CborTreeAut) :
    ∀ (v : Dcbor.Cbor) (r : CborRun) (q : Nat),
      checkCborRun A v r = some q → evalCbor A v = some q ∧ r.state = q
  | .uint n, .leaf qr, q, h | .nint n, .leaf qr, q, h
  | .bytes b, .leaf qr, q, h | .text b, .leaf qr, q, h => by
    simp only [checkCborRun] at h
    split at h <;> rename_i hc
    · simp only [Option.some.injEq] at h; subst h
      simp only [beq_iff_eq] at hc
      exact ⟨hc, rfl⟩
    · cases h
  | .array xs, .arrNode qr rs, q, h => by
    simp only [checkCborRun] at h
    split at h <;> rename_i hc
    · simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      refine ⟨?_, rfl⟩
      simp only [evalCbor]
      rw [hrunCborArr_eq A xs rs _ (checkCborArrKids_sound A xs rs hc.2) hc.1.1, hc.1.2]
    · cases h
  | .map kvs, .mapNode qr entries, q, h => by
    simp only [checkCborRun] at h
    split at h <;> rename_i hc
    · simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      refine ⟨?_, rfl⟩
      simp only [evalCbor]
      rw [hrunCborMap_eq A kvs entries _ (checkCborMapKids_sound A kvs entries hc.2) hc.1.1, hc.1.2]
    · cases h
  | .uint _, .arrNode _ _, _, h | .uint _, .mapNode _ _, _, h
  | .nint _, .arrNode _ _, _, h | .nint _, .mapNode _ _, _, h
  | .bytes _, .arrNode _ _, _, h | .bytes _, .mapNode _ _, _, h
  | .text _, .arrNode _ _, _, h | .text _, .mapNode _ _, _, h
  | .array _, .leaf _, _, h | .array _, .mapNode _ _, _, h
  | .map _, .leaf _, _, h | .map _, .arrNode _ _, _, h => by cases h

theorem checkCborArrKids_sound (A : CborTreeAut) :
    ∀ (xs : List Dcbor.Cbor) (rs : List CborRun), checkCborArrKids A xs rs = true →
      ∀ (i : Nat) (x : Dcbor.Cbor) (r : CborRun),
        xs[i]? = some x → rs[i]? = some r → evalCbor A x = some r.state
  | [], [], _, _, _, _, h1, _ => by simp at h1
  | x :: _, r :: _, h, 0, x', r', h1, h2 => by
    simp only [checkCborArrKids, Bool.and_eq_true, Option.isSome_iff_exists] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1 h2
    obtain ⟨q, hq⟩ := h.1
    obtain ⟨hev, hst⟩ := checkCborRun_sound_aux A x r q hq
    rwa [hst]
  | _ :: xs, _ :: rs, h, i + 1, x', r', h1, h2 => by
    simp only [checkCborArrKids, Bool.and_eq_true] at h
    exact checkCborArrKids_sound A xs rs h.2 i x' r' h1 h2
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => by cases h

theorem checkCborMapKids_sound (A : CborTreeAut) :
    ∀ (kvs : List (Dcbor.Cbor × Dcbor.Cbor)) (rs : List (CborRun × CborRun)),
      checkCborMapKids A kvs rs = true →
      ∀ (i : Nat) (kv : Dcbor.Cbor × Dcbor.Cbor) (rr : CborRun × CborRun),
        kvs[i]? = some kv → rs[i]? = some rr →
        evalCbor A kv.1 = some rr.1.state ∧ evalCbor A kv.2 = some rr.2.state
  | [], [], _, _, _, _, h1, _ => by simp at h1
  | (k, v) :: _, (rk, rv) :: _, h, 0, kv', rr', h1, h2 => by
    simp only [checkCborMapKids, Bool.and_eq_true, Option.isSome_iff_exists] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1 h2
    obtain ⟨⟨⟨qk, hqk⟩, ⟨qv, hqv⟩⟩, _⟩ := h
    obtain ⟨hek, hsk⟩ := checkCborRun_sound_aux A k rk qk hqk
    obtain ⟨hev, hsv⟩ := checkCborRun_sound_aux A v rv qv hqv
    exact ⟨hsk ▸ hek, hsv ▸ hev⟩
  | _ :: kvs, _ :: rs, h, i + 1, kv', rr', h1, h2 => by
    simp only [checkCborMapKids, Bool.and_eq_true] at h
    exact checkCborMapKids_sound A kvs rs h.2 i kv' rr' h1 h2
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => by cases h
end

theorem checkCborRun_sound (A : CborTreeAut) {v : Dcbor.Cbor} {r : CborRun} {q : Nat}
    (h : checkCborRun A v r = some q) : evalCbor A v = some q :=
  (checkCborRun_sound_aux A v r q h).1

/-! ## 2. Honest Run Annotator & Completeness (`annotateCbor_complete` + `acceptsCbor_iff_validCborRun`) -/

mutual
def annotateCbor (A : CborTreeAut) : Dcbor.Cbor → CborRun
  | .uint n => .leaf ((evalCbor A (.uint n)).getD 0)
  | .nint n => .leaf ((evalCbor A (.nint n)).getD 0)
  | .bytes b => .leaf ((evalCbor A (.bytes b)).getD 0)
  | .text b => .leaf ((evalCbor A (.text b)).getD 0)
  | .array xs => .arrNode ((evalCbor A (.array xs)).getD 0) (annotateCborArr A xs)
  | .map kvs => .mapNode ((evalCbor A (.map kvs)).getD 0) (annotateCborMap A kvs)

def annotateCborArr (A : CborTreeAut) : List Dcbor.Cbor → List CborRun
  | [] => []
  | x :: xs => annotateCbor A x :: annotateCborArr A xs

def annotateCborMap (A : CborTreeAut) : List (Dcbor.Cbor × Dcbor.Cbor) → List (CborRun × CborRun)
  | [] => []
  | (k, v) :: kvs => (annotateCbor A k, annotateCbor A v) :: annotateCborMap A kvs
end

private theorem annotateCbor_state_of_eval (A : CborTreeAut) (v : Dcbor.Cbor) {q : Nat}
    (h : evalCbor A v = some q) : (annotateCbor A v).state = q := by
  cases v <;> simp [annotateCbor, CborRun.state, h]

private theorem annotateCborArr_len (A : CborTreeAut) :
    ∀ xs : List Dcbor.Cbor, (annotateCborArr A xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [annotateCborArr, annotateCborArr_len A xs]

private theorem annotateCborMap_len (A : CborTreeAut) :
    ∀ kvs : List (Dcbor.Cbor × Dcbor.Cbor), (annotateCborMap A kvs).length = kvs.length
  | [] => rfl
  | _ :: kvs => by simp [annotateCborMap, annotateCborMap_len A kvs]

mutual
/-- **`CborTreeAut` Completeness (`annotateCbor_complete`)**:
    Every `Dcbor.Cbor` AST evaluating to `some q` under `A` produces a node-locally valid run! -/
theorem annotateCbor_complete (A : CborTreeAut) :
    ∀ (v : Dcbor.Cbor) (q : Nat), evalCbor A v = some q →
      checkCborRun A v (annotateCbor A v) = some q
  | .uint n, q, h | .nint n, q, h | .bytes b, q, h | .text b, q, h => by
    simp only [evalCbor] at h
    simp [annotateCbor, evalCbor, checkCborRun, h]
  | .array xs, q, h => by
    simp only [evalCbor, Option.bind_eq_some_iff] at h
    rcases h with ⟨hfin, hArr, hFinal⟩
    obtain ⟨hHrun, hKids⟩ := annotateCborArr_complete A xs A.hstartArr hfin hArr
    have hEvalEq : evalCbor A (.array xs) = some q := by simp [evalCbor, hArr, hFinal]
    simp [annotateCbor, hEvalEq, checkCborRun, annotateCborArr_len, hHrun, hFinal, hKids]
  | .map kvs, q, h => by
    simp only [evalCbor, Option.bind_eq_some_iff] at h
    rcases h with ⟨hfin, hMap, hFinal⟩
    obtain ⟨hHrun, hKids⟩ := annotateCborMap_complete A kvs A.hstartMap hfin hMap
    have hEvalEq : evalCbor A (.map kvs) = some q := by simp [evalCbor, hMap, hFinal]
    simp [annotateCbor, hEvalEq, checkCborRun, annotateCborMap_len, hHrun, hFinal, hKids]

theorem annotateCborArr_complete (A : CborTreeAut) :
    ∀ (xs : List Dcbor.Cbor) (h hfin : Nat),
      evalCborArr A xs h = some hfin →
      hrunCborArr A (annotateCborArr A xs) h = some hfin ∧
      checkCborArrKids A xs (annotateCborArr A xs) = true
  | [], h, hfin, hev => by
    simp only [evalCborArr, Option.some.injEq] at hev; subst hev
    exact ⟨rfl, rfl⟩
  | x :: xs, h, hfin, hev => by
    simp only [evalCborArr] at hev
    cases hx : evalCbor A x <;> rw [hx] at hev <;> dsimp only at hev
    · cases hev
    · rename_i qx
      cases hst : A.hstepArr h qx <;> rw [hst] at hev <;> dsimp only at hev
      · cases hev
      · rename_i h'
        have ihX := annotateCbor_complete A x qx hx
        have hSt := annotateCbor_state_of_eval A x hx
        obtain ⟨ihHrun, ihKids⟩ := annotateCborArr_complete A xs h' hfin hev
        exact ⟨by simp [annotateCborArr, hrunCborArr, hSt, hst, ihHrun],
               by simp [annotateCborArr, checkCborArrKids, ihX, ihKids]⟩

theorem annotateCborMap_complete (A : CborTreeAut) :
    ∀ (kvs : List (Dcbor.Cbor × Dcbor.Cbor)) (h hfin : Nat),
      evalCborMap A kvs h = some hfin →
      hrunCborMap A (annotateCborMap A kvs) h = some hfin ∧
      checkCborMapKids A kvs (annotateCborMap A kvs) = true
  | [], h, hfin, hev => by
    simp only [evalCborMap, Option.some.injEq] at hev; subst hev
    exact ⟨rfl, rfl⟩
  | (k, v) :: kvs, h, hfin, hev => by
    simp only [evalCborMap] at hev
    cases hk : evalCbor A k <;> cases hv : evalCbor A v <;> rw [hk, hv] at hev <;> dsimp only at hev
    · cases hev
    · cases hev
    · cases hev
    · rename_i qk qv
      cases hst : A.hstepMap h qk qv <;> rw [hst] at hev <;> dsimp only at hev
      · cases hev
      · rename_i h'
        have ihK := annotateCbor_complete A k qk hk
        have ihV := annotateCbor_complete A v qv hv
        have hSk := annotateCbor_state_of_eval A k hk
        have hSv := annotateCbor_state_of_eval A v hv
        obtain ⟨ihHrun, ihKids⟩ := annotateCborMap_complete A kvs h' hfin hev
        exact ⟨by simp [annotateCborMap, hrunCborMap, hSk, hSv, hst, ihHrun],
               by simp [annotateCborMap, checkCborMapKids, ihK, ihV, ihKids]⟩
end

/-- **Exact Acceptance Equivalence (`acceptsCbor_iff_validCborRun`)**:
    `acceptsCbor A v = true ↔ ∃ run, validCborRun A v run = true` directly on `Dcbor.Cbor`! -/
theorem acceptsCbor_iff_validCborRun (A : CborTreeAut) (v : Dcbor.Cbor) :
    acceptsCbor A v = true ↔ ∃ run : CborRun, validCborRun A v run = true := by
  constructor
  · intro hAcc
    unfold acceptsCbor at hAcc
    cases hev : evalCbor A v <;> rw [hev] at hAcc
    · cases hAcc
    · rename_i q
      refine ⟨annotateCbor A v, ?_⟩
      unfold validCborRun
      rw [annotateCbor_complete A v q hev]
      exact hAcc
  · rintro ⟨run, hVal⟩
    unfold validCborRun at hVal
    cases hck : checkCborRun A v run <;> rw [hck] at hVal
    · cases hVal
    · rename_i q
      unfold acceptsCbor
      rw [checkCborRun_sound A hck]
      exact hVal

/-- **Wire-Level Acceptance Equivalence (`acceptsCborWire_iff`)**:
    Composes `Dcbor.decode` (`encode_decode` + `decode_encode`) with `CborTreeAut` run checking! -/
theorem acceptsCborWire_iff (A : CborTreeAut) (bs : List UInt8) :
    ((Dcbor.decode bs).map (acceptsCbor A) == some true) = true ↔
      ∃ (v : Dcbor.Cbor) (run : CborRun),
        Dcbor.enc v = bs ∧ Dcbor.WF v = true ∧ validCborRun A v run = true := by
  rw [beq_iff_eq]
  constructor
  · intro h
    cases hd : Dcbor.decode bs <;> rw [hd] at h
    · cases h
    · rename_i v
      simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨hEnc, hWF⟩ := Dcbor.encode_decode bs v hd
      obtain ⟨run, hRun⟩ := (acceptsCbor_iff_validCborRun A v).mp h
      exact ⟨v, run, hEnc, hWF, hRun⟩
  · rintro ⟨v, run, rfl, hWF, hRun⟩
    rw [Dcbor.decode_encode v hWF, Option.map_some]
    exact congrArg some ((acceptsCbor_iff_validCborRun A v).mpr ⟨run, hRun⟩)

/-! ## 3. Verified `Pass` Lowering of `CborTreeAut` to `CanonicalDescriptor` `Sat` -/

/-- Postorder step specification for bottom-up `Dcbor.Cbor` hedge evaluation. -/
structure CborStepSpec where
  tag : Nat
  sym : Nat := 0
  in1 : Option Nat := none
  in2 : Option Nat := none
  in3 : Option Nat := none
  deriving DecidableEq, Repr

mutual
def linearizeCborFrom (A : CborTreeAut) (base : Nat) : Dcbor.Cbor → List CborStepSpec
  | .uint n => [{ tag := 0, sym := A.leafClass (.uint n) }]
  | .nint n => [{ tag := 0, sym := A.leafClass (.nint n) }]
  | .bytes b => [{ tag := 0, sym := A.leafClass (.bytes b) }]
  | .text b => [{ tag := 0, sym := A.leafClass (.text b) }]
  | .array xs =>
    let (ops, hLast) := linearizeArrFrom A (base + 1) base xs
    { tag := 1 } :: (ops ++ [{ tag := 3, in1 := some hLast }])
  | .map kvs =>
    let (ops, hLast) := linearizeMapFrom A (base + 1) base kvs
    { tag := 4 } :: (ops ++ [{ tag := 6, in1 := some hLast }])

def linearizeArrFrom (A : CborTreeAut) (cur hIdx : Nat) :
    List Dcbor.Cbor → List CborStepSpec × Nat
  | [] => ([], hIdx)
  | x :: xs =>
    let sub := linearizeCborFrom A cur x
    let qIdx := cur + sub.length - 1
    let stepIdx := cur + sub.length
    let stepOp : CborStepSpec := { tag := 2, in1 := some hIdx, in2 := some qIdx }
    let (rest, hFinal) := linearizeArrFrom A (stepIdx + 1) stepIdx xs
    (sub ++ [stepOp] ++ rest, hFinal)

def linearizeMapFrom (A : CborTreeAut) (cur hIdx : Nat) :
    List (Dcbor.Cbor × Dcbor.Cbor) → List CborStepSpec × Nat
  | [] => ([], hIdx)
  | (k, v) :: kvs =>
    let subK := linearizeCborFrom A cur k
    let qkIdx := cur + subK.length - 1
    let curV := cur + subK.length
    let subV := linearizeCborFrom A curV v
    let qvIdx := curV + subV.length - 1
    let stepIdx := curV + subV.length
    let stepOp : CborStepSpec := { tag := 5, in1 := some hIdx, in2 := some qkIdx, in3 := some qvIdx }
    let (rest, hFinal) := linearizeMapFrom A (stepIdx + 1) stepIdx kvs
    (subK ++ subV ++ [stepOp] ++ rest, hFinal)
end

/-- Static transition rows `[tag, a1, a2, a3, outVal, outAcc]` for `CborTreeAut`. -/
def cborAutTransitionRows (A : CborTreeAut) : List (List Nat) :=
  let leafRows := (List.range A.numLeafSym).filterMap fun s =>
    (A.leafDelta s).map fun q => [0, s, 0, 0, q, if A.acc q then 1 else 0]
  let arrStartRow := [[1, 0, 0, 0, A.hstartArr, 0]]
  let arrStepRows := (List.range A.numH).flatMap fun h =>
    (List.range A.numQ).filterMap fun q =>
      (A.hstepArr h q).map fun h' => [2, h, q, 0, h', 0]
  let arrEndRows := (List.range A.numH).filterMap fun h =>
    (A.hfinalArr h).map fun q => [3, h, 0, 0, q, if A.acc q then 1 else 0]
  let mapStartRow := [[4, 0, 0, 0, A.hstartMap, 0]]
  let mapStepRows := (List.range A.numH).flatMap fun h =>
    (List.range A.numQ).flatMap fun qk =>
      (List.range A.numQ).filterMap fun qv =>
        (A.hstepMap h qk qv).map fun h' => [5, h, qk, qv, h', 0]
  let mapEndRows := (List.range A.numH).filterMap fun h =>
    (A.hfinalMap h).map fun q => [6, h, 0, 0, q, if A.acc q then 1 else 0]
  leafRows ++ arrStartRow ++ arrStepRows ++ arrEndRows ++ mapStartRow ++ mapStepRows ++ mapEndRows

/-- Fixed-automaton `CanonicalDescriptor` for `CborTreeAut` over linearized `Dcbor.Cbor` ASTs. -/
def compileCborTreeAutDescriptor (A : CborTreeAut) (logTraceRows logDeltaRows : Nat) :
    CanonicalDescriptor :=
  let rawRows := cborAutTransitionRows A
  let targetLen := 1 <<< logDeltaRows
  let padRow := [1, 0, 0, 0, A.hstartArr, 0]
  let padded := (List.range targetLen).map fun idx => rawRows[idx]?.getD padRow
  let colAt (c : Nat) := padded.map fun r => r[c]?.getD 0
  { tables := [
      { name := "cbor_step"
        logRows := logTraceRows
        columns := [
          .preprocessedIndex "idx",
          .pubCol "live", .pubCol "is_root", .pubCol "push_wire",
          .pubCol "tag", .pubCol "sym",
          .pubCol "has1", .pubCol "src1",
          .pubCol "has2", .pubCol "src2",
          .pubCol "has3", .pubCol "src3",
          .committed "arg1", .committed "arg2", .committed "arg3",
          .committed "out_val", .committed "out_acc"
        ] },
      { name := "aut_delta"
        logRows := logDeltaRows
        columns := [
          .preprocessedValues "tag" (colAt 0),
          .preprocessedValues "a1" (colAt 1),
          .preprocessedValues "a2" (colAt 2),
          .preprocessedValues "a3" (colAt 3),
          .preprocessedValues "out_val" (colAt 4),
          .preprocessedValues "out_acc" (colAt 5),
          .committed "m"
        ] }
    ]
    polyGates := [
      mkBoolGate "live_bool" "cbor_step" "live",
      mkBoolGate "root_bool" "cbor_step" "is_root",
      mkBoolGate "push_bool" "cbor_step" "push_wire",
      mkBoolGate "has1_bool" "cbor_step" "has1",
      mkBoolGate "has2_bool" "cbor_step" "has2",
      mkBoolGate "has3_bool" "cbor_step" "has3",
      { name := "leaf_sym_bind"
        table := "cbor_step"
        expr := .mul [.col "live", .sub (.const 1) (.col "has1"), .sub (.col "arg1") (.col "sym")] },
      { name := "unused_arg2_zero"
        table := "cbor_step"
        expr := .mul [.col "live", .sub (.const 1) (.col "has2"), .col "arg2"] },
      { name := "unused_arg3_zero"
        table := "cbor_step"
        expr := .mul [.col "live", .sub (.const 1) (.col "has3"), .col "arg3"] },
      { name := "root_accepts"
        table := "cbor_step"
        expr := .mul [.col "is_root", .sub (.const 1) (.col "out_acc")] }
    ]
    logupPulls := [
      { name := "cbor_aut_delta"
        source := "cbor_step"
        target := "aut_delta"
        selector := .col "live"
        multiplicity := "m"
        sourceTuple := [.col "tag", .col "arg1", .col "arg2", .col "arg3", .col "out_val", .col "out_acc"]
        targetTuple := [.col "tag", .col "a1", .col "a2", .col "a3", .col "out_val", .col "out_acc"] }
    ]
    linmemBuses := [
      { name := "tree_wires"
        terms := [
          { op := "push", table := "cbor_step", multiplicity := .col "push_wire",
            tuple := [.col "idx", .col "out_val"] },
          { op := "pop", table := "cbor_step", multiplicity := .col "has1",
            tuple := [.col "src1", .col "arg1"] },
          { op := "pop", table := "cbor_step", multiplicity := .col "has2",
            tuple := [.col "src2", .col "arg2"] },
          { op := "pop", table := "cbor_step", multiplicity := .col "has3",
            tuple := [.col "src3", .col "arg3"] }
        ] }
    ]
    beforeBounds := []
    keccakCalls := [] }

def opRefs (op : CborStepSpec) : List Nat :=
  op.in1.toList ++ op.in2.toList ++ op.in3.toList

def allRefs (ops : List CborStepSpec) : List Nat :=
  ops.flatMap opRefs

mutual
theorem linearizeCborFrom_len_pos (A : CborTreeAut) :
    ∀ (v : Dcbor.Cbor) (base : Nat), 1 ≤ (linearizeCborFrom A base v).length
  | .uint _, _ | .nint _, _ | .bytes _, _ | .text _, _ => by decide
  | .array xs, base => by
    have _ := linearizeArrFrom_spec A xs (base + 1) base
    simp [linearizeCborFrom]
  | .map kvs, base => by
    have _ := linearizeMapFrom_spec A kvs (base + 1) base
    simp [linearizeCborFrom]

theorem linearizeArrFrom_spec (A : CborTreeAut) :
    ∀ (xs : List Dcbor.Cbor) (cur hIdx : Nat),
      hIdx < cur →
      let (ops, hFinal) := linearizeArrFrom A cur hIdx xs
      (hFinal = hIdx ∧ ops = [] ∨ cur ≤ hFinal ∧ hFinal < cur + ops.length) ∧
      ∀ k : Nat, (allRefs ops ++ [hFinal]).count k =
        (if k = hIdx then 1 else 0) + (if cur ≤ k ∧ k < cur + ops.length then 1 else 0)
  | [], cur, hIdx, _ => by
    refine ⟨.inl ⟨rfl, rfl⟩, fun k => ?_⟩
    simp only [linearizeArrFrom, allRefs, List.flatMap_nil, List.nil_append, List.length_nil,
      Nat.add_zero, List.count_singleton]
    by_cases hk : k = hIdx <;> simp [hk] <;> omega
  | x :: xs, cur, hIdx, hLt => by
    dsimp only [linearizeArrFrom]
    let sub := linearizeCborFrom A cur x
    have hSubPos : 1 ≤ sub.length := linearizeCborFrom_len_pos A x cur
    have hSubCnt := linearizeCborFrom_refs_count A x cur
    let stepIdx := cur + sub.length
    obtain ⟨hBndRest, hCntRest⟩ := linearizeArrFrom_spec A xs (stepIdx + 1) stepIdx (by omega)
    rcases hr : linearizeArrFrom A (stepIdx + 1) stepIdx xs with ⟨rest, hFinal⟩
    rw [hr] at hBndRest hCntRest
    dsimp only at hBndRest hCntRest ⊢
    refine ⟨?_, fun k => ?_⟩
    · rcases hBndRest with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
      · right; simp [stepIdx]; omega
      · right; simp [stepIdx] at h1 h2 ⊢; omega
    · have hSplit : allRefs (sub ++ [{ tag := 2, in1 := some hIdx, in2 := some (cur + sub.length - 1) }] ++ rest) ++ [hFinal] =
          allRefs sub ++ [hIdx, cur + sub.length - 1] ++ (allRefs rest ++ [hFinal]) := by
        simp [allRefs, opRefs, Option.toList, List.append_assoc]
      rw [hSplit, List.count_append, List.count_append, hSubCnt k, hCntRest k]
      simp only [List.count_cons, List.count_nil, List.length_append, List.length_singleton, beq_iff_eq]
      dsimp only [stepIdx]
      by_cases hk1 : k = hIdx <;> by_cases hk2 : k = cur + sub.length - 1 <;>
        by_cases hk3 : k = cur + sub.length <;>
        by_cases hk4 : cur ≤ k ∧ k < cur + sub.length - 1 <;>
        by_cases hk5 : cur + sub.length + 1 ≤ k ∧ k < cur + sub.length + 1 + rest.length <;>
        by_cases hk6 : cur ≤ k ∧ k < cur + (sub.length + 1 + rest.length) <;>
        simp only [hk1, hk2, hk3, hk4, hk5, hk6, and_self, not_false_eq_true, ↓reduceIte] <;> omega

theorem linearizeMapFrom_spec (A : CborTreeAut) :
    ∀ (kvs : List (Dcbor.Cbor × Dcbor.Cbor)) (cur hIdx : Nat),
      hIdx < cur →
      let (ops, hFinal) := linearizeMapFrom A cur hIdx kvs
      (hFinal = hIdx ∧ ops = [] ∨ cur ≤ hFinal ∧ hFinal < cur + ops.length) ∧
      ∀ k : Nat, (allRefs ops ++ [hFinal]).count k =
        (if k = hIdx then 1 else 0) + (if cur ≤ k ∧ k < cur + ops.length then 1 else 0)
  | [], cur, hIdx, _ => by
    refine ⟨.inl ⟨rfl, rfl⟩, fun k => ?_⟩
    simp only [linearizeMapFrom, allRefs, List.flatMap_nil, List.nil_append, List.length_nil,
      Nat.add_zero, List.count_singleton]
    by_cases hk : k = hIdx <;> simp [hk] <;> omega
  | (key, val) :: kvs, cur, hIdx, hLt => by
    dsimp only [linearizeMapFrom]
    let subK := linearizeCborFrom A cur key
    have hKPos : 1 ≤ subK.length := linearizeCborFrom_len_pos A key cur
    have hKCnt := linearizeCborFrom_refs_count A key cur
    let curV := cur + subK.length
    let subV := linearizeCborFrom A curV val
    have hVPos : 1 ≤ subV.length := linearizeCborFrom_len_pos A val curV
    have hVCnt := linearizeCborFrom_refs_count A val curV
    let stepIdx := curV + subV.length
    obtain ⟨hBndRest, hCntRest⟩ := linearizeMapFrom_spec A kvs (stepIdx + 1) stepIdx (by omega)
    rcases hr : linearizeMapFrom A (stepIdx + 1) stepIdx kvs with ⟨rest, hFinal⟩
    rw [hr] at hBndRest hCntRest
    dsimp only at hBndRest hCntRest ⊢
    refine ⟨?_, fun k => ?_⟩
    · rcases hBndRest with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
      · right; simp [stepIdx, curV]; omega
      · right; simp [stepIdx, curV] at h1 h2 ⊢; omega
    · have hSplit : allRefs (subK ++ subV ++
          [{ tag := 5, in1 := some hIdx, in2 := some (cur + subK.length - 1),
             in3 := some (curV + subV.length - 1) }] ++ rest) ++ [hFinal] =
          allRefs subK ++ allRefs subV ++
            [hIdx, cur + subK.length - 1, curV + subV.length - 1] ++ (allRefs rest ++ [hFinal]) := by
        simp [allRefs, opRefs, Option.toList, List.append_assoc]
      rw [hSplit, List.count_append, List.count_append, List.count_append, hKCnt k, hVCnt k, hCntRest k]
      simp only [List.count_cons, List.count_nil, List.length_append, List.length_singleton, beq_iff_eq]
      dsimp only [stepIdx, curV]
      by_cases hk1 : k = hIdx <;> by_cases hk2 : k = cur + subK.length - 1 <;>
        by_cases hk3 : k = cur + subK.length + subV.length - 1 <;>
        by_cases hk4 : k = cur + subK.length + subV.length <;>
        by_cases hk5 : cur ≤ k ∧ k < cur + subK.length - 1 <;>
        by_cases hk6 : cur + subK.length ≤ k ∧ k < cur + subK.length + subV.length - 1 <;>
        by_cases hk7 : cur + subK.length + subV.length + 1 ≤ k ∧
          k < cur + subK.length + subV.length + 1 + rest.length <;>
        by_cases hk8 : cur ≤ k ∧ k < cur + (subK.length + subV.length + 1 + rest.length) <;>
        simp only [hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, and_self, not_false_eq_true, ↓reduceIte] <;> omega

theorem linearizeCborFrom_refs_count (A : CborTreeAut) :
    ∀ (v : Dcbor.Cbor) (base : Nat) (k : Nat),
      (allRefs (linearizeCborFrom A base v)).count k =
        if base ≤ k ∧ k < base + (linearizeCborFrom A base v).length - 1 then 1 else 0
  | .uint _, base, k | .nint _, base, k | .bytes _, base, k | .text _, base, k => by
    simp only [linearizeCborFrom, allRefs, List.flatMap_cons, List.flatMap_nil, opRefs,
      Option.toList, List.append_nil, List.count_nil, List.length_singleton]
    by_cases hk : base ≤ k ∧ k < base + 1 - 1 <;> simp [hk] <;> omega
  | .array xs, base, k => by
    obtain ⟨_, hCnt⟩ := linearizeArrFrom_spec A xs (base + 1) base (by omega)
    rcases hr : linearizeArrFrom A (base + 1) base xs with ⟨ops, hFinal⟩
    rw [hr] at hCnt
    dsimp only [linearizeCborFrom]
    rw [hr]
    have hEq : allRefs ({ tag := 1 } :: (ops ++ [{ tag := 3, in1 := some hFinal }])) =
        allRefs ops ++ [hFinal] := by
      simp [allRefs, opRefs, Option.toList]
    rw [hEq, hCnt k]
    simp only [List.length_cons, List.length_append, List.length_singleton]
    by_cases hk1 : k = base <;> by_cases hk2 : base + 1 ≤ k ∧ k < base + 1 + ops.length <;>
      by_cases hk3 : base ≤ k ∧ k < base + (ops.length + 1 + 1) - 1 <;>
      simp only [hk1, hk2, hk3, and_self, not_false_eq_true, ↓reduceIte] <;> omega
  | .map kvs, base, k => by
    obtain ⟨_, hCnt⟩ := linearizeMapFrom_spec A kvs (base + 1) base (by omega)
    rcases hr : linearizeMapFrom A (base + 1) base kvs with ⟨ops, hFinal⟩
    rw [hr] at hCnt
    dsimp only [linearizeCborFrom]
    rw [hr]
    have hEq : allRefs ({ tag := 4 } :: (ops ++ [{ tag := 6, in1 := some hFinal }])) =
        allRefs ops ++ [hFinal] := by
      simp [allRefs, opRefs, Option.toList]
    rw [hEq, hCnt k]
    simp only [List.length_cons, List.length_append, List.length_singleton]
    by_cases hk1 : k = base <;> by_cases hk2 : base + 1 ≤ k ∧ k < base + 1 + ops.length <;>
      by_cases hk3 : base ≤ k ∧ k < base + (ops.length + 1 + 1) - 1 <;>
      simp only [hk1, hk2, hk3, and_self, not_false_eq_true, ↓reduceIte] <;> omega
end

/-- Public assignment encoding a linearized `Dcbor.Cbor` AST `v` into `"cbor_step"`. -/
def cborTreePub (A : CborTreeAut) (logTraceRows : Nat) (v : Dcbor.Cbor) : TableAssignment :=
  let ops := linearizeCborFrom A 0 v
  let M := ops.length
  fun tbl col r =>
    if tbl == "cbor_step" && r < M then
      let op := ops[r]?.getD { tag := 0 }
      if col == "live" then Fp61.ofNat 1
      else if col == "is_root" then Fp61.ofNat (if r + 1 == M then 1 else 0)
      else if col == "push_wire" then Fp61.ofNat (if r + 1 < M then 1 else 0)
      else if col == "tag" then Fp61.ofNat op.tag
      else if col == "sym" then Fp61.ofNat op.sym
      else if col == "has1" then Fp61.ofNat (if op.in1.isSome then 1 else 0)
      else if col == "src1" then Fp61.ofNat (op.in1.getD 0)
      else if col == "has2" then Fp61.ofNat (if op.in2.isSome then 1 else 0)
      else if col == "src2" then Fp61.ofNat (op.in2.getD 0)
      else if col == "has3" then Fp61.ofNat (if op.in3.isSome then 1 else 0)
      else if col == "src3" then Fp61.ofNat (op.in3.getD 0)
      else Fp61.ofNat 0
    else Fp61.ofNat 0

/-- Step-by-step evaluation of `ops : List CborStepSpec` against `A : CborTreeAut`. -/
def evalStepOps (A : CborTreeAut) : List CborStepSpec → List Nat → Option (List Nat)
  | [], acc => some acc
  | op :: rest, acc =>
    let nextOpt : Option Nat :=
      match op.tag with
      | 0 => A.leafDelta op.sym
      | 1 => some A.hstartArr
      | 2 =>
        match op.in1.bind (acc[·]?), op.in2.bind (acc[·]?) with
        | some h, some q => A.hstepArr h q
        | _, _ => none
      | 3 => (op.in1.bind (acc[·]?)).bind A.hfinalArr
      | 4 => some A.hstartMap
      | 5 =>
        match op.in1.bind (acc[·]?), op.in2.bind (acc[·]?), op.in3.bind (acc[·]?) with
        | some h, some qk, some qv => A.hstepMap h qk qv
        | _, _, _ => none
      | 6 => (op.in1.bind (acc[·]?)).bind A.hfinalMap
      | _ => none
    match nextOpt with
    | none => none
    | some outVal => evalStepOps A rest (acc ++ [outVal])

theorem evalStepOps_append (A : CborTreeAut) :
    ∀ (xs ys : List CborStepSpec) (acc : List Nat),
      evalStepOps A (xs ++ ys) acc = (evalStepOps A xs acc).bind (evalStepOps A ys)
  | [], _, acc => rfl
  | op :: xs, ys, acc => by
    simp only [List.cons_append, evalStepOps]
    split
    · rfl
    · exact evalStepOps_append A xs ys _

theorem evalStepOps_len_ge (A : CborTreeAut) :
    ∀ (ops : List CborStepSpec) (acc out : List Nat),
      evalStepOps A ops acc = some out →
      out.length = acc.length + ops.length ∧ acc.IsPrefix out
  | [], acc, out, h => by
    simp only [evalStepOps, Option.some.injEq] at h; subst h
    exact ⟨by simp, ⟨[], List.append_nil acc⟩⟩
  | op :: rest, acc, out, h => by
    simp only [evalStepOps] at h
    split at h
    · cases h
    · rename_i v _
      obtain ⟨hLen, sfx, hPfx⟩ := evalStepOps_len_ge A rest (acc ++ [v]) out h
      refine ⟨by simp at hLen ⊢; omega, v :: sfx, ?_⟩
      simpa [List.append_assoc] using hPfx

private theorem getElem?_of_isPrefix {α : Type} {xs ys : List α} (h : xs.IsPrefix ys)
    {i : Nat} (hi : i < xs.length) : ys[i]? = xs[i]? := by
  rcases h with ⟨sfx, rfl⟩
  exact List.getElem?_append_left hi

mutual
theorem evalStepOps_linearize (A : CborTreeAut) :
    ∀ (v : Dcbor.Cbor) (acc : List Nat),
      (evalCbor A v = none → evalStepOps A (linearizeCborFrom A acc.length v) acc = none) ∧
      (∀ q, evalCbor A v = some q →
        ∃ out, evalStepOps A (linearizeCborFrom A acc.length v) acc = some out ∧
          out.length = acc.length + (linearizeCborFrom A acc.length v).length ∧
          acc.IsPrefix out ∧
          out[acc.length + (linearizeCborFrom A acc.length v).length - 1]? = some q)
  | .uint n, acc | .nint n, acc | .bytes n, acc | .text n, acc => by
    constructor
    · intro hNone; simp [linearizeCborFrom, evalStepOps, evalCbor] at hNone ⊢; rw [hNone]
    · intro q hSome
      simp only [linearizeCborFrom, evalStepOps, evalCbor] at hSome ⊢
      rw [hSome]
      refine ⟨acc ++ [q], rfl, by simp, ⟨[q], rfl⟩, ?_⟩
      simp [List.getElem?_append_right]
  | .array xs, acc => by
    have hArr := evalStepOps_linearizeArr A xs (acc ++ [A.hstartArr]) acc.length A.hstartArr
      (by simp) (by simp [List.getElem?_append_right])
    rcases hr : linearizeArrFrom A (acc.length + 1) acc.length xs with ⟨ops, hLast⟩
    have hLen1 : (acc ++ [A.hstartArr]).length = acc.length + 1 := by simp
    rw [hLen1, hr] at hArr
    dsimp only at hArr
    constructor
    · intro hNone
      simp only [linearizeCborFrom, hr, evalStepOps, evalStepOps_append]
      simp only [evalCbor] at hNone
      cases hev : evalCborArr A xs A.hstartArr <;> rw [hev] at hNone
      · rw [hArr.1 hev]; rfl
      · rename_i hfin
        simp only [Option.bind_some] at hNone
        obtain ⟨mid, hMid, hMidLen, _, hMidLast⟩ := hArr.2 hfin hev
        rw [hMid, Option.bind_some]
        simp [evalStepOps, hMidLast, hNone]
    · intro q hSome
      simp only [evalCbor, Option.bind_eq_some_iff] at hSome
      rcases hSome with ⟨hfin, hev, hFinal⟩
      obtain ⟨mid, hMid, hMidLen, hMidPfx, hMidLast⟩ := hArr.2 hfin hev
      refine ⟨mid ++ [q], ?_, ?_, ?_, ?_⟩
      · simp only [linearizeCborFrom, hr, evalStepOps, evalStepOps_append, hMid, Option.bind_some]
        simp [evalStepOps, hMidLast, hFinal]
      · simp [linearizeCborFrom, hr] at hMidLen ⊢; omega
      · rcases hMidPfx with ⟨sfx, rfl⟩
        exact ⟨A.hstartArr :: (sfx ++ [q]), by simp [List.append_assoc]⟩
      · have hIdxEq : acc.length + (linearizeCborFrom A acc.length (.array xs)).length - 1 = mid.length := by
          simp [linearizeCborFrom, hr] at hMidLen ⊢; omega
        rw [hIdxEq]; simp [List.getElem?_append_right]
  | .map kvs, acc => by
    have hMap := evalStepOps_linearizeMap A kvs (acc ++ [A.hstartMap]) acc.length A.hstartMap
      (by simp) (by simp [List.getElem?_append_right])
    rcases hr : linearizeMapFrom A (acc.length + 1) acc.length kvs with ⟨ops, hLast⟩
    have hLen1 : (acc ++ [A.hstartMap]).length = acc.length + 1 := by simp
    rw [hLen1, hr] at hMap
    dsimp only at hMap
    constructor
    · intro hNone
      simp only [linearizeCborFrom, hr, evalStepOps, evalStepOps_append]
      simp only [evalCbor] at hNone
      cases hev : evalCborMap A kvs A.hstartMap <;> rw [hev] at hNone
      · rw [hMap.1 hev]; rfl
      · rename_i hfin
        simp only [Option.bind_some] at hNone
        obtain ⟨mid, hMid, hMidLen, _, hMidLast⟩ := hMap.2 hfin hev
        rw [hMid, Option.bind_some]
        simp [evalStepOps, hMidLast, hNone]
    · intro q hSome
      simp only [evalCbor, Option.bind_eq_some_iff] at hSome
      rcases hSome with ⟨hfin, hev, hFinal⟩
      obtain ⟨mid, hMid, hMidLen, hMidPfx, hMidLast⟩ := hMap.2 hfin hev
      refine ⟨mid ++ [q], ?_, ?_, ?_, ?_⟩
      · simp only [linearizeCborFrom, hr, evalStepOps, evalStepOps_append, hMid, Option.bind_some]
        simp [evalStepOps, hMidLast, hFinal]
      · simp [linearizeCborFrom, hr] at hMidLen ⊢; omega
      · rcases hMidPfx with ⟨sfx, rfl⟩
        exact ⟨A.hstartMap :: (sfx ++ [q]), by simp [List.append_assoc]⟩
      · have hIdxEq : acc.length + (linearizeCborFrom A acc.length (.map kvs)).length - 1 = mid.length := by
          simp [linearizeCborFrom, hr] at hMidLen ⊢; omega
        rw [hIdxEq]; simp [List.getElem?_append_right]

theorem evalStepOps_linearizeArr (A : CborTreeAut) :
    ∀ (xs : List Dcbor.Cbor) (acc : List Nat) (hIdx hVal : Nat),
      hIdx < acc.length → acc[hIdx]? = some hVal →
      let (ops, hLast) := linearizeArrFrom A acc.length hIdx xs
      (evalCborArr A xs hVal = none → evalStepOps A ops acc = none) ∧
      (∀ hfin, evalCborArr A xs hVal = some hfin →
        ∃ out, evalStepOps A ops acc = some out ∧
          out.length = acc.length + ops.length ∧
          acc.IsPrefix out ∧
          out[hLast]? = some hfin)
  | [], acc, hIdx, hVal, _, hGet =>
    ⟨fun h => by simp [evalCborArr] at h,
     fun hfin h => by
       simp only [evalCborArr, Option.some.injEq] at h; subst h
       exact ⟨acc, rfl, by simp, ⟨[], List.append_nil acc⟩, hGet⟩⟩
  | x :: xs, acc, hIdx, hVal, hLt, hGet => by
    dsimp only [linearizeArrFrom]
    have ihX := evalStepOps_linearize A x acc
    let sub := linearizeCborFrom A acc.length x
    have hSubPos := linearizeCborFrom_len_pos A x acc.length
    let stepIdx := acc.length + sub.length
    rcases hr : linearizeArrFrom A (stepIdx + 1) stepIdx xs with ⟨rest, hFinal⟩
    dsimp only
    constructor
    · intro hNone
      simp only [evalCborArr] at hNone
      rw [List.append_assoc, evalStepOps_append]
      cases hx : evalCbor A x <;> rw [hx] at hNone
      · rw [ihX.1 hx]; rfl
      · rename_i qx
        obtain ⟨acc1, hAcc1, hLen1, hPfx1, hLast1⟩ := ihX.2 qx hx
        rw [hAcc1, Option.bind_some, evalStepOps_append]
        have hGetH1 : acc1[hIdx]? = some hVal := (getElem?_of_isPrefix hPfx1 hLt).trans hGet
        cases hst : A.hstepArr hVal qx <;> rw [hst] at hNone
        · simp [evalStepOps, hGetH1, hLast1, hst]
        · rename_i h'
          simp only [evalStepOps, hGetH1, hLast1, hst, Option.bind_some]
          have hStepLen : (acc1 ++ [h']).length = stepIdx + 1 := by simp [stepIdx, hLen1]
          have ihRest := evalStepOps_linearizeArr A xs (acc1 ++ [h']) stepIdx h'
            (by rw [hStepLen]; omega)
            (by rw [← hLen1]; simp [stepIdx, List.getElem?_append_right])
          rw [hStepLen, hr] at ihRest
          exact ihRest.1 hNone
    · intro hfin hSome
      simp only [evalCborArr] at hSome
      cases hx : evalCbor A x <;> rw [hx] at hSome
      · cases hSome
      · rename_i qx
        cases hst : A.hstepArr hVal qx <;> rw [hst] at hSome
        · cases hSome
        · rename_i h'
          obtain ⟨acc1, hAcc1, hLen1, hPfx1, hLast1⟩ := ihX.2 qx hx
          have hGetH1 : acc1[hIdx]? = some hVal := (getElem?_of_isPrefix hPfx1 hLt).trans hGet
          have hStepLen : (acc1 ++ [h']).length = stepIdx + 1 := by simp [stepIdx, hLen1]
          have ihRest := evalStepOps_linearizeArr A xs (acc1 ++ [h']) stepIdx h'
            (by rw [hStepLen]; omega)
            (by rw [← hLen1]; simp [stepIdx, List.getElem?_append_right])
          rw [hStepLen, hr] at ihRest
          obtain ⟨out, hOut, hOutLen, hOutPfx, hOutLast⟩ := ihRest.2 hfin hSome
          refine ⟨out, ?_, ?_, ?_, hOutLast⟩
          · rw [List.append_assoc, evalStepOps_append, hAcc1, Option.bind_some, evalStepOps_append]
            simp [evalStepOps, hGetH1, hLast1, hst, hOut]
          · simp [stepIdx, hLen1] at hOutLen ⊢; omega
          · rcases hPfx1 with ⟨s1, rfl⟩; rcases hOutPfx with ⟨s2, rfl⟩
            exact ⟨s1 ++ [h'] ++ s2, by simp [List.append_assoc]⟩

theorem evalStepOps_linearizeMap (A : CborTreeAut) :
    ∀ (kvs : List (Dcbor.Cbor × Dcbor.Cbor)) (acc : List Nat) (hIdx hVal : Nat),
      hIdx < acc.length → acc[hIdx]? = some hVal →
      let (ops, hLast) := linearizeMapFrom A acc.length hIdx kvs
      (evalCborMap A kvs hVal = none → evalStepOps A ops acc = none) ∧
      (∀ hfin, evalCborMap A kvs hVal = some hfin →
        ∃ out, evalStepOps A ops acc = some out ∧
          out.length = acc.length + ops.length ∧
          acc.IsPrefix out ∧
          out[hLast]? = some hfin)
  | [], acc, hIdx, hVal, _, hGet =>
    ⟨fun h => by simp [evalCborMap] at h,
     fun hfin h => by
       simp only [evalCborMap, Option.some.injEq] at h; subst h
       exact ⟨acc, rfl, by simp, ⟨[], List.append_nil acc⟩, hGet⟩⟩
  | (key, val) :: kvs, acc, hIdx, hVal, hLt, hGet => by
    dsimp only [linearizeMapFrom]
    have ihK := evalStepOps_linearize A key acc
    let subK := linearizeCborFrom A acc.length key
    let curV := acc.length + subK.length
    let subV := linearizeCborFrom A curV val
    let stepIdx := curV + subV.length
    rcases hr : linearizeMapFrom A (stepIdx + 1) stepIdx kvs with ⟨rest, hFinal⟩
    dsimp only
    constructor
    · intro hNone
      simp only [evalCborMap] at hNone
      rw [List.append_assoc, List.append_assoc, evalStepOps_append]
      cases hk : evalCbor A key <;> rw [hk] at hNone
      · rw [ihK.1 hk]; rfl
      · rename_i qk
        obtain ⟨acc1, hAcc1, hLen1, hPfx1, hLast1⟩ := ihK.2 qk hk
        rw [hAcc1, Option.bind_some, evalStepOps_append]
        have ihV := evalStepOps_linearize A val acc1
        rw [hLen1] at ihV
        cases hv : evalCbor A val <;> rw [hv] at hNone
        · rw [ihV.1 hv]; rfl
        · rename_i qv
          obtain ⟨acc2, hAcc2, hLen2, hPfx2, hLast2⟩ := ihV.2 qv hv
          rw [hAcc2, Option.bind_some, evalStepOps_append]
          have hGetH2 : acc2[hIdx]? = some hVal :=
            (getElem?_of_isPrefix hPfx2 (by omega)).trans ((getElem?_of_isPrefix hPfx1 hLt).trans hGet)
          have hGetK2 : acc2[acc.length + subK.length - 1]? = some qk :=
            (getElem?_of_isPrefix hPfx2 (by have := linearizeCborFrom_len_pos A key acc.length; omega)).trans hLast1
          cases hst : A.hstepMap hVal qk qv <;> rw [hst] at hNone
          · simp [evalStepOps, hGetH2, hGetK2, hLast2, hst]
          · rename_i h'
            simp only [evalStepOps, hGetH2, hGetK2, hLast2, hst, Option.bind_some]
            have hStepLen : (acc2 ++ [h']).length = stepIdx + 1 := by simp [stepIdx, curV, hLen2]
            have ihRest := evalStepOps_linearizeMap A kvs (acc2 ++ [h']) stepIdx h'
              (by rw [hStepLen]; omega)
              (by rw [← hLen2]; simp [stepIdx, curV, List.getElem?_append_right])
            rw [hStepLen, hr] at ihRest
            exact ihRest.1 hNone
    · intro hfin hSome
      simp only [evalCborMap] at hSome
      cases hk : evalCbor A key <;> cases hv : evalCbor A val <;> rw [hk, hv] at hSome
      · cases hSome
      · cases hSome
      · cases hSome
      · rename_i qk qv
        cases hst : A.hstepMap hVal qk qv <;> rw [hst] at hSome
        · cases hSome
        · rename_i h'
          obtain ⟨acc1, hAcc1, hLen1, hPfx1, hLast1⟩ := ihK.2 qk hk
          have ihV := evalStepOps_linearize A val acc1
          rw [hLen1] at ihV
          obtain ⟨acc2, hAcc2, hLen2, hPfx2, hLast2⟩ := ihV.2 qv hv
          have hGetH2 : acc2[hIdx]? = some hVal :=
            (getElem?_of_isPrefix hPfx2 (by omega)).trans ((getElem?_of_isPrefix hPfx1 hLt).trans hGet)
          have hGetK2 : acc2[acc.length + subK.length - 1]? = some qk :=
            (getElem?_of_isPrefix hPfx2 (by have := linearizeCborFrom_len_pos A key acc.length; omega)).trans hLast1
          have hStepLen : (acc2 ++ [h']).length = stepIdx + 1 := by simp [stepIdx, curV, hLen2]
          have ihRest := evalStepOps_linearizeMap A kvs (acc2 ++ [h']) stepIdx h'
            (by rw [hStepLen]; omega)
            (by rw [← hLen2]; simp [stepIdx, curV, List.getElem?_append_right])
          rw [hStepLen, hr] at ihRest
          obtain ⟨out, hOut, hOutLen, hOutPfx, hOutLast⟩ := ihRest.2 hfin hSome
          refine ⟨out, ?_, ?_, ?_, hOutLast⟩
          · rw [List.append_assoc, List.append_assoc, evalStepOps_append, hAcc1, Option.bind_some,
                evalStepOps_append, hAcc2, Option.bind_some, evalStepOps_append]
            simp [evalStepOps, hGetH2, hGetK2, hLast2, hst, hOut]
          · simp [stepIdx, curV, hLen2] at hOutLen ⊢; omega
          · rcases hPfx1 with ⟨s1, rfl⟩; rcases hPfx2 with ⟨s2, rfl⟩; rcases hOutPfx with ⟨s3, rfl⟩
            exact ⟨s1 ++ s2 ++ [h'] ++ s3, by simp [List.append_assoc]⟩
end

/-- Field-bounded well-formedness (`BoundedFp61`) ensuring all `CborTreeAut` states, hedge states,
    and leaf symbol classes fit strictly inside `Fp61` (`< p61`). -/
def CborTreeAut.BoundedFp61 (A : CborTreeAut) : Prop :=
  A.WF ∧ A.numQ < p61 ∧ A.numH < p61 ∧ A.numLeafSym < p61

mutual
theorem linearizeCborFrom_refs_lt (A : CborTreeAut) :
    ∀ (v : Dcbor.Cbor) (base i : Nat) (hLt : i < (linearizeCborFrom A base v).length)
      (s : Nat), s ∈ opRefs ((linearizeCborFrom A base v)[i]) → s < base + i
  | .uint _, _, i, hLt, s, hs | .nint _, _, i, hLt, s, hs
  | .bytes _, _, i, hLt, s, hs | .text _, _, i, hLt, s, hs => by
    cases i with
    | zero => simp [linearizeCborFrom, opRefs, Option.toList] at hs
    | succ k => simp [linearizeCborFrom] at hLt
  | .array xs, base, i, hLt, s, hs => by
    have hSpec := (linearizeArrFrom_spec A xs (base + 1) base (by omega)).1
    have hSub := linearizeArrFrom_refs_lt A xs (base + 1) base (by omega)
    rcases hr : linearizeArrFrom A (base + 1) base xs with ⟨ops, hFinal⟩
    rw [hr] at hSpec hSub
    dsimp only [linearizeCborFrom] at hLt hs
    simp only [hr] at hLt hs
    cases i with
    | zero => simp [opRefs, Option.toList] at hs
    | succ j =>
      simp only [List.length_cons, List.length_append, List.length_singleton] at hLt
      simp only [List.getElem_cons_succ] at hs
      by_cases hj : j < ops.length
      · rw [List.getElem_append_left hj] at hs
        have := hSub j hj s hs
        omega
      · have hjEq : j = ops.length := by omega
        subst hjEq
        simp only [Nat.sub_self, List.getElem_append_right (Nat.le_refl _),
          List.getElem_cons_zero, opRefs, Option.toList, List.append_nil, List.mem_singleton] at hs
        subst hs
        rcases hSpec with ⟨rfl, rfl⟩ | ⟨_, h2⟩ <;> omega
  | .map kvs, base, i, hLt, s, hs => by
    have hSpec := (linearizeMapFrom_spec A kvs (base + 1) base (by omega)).1
    have hSub := linearizeMapFrom_refs_lt A kvs (base + 1) base (by omega)
    rcases hr : linearizeMapFrom A (base + 1) base kvs with ⟨ops, hFinal⟩
    rw [hr] at hSpec hSub
    dsimp only [linearizeCborFrom] at hLt hs
    simp only [hr] at hLt hs
    cases i with
    | zero => simp [opRefs, Option.toList] at hs
    | succ j =>
      simp only [List.length_cons, List.length_append, List.length_singleton] at hLt
      simp only [List.getElem_cons_succ] at hs
      by_cases hj : j < ops.length
      · rw [List.getElem_append_left hj] at hs
        have := hSub j hj s hs
        omega
      · have hjEq : j = ops.length := by omega
        subst hjEq
        simp only [Nat.sub_self, List.getElem_append_right (Nat.le_refl _),
          List.getElem_cons_zero, opRefs, Option.toList, List.append_nil, List.mem_singleton] at hs
        subst hs
        rcases hSpec with ⟨rfl, rfl⟩ | ⟨_, h2⟩ <;> omega

theorem linearizeArrFrom_refs_lt (A : CborTreeAut) :
    ∀ (xs : List Dcbor.Cbor) (cur hIdx : Nat), hIdx < cur →
      ∀ (i : Nat) (hLt : i < (linearizeArrFrom A cur hIdx xs).1.length)
        (s : Nat), s ∈ opRefs ((linearizeArrFrom A cur hIdx xs).1[i]) → s < cur + i
  | [], _, _, _, i, hLt, _, _ => by simp [linearizeArrFrom] at hLt
  | x :: xs, cur, hIdx, hCur, i, hLt, s, hs => by
    dsimp only [linearizeArrFrom] at hLt hs
    let sub := linearizeCborFrom A cur x
    have hSubPos := linearizeCborFrom_len_pos A x cur
    let stepIdx := cur + sub.length
    have ihX := linearizeCborFrom_refs_lt A x cur
    have ihRest := linearizeArrFrom_refs_lt A xs (stepIdx + 1) stepIdx (by omega)
    rcases hr : linearizeArrFrom A (stepIdx + 1) stepIdx xs with ⟨rest, hFinal⟩
    rw [hr] at ihRest
    simp only [hr, List.append_assoc, List.singleton_append, List.length_append, List.length_cons] at hLt hs
    by_cases hi1 : i < sub.length
    · rw [List.getElem_append_left hi1] at hs
      exact ihX i hi1 s hs
    · rw [List.getElem_append_right (Nat.le_of_not_lt hi1)] at hs
      cases hk : i - sub.length with
      | zero =>
        have hiEq : i = sub.length := by omega
        simp only [hk, List.getElem_cons_zero, opRefs, Option.toList] at hs
        rcases List.mem_append.mp hs with h1 | h2
        · simp at h1; omega
        · simp at h2; omega
      | succ j =>
        simp only [hk, List.getElem_cons_succ] at hs
        have hjLt : j < rest.length := by omega
        have := ihRest j hjLt s hs
        dsimp only [stepIdx] at this
        omega

theorem linearizeMapFrom_refs_lt (A : CborTreeAut) :
    ∀ (kvs : List (Dcbor.Cbor × Dcbor.Cbor)) (cur hIdx : Nat), hIdx < cur →
      ∀ (i : Nat) (hLt : i < (linearizeMapFrom A cur hIdx kvs).1.length)
        (s : Nat), s ∈ opRefs ((linearizeMapFrom A cur hIdx kvs).1[i]) → s < cur + i
  | [], _, _, _, i, hLt, _, _ => by simp [linearizeMapFrom] at hLt
  | (key, val) :: kvs, cur, hIdx, hCur, i, hLt, s, hs => by
    dsimp only [linearizeMapFrom] at hLt hs
    let subK := linearizeCborFrom A cur key
    have hKPos := linearizeCborFrom_len_pos A key cur
    let curV := cur + subK.length
    let subV := linearizeCborFrom A curV val
    have hVPos := linearizeCborFrom_len_pos A val curV
    let stepIdx := curV + subV.length
    have ihK := linearizeCborFrom_refs_lt A key cur
    have ihV := linearizeCborFrom_refs_lt A val curV
    have ihRest := linearizeMapFrom_refs_lt A kvs (stepIdx + 1) stepIdx (by omega)
    rcases hr : linearizeMapFrom A (stepIdx + 1) stepIdx kvs with ⟨rest, hFinal⟩
    rw [hr] at ihRest
    simp only [hr, List.append_assoc, List.singleton_append, List.length_append, List.length_cons] at hLt hs
    by_cases hi1 : i < subK.length
    · rw [List.getElem_append_left hi1] at hs
      exact ihK i hi1 s hs
    · rw [List.getElem_append_right (Nat.le_of_not_lt hi1)] at hs
      by_cases hi2 : i - subK.length < subV.length
      · rw [List.getElem_append_left hi2] at hs
        have := ihV (i - subK.length) hi2 s hs
        dsimp only [curV] at this; omega
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi2)] at hs
        cases hk : i - subK.length - subV.length with
        | zero =>
          simp only [hk, List.getElem_cons_zero, opRefs, Option.toList] at hs
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl <;> dsimp only [curV] <;> omega
        | succ j =>
          simp only [hk, List.getElem_cons_succ] at hs
          have hjLt : j < rest.length := by omega
          have := ihRest j hjLt s hs
          dsimp only [stepIdx, curV] at this; omega
end

theorem linearizeCborFrom_last_tag (A : CborTreeAut) (base : Nat) (v : Dcbor.Cbor) :
    let ops := linearizeCborFrom A base v
    let hPos := linearizeCborFrom_len_pos A v base
    (ops[ops.length - 1]'(by omega)).tag = 0 ∨
    (ops[ops.length - 1]'(by omega)).tag = 3 ∨
    (ops[ops.length - 1]'(by omega)).tag = 6 := by
  cases v with
  | uint _ | nint _ | bytes _ | text _ => left; rfl
  | array xs =>
    right; left
    dsimp only [linearizeCborFrom]
    rcases linearizeArrFrom A (base + 1) base xs with ⟨ops, hLast⟩
    simp [List.getElem_cons_succ, List.getElem_append_right]
  | map kvs =>
    right; right
    dsimp only [linearizeCborFrom]
    rcases linearizeMapFrom A (base + 1) base kvs with ⟨ops, hLast⟩
    simp [List.getElem_cons_succ, List.getElem_append_right]

theorem ValidStepSpec.refs_lt {A : CborTreeAut} {op : CborStepSpec} {i : Nat}
    (hRef : ∀ s ∈ opRefs op, s < i) :
    (∀ s1, op.in1 = some s1 → s1 < i) ∧
    (∀ s2, op.in2 = some s2 → s2 < i) ∧
    (∀ s3, op.in3 = some s3 → s3 < i) := by
  refine ⟨fun s1 h1 => hRef s1 ?_, fun s2 h2 => hRef s2 ?_, fun s3 h3 => hRef s3 ?_⟩ <;>
    simp [opRefs, h1, h2, h3, Option.toList]

theorem mem_cborAutTransitionRows_iff (A : CborTreeAut) (row : List Nat) :
    row ∈ cborAutTransitionRows A ↔
      (∃ s < A.numLeafSym, ∃ q, A.leafDelta s = some q ∧ row = [0, s, 0, 0, q, if A.acc q then 1 else 0]) ∨
      row = [1, 0, 0, 0, A.hstartArr, 0] ∨
      (∃ h < A.numH, ∃ q < A.numQ, ∃ h', A.hstepArr h q = some h' ∧ row = [2, h, q, 0, h', 0]) ∨
      (∃ h < A.numH, ∃ q, A.hfinalArr h = some q ∧ row = [3, h, 0, 0, q, if A.acc q then 1 else 0]) ∨
      row = [4, 0, 0, 0, A.hstartMap, 0] ∨
      (∃ h < A.numH, ∃ qk < A.numQ, ∃ qv < A.numQ, ∃ h',
        A.hstepMap h qk qv = some h' ∧ row = [5, h, qk, qv, h', 0]) ∨
      (∃ h < A.numH, ∃ q, A.hfinalMap h = some q ∧ row = [6, h, 0, 0, q, if A.acc q then 1 else 0]) := by
  unfold cborAutTransitionRows
  simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap, List.mem_range,
    List.mem_singleton, Option.map_eq_some_iff]
  constructor
  · rintro ((((((⟨s, hs, q, hd, rfl⟩ | rfl) | ⟨h, hh, q, hq, h', hst, rfl⟩) | ⟨h, hh, q, hf, rfl⟩) | rfl) |
      ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩) | ⟨h, hh, q, hf, rfl⟩)
    · exact .inl ⟨s, hs, q, hd, rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl ⟨h, hh, q, hq, h', hst, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨h, hh, q, hf, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h, hh, q, hf, rfl⟩)))))
  · rintro (⟨s, hs, q, hd, rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
      rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩)
    · exact .inl (.inl (.inl (.inl (.inl (.inl ⟨s, hs, q, hd, rfl⟩)))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr rfl)))))
    · exact .inl (.inl (.inl (.inl (.inr ⟨h, hh, q, hq, h', hst, rfl⟩))))
    · exact .inl (.inl (.inl (.inr ⟨h, hh, q, hf, rfl⟩)))
    · exact .inl (.inl (.inr rfl))
    · exact .inl (.inr ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩)
    · exact .inr ⟨h, hh, q, hf, rfl⟩

theorem cborAutTransitionRows_bounds {A : CborTreeAut} (hBnd : A.BoundedFp61) :
    ∀ row ∈ cborAutTransitionRows A, row.length = 6 ∧ ∀ x ∈ row, x < p61 := by
  obtain ⟨⟨_, _, _, hhA, hhM, _, hLD, hSA, hFA, hSM, hFM⟩, hQLt, hHLt, hSLt⟩ := hBnd
  intro row hMem
  have h01 : ∀ b : Bool, (if b then 1 else 0) < p61 := fun b => by cases b <;> decide
  rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
    ⟨s, hs, q, hd, rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
    rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩
  · have hq := hLD s hs q hd
    refine ⟨rfl, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> try exact h01 _
    all_goals omega
  · refine ⟨rfl, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  · have hh' := hSA h hh q hq h' hst
    refine ⟨rfl, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  · have hq := hFA h hh q hf
    refine ⟨rfl, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> try exact h01 _
    all_goals omega
  · refine ⟨rfl, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  · have hh' := hSM h hh qk hqk qv hqv h' hst
    refine ⟨rfl, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  · have hq := hFM h hh q hf
    refine ⟨rfl, ?_⟩; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> try exact h01 _
    all_goals omega

theorem cborAutTransitionRows_nodup (A : CborTreeAut) :
    (cborAutTransitionRows A).Nodup := by
  unfold cborAutTransitionRows
  have hNd0 : ((List.range A.numLeafSym).filterMap fun s =>
      (A.leafDelta s).map fun q => [0, s, 0, 0, q, if A.acc q then 1 else 0]).Nodup :=
    nodup_filterMap_inj _ List.nodup_range fun a _ b _ _ h1 h2 => by
      simp only [Option.map_eq_some_iff] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩; injection hEq with _ hEq'; injection hEq'
  have hNd2 : ((List.range A.numH).flatMap fun h => (List.range A.numQ).filterMap fun q =>
      (A.hstepArr h q).map fun h' => [2, h, q, 0, h', 0]).Nodup :=
    nodup_flatMap_inj _ List.nodup_range
      (fun h _ => nodup_filterMap_inj _ List.nodup_range fun q1 _ q2 _ _ h1 h2 => by
        simp only [Option.map_eq_some_iff] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
        injection hEq with _ e1; injection e1 with _ e2; injection e2)
      (fun h1 _ h2 _ _ m1 m2 => by
        simp only [List.mem_filterMap, Option.map_eq_some_iff] at m1 m2
        rcases m1 with ⟨_, _, _, _, rfl⟩; rcases m2 with ⟨_, _, _, _, hEq⟩
        injection hEq with _ e1; injection e1)
  have hNd3 : ((List.range A.numH).filterMap fun h =>
      (A.hfinalArr h).map fun q => [3, h, 0, 0, q, if A.acc q then 1 else 0]).Nodup :=
    nodup_filterMap_inj _ List.nodup_range fun a _ b _ _ h1 h2 => by
      simp only [Option.map_eq_some_iff] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩; injection hEq with _ e1; injection e1
  have hNd5 : ((List.range A.numH).flatMap fun h => (List.range A.numQ).flatMap fun qk =>
      (List.range A.numQ).filterMap fun qv => (A.hstepMap h qk qv).map fun h' => [5, h, qk, qv, h', 0]).Nodup :=
    nodup_flatMap_inj _ List.nodup_range
      (fun h _ => nodup_flatMap_inj _ List.nodup_range
        (fun qk _ => nodup_filterMap_inj _ List.nodup_range fun qv1 _ qv2 _ _ h1 h2 => by
          simp only [Option.map_eq_some_iff] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
          injection hEq with _ e1; injection e1 with _ e2; injection e2 with _ e3; injection e3)
        (fun qk1 _ qk2 _ _ m1 m2 => by
          simp only [List.mem_filterMap, Option.map_eq_some_iff] at m1 m2
          rcases m1 with ⟨_, _, _, _, rfl⟩; rcases m2 with ⟨_, _, _, _, hEq⟩
          injection hEq with _ e1; injection e1 with _ e2; injection e2))
      (fun h1 _ h2 _ _ m1 m2 => by
        simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at m1 m2
        rcases m1 with ⟨_, _, _, _, _, _, rfl⟩; rcases m2 with ⟨_, _, _, _, _, _, hEq⟩
        injection hEq with _ e1; injection e1)
  have hNd6 : ((List.range A.numH).filterMap fun h =>
      (A.hfinalMap h).map fun q => [6, h, 0, 0, q, if A.acc q then 1 else 0]).Nodup :=
    nodup_filterMap_inj _ List.nodup_range fun a _ b _ _ h1 h2 => by
      simp only [Option.map_eq_some_iff] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩; injection hEq with _ e1; injection e1
  have hT0 : ∀ r ∈ (List.range A.numLeafSym).filterMap (fun s =>
      (A.leafDelta s).map fun q => [0, s, 0, 0, q, if A.acc q then 1 else 0]), r.head? = some 0 := by
    intro r hr; simp only [List.mem_filterMap, Option.map_eq_some_iff] at hr
    rcases hr with ⟨_, _, _, _, rfl⟩; rfl
  have hT1 : ∀ r ∈ ([[1, 0, 0, 0, A.hstartArr, 0]] : List (List Nat)), r.head? = some 1 := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; rfl
  have hT2 : ∀ r ∈ (List.range A.numH).flatMap (fun h => (List.range A.numQ).filterMap fun q =>
      (A.hstepArr h q).map fun h' => [2, h, q, 0, h', 0]), r.head? = some 2 := by
    intro r hr; simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at hr
    rcases hr with ⟨_, _, _, _, _, _, rfl⟩; rfl
  have hT3 : ∀ r ∈ (List.range A.numH).filterMap (fun h =>
      (A.hfinalArr h).map fun q => [3, h, 0, 0, q, if A.acc q then 1 else 0]), r.head? = some 3 := by
    intro r hr; simp only [List.mem_filterMap, Option.map_eq_some_iff] at hr
    rcases hr with ⟨_, _, _, _, rfl⟩; rfl
  have hT4 : ∀ r ∈ ([[4, 0, 0, 0, A.hstartMap, 0]] : List (List Nat)), r.head? = some 4 := by
    intro r hr; simp only [List.mem_singleton] at hr; subst hr; rfl
  have hT5 : ∀ r ∈ (List.range A.numH).flatMap (fun h => (List.range A.numQ).flatMap fun qk =>
      (List.range A.numQ).filterMap fun qv => (A.hstepMap h qk qv).map fun h' => [5, h, qk, qv, h', 0]),
      r.head? = some 5 := by
    intro r hr; simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at hr
    rcases hr with ⟨_, _, _, _, _, _, _, _, rfl⟩; rfl
  have hT6 : ∀ r ∈ (List.range A.numH).filterMap (fun h =>
      (A.hfinalMap h).map fun q => [6, h, 0, 0, q, if A.acc q then 1 else 0]), r.head? = some 6 := by
    intro r hr; simp only [List.mem_filterMap, Option.map_eq_some_iff] at hr
    rcases hr with ⟨_, _, _, _, rfl⟩; rfl
  repeat' rw [List.nodup_append]
  refine ⟨⟨⟨⟨⟨⟨hNd0, List.nodup_singleton _, ?_⟩, hNd2, ?_⟩, hNd3, ?_⟩, List.nodup_singleton _, ?_⟩, hNd5, ?_⟩, hNd6, ?_⟩
  · intro r hL hR; have e := (hT0 r hL).symm.trans (hT1 r hR); cases e
  · intro r hL hR; rcases List.mem_append.mp hL with h | h
    · have e := (hT0 r h).symm.trans (hT2 r hR); cases e
    · have e := (hT1 r h).symm.trans (hT2 r hR); cases e
  · intro r hL hR; rcases List.mem_append.mp hL with hL | h
    · rcases List.mem_append.mp hL with h | h
      · have e := (hT0 r h).symm.trans (hT3 r hR); cases e
      · have e := (hT1 r h).symm.trans (hT3 r hR); cases e
    · have e := (hT2 r h).symm.trans (hT3 r hR); cases e
  · intro r hL hR; rcases List.mem_append.mp hL with hL | h
    · rcases List.mem_append.mp hL with hL | h
      · rcases List.mem_append.mp hL with h | h
        · have e := (hT0 r h).symm.trans (hT4 r hR); cases e
        · have e := (hT1 r h).symm.trans (hT4 r hR); cases e
      · have e := (hT2 r h).symm.trans (hT4 r hR); cases e
    · have e := (hT3 r h).symm.trans (hT4 r hR); cases e
  · intro r hL hR; rcases List.mem_append.mp hL with hL | h
    · rcases List.mem_append.mp hL with hL | h
      · rcases List.mem_append.mp hL with hL | h
        · rcases List.mem_append.mp hL with h | h
          · have e := (hT0 r h).symm.trans (hT5 r hR); cases e
          · have e := (hT1 r h).symm.trans (hT5 r hR); cases e
        · have e := (hT2 r h).symm.trans (hT5 r hR); cases e
      · have e := (hT3 r h).symm.trans (hT5 r hR); cases e
    · have e := (hT4 r h).symm.trans (hT5 r hR); cases e
  · intro r hL hR; rcases List.mem_append.mp hL with hL | h
    · rcases List.mem_append.mp hL with hL | h
      · rcases List.mem_append.mp hL with hL | h
        · rcases List.mem_append.mp hL with hL | h
          · rcases List.mem_append.mp hL with h | h
            · have e := (hT0 r h).symm.trans (hT6 r hR); cases e
            · have e := (hT1 r h).symm.trans (hT6 r hR); cases e
          · have e := (hT2 r h).symm.trans (hT6 r hR); cases e
        · have e := (hT3 r h).symm.trans (hT6 r hR); cases e
      · have e := (hT4 r h).symm.trans (hT6 r hR); cases e
    · have e := (hT5 r h).symm.trans (hT6 r hR); cases e

theorem cborAutTransitionRows_fp61_nodup {A : CborTreeAut} (hBnd : A.BoundedFp61) :
    ((cborAutTransitionRows A).map fun r => r.map Fp61.ofNat).Nodup :=
  nodup_map_inj_on _ (cborAutTransitionRows_nodup A) fun r1 h1 r2 h2 hEq =>
    list_ofNat_inj (cborAutTransitionRows_bounds hBnd r1 h1).2 (cborAutTransitionRows_bounds hBnd r2 h2).2 hEq

def cborStepSrcTuple (A : CborTreeAut) (ops : List CborStepSpec) (outVals : List Nat) (r : Nat) :
    List Fp61 :=
  let op := ops[r]?.getD { tag := 0 }
  let ov := outVals[r]?.getD 0
  let a1 := match op.in1 with | some s1 => outVals[s1]?.getD 0 | none => op.sym
  let a2 := match op.in2 with | some s2 => outVals[s2]?.getD 0 | none => 0
  let a3 := match op.in3 with | some s3 => outVals[s3]?.getD 0 | none => 0
  let acc := if (op.tag == 0 || op.tag == 3 || op.tag == 6) && A.acc ov then 1 else 0
  [Fp61.ofNat op.tag, Fp61.ofNat a1, Fp61.ofNat a2, Fp61.ofNat a3, Fp61.ofNat ov, Fp61.ofNat acc]

/-- Honest witness builder for `compileCborTreeAutDescriptor`. -/
def honestCborTreeWitness (A : CborTreeAut) (logTraceRows : Nat) (v : Dcbor.Cbor) : TableAssignment :=
  let ops := linearizeCborFrom A 0 v
  let M := ops.length
  let outVals := (evalStepOps A ops []).getD []
  let rawFp := (cborAutTransitionRows A).map fun rw => rw.map Fp61.ofNat
  fun tbl col r =>
    if tbl == "cbor_step" && r < M then
      let op := ops[r]?.getD { tag := 0 }
      let ov := outVals[r]?.getD 0
      if col == "arg1" then Fp61.ofNat (match op.in1 with | some s1 => outVals[s1]?.getD 0 | none => op.sym)
      else if col == "arg2" then Fp61.ofNat (match op.in2 with | some s2 => outVals[s2]?.getD 0 | none => 0)
      else if col == "arg3" then Fp61.ofNat (match op.in3 with | some s3 => outVals[s3]?.getD 0 | none => 0)
      else if col == "out_val" then Fp61.ofNat ov
      else if col == "out_acc" then
        Fp61.ofNat (if (op.tag == 0 || op.tag == 3 || op.tag == 6) && A.acc ov then 1 else 0)
      else Fp61.ofNat 0
    else if tbl == "aut_delta" && col == "m" then
      if hj : r < rawFp.length then
        Fp61.ofNat (((List.range (1 <<< logTraceRows)).filter fun i =>
          decide (i < M) && cborStepSrcTuple A ops outVals i == rawFp[r]).length)
      else Fp61.ofNat 0
    else Fp61.ofNat 0

private theorem padded_delta_mem (A : CborTreeAut) (logDeltaRows j : Nat) (hj : j < 1 <<< logDeltaRows) :
    let rawRows := cborAutTransitionRows A
    let padded := (List.range (1 <<< logDeltaRows)).map fun idx => rawRows[idx]?.getD [1, 0, 0, 0, A.hstartArr, 0]
    padded[j]'(by simp [hj]) ∈ cborAutTransitionRows A := by
  simp only [List.getElem_map, List.getElem_range]
  by_cases hLt : j < (cborAutTransitionRows A).length
  · simp [List.getElem?_eq_getElem hLt, List.getElem_mem]
  · simp only [List.getElem?_eq_none (Nat.le_of_not_lt hLt), Option.getD_none]
    exact (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inl rfl))

private theorem cbor_step_col_eval (A : CborTreeAut) (logT logD : Nat)
    (pub w : TableAssignment) (r : Nat) :
    let t := (compileCborTreeAutDescriptor A logT logD).tables[0]'(by decide)
    evalEmitColAt pub w t r "idx" = Fp61.ofNat r ∧
    evalEmitColAt pub w t r "live" = pub "cbor_step" "live" r ∧
    evalEmitColAt pub w t r "is_root" = pub "cbor_step" "is_root" r ∧
    evalEmitColAt pub w t r "push_wire" = pub "cbor_step" "push_wire" r ∧
    evalEmitColAt pub w t r "tag" = pub "cbor_step" "tag" r ∧
    evalEmitColAt pub w t r "sym" = pub "cbor_step" "sym" r ∧
    evalEmitColAt pub w t r "has1" = pub "cbor_step" "has1" r ∧
    evalEmitColAt pub w t r "src1" = pub "cbor_step" "src1" r ∧
    evalEmitColAt pub w t r "has2" = pub "cbor_step" "has2" r ∧
    evalEmitColAt pub w t r "src2" = pub "cbor_step" "src2" r ∧
    evalEmitColAt pub w t r "has3" = pub "cbor_step" "has3" r ∧
    evalEmitColAt pub w t r "src3" = pub "cbor_step" "src3" r ∧
    evalEmitColAt pub w t r "arg1" = w "cbor_step" "arg1" r ∧
    evalEmitColAt pub w t r "arg2" = w "cbor_step" "arg2" r ∧
    evalEmitColAt pub w t r "arg3" = w "cbor_step" "arg3" r ∧
    evalEmitColAt pub w t r "out_val" = w "cbor_step" "out_val" r ∧
    evalEmitColAt pub w t r "out_acc" = w "cbor_step" "out_acc" r := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem evalStepOps_from_steps (A : CborTreeAut) (ops : List CborStepSpec) (wVals : List Nat)
    (hLen : wVals.length = ops.length)
    (hStep : ∀ (r : Nat) (hr : r < ops.length),
      evalStepOps A [ops[r]] (wVals.take r) = some (wVals.take r ++ [wVals[r]'(by omega)])) :
    evalStepOps A ops [] = some wVals := by
  suffices ∀ k ≤ ops.length, evalStepOps A (ops.take k) [] = some (wVals.take k) by
    simpa [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (Nat.le_of_eq hLen.symm)]
      using this ops.length (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkLt : k < ops.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
    have hTakeOp : ops.take (k + 1) = ops.take k ++ [ops[k]] := by simp [List.take_add_one, hkLt]
    have hTakeW : wVals.take (k + 1) = wVals.take k ++ [wVals[k]'(by omega)] := by
      simp [List.take_add_one, show k < wVals.length by omega]
    rw [hTakeOp, hTakeW, evalStepOps_append, ih (Nat.le_of_lt hkLt), Option.bind_some]
    exact hStep k hkLt

/-- **Soundness of `compileCborTreeAutDescriptor`**:
    Any witness `w` satisfying `Sat (compileCborTreeAutDescriptor A logT logD) (cborTreePub A logT v) w`
    implies `acceptsCbor A v = true`! -/
theorem compileCborTreeAutDescriptor_sound (A : CborTreeAut) (hBnd : A.BoundedFp61)
    (logT logD : Nat) (hTraceLt : 1 <<< logT < p61)
    (v : Dcbor.Cbor) (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT)
    (w : TableAssignment)
    (hSat : Sat (compileCborTreeAutDescriptor A logT logD) (cborTreePub A logT v) w) :
    acceptsCbor A v = true := by
  let d := compileCborTreeAutDescriptor A logT logD
  let pub := cborTreePub A logT v
  let ops := linearizeCborFrom A 0 v
  let M := ops.length
  have hMPos : 1 ≤ M := linearizeCborFrom_len_pos A v 0
  let stepTbl := d.tables[0]'(by decide)
  let deltaTbl := d.tables[1]'(by decide)
  have hFindStep : d.tables.find? (fun t => t.name == "cbor_step") = some stepTbl := rfl
  have hFindDelta : d.tables.find? (fun t => t.name == "aut_delta") = some deltaTbl := rfl
  -- 1. Extract `LinMem` `"tree_wires"` wire-equality for `in1`, `in2`, `in3`:
  have hBus := hSat.2.2.1 {
    name := "tree_wires"
    terms := [
      { op := "push", table := "cbor_step", multiplicity := .col "push_wire", tuple := [.col "idx", .col "out_val"] },
      { op := "pop", table := "cbor_step", multiplicity := .col "has1", tuple := [.col "src1", .col "arg1"] },
      { op := "pop", table := "cbor_step", multiplicity := .col "has2", tuple := [.col "src2", .col "arg2"] },
      { op := "pop", table := "cbor_step", multiplicity := .col "has3", tuple := [.col "src3", .col "arg3"] }
    ] } (by dsimp [d, compileCborTreeAutDescriptor]; simp)
  unfold linmemBusSat at hBus
  have hPubBool : ∀ colName ∈ ["push_wire", "has1", "has2", "has3"], ∀ i ∈ List.range (1 <<< logT),
      (let wt := evalEmitExpr (evalEmitColAt pub w stepTbl i) (.col colName)
       wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) = true := by
    intro colName hc i _
    obtain ⟨_, _, _, hPW, _, _, hH1, _, hH2, _, hH3, _, _, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w i
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [evalEmitExpr, hPW, pub, cborTreePub]
      split <;> try decide
      split <;> decide
    · rcases List.mem_cons.mp hc with rfl | hc
      · simp only [evalEmitExpr, hH1, pub, cborTreePub]
        split <;> try decide
        split <;> try decide
        split <;> try decide
        split <;> try decide
        split <;> try decide
        split <;> decide
      · rcases List.mem_cons.mp hc with rfl | hc
        · simp only [evalEmitExpr, hH2, pub, cborTreePub]
          repeat' (first | decide | split)
        · simp only [List.mem_singleton] at hc; subst hc
          simp only [evalEmitExpr, hH3, pub, cborTreePub]
          repeat' (first | decide | split)
  have hWireEq : ∀ (r : Nat) (hr : r < M) (s : Nat),
      (ops[r].in1 = some s → w "cbor_step" "arg1" r = w "cbor_step" "out_val" s) ∧
      (ops[r].in2 = some s → w "cbor_step" "arg2" r = w "cbor_step" "out_val" s) ∧
      (ops[r].in3 = some s → w "cbor_step" "arg3" r = w "cbor_step" "out_val" s) := by
    dsimp only [collectLinMemOp, linmemTermCollect] at hBus
    simp only [hFindStep, List.all_eq_true.mpr (hPubBool "push_wire" (by simp)),
      List.all_eq_true.mpr (hPubBool "has1" (by simp)),
      List.all_eq_true.mpr (hPubBool "has2" (by simp)),
      List.all_eq_true.mpr (hPubBool "has3" (by simp)), ↓reduceIte,
      Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hBus
    obtain ⟨_, hCountEq⟩ := hBus
    have hPopMemPush : ∀ {tup}, tup ∈
        ((List.range (1 <<< logT)).filter (fun i => evalEmitExpr (evalEmitColAt pub w stepTbl i) (.col "has1") == Fp61.ofNat 1)).map
          (fun i => evalEmitTuple (evalEmitColAt pub w stepTbl i) [.col "src1", .col "arg1"]) ++
        (((List.range (1 <<< logT)).filter (fun i => evalEmitExpr (evalEmitColAt pub w stepTbl i) (.col "has2") == Fp61.ofNat 1)).map
          (fun i => evalEmitTuple (evalEmitColAt pub w stepTbl i) [.col "src2", .col "arg2"]) ++
         (((List.range (1 <<< logT)).filter (fun i => evalEmitExpr (evalEmitColAt pub w stepTbl i) (.col "has3") == Fp61.ofNat 1)).map
          (fun i => evalEmitTuple (evalEmitColAt pub w stepTbl i) [.col "src3", .col "arg3"]) ++ [])) →
        ∃ k < 1 <<< logT, tup = [Fp61.ofNat k, w "cbor_step" "out_val" k] := by
      intro tup hInPops
      have hCnt := hCountEq tup (List.mem_append.mpr (.inr hInPops))
      have hPos : 0 < (_ ++ []).count tup := by rw [hCnt]; exact List.count_pos_iff.mpr hInPops
      have hInPush := List.count_pos_iff.mp hPos
      rw [List.append_nil] at hInPush
      rcases List.mem_map.mp hInPush with ⟨k, hkF, hTupEq⟩
      have hkLt := List.mem_range.mp (List.mem_of_mem_filter hkF)
      obtain ⟨hIdx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hOV, _⟩ := cbor_step_col_eval A logT logD pub w k
      exact ⟨k, hkLt, by simpa [evalEmitTuple, evalEmitExpr, hIdx, hOV] using hTupEq.symm⟩
    intro r hr s
    have hrRange : r ∈ List.range (1 <<< logT) := List.mem_range.mpr (Nat.lt_of_lt_of_le hr hFit)
    obtain ⟨_, _, _, _, _, _, hH1, hS1, hH2, hS2, hH3, hS3, hA1, hA2, hA3, _, _⟩ := cbor_step_col_eval A logT logD pub w r
    have hRefs := ValidStepSpec.refs_lt (linearizeCborFrom_refs_lt A v 0 r hr)
    refine ⟨fun hin1 => ?_, fun hin2 => ?_, fun hin3 => ?_⟩
    · have hsLt : s < p61 := by have := hRefs.1 s hin1; omega
      have hF1 : evalEmitExpr (evalEmitColAt pub w stepTbl r) (.col "has1") == Fp61.ofNat 1 := by
        simp [evalEmitExpr, hH1, pub, cborTreePub, show r < M from hr, List.getElem?_eq_getElem hr, hin1]
      have hS1V : pub "cbor_step" "src1" r = Fp61.ofNat s := by
        simp [pub, cborTreePub, show r < M from hr, List.getElem?_eq_getElem hr, hin1]
      obtain ⟨k, hkLt, hkEq⟩ := hPopMemPush (List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨r, List.mem_filter.mpr ⟨hrRange, hF1⟩, by simp [evalEmitTuple, evalEmitExpr, hS1, hA1, hS1V]⟩)))
      simp only [List.cons.injEq, and_true] at hkEq
      rw [fp61_ofNat_inj_lt hsLt (Nat.lt_trans hkLt hTraceLt) hkEq.1, hkEq.2]
    · have hsLt : s < p61 := by have := hRefs.2.1 s hin2; omega
      have hF2 : evalEmitExpr (evalEmitColAt pub w stepTbl r) (.col "has2") == Fp61.ofNat 1 := by
        simp [evalEmitExpr, hH2, pub, cborTreePub, show r < M from hr, List.getElem?_eq_getElem hr, hin2]
      have hS2V : pub "cbor_step" "src2" r = Fp61.ofNat s := by
        simp [pub, cborTreePub, show r < M from hr, List.getElem?_eq_getElem hr, hin2]
      obtain ⟨k, hkLt, hkEq⟩ := hPopMemPush (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨r, List.mem_filter.mpr ⟨hrRange, hF2⟩, by simp [evalEmitTuple, evalEmitExpr, hS2, hA2, hS2V]⟩)))))
      simp only [List.cons.injEq, and_true] at hkEq
      rw [fp61_ofNat_inj_lt hsLt (Nat.lt_trans hkLt hTraceLt) hkEq.1, hkEq.2]
    · have hsLt : s < p61 := by have := hRefs.2.2 s hin3; omega
      have hF3 : evalEmitExpr (evalEmitColAt pub w stepTbl r) (.col "has3") == Fp61.ofNat 1 := by
        simp [evalEmitExpr, hH3, pub, cborTreePub, show r < M from hr, List.getElem?_eq_getElem hr, hin3]
      have hS3V : pub "cbor_step" "src3" r = Fp61.ofNat s := by
        simp [pub, cborTreePub, show r < M from hr, List.getElem?_eq_getElem hr, hin3]
      obtain ⟨k, hkLt, hkEq⟩ := hPopMemPush (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨r, List.mem_filter.mpr ⟨hrRange, hF3⟩, by simp [evalEmitTuple, evalEmitExpr, hS3, hA3, hS3V]⟩)))))))
      simp only [List.cons.injEq, and_true] at hkEq
      rw [fp61_ofNat_inj_lt hsLt (Nat.lt_trans hkLt hTraceLt) hkEq.1, hkEq.2]
  -- 2. Extract `LogUp` `"cbor_aut_delta"` + polynomial gates on each active row `r < M`:
  let pull := d.logupPulls[0]'(by decide)
  have hPullSat := hSat.2.1 pull (by dsimp [d, pull, compileCborTreeAutDescriptor]; simp)
  have hRowDelta : ∀ (r : Nat) (hr : r < M),
      ∃ row ∈ cborAutTransitionRows A,
        row.map Fp61.ofNat = [Fp61.ofNat ops[r].tag, w "cbor_step" "arg1" r,
          w "cbor_step" "arg2" r, w "cbor_step" "arg3" r,
          w "cbor_step" "out_val" r, w "cbor_step" "out_acc" r] := by
    intro r hr
    obtain ⟨_, hLv, _, _, hTg, _, _, _, _, _, _, _, hA1, hA2, hA3, hOV, hOA⟩ := cbor_step_col_eval A logT logD pub w r
    have hAct : evalEmitExpr (evalEmitColAt pub w stepTbl r) pull.selector = Fp61.ofNat 1 := by
      simp [pull, compileCborTreeAutDescriptor, evalEmitExpr, hLv, pub, cborTreePub, show r < M from hr]
    obtain ⟨j, hj, hTupEq, _⟩ := logupPullSat_sound_row hFindStep hFindDelta hTraceLt hPullSat
      r (Nat.lt_of_lt_of_le hr hFit) hAct
    let rawRows := cborAutTransitionRows A
    let padded := (List.range (1 <<< logD)).map fun idx => rawRows[idx]?.getD [1, 0, 0, 0, A.hstartArr, 0]
    have hPadMem : padded[j]'(by simp [padded, hj]) ∈ cborAutTransitionRows A := padded_delta_mem A logD j hj
    obtain ⟨hLen6, _⟩ := cborAutTransitionRows_bounds hBnd _ hPadMem
    rcases hpj : padded[j]'(by simp [padded, hj]) with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      simp [hpj] at hLen6
    refine ⟨[c0, c1, c2, c3, c4, c5], hpj ▸ hPadMem, ?_⟩
    have hTgtEval : evalEmitTuple (evalEmitColAt pub w deltaTbl j) pull.targetTuple =
        [Fp61.ofNat c0, Fp61.ofNat c1, Fp61.ofNat c2, Fp61.ofNat c3, Fp61.ofNat c4, Fp61.ofNat c5] := by
      dsimp only [pull, deltaTbl, d, compileCborTreeAutDescriptor, evalEmitTuple, evalEmitExpr, evalEmitColAt, List.find?]
      simp [List.getElem?_map, show padded[j]? = some [c0, c1, c2, c3, c4, c5] by
        rw [List.getElem?_eq_getElem (by simp [padded, hj])]; exact congrArg some hpj]
    have hSrcEval : evalEmitTuple (evalEmitColAt pub w stepTbl r) pull.sourceTuple =
        [Fp61.ofNat ops[r].tag, w "cbor_step" "arg1" r, w "cbor_step" "arg2" r,
         w "cbor_step" "arg3" r, w "cbor_step" "out_val" r, w "cbor_step" "out_acc" r] := by
      dsimp only [pull, compileCborTreeAutDescriptor, evalEmitTuple, evalEmitExpr]
      rw [hTg, hA1, hA2, hA3, hOV, hOA]
      simp [pub, cborTreePub, show r < M from hr, List.getElem?_eq_getElem hr]
    exact hTgtEval.symm.trans (hTupEq.trans hSrcEval)
  -- 3. Deduce `evalStepOps A ops [] = some wVals` and `acceptsCbor A v = true`:
  let wVals := (List.range M).map fun i => (w "cbor_step" "out_val" i).val
  have hOutValFp : ∀ (i : Nat) (hi : i < M), Fp61.ofNat (wVals[i]'(by simp [wVals, hi])) = w "cbor_step" "out_val" i ∧
      wVals[i]'(by simp [wVals, hi]) < p61 := by
    intro i hi
    obtain ⟨row, hMem, hMapEq⟩ := hRowDelta i hi
    obtain ⟨hL6, hLtP⟩ := cborAutTransitionRows_bounds hBnd row hMem
    rcases row with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hL6
    simp only [List.map_cons, List.cons.injEq] at hMapEq
    have hc4 : c4 < p61 := hLtP c4 (by simp)
    have hValEq : (w "cbor_step" "out_val" i).val = c4 := by
      rw [← hMapEq.2.2.2.2.1]; exact Nat.mod_eq_of_lt hc4
    simp only [wVals, List.getElem_map, List.getElem_range, hValEq]
    exact ⟨hMapEq.2.2.2.2.1, hc4⟩
  have hStepAll : ∀ (r : Nat) (hr : r < M),
      evalStepOps A [ops[r]] (wVals.take r) = some (wVals.take r ++ [wVals[r]'(by simp [wVals, hr])]) := by
    intro r hr
    obtain ⟨row, hMem, hMapEq⟩ := hRowDelta r hr
    have hValidOp := linearizeCborFrom_validStep A hBnd.1 v 0 ops[r] (List.getElem_mem hr)
    have hRefs := ValidStepSpec.refs_lt (linearizeCborFrom_refs_lt A v 0 r hr)
    have hSymGate := hSat.1 { name := "leaf_sym_bind", table := "cbor_step",
      expr := .mul [.col "live", .sub (.const 1) (.col "has1"), .sub (.col "arg1") (.col "sym")] }
      (by dsimp [d, compileCborTreeAutDescriptor]; simp)
    unfold polyGateSat at hSymGate; rw [hFindStep] at hSymGate; dsimp only at hSymGate
    have hSymR := beq_iff_eq.mp (List.all_eq_true.mp hSymGate r (List.mem_range.mpr (Nat.lt_of_lt_of_le hr hFit)))
    obtain ⟨_, hLv, _, _, _, hSy, hH1, _, _, _, _, _, hA1, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w r
    simp only [evalEmitExpr, evalEmitMul, hLv, hH1, hA1, hSy] at hSymR
    have hTakeAt : ∀ (s : Nat) (hs : s < r), (wVals.take r)[s]? = some (wVals[s]'(by simp [wVals]; omega)) := by
      intro s hs; rw [List.getElem?_take_of_lt hs, List.getElem?_eq_getElem (by simp [wVals]; omega)]
    cases hop : ops[r] with | mk tg sy i1 i2 i3 =>
    rw [hop] at hValidOp hMapEq
    cases hValidOp with
    | leaf s hs =>
      have hArgSym : w "cbor_step" "arg1" r = Fp61.ofNat s := by
        simp only [pub, cborTreePub, show r < M from hr, List.getElem?_eq_getElem hr, hop, Option.isSome,
          ↓reduceIte, CommRingOps.sub_zero, LawfulCommRing.one_mul, LawfulCommRing.mul_one] at hSymR
        exact (CommRingOps.sub_eq_zero_iff _ _).mp hSymR
      rw [hArgSym, ← (hOutValFp r hr).1] at hMapEq
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨s', hs', q', hd', rfl⟩ | rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        rfl | ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      · have hsEq := fp61_ofNat_inj_lt hs' (Nat.lt_trans hs hBnd.2.2.2) hMapEq.2.1
        have hqEq := fp61_ofNat_inj_lt (hBnd.1.2.2.2.2.2.2.1 s' hs' q' hd') (hOutValFp r hr).2 hMapEq.2.2.2.2.1
        subst hsEq hqEq; simp [evalStepOps, hd']
      all_goals exact absurd hMapEq.1 (by decide)
    | arrStart =>
      rw [← (hOutValFp r hr).1] at hMapEq
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        rfl | ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      · exact absurd hMapEq.1 (by decide)
      · have hEq := fp61_ofNat_inj_lt (Nat.lt_trans hBnd.1.2.2.2.1 hBnd.2.2.1) (hOutValFp r hr).2 hMapEq.2.2.2.2.1
        rw [← hEq]; rfl
      all_goals exact absurd hMapEq.1 (by decide)
    | arrStep s1 s2 =>
      have hs1Lt : s1 < r := hRefs.1 s1 (by simp [hop])
      have hs2Lt : s2 < r := hRefs.2.1 s2 (by simp [hop])
      have hw1 := (hWireEq r hr s1).1 (by simp [hop])
      have hw2 := (hWireEq r hr s2).2.1 (by simp [hop])
      rw [hw1, hw2, ← (hOutValFp s1 (by omega)).1, ← (hOutValFp s2 (by omega)).1, ← (hOutValFp r hr).1] at hMapEq
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨_, _, _, _, rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        rfl | ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · have e1 := fp61_ofNat_inj_lt (Nat.lt_trans hh hBnd.2.2.1) (hOutValFp s1 (by omega)).2 hMapEq.2.1
        have e2 := fp61_ofNat_inj_lt (Nat.lt_trans hq hBnd.2.1) (hOutValFp s2 (by omega)).2 hMapEq.2.2.1
        have e3 := fp61_ofNat_inj_lt (Nat.lt_trans (hBnd.1.2.2.2.2.2.2.2.1 h hh q hq h' hst) hBnd.2.2.1)
          (hOutValFp r hr).2 hMapEq.2.2.2.2.1
        subst e1 e2 e3; simp [evalStepOps, hTakeAt s1 hs1Lt, hTakeAt s2 hs2Lt, hst]
      all_goals exact absurd hMapEq.1 (by decide)
    | arrEnd s1 =>
      have hs1Lt : s1 < r := hRefs.1 s1 (by simp [hop])
      have hw1 := (hWireEq r hr s1).1 (by simp [hop])
      rw [hw1, ← (hOutValFp s1 (by omega)).1, ← (hOutValFp r hr).1] at hMapEq
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
        rfl | ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · have e1 := fp61_ofNat_inj_lt (Nat.lt_trans hh hBnd.2.2.1) (hOutValFp s1 (by omega)).2 hMapEq.2.1
        have e2 := fp61_ofNat_inj_lt (Nat.lt_trans (hBnd.1.2.2.2.2.2.2.2.2.1 h hh q hf) hBnd.2.1)
          (hOutValFp r hr).2 hMapEq.2.2.2.2.1
        subst e1 e2; simp [evalStepOps, hTakeAt s1 hs1Lt, hf]
      all_goals exact absurd hMapEq.1 (by decide)
    | mapStart =>
      rw [← (hOutValFp r hr).1] at hMapEq
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        rfl | ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · have hEq := fp61_ofNat_inj_lt (Nat.lt_trans hBnd.1.2.2.2.2.1 hBnd.2.2.1) (hOutValFp r hr).2 hMapEq.2.2.2.2.1
        rw [← hEq]; rfl
      all_goals exact absurd hMapEq.1 (by decide)
    | mapStep s1 s2 s3 =>
      have hs1Lt : s1 < r := hRefs.1 s1 (by simp [hop])
      have hs2Lt : s2 < r := hRefs.2.1 s2 (by simp [hop])
      have hs3Lt : s3 < r := hRefs.2.2 s3 (by simp [hop])
      rw [(hWireEq r hr s1).1 (by simp [hop]), (hWireEq r hr s2).2.1 (by simp [hop]),
          (hWireEq r hr s3).2.2 (by simp [hop]),
          ← (hOutValFp s1 (by omega)).1, ← (hOutValFp s2 (by omega)).1,
          ← (hOutValFp s3 (by omega)).1, ← (hOutValFp r hr).1] at hMapEq
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · have e1 := fp61_ofNat_inj_lt (Nat.lt_trans hh hBnd.2.2.1) (hOutValFp s1 (by omega)).2 hMapEq.2.1
        have e2 := fp61_ofNat_inj_lt (Nat.lt_trans hqk hBnd.2.1) (hOutValFp s2 (by omega)).2 hMapEq.2.2.1
        have e3 := fp61_ofNat_inj_lt (Nat.lt_trans hqv hBnd.2.1) (hOutValFp s3 (by omega)).2 hMapEq.2.2.2.1
        have e4 := fp61_ofNat_inj_lt (Nat.lt_trans (hBnd.1.2.2.2.2.2.2.2.2.2.1 h hh qk hqk qv hqv h' hst) hBnd.2.2.1)
          (hOutValFp r hr).2 hMapEq.2.2.2.2.1
        subst e1 e2 e3 e4; simp [evalStepOps, hTakeAt s1 hs1Lt, hTakeAt s2 hs2Lt, hTakeAt s3 hs3Lt, hst]
      · exact absurd hMapEq.1 (by decide)
    | mapEnd s1 =>
      have hs1Lt : s1 < r := hRefs.1 s1 (by simp [hop])
      rw [(hWireEq r hr s1).1 (by simp [hop]), ← (hOutValFp s1 (by omega)).1, ← (hOutValFp r hr).1] at hMapEq
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨_, _, _, _, rfl⟩ | rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        rfl | ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · exact absurd hMapEq.1 (by decide)
      · have e1 := fp61_ofNat_inj_lt (Nat.lt_trans hh hBnd.2.2.1) (hOutValFp s1 (by omega)).2 hMapEq.2.1
        have e2 := fp61_ofNat_inj_lt (Nat.lt_trans (hBnd.1.2.2.2.2.2.2.2.2.2.2 h hh q hf) hBnd.2.1)
          (hOutValFp r hr).2 hMapEq.2.2.2.2.1
        subst e1 e2; simp [evalStepOps, hTakeAt s1 hs1Lt, hf]
  have hEvalOps := evalStepOps_from_steps A ops wVals (by simp [wVals, M]) hStepAll
  have hLin := evalStepOps_linearize A v []
  dsimp only [List.length_nil, Nat.zero_add] at hLin
  cases hEv : evalCbor A v with
  | none =>
    have hNone := hLin.1 hEv
    rw [hEvalOps] at hNone; cases hNone
  | some qRoot =>
    obtain ⟨out, hOut, _, _, hLastOut⟩ := hLin.2 qRoot hEv
    rw [hEvalOps] at hOut; injection hOut with hWOut; subst hWOut
    rw [List.getElem?_eq_getElem (by simp [wVals, M]; omega), Option.some.injEq] at hLastOut
    have hrLast : M - 1 < M := by omega
    have hRootGate := hSat.1 { name := "root_accepts", table := "cbor_step",
      expr := .mul [.col "is_root", .sub (.const 1) (.col "out_acc")] }
      (by dsimp [d, compileCborTreeAutDescriptor]; simp)
    unfold polyGateSat at hRootGate; rw [hFindStep] at hRootGate; dsimp only at hRootGate
    have hRootR := beq_iff_eq.mp (List.all_eq_true.mp hRootGate (M - 1) (List.mem_range.mpr (by omega)))
    obtain ⟨_, _, hRt, _, _, _, _, _, _, _, _, _, _, _, _, _, hOA⟩ := cbor_step_col_eval A logT logD pub w (M - 1)
    simp only [evalEmitExpr, evalEmitMul, hRt, hOA, pub, cborTreePub, show M - 1 < M from hrLast,
      show M - 1 + 1 = M by omega, beq_self_eq_true, ↓reduceIte, LawfulCommRing.one_mul,
      LawfulCommRing.mul_one] at hRootR
    have hAccOne : w "cbor_step" "out_acc" (M - 1) = Fp61.ofNat 1 :=
      ((CommRingOps.sub_eq_zero_iff _ _).mp hRootR).symm
    obtain ⟨row, hMem, hMapEq⟩ := hRowDelta (M - 1) hrLast
    rw [← (hOutValFp (M - 1) hrLast).1, hLastOut, hAccOne] at hMapEq
    have hTagLast := linearizeCborFrom_last_tag A 0 v
    rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
      ⟨_, _, q, hd, rfl⟩ | rfl | ⟨_, _, _, _, _, _, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
      rfl | ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ <;>
      simp only [List.map_cons, List.cons.injEq] at hMapEq
    · have hqEq := fp61_ofNat_inj_lt (Nat.lt_trans (hBnd.1.2.2.2.2.2.2.1 _ ‹_› q hd) hBnd.2.1)
        (hLastOut ▸ (hOutValFp (M - 1) hrLast).2) hMapEq.2.2.2.2.1
      subst hqEq; unfold acceptsCbor; rw [hEv]
      cases hA : A.acc q <;> simp [hA] at hMapEq ⊢
      exact absurd hMapEq.2.2.2.2.2.1 (by decide)
    · rcases hTagLast with h0 | h3 | h6 <;> [rw [h0] at hMapEq; rw [h3] at hMapEq; rw [h6] at hMapEq] <;>
        exact absurd hMapEq.1 (by decide)
    · rcases hTagLast with h0 | h3 | h6 <;> [rw [h0] at hMapEq; rw [h3] at hMapEq; rw [h6] at hMapEq] <;>
        exact absurd hMapEq.1 (by decide)
    · have hqEq := fp61_ofNat_inj_lt (Nat.lt_trans (hBnd.1.2.2.2.2.2.2.2.2.1 h hh q hf) hBnd.2.1)
        (hLastOut ▸ (hOutValFp (M - 1) hrLast).2) hMapEq.2.2.2.2.1
      subst hqEq; unfold acceptsCbor; rw [hEv]
      cases hA : A.acc q <;> simp [hA] at hMapEq ⊢
      exact absurd hMapEq.2.2.2.2.2.1 (by decide)
    · rcases hTagLast with h0 | h3 | h6 <;> [rw [h0] at hMapEq; rw [h3] at hMapEq; rw [h6] at hMapEq] <;>
        exact absurd hMapEq.1 (by decide)
    · rcases hTagLast with h0 | h3 | h6 <;> [rw [h0] at hMapEq; rw [h3] at hMapEq; rw [h6] at hMapEq] <;>
        exact absurd hMapEq.1 (by decide)
    · have hqEq := fp61_ofNat_inj_lt (Nat.lt_trans (hBnd.1.2.2.2.2.2.2.2.2.2.2 h hh q hf) hBnd.2.1)
        (hLastOut ▸ (hOutValFp (M - 1) hrLast).2) hMapEq.2.2.2.2.1
      subst hqEq; unfold acceptsCbor; rw [hEv]
      cases hA : A.acc q <;> simp [hA] at hMapEq ⊢
      exact absurd hMapEq.2.2.2.2.2.1 (by decide)

private def isHedgeTag (t : Nat) : Bool := t == 1 || t == 2 || t == 4 || t == 5
private def isStateTag (t : Nat) : Bool := t == 0 || t == 3 || t == 6

private def StepRefSorts (ops : List CborStepSpec) : Prop :=
  ∀ (r : Nat) (hr : r < ops.length),
    (∀ s1, ops[r].in1 = some s1 → ∃ hs1 : s1 < r, isHedgeTag (ops[s1]'(by omega)).tag = true) ∧
    (∀ s2, ops[r].in2 = some s2 → ∃ hs2 : s2 < r, isStateTag (ops[s2]'(by omega)).tag = true) ∧
    (∀ s3, ops[r].in3 = some s3 → ∃ hs3 : s3 < r, isStateTag (ops[s3]'(by omega)).tag = true)

private theorem isStateTag_of_last (A : CborTreeAut) (base : Nat) (v : Dcbor.Cbor) :
    let ops := linearizeCborFrom A base v
    isStateTag (ops[ops.length - 1]'(by have := linearizeCborFrom_len_pos A v base; omega)).tag = true := by
  rcases linearizeCborFrom_last_tag A base v with h0 | h3 | h6 <;> simp [isStateTag, h0, h3, h6]

mutual
private theorem linearizeCborFrom_sorts (A : CborTreeAut) :
    ∀ (v : Dcbor.Cbor) (base : Nat) (pfx : List CborStepSpec),
      pfx.length = base →
      StepRefSorts (pfx ++ linearizeCborFrom A base v) ↔ StepRefSorts pfx
  | .uint _, base, pfx, hPfx | .nint _, base, pfx, hPfx
  | .bytes _, base, pfx, hPfx | .text _, base, pfx, hPfx => by
    constructor
    · intro h r hr
      have hr' : r < (pfx ++ linearizeCborFrom A base _).length := by simp; omega
      obtain ⟨h1, h2, h3⟩ := h r hr'
      simp only [List.getElem_append_left hr] at h1 h2 h3
      exact ⟨fun s1 e => let ⟨hlt, hs⟩ := h1 s1 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hr)] using hs⟩,
             fun s2 e => let ⟨hlt, hs⟩ := h2 s2 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hr)] using hs⟩,
             fun s3 e => let ⟨hlt, hs⟩ := h3 s3 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hr)] using hs⟩⟩
    · intro h r hr
      simp only [linearizeCborFrom, List.length_append, List.length_singleton] at hr
      by_cases hrP : r < pfx.length
      · obtain ⟨h1, h2, h3⟩ := h r hrP
        simp only [List.getElem_append_left hrP]
        exact ⟨fun s1 e => let ⟨hlt, hs⟩ := h1 s1 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrP)] using hs⟩,
               fun s2 e => let ⟨hlt, hs⟩ := h2 s2 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrP)] using hs⟩,
               fun s3 e => let ⟨hlt, hs⟩ := h3 s3 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrP)] using hs⟩⟩
      · have hrEq : r = pfx.length := by omega
        subst hrEq; simp [linearizeCborFrom, List.getElem_append_right]
  | .array xs, base, pfx, hPfx => by
    constructor
    · intro h r hr
      have hr' : r < (pfx ++ linearizeCborFrom A base (.array xs)).length := by simp; omega
      obtain ⟨h1, h2, h3⟩ := h r hr'
      simp only [List.getElem_append_left hr] at h1 h2 h3
      exact ⟨fun s1 e => let ⟨hlt, hs⟩ := h1 s1 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hr)] using hs⟩,
             fun s2 e => let ⟨hlt, hs⟩ := h2 s2 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hr)] using hs⟩,
             fun s3 e => let ⟨hlt, hs⟩ := h3 s3 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hr)] using hs⟩⟩
    · intro hPfxOk
      dsimp only [linearizeCborFrom]
      have hPfx1 : StepRefSorts (pfx ++ [{ tag := 1 }]) := by
        intro r hr
        by_cases hrP : r < pfx.length
        · obtain ⟨h1, h2, h3⟩ := hPfxOk r hrP
          simp only [List.getElem_append_left hrP]
          exact ⟨fun s1 e => let ⟨hlt, hs⟩ := h1 s1 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrP)] using hs⟩,
                 fun s2 e => let ⟨hlt, hs⟩ := h2 s2 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrP)] using hs⟩,
                 fun s3 e => let ⟨hlt, hs⟩ := h3 s3 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrP)] using hs⟩⟩
        · have hrEq : r = pfx.length := by simp at hr; omega
          subst hrEq; simp [List.getElem_append_right]
      obtain ⟨hMidOk, hLastLt, hLastHedge⟩ := linearizeArrFrom_sorts A xs (base + 1) base
        (pfx ++ [{ tag := 1 }]) (by simp [hPfx]) (by simp [hPfx])
        (by simp [hPfx, List.getElem_append_right, isHedgeTag]) hPfx1
      rcases hr : linearizeArrFrom A (base + 1) base xs with ⟨ops, hFinal⟩
      rw [hr] at hMidOk hLastLt hLastHedge ⊢
      have hAssoc : pfx ++ ({ tag := 1 } :: (ops ++ [{ tag := 3, in1 := some hFinal }])) =
          ((pfx ++ [{ tag := 1 }]) ++ ops) ++ [{ tag := 3, in1 := some hFinal }] := by simp [List.append_assoc]
      rw [hAssoc]
      intro r hrLen
      let mid := (pfx ++ [{ tag := 1 }]) ++ ops
      by_cases hrM : r < mid.length
      · obtain ⟨h1, h2, h3⟩ := hMidOk r hrM
        simp only [List.getElem_append_left hrM]
        exact ⟨fun s1 e => let ⟨hlt, hs⟩ := h1 s1 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrM)] using hs⟩,
               fun s2 e => let ⟨hlt, hs⟩ := h2 s2 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrM)] using hs⟩,
               fun s3 e => let ⟨hlt, hs⟩ := h3 s3 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrM)] using hs⟩⟩
      · have hrEq : r = mid.length := by simp [mid] at hrLen ⊢; omega
        subst hrEq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        refine ⟨fun s1 e => ?_, fun _ e => by cases e, fun _ e => by cases e⟩
        injection e with e; subst e
        exact ⟨by simpa [mid, hPfx] using hLastLt, by simpa [List.getElem_append_left hLastLt] using hLastHedge⟩
  | .map kvs, base, pfx, hPfx => by
    constructor
    · intro h r hr
      have hr' : r < (pfx ++ linearizeCborFrom A base (.map kvs)).length := by simp; omega
      obtain ⟨h1, h2, h3⟩ := h r hr'
      simp only [List.getElem_append_left hr] at h1 h2 h3
      exact ⟨fun s1 e => let ⟨hlt, hs⟩ := h1 s1 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hr)] using hs⟩,
             fun s2 e => let ⟨hlt, hs⟩ := h2 s2 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hr)] using hs⟩,
             fun s3 e => let ⟨hlt, hs⟩ := h3 s3 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hr)] using hs⟩⟩
    · intro hPfxOk
      dsimp only [linearizeCborFrom]
      have hPfx1 : StepRefSorts (pfx ++ [{ tag := 4 }]) := by
        intro r hr
        by_cases hrP : r < pfx.length
        · obtain ⟨h1, h2, h3⟩ := hPfxOk r hrP
          simp only [List.getElem_append_left hrP]
          exact ⟨fun s1 e => let ⟨hlt, hs⟩ := h1 s1 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrP)] using hs⟩,
                 fun s2 e => let ⟨hlt, hs⟩ := h2 s2 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrP)] using hs⟩,
                 fun s3 e => let ⟨hlt, hs⟩ := h3 s3 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrP)] using hs⟩⟩
        · have hrEq : r = pfx.length := by simp at hr; omega
          subst hrEq; simp [List.getElem_append_right]
      obtain ⟨hMidOk, hLastLt, hLastHedge⟩ := linearizeMapFrom_sorts A kvs (base + 1) base
        (pfx ++ [{ tag := 4 }]) (by simp [hPfx]) (by simp [hPfx])
        (by simp [hPfx, List.getElem_append_right, isHedgeTag]) hPfx1
      rcases hr : linearizeMapFrom A (base + 1) base kvs with ⟨ops, hFinal⟩
      rw [hr] at hMidOk hLastLt hLastHedge ⊢
      have hAssoc : pfx ++ ({ tag := 4 } :: (ops ++ [{ tag := 6, in1 := some hFinal }])) =
          ((pfx ++ [{ tag := 4 }]) ++ ops) ++ [{ tag := 6, in1 := some hFinal }] := by simp [List.append_assoc]
      rw [hAssoc]
      intro r hrLen
      let mid := (pfx ++ [{ tag := 4 }]) ++ ops
      by_cases hrM : r < mid.length
      · obtain ⟨h1, h2, h3⟩ := hMidOk r hrM
        simp only [List.getElem_append_left hrM]
        exact ⟨fun s1 e => let ⟨hlt, hs⟩ := h1 s1 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrM)] using hs⟩,
               fun s2 e => let ⟨hlt, hs⟩ := h2 s2 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrM)] using hs⟩,
               fun s3 e => let ⟨hlt, hs⟩ := h3 s3 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrM)] using hs⟩⟩
      · have hrEq : r = mid.length := by simp [mid] at hrLen ⊢; omega
        subst hrEq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
        refine ⟨fun s1 e => ?_, fun _ e => by cases e, fun _ e => by cases e⟩
        injection e with e; subst e
        exact ⟨by simpa [mid, hPfx] using hLastLt, by simpa [List.getElem_append_left hLastLt] using hLastHedge⟩

private theorem linearizeArrFrom_sorts (A : CborTreeAut) :
    ∀ (xs : List Dcbor.Cbor) (cur hIdx : Nat) (pfx : List CborStepSpec),
      pfx.length = cur → (hh : hIdx < pfx.length) → isHedgeTag pfx[hIdx].tag = true →
      StepRefSorts pfx →
      let (ops, hFinal) := linearizeArrFrom A cur hIdx xs
      StepRefSorts (pfx ++ ops) ∧
      ∃ hf : hFinal < (pfx ++ ops).length, isHedgeTag ((pfx ++ ops)[hFinal]).tag = true
  | [], cur, hIdx, pfx, _, hh, hHedge, hPfx => by
    simp [linearizeArrFrom, hPfx, hh, hHedge]
  | x :: xs, cur, hIdx, pfx, hLen, hh, hHedge, hPfx => by
    dsimp only [linearizeArrFrom]
    let sub := linearizeCborFrom A cur x
    have hSubPos := linearizeCborFrom_len_pos A x cur
    have hPfxSub : StepRefSorts (pfx ++ sub) := (linearizeCborFrom_sorts A x cur pfx hLen).mpr hPfx
    let qIdx := cur + sub.length - 1
    let stepOp : CborStepSpec := { tag := 2, in1 := some hIdx, in2 := some qIdx }
    have hQState : isStateTag ((pfx ++ sub)[qIdx]'(by simp [qIdx, hLen]; omega)).tag = true := by
      have hSt := isStateTag_of_last A cur x
      simpa [qIdx, hLen, List.getElem_append_right (Nat.le_sub_one_of_lt (by omega : cur < cur + sub.length)),
        show cur + sub.length - 1 - cur = sub.length - 1 by omega] using hSt
    have hPfxStep : StepRefSorts ((pfx ++ sub) ++ [stepOp]) := by
      intro r hr
      by_cases hrL : r < (pfx ++ sub).length
      · obtain ⟨h1, h2, h3⟩ := hPfxSub r hrL
        simp only [List.getElem_append_left hrL]
        exact ⟨fun s1 e => let ⟨hlt, hs⟩ := h1 s1 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrL)] using hs⟩,
               fun s2 e => let ⟨hlt, hs⟩ := h2 s2 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrL)] using hs⟩,
               fun s3 e => let ⟨hlt, hs⟩ := h3 s3 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrL)] using hs⟩⟩
      · have hrEq : r = (pfx ++ sub).length := by simp at hr; omega
        subst hrEq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero, stepOp]
        refine ⟨fun s1 e => ?_, fun s2 e => ?_, fun _ e => by cases e⟩
        · injection e with e; subst e
          have hh' : hIdx < (pfx ++ sub).length := by simp; omega
          exact ⟨hh', by simpa [List.getElem_append_left hh, List.getElem_append_left hh'] using hHedge⟩
        · injection e with e; subst e
          have hq' : qIdx < (pfx ++ sub).length := by simp [qIdx, hLen]; omega
          exact ⟨hq', by simpa [List.getElem_append_left hq'] using hQState⟩
    let stepIdx := cur + sub.length
    have ih := linearizeArrFrom_sorts A xs (stepIdx + 1) stepIdx ((pfx ++ sub) ++ [stepOp])
      (by simp [stepIdx, hLen]) (by simp [stepIdx, hLen])
      (by simp [stepIdx, hLen, List.getElem_append_right, stepOp, isHedgeTag]) hPfxStep
    rcases hr : linearizeArrFrom A (stepIdx + 1) stepIdx xs with ⟨rest, hFinal⟩
    rw [hr] at ih
    simpa [List.append_assoc] using ih

private theorem linearizeMapFrom_sorts (A : CborTreeAut) :
    ∀ (kvs : List (Dcbor.Cbor × Dcbor.Cbor)) (cur hIdx : Nat) (pfx : List CborStepSpec),
      pfx.length = cur → (hh : hIdx < pfx.length) → isHedgeTag pfx[hIdx].tag = true →
      StepRefSorts pfx →
      let (ops, hFinal) := linearizeMapFrom A cur hIdx kvs
      StepRefSorts (pfx ++ ops) ∧
      ∃ hf : hFinal < (pfx ++ ops).length, isHedgeTag ((pfx ++ ops)[hFinal]).tag = true
  | [], cur, hIdx, pfx, _, hh, hHedge, hPfx => by
    simp [linearizeMapFrom, hPfx, hh, hHedge]
  | (key, val) :: kvs, cur, hIdx, pfx, hLen, hh, hHedge, hPfx => by
    dsimp only [linearizeMapFrom]
    let subK := linearizeCborFrom A cur key
    have hKPos := linearizeCborFrom_len_pos A key cur
    let curV := cur + subK.length
    let subV := linearizeCborFrom A curV val
    have hVPos := linearizeCborFrom_len_pos A val curV
    have hPfxK : StepRefSorts (pfx ++ subK) := (linearizeCborFrom_sorts A key cur pfx hLen).mpr hPfx
    have hPfxKV : StepRefSorts ((pfx ++ subK) ++ subV) :=
      (linearizeCborFrom_sorts A val curV (pfx ++ subK) (by simp [curV, hLen])).mpr hPfxK
    let qkIdx := cur + subK.length - 1
    let qvIdx := curV + subV.length - 1
    let stepOp : CborStepSpec := { tag := 5, in1 := some hIdx, in2 := some qkIdx, in3 := some qvIdx }
    have hQkState : isStateTag (((pfx ++ subK) ++ subV)[qkIdx]'(by simp [qkIdx, hLen]; omega)).tag = true := by
      have hSt := isStateTag_of_last A cur key
      have hLtK : qkIdx < (pfx ++ subK).length := by simp [qkIdx, hLen]; omega
      rw [List.getElem_append_left hLtK]
      simpa [qkIdx, hLen, List.getElem_append_right (by omega : pfx.length ≤ qkIdx),
        show cur + subK.length - 1 - cur = subK.length - 1 by omega] using hSt
    have hQvState : isStateTag (((pfx ++ subK) ++ subV)[qvIdx]'(by simp [qvIdx, curV, hLen]; omega)).tag = true := by
      have hSt := isStateTag_of_last A curV val
      simpa [qvIdx, curV, hLen, List.getElem_append_right (by simp [curV, hLen]; omega : (pfx ++ subK).length ≤ qvIdx),
        show cur + subK.length + subV.length - 1 - (cur + subK.length) = subV.length - 1 by omega] using hSt
    have hPfxStep : StepRefSorts (((pfx ++ subK) ++ subV) ++ [stepOp]) := by
      intro r hr
      let baseKV := (pfx ++ subK) ++ subV
      by_cases hrL : r < baseKV.length
      · obtain ⟨h1, h2, h3⟩ := hPfxKV r hrL
        simp only [List.getElem_append_left hrL]
        exact ⟨fun s1 e => let ⟨hlt, hs⟩ := h1 s1 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrL)] using hs⟩,
               fun s2 e => let ⟨hlt, hs⟩ := h2 s2 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrL)] using hs⟩,
               fun s3 e => let ⟨hlt, hs⟩ := h3 s3 e; ⟨hlt, by simpa [List.getElem_append_left (Nat.lt_trans hlt hrL)] using hs⟩⟩
      · have hrEq : r = baseKV.length := by simp [baseKV] at hr; omega
        subst hrEq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero, stepOp]
        refine ⟨fun s1 e => ?_, fun s2 e => ?_, fun s3 e => ?_⟩
        · injection e with e; subst e
          have hh' : hIdx < baseKV.length := by simp [baseKV]; omega
          have hh1 : hIdx < (pfx ++ subK).length := by simp; omega
          exact ⟨hh', by simpa [baseKV, List.getElem_append_left hh', List.getElem_append_left hh1, List.getElem_append_left hh] using hHedge⟩
        · injection e with e; subst e
          have hqk' : qkIdx < baseKV.length := by simp [baseKV, qkIdx, hLen]; omega
          exact ⟨hqk', by simpa [baseKV, List.getElem_append_left hqk'] using hQkState⟩
        · injection e with e; subst e
          have hqv' : qvIdx < baseKV.length := by simp [baseKV, qvIdx, curV, hLen]; omega
          exact ⟨hqv', by simpa [baseKV, List.getElem_append_left hqv'] using hQvState⟩
    let stepIdx := curV + subV.length
    have ih := linearizeMapFrom_sorts A kvs (stepIdx + 1) stepIdx (((pfx ++ subK) ++ subV) ++ [stepOp])
      (by simp [stepIdx, curV, hLen]) (by simp [stepIdx, curV, hLen])
      (by simp [stepIdx, curV, hLen, List.getElem_append_right, stepOp, isHedgeTag]) hPfxStep
    rcases hr : linearizeMapFrom A (stepIdx + 1) stepIdx kvs with ⟨rest, hFinal⟩
    rw [hr] at ih
    simpa [List.append_assoc] using ih
end

private theorem evalStepOps_step_in_delta (A : CborTreeAut) (hBnd : A.BoundedFp61)
    (v : Dcbor.Cbor) (outVals : List Nat)
    (hEval : evalStepOps A (linearizeCborFrom A 0 v) [] = some outVals) :
    let ops := linearizeCborFrom A 0 v
    outVals.length = ops.length ∧
    ∀ (r : Nat) (hr : r < ops.length),
      (isHedgeTag ops[r].tag = true → outVals[r]'(by have := (evalStepOps_len_ge A ops [] outVals hEval).1; omega) < A.numH) ∧
      (isStateTag ops[r].tag = true → outVals[r]'(by have := (evalStepOps_len_ge A ops [] outVals hEval).1; omega) < A.numQ) ∧
      cborStepSrcTuple A ops outVals r ∈ (cborAutTransitionRows A).map fun rw => rw.map Fp61.ofNat := by
  let ops := linearizeCborFrom A 0 v
  have hLen : outVals.length = ops.length := by
    simpa using (evalStepOps_len_ge A ops [] outVals hEval).1
  have hSorts : StepRefSorts ops := by
    simpa [ops] using (linearizeCborFrom_sorts A v 0 [] rfl).mpr (fun _ h => nomatch h)
  refine ⟨hLen, fun r => ?_⟩
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    have hSplit : ops = ops.take r ++ (ops[r] :: ops.drop (r + 1)) := by
      conv_lhs => rw [← List.take_append_drop r ops, List.drop_eq_getElem_cons hr]
    have hEvSplit := hEval
    rw [hSplit, evalStepOps_append] at hEvSplit
    simp only [Option.bind_eq_some_iff] at hEvSplit
    rcases hEvSplit with ⟨pre, hPre, hRest⟩
    obtain ⟨hPreLen, hPrePfx⟩ := evalStepOps_len_ge A (ops.take r) [] pre hPre
    simp only [List.length_nil, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hr)] at hPreLen
    dsimp only [evalStepOps] at hRest
    split at hRest
    · cases hRest
    · rename_i stepV hNext
      obtain ⟨_, hPostPfx⟩ := evalStepOps_len_ge A (ops.drop (r + 1)) (pre ++ [stepV]) outVals hRest
      have hOutR : outVals[r]'(by omega) = stepV := by
        have h1 := getElem?_of_isPrefix hPostPfx (by simp [hPreLen] : r < (pre ++ [stepV]).length)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_append_right (Nat.le_of_eq hPreLen.symm)] at h1
        simpa [hPreLen] using Option.some.inj h1
      have hPreAt : ∀ (s : Nat) (hs : s < r), pre[s]? = some (outVals[s]'(by omega)) := by
        intro s hs
        rw [← getElem?_of_isPrefix hPrePfx (by omega), List.getElem?_eq_getElem (by omega)]
      have hValid := linearizeCborFrom_validStep A hBnd.1 v 0 ops[r] (List.getElem_mem hr)
      obtain ⟨hRef1, hRef2, hRef3⟩ := hSorts r hr
      have hSrcUnfold : cborStepSrcTuple A ops outVals r =
          [Fp61.ofNat ops[r].tag,
           Fp61.ofNat (match ops[r].in1 with | some s1 => outVals[s1]?.getD 0 | none => ops[r].sym),
           Fp61.ofNat (match ops[r].in2 with | some s2 => outVals[s2]?.getD 0 | none => 0),
           Fp61.ofNat (match ops[r].in3 with | some s3 => outVals[s3]?.getD 0 | none => 0),
           Fp61.ofNat stepV,
           Fp61.ofNat (if (ops[r].tag == 0 || ops[r].tag == 3 || ops[r].tag == 6) && A.acc stepV then 1 else 0)] := by
        simp [cborStepSrcTuple, List.getElem?_eq_getElem hr,
          List.getElem?_eq_getElem (by omega : r < outVals.length), hOutR]
      rw [hSrcUnfold]
      simp only [hOutR]
      cases hop : ops[r] with | mk tg sy i1 i2 i3 =>
      rw [hop] at hValid hNext hRef1 hRef2 hRef3 ⊢
      cases hValid with
      | leaf s hs =>
        dsimp only at hNext
        have hq := hBnd.1.2.2.2.2.2.2.1 s hs stepV hNext
        refine ⟨by simp [isHedgeTag], fun _ => hq, List.mem_map.mpr ⟨[0, s, 0, 0, stepV, if A.acc stepV then 1 else 0],
          (mem_cborAutTransitionRows_iff A _).mpr (.inl ⟨s, hs, stepV, hNext, rfl⟩), by simp⟩⟩
      | arrStart =>
        injection hNext with hNext; subst hNext
        exact ⟨fun _ => hBnd.1.2.2.2.1, by simp [isStateTag],
          List.mem_map.mpr ⟨[1, 0, 0, 0, A.hstartArr, 0],
            (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inl rfl)), by simp⟩⟩
      | arrStep s1 s2 =>
        obtain ⟨hs1, hH1⟩ := hRef1 s1 rfl
        obtain ⟨hs2, hS2⟩ := hRef2 s2 rfl
        have hh := (ih s1 hs1 (by omega)).1 hH1
        have hq := (ih s2 hs2 (by omega)).2.1 hS2
        simp only [Option.bind_some, hPreAt s1 hs1, hPreAt s2 hs2] at hNext
        have hh' := hBnd.1.2.2.2.2.2.2.2.1 _ hh _ hq stepV hNext
        refine ⟨fun _ => hh', by simp [isStateTag], List.mem_map.mpr ⟨[2, outVals[s1]'(by omega), outVals[s2]'(by omega), 0, stepV, 0],
          (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inr (.inl ⟨_, hh, _, hq, stepV, hNext, rfl⟩))), ?_⟩⟩
        simp [List.getElem?_eq_getElem (by omega : s1 < outVals.length),
          List.getElem?_eq_getElem (by omega : s2 < outVals.length)]
      | arrEnd s1 =>
        obtain ⟨hs1, hH1⟩ := hRef1 s1 rfl
        have hh := (ih s1 hs1 (by omega)).1 hH1
        simp only [Option.bind_some, hPreAt s1 hs1] at hNext
        have hq := hBnd.1.2.2.2.2.2.2.2.2.1 _ hh stepV hNext
        refine ⟨by simp [isHedgeTag], fun _ => hq, List.mem_map.mpr ⟨[3, outVals[s1]'(by omega), 0, 0, stepV, if A.acc stepV then 1 else 0],
          (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inr (.inr (.inl ⟨_, hh, stepV, hNext, rfl⟩)))), ?_⟩⟩
        simp [List.getElem?_eq_getElem (by omega : s1 < outVals.length)]
      | mapStart =>
        injection hNext with hNext; subst hNext
        exact ⟨fun _ => hBnd.1.2.2.2.2.1, by simp [isStateTag],
          List.mem_map.mpr ⟨[4, 0, 0, 0, A.hstartMap, 0],
            (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inr (.inr (.inr (.inl rfl))))), by simp⟩⟩
      | mapStep s1 s2 s3 =>
        obtain ⟨hs1, hH1⟩ := hRef1 s1 rfl
        obtain ⟨hs2, hS2⟩ := hRef2 s2 rfl
        obtain ⟨hs3, hS3⟩ := hRef3 s3 rfl
        have hh := (ih s1 hs1 (by omega)).1 hH1
        have hqk := (ih s2 hs2 (by omega)).2.1 hS2
        have hqv := (ih s3 hs3 (by omega)).2.1 hS3
        simp only [Option.bind_some, hPreAt s1 hs1, hPreAt s2 hs2, hPreAt s3 hs3] at hNext
        have hh' := hBnd.1.2.2.2.2.2.2.2.2.2.1 _ hh _ hqk _ hqv stepV hNext
        refine ⟨fun _ => hh', by simp [isStateTag], List.mem_map.mpr
          ⟨[5, outVals[s1]'(by omega), outVals[s2]'(by omega), outVals[s3]'(by omega), stepV, 0],
           (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, hh, _, hqk, _, hqv, stepV, hNext, rfl⟩)))))), ?_⟩⟩
        simp [List.getElem?_eq_getElem (by omega : s1 < outVals.length),
          List.getElem?_eq_getElem (by omega : s2 < outVals.length),
          List.getElem?_eq_getElem (by omega : s3 < outVals.length)]
      | mapEnd s1 =>
        obtain ⟨hs1, hH1⟩ := hRef1 s1 rfl
        have hh := (ih s1 hs1 (by omega)).1 hH1
        simp only [Option.bind_some, hPreAt s1 hs1] at hNext
        have hq := hBnd.1.2.2.2.2.2.2.2.2.2.2 _ hh stepV hNext
        refine ⟨by simp [isHedgeTag], fun _ => hq, List.mem_map.mpr ⟨[6, outVals[s1]'(by omega), 0, 0, stepV, if A.acc stepV then 1 else 0],
          (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, hh, stepV, hNext, rfl⟩)))))), ?_⟩⟩
        simp [List.getElem?_eq_getElem (by omega : s1 < outVals.length)]

private theorem range_succ_cons : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (· + 1)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, range_succ_cons n, List.map_append, List.map_singleton, List.cons_append]
    simp [List.range_succ]

private theorem filter_range_lt_eq {N M : Nat} (hLe : M ≤ N) (P : Nat → Bool) :
    (List.range N).filter (fun r => decide (r < M) && P r) = (List.range M).filter P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hLe
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    exact List.filter_congr fun r hr => by simp [List.mem_range.mp hr]
  | succ k ih =>
    rw [Nat.add_succ, List.range_succ, List.filter_append, ih]
    simp [show ¬ (M + k < M) by omega]

private theorem filter_map_option_eq {α : Type} (proj : α → Option Nat) (dflt : α) :
    ∀ xs : List α,
      ((List.range xs.length).filter (fun r => (proj (xs[r]?.getD dflt)).isSome)).map
        (fun r => (proj (xs[r]?.getD dflt)).getD 0) = xs.filterMap proj
  | [] => rfl
  | x :: xs => by
    rw [List.length_cons, range_succ_cons, List.filter_cons, List.filter_map, List.map_map]
    have hSub : (List.map ((fun r => (proj ((x :: xs)[r]?.getD dflt)).getD 0) ∘ (· + 1))
        ((List.range xs.length).filter (fun r => (proj ((x :: xs)[r + 1]?.getD dflt)).isSome))) =
        xs.filterMap proj := by
      simpa [Function.comp_def] using filter_map_option_eq proj dflt xs
    cases hx : proj x <;> simp [hx, Function.comp_def]
    · exact filter_map_option_eq proj dflt xs
    · exact filter_map_option_eq proj dflt xs

private theorem filterMap_refs_count :
    ∀ (ops : List CborStepSpec) (k : Nat),
      (ops.filterMap (·.in1) ++ (ops.filterMap (·.in2) ++ ops.filterMap (·.in3))).count k =
        (allRefs ops).count k
  | [], _ => rfl
  | op :: rest, k => by
    have ih := filterMap_refs_count rest k
    simp only [allRefs, List.flatMap_cons, opRefs, List.count_append] at ih ⊢
    cases op.in1 <;> cases op.in2 <;> cases op.in3 <;>
      simp [Option.toList, List.count_append, List.count_cons] at ih ⊢ <;> omega

private theorem count_map_pair_fp61 (g : Nat → Fp61) :
    ∀ (ks : List Nat), (∀ k ∈ ks, k < p61) → ∀ tup : List Fp61,
      (ks.map fun k => [Fp61.ofNat k, g k]).count tup =
        match tup with
        | [a, b] => if g a.val = b then ks.count a.val else 0
        | _ => 0
  | [], _, tup => by cases tup with | nil => rfl | cons a rest => cases rest with | nil => rfl | cons b tl => cases tl <;> simp
  | k :: ks, hLt, tup => by
    have hk : k < p61 := hLt k List.mem_cons_self
    have ih := count_map_pair_fp61 g ks (fun x hx => hLt x (List.mem_cons_of_mem k hx)) tup
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq]
    cases tup with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b tl =>
        cases tl with
        | cons _ _ => simp
        | nil =>
          by_cases hkv : k = a.val
          · subst hkv
            have hFpA : Fp61.ofNat a.val = a := Fp61.ext (Nat.mod_eq_of_lt a.isLt)
            by_cases hgb : g a.val = b <;> simp [hFpA, hgb]
          · have hNeFp : Fp61.ofNat k ≠ a := fun hEq =>
              hkv (fp61_ofNat_inj_lt hk a.isLt (hEq.trans (Fp61.ext (Nat.mod_eq_of_lt a.isLt)).symm))
            by_cases hgb : g a.val = b <;> simp [hNeFp, hkv, hgb]

/-- **Completeness of `compileCborTreeAutDescriptor`**:
    Whenever `acceptsCbor A v = true`, `honestCborTreeWitness A logT v` satisfies `Sat`! -/
theorem compileCborTreeAutDescriptor_complete (A : CborTreeAut) (hBnd : A.BoundedFp61)
    (logT logD : Nat) (hTraceLt : 1 <<< logT < p61)
    (hDeltaFit : (cborAutTransitionRows A).length ≤ 1 <<< logD)
    (v : Dcbor.Cbor) (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT)
    (hAcc : acceptsCbor A v = true) :
    Sat (compileCborTreeAutDescriptor A logT logD)
        (cborTreePub A logT v) (honestCborTreeWitness A logT v) := by
  let d := compileCborTreeAutDescriptor A logT logD
  let pub := cborTreePub A logT v
  let w := honestCborTreeWitness A logT v
  let ops := linearizeCborFrom A 0 v
  let M := ops.length
  have hMPos : 1 ≤ M := linearizeCborFrom_len_pos A v 0
  unfold acceptsCbor at hAcc
  cases hEv : evalCbor A v <;> rw [hEv] at hAcc
  · cases hAcc
  · rename_i qRoot
    obtain ⟨outVals, hEval, hOutLen, _, hOutLast⟩ := (evalStepOps_linearize A v []).2 qRoot hEv
    dsimp only [List.length_nil, Nat.zero_add] at hEval hOutLen hOutLast
    have hGetDOut : (evalStepOps A ops []).getD [] = outVals := by simp [ops, hEval]
    let stepTbl := d.tables[0]'(by decide)
    let deltaTbl := d.tables[1]'(by decide)
    have hFindStep : d.tables.find? (fun t => t.name == "cbor_step") = some stepTbl := rfl
    have hFindDelta : d.tables.find? (fun t => t.name == "aut_delta") = some deltaTbl := rfl
    refine ⟨?_, ?_, ?_, fun _ h => nomatch h⟩
    · -- 1. `polyGates`:
      intro g hg
      dsimp only [d, compileCborTreeAutDescriptor] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hNil
      · unfold polyGateSat mkBoolGate; rw [hFindStep]; dsimp only; rw [List.all_eq_true]; intro r _
        obtain ⟨_, hLv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w r
        simp only [evalEmitExpr, evalEmitMul, hLv, pub, cborTreePub]; split <;> decide
      · unfold polyGateSat mkBoolGate; rw [hFindStep]; dsimp only; rw [List.all_eq_true]; intro r _
        obtain ⟨_, _, hRt, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w r
        simp only [evalEmitExpr, evalEmitMul, hRt, pub, cborTreePub]; repeat' (first | decide | split)
      · unfold polyGateSat mkBoolGate; rw [hFindStep]; dsimp only; rw [List.all_eq_true]; intro r _
        obtain ⟨_, _, _, hPW, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w r
        simp only [evalEmitExpr, evalEmitMul, hPW, pub, cborTreePub]; repeat' (first | decide | split)
      · unfold polyGateSat mkBoolGate; rw [hFindStep]; dsimp only; rw [List.all_eq_true]; intro r _
        obtain ⟨_, _, _, _, _, _, hH1, _, _, _, _, _, _, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w r
        simp only [evalEmitExpr, evalEmitMul, hH1, pub, cborTreePub]; repeat' (first | decide | split)
      · unfold polyGateSat mkBoolGate; rw [hFindStep]; dsimp only; rw [List.all_eq_true]; intro r _
        obtain ⟨_, _, _, _, _, _, _, _, hH2, _, _, _, _, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w r
        simp only [evalEmitExpr, evalEmitMul, hH2, pub, cborTreePub]; repeat' (first | decide | split)
      · unfold polyGateSat mkBoolGate; rw [hFindStep]; dsimp only; rw [List.all_eq_true]; intro r _
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hH3, _, _, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w r
        simp only [evalEmitExpr, evalEmitMul, hH3, pub, cborTreePub]; repeat' (first | decide | split)
      · unfold polyGateSat; rw [hFindStep]; dsimp only; rw [List.all_eq_true]; intro r _
        obtain ⟨_, hLv, _, _, _, hSy, hH1, _, _, _, _, _, hA1, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w r
        simp only [evalEmitExpr, evalEmitMul, hLv, hH1, hA1, hSy, beq_iff_eq]
        by_cases hrM : r < M
        · simp only [pub, cborTreePub, w, honestCborTreeWitness, hrM, Bool.true_and, ↓reduceIte, beq_self_eq_true]
          cases (ops[r]?.getD { tag := 0 }).in1 <;>
            simp [CommRingOps.sub_self, show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) by decide,
              LawfulCommRing.zero_mul, LawfulCommRing.mul_zero]
        · simp [pub, cborTreePub, hrM, show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) by decide, LawfulCommRing.zero_mul]
      · unfold polyGateSat; rw [hFindStep]; dsimp only; rw [List.all_eq_true]; intro r _
        obtain ⟨_, hLv, _, _, _, _, _, _, hH2, _, _, _, _, hA2, _, _, _⟩ := cbor_step_col_eval A logT logD pub w r
        simp only [evalEmitExpr, evalEmitMul, hLv, hH2, hA2, beq_iff_eq]
        by_cases hrM : r < M
        · simp only [pub, cborTreePub, w, honestCborTreeWitness, hrM, Bool.true_and, ↓reduceIte]
          cases (ops[r]?.getD { tag := 0 }).in2 <;>
            simp [CommRingOps.sub_self, show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) by decide,
              LawfulCommRing.zero_mul, LawfulCommRing.mul_zero]
        · simp [pub, cborTreePub, hrM, show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) by decide, LawfulCommRing.zero_mul]
      · unfold polyGateSat; rw [hFindStep]; dsimp only; rw [List.all_eq_true]; intro r _
        obtain ⟨_, hLv, _, _, _, _, _, _, _, _, hH3, _, _, _, hA3, _, _⟩ := cbor_step_col_eval A logT logD pub w r
        simp only [evalEmitExpr, evalEmitMul, hLv, hH3, hA3, beq_iff_eq]
        by_cases hrM : r < M
        · simp only [pub, cborTreePub, w, honestCborTreeWitness, hrM, Bool.true_and, ↓reduceIte]
          cases (ops[r]?.getD { tag := 0 }).in3 <;>
            simp [CommRingOps.sub_self, show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) by decide,
              LawfulCommRing.zero_mul, LawfulCommRing.mul_zero]
        · simp [pub, cborTreePub, hrM, show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) by decide, LawfulCommRing.zero_mul]
      · unfold polyGateSat; rw [hFindStep]; dsimp only; rw [List.all_eq_true]; intro r _
        obtain ⟨_, _, hRt, _, _, _, _, _, _, _, _, _, _, _, _, _, hOA⟩ := cbor_step_col_eval A logT logD pub w r
        simp only [evalEmitExpr, evalEmitMul, hRt, hOA, beq_iff_eq]
        by_cases hrLast : r < M ∧ r + 1 = M
        · have hrEq : r = M - 1 := by omega
          subst hrEq
          have hTag := linearizeCborFrom_last_tag A 0 v
          simp only [pub, cborTreePub, w, honestCborTreeWitness, hrLast.1, hrLast.2, beq_self_eq_true,
            Bool.true_and, ↓reduceIte, hGetDOut, hOutLast, Option.getD_some, hAcc, Bool.and_true,
            List.getElem?_eq_getElem hrLast.1]
          rcases hTag with h0 | h3 | h6 <;> [rw [h0]; rw [h3]; rw [h6]] <;>
            simp [CommRingOps.sub_self, show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) by decide,
              LawfulCommRing.mul_zero]
        · have hRtZero : pub "cbor_step" "is_root" r = Fp61.ofNat 0 := by
            simp only [pub, cborTreePub]
            by_cases hrM : r < M
            · have hNe : (r + 1 == M) = false := beq_eq_false_iff_ne.mpr (fun e => hrLast ⟨hrM, e⟩)
              simp [hrM, hNe]
            · simp [hrM]
          simp [hRtZero, show Fp61.ofNat 0 = (CommRingOps.zero : Fp61) by decide, LawfulCommRing.zero_mul]
      · cases hNil
    · -- 2. `logupPulls`:
      intro p hp
      dsimp only [d, compileCborTreeAutDescriptor] at hp
      rcases hp with rfl | hNil
      · let rawFp := (cborAutTransitionRows A).map fun rw => rw.map Fp61.ofNat
        have hSrcTupEq : ∀ i < M,
            evalEmitTuple (evalEmitColAt pub w stepTbl i)
              [.col "tag", .col "arg1", .col "arg2", .col "arg3", .col "out_val", .col "out_acc"] =
              cborStepSrcTuple A ops outVals i := by
          intro i hi
          obtain ⟨_, _, _, _, hTg, _, _, _, _, _, _, _, hA1, hA2, hA3, hOV, hOA⟩ := cbor_step_col_eval A logT logD pub w i
          simp [evalEmitTuple, evalEmitExpr, hTg, hA1, hA2, hA3, hOV, hOA, pub, cborTreePub, w,
            honestCborTreeWitness, hi, hGetDOut, cborStepSrcTuple]
        apply logupPullSat_complete_of_rawRows rawFp hFindStep hFindDelta
          (cborAutTransitionRows_fp61_nodup hBnd) (by simpa [rawFp] using hDeltaFit)
        · intro j hj
          simp only [rawFp, List.length_map] at hj
          obtain ⟨hL6, _⟩ := cborAutTransitionRows_bounds hBnd _ (List.getElem_mem hj)
          rcases hRj : (cborAutTransitionRows A)[j] with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | _⟩⟩⟩⟩⟩⟩ <;>
            simp [hRj] at hL6
          dsimp only [deltaTbl, d, compileCborTreeAutDescriptor, evalEmitTuple, evalEmitExpr, evalEmitColAt, List.find?]
          have hjD : j < 1 <<< logD := Nat.lt_of_lt_of_le hj hDeltaFit
          simp [rawFp, List.getElem?_map, List.getElem?_range hjD, List.getElem?_eq_getElem hj, hRj]
        · intro j hjD
          have hMCol : evalEmitColAt pub w deltaTbl j "m" = w "aut_delta" "m" j := rfl
          simp only [evalEmitExpr, hMCol, w, honestCborTreeWitness,
            show ("aut_delta" == "cbor_step") = false by decide, Bool.false_and, ↓reduceIte, beq_self_eq_true, hGetDOut]
          split
          · congr 2; apply List.filter_congr; intro i _
            obtain ⟨_, hLv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w i
            by_cases hiM : i < M
            · simp [evalEmitExpr, hLv, pub, cborTreePub, hiM, hSrcTupEq i hiM]
            · simp [evalEmitExpr, hLv, pub, cborTreePub, hiM, show (Fp61.ofNat 0 == Fp61.ofNat 1) = false by decide]
          · rfl
        · intro r _; obtain ⟨_, hLv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w r
          simp only [evalEmitExpr, hLv, pub, cborTreePub]; split <;> [right; left] <;> rfl
        · intro r _ hAct
          obtain ⟨_, hLv, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w r
          have hrM : r < M := by
            by_contra hGe
            simp [evalEmitExpr, hLv, pub, cborTreePub, hGe] at hAct
            exact absurd hAct (by decide)
          rw [hSrcTupEq r hrM]
          exact ((evalStepOps_step_in_delta A hBnd v outVals hEval).2 r hrM).2.2
      · cases hNil
    · -- 3. `linmemBuses`:
      intro b hb
      dsimp only [d, compileCborTreeAutDescriptor] at hb
      rcases hb with rfl | hNil
      · unfold linmemBusSat
        have hBoolCol : ∀ colName ∈ ["push_wire", "has1", "has2", "has3"],
            (List.range (1 <<< logT)).all (fun r =>
              let wt := evalEmitExpr (evalEmitColAt pub w stepTbl r) (.col colName)
              wt == Fp61.ofNat 0 || wt == Fp61.ofNat 1) = true := by
          intro colName hc; rw [List.all_eq_true]; intro i _
          obtain ⟨_, _, _, hPW, _, _, hH1, _, hH2, _, hH3, _, _, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w i
          rcases List.mem_cons.mp hc with rfl | hc
          · simp only [evalEmitExpr, hPW, pub, cborTreePub]; repeat' (first | decide | split)
          · rcases List.mem_cons.mp hc with rfl | hc
            · simp only [evalEmitExpr, hH1, pub, cborTreePub]; repeat' (first | decide | split)
            · rcases List.mem_cons.mp hc with rfl | hc
              · simp only [evalEmitExpr, hH2, pub, cborTreePub]; repeat' (first | decide | split)
              · simp only [List.mem_singleton] at hc; subst hc
                simp only [evalEmitExpr, hH3, pub, cborTreePub]; repeat' (first | decide | split)
        dsimp only [collectLinMemOp, linmemTermCollect]
        simp only [hFindStep, hBoolCol "push_wire" (by simp), hBoolCol "has1" (by simp),
          hBoolCol "has2" (by simp), hBoolCol "has3" (by simp), ↓reduceIte, Bool.and_eq_true,
          List.all_eq_true, decide_eq_true_eq, List.append_nil]
        refine ⟨by decide, fun tup _ => ?_⟩
        let g (k : Nat) : Fp61 := Fp61.ofNat (outVals[k]?.getD 0)
        have hPushEq : ((List.range (1 <<< logT)).filter (fun r =>
            evalEmitExpr (evalEmitColAt pub w stepTbl r) (.col "push_wire") == Fp61.ofNat 1)).map
            (fun r => evalEmitTuple (evalEmitColAt pub w stepTbl r) [.col "idx", .col "out_val"]) =
            (List.range (M - 1)).map (fun k => [Fp61.ofNat k, g k]) := by
          have hF : (List.range (1 <<< logT)).filter (fun r =>
              evalEmitExpr (evalEmitColAt pub w stepTbl r) (.col "push_wire") == Fp61.ofNat 1) =
              List.range (M - 1) := by
            have hSub := filter_range_lt_eq (M := M - 1) (N := 1 <<< logT) (by omega) (fun _ => true)
            rw [List.filter_true] at hSub
            rw [← hSub]; apply List.filter_congr; intro r _
            obtain ⟨_, _, _, hPW, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := cbor_step_col_eval A logT logD pub w r
            simp only [evalEmitExpr, hPW, pub, cborTreePub, Bool.and_true]
            by_cases hr1 : r < M - 1
            · simp [show r < M by omega, show r + 1 < M by omega, hr1]
            · by_cases hrM : r < M
              · simp [hrM, show ¬ (r + 1 < M) by omega, hr1, show (Fp61.ofNat 0 == Fp61.ofNat 1) = false by decide]
              · simp [hrM, hr1, show (Fp61.ofNat 0 == Fp61.ofNat 1) = false by decide]
          rw [hF]; apply List.map_congr_left; intro k hk
          have hkM : k < M := by have := List.mem_range.mp hk; omega
          obtain ⟨hIdx, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hOV, _⟩ := cbor_step_col_eval A logT logD pub w k
          simp [evalEmitTuple, evalEmitExpr, hIdx, hOV, w, honestCborTreeWitness, hkM, hGetDOut, g]
        have hPopTerm : ∀ (colH colS colA : String) (proj : CborStepSpec → Option Nat),
            (∀ r < M, pub "cbor_step" colH r = Fp61.ofNat (if (proj (ops[r]?.getD { tag := 0 })).isSome then 1 else 0) ∧
                      pub "cbor_step" colS r = Fp61.ofNat ((proj (ops[r]?.getD { tag := 0 })).getD 0) ∧
                      ((proj (ops[r]?.getD { tag := 0 })).isSome = true →
                        w "cbor_step" colA r = g ((proj (ops[r]?.getD { tag := 0 })).getD 0))) →
            (∀ r, ¬ r < M → pub "cbor_step" colH r = Fp61.ofNat 0) →
            (∀ r, evalEmitColAt pub w stepTbl r colH = pub "cbor_step" colH r ∧
                  evalEmitColAt pub w stepTbl r colS = pub "cbor_step" colS r ∧
                  evalEmitColAt pub w stepTbl r colA = w "cbor_step" colA r) →
            ((List.range (1 <<< logT)).filter (fun r =>
              evalEmitExpr (evalEmitColAt pub w stepTbl r) (.col colH) == Fp61.ofNat 1)).map
              (fun r => evalEmitTuple (evalEmitColAt pub w stepTbl r) [.col colS, .col colA]) =
            (ops.filterMap proj).map (fun k => [Fp61.ofNat k, g k]) := by
          intro colH colS colA proj hInM hOutM hCols
          have hF : (List.range (1 <<< logT)).filter (fun r =>
              evalEmitExpr (evalEmitColAt pub w stepTbl r) (.col colH) == Fp61.ofNat 1) =
              (List.range M).filter (fun r => (proj (ops[r]?.getD { tag := 0 })).isSome) := by
            rw [← filter_range_lt_eq hFit]
            apply List.filter_congr; intro r _
            obtain ⟨eH, _, _⟩ := hCols r
            by_cases hrM : r < M
            · obtain ⟨pH, _, _⟩ := hInM r hrM
              simp only [evalEmitExpr, eH, pH, decide_eq_true hrM, Bool.true_and]
              cases (proj (ops[r]?.getD { tag := 0 })).isSome <;> decide
            · simp [evalEmitExpr, eH, hOutM r hrM, hrM, show (Fp61.ofNat 0 == Fp61.ofNat 1) = false by decide]
          rw [hF, ← filter_map_option_eq proj { tag := 0 } ops, List.map_map]
          apply List.map_congr_left; intro r hrF
          obtain ⟨hrR, hIsSome⟩ := List.mem_filter.mp hrF
          have hrM : r < M := List.mem_range.mp hrR
          obtain ⟨_, eS, eA⟩ := hCols r
          obtain ⟨_, pS, pA⟩ := hInM r hrM
          simp [evalEmitTuple, evalEmitExpr, eS, eA, pS, pA hIsSome]
        have hPop1 := hPopTerm "has1" "src1" "arg1" (·.in1)
          (fun r hr => ⟨by simp [pub, cborTreePub, hr], by simp [pub, cborTreePub, hr], fun hs => by
            cases hOpt : (ops[r]?.getD { tag := 0 }).in1 <;> simp [hOpt] at hs
            simp [w, honestCborTreeWitness, hr, hOpt, hGetDOut, g]⟩)
          (fun r hr => by simp [pub, cborTreePub, hr])
          (fun r => ⟨rfl, rfl, rfl⟩)
        have hPop2 := hPopTerm "has2" "src2" "arg2" (·.in2)
          (fun r hr => ⟨by simp [pub, cborTreePub, hr], by simp [pub, cborTreePub, hr], fun hs => by
            cases hOpt : (ops[r]?.getD { tag := 0 }).in2 <;> simp [hOpt] at hs
            simp [w, honestCborTreeWitness, hr, hOpt, hGetDOut, g]⟩)
          (fun r hr => by simp [pub, cborTreePub, hr])
          (fun r => ⟨rfl, rfl, rfl⟩)
        have hPop3 := hPopTerm "has3" "src3" "arg3" (·.in3)
          (fun r hr => ⟨by simp [pub, cborTreePub, hr], by simp [pub, cborTreePub, hr], fun hs => by
            cases hOpt : (ops[r]?.getD { tag := 0 }).in3 <;> simp [hOpt] at hs
            simp [w, honestCborTreeWitness, hr, hOpt, hGetDOut, g]⟩)
          (fun r hr => by simp [pub, cborTreePub, hr])
          (fun r => ⟨rfl, rfl, rfl⟩)
        rw [hPushEq, hPop1, hPop2, hPop3, ← List.map_append, ← List.map_append]
        have hPopAllLt : ∀ k ∈ ops.filterMap (·.in1) ++ (ops.filterMap (·.in2) ++ ops.filterMap (·.in3)), k < p61 := by
          intro k hk
          have hPos : 0 < (allRefs ops).count k := by
            rw [← filterMap_refs_count]; exact List.count_pos_iff.mpr hk
          have hCnt := linearizeCborFrom_refs_count A v 0 k
          dsimp only [Nat.zero_add] at hCnt
          by_cases hkM : k < M - 1
          · omega
          · simp [hkM] at hCnt; rw [hCnt] at hPos; omega
        rw [count_map_pair_fp61 g (List.range (M - 1)) (fun k hk => by have := List.mem_range.mp hk; omega) tup,
            count_map_pair_fp61 g _ hPopAllLt tup]
        cases tup with
        | nil => rfl
        | cons a rest =>
          cases rest with
          | nil => rfl
          | cons b tl =>
            cases tl with
            | cons _ _ => rfl
            | nil =>
              by_cases hgb : g a.val = b <;> simp only [hgb, ↓reduceIte]
              rw [filterMap_refs_count, linearizeCborFrom_refs_count A v 0 a.val]
              simp only [Nat.zero_le, true_and, Nat.zero_add]
              by_cases haLt : a.val < M - 1
              · simp [haLt, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr haLt)]
              · simp [haLt, List.count_eq_zero_of_not_mem (fun hm => haLt (List.mem_range.mp hm))]
      · cases hNil

/-- **End-to-End `CborTreeAut` Descriptor Equivalence (`compileCborTreeAutDescriptor_sat_iff`)**:
    `compileCborTreeAutDescriptor A logT logD` is satisfiable (`∃ w, Sat ... w`) on `cborTreePub A logT v`
    **if and only if** `acceptsCbor A v = true`! -/
theorem compileCborTreeAutDescriptor_sat_iff (A : CborTreeAut) (hBnd : A.BoundedFp61)
    (logT logD : Nat) (hTraceLt : 1 <<< logT < p61)
    (hDeltaFit : (cborAutTransitionRows A).length ≤ 1 <<< logD)
    (v : Dcbor.Cbor) (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT) :
    (∃ w : TableAssignment,
      Sat (compileCborTreeAutDescriptor A logT logD) (cborTreePub A logT v) w) ↔
    acceptsCbor A v = true :=
  ⟨fun ⟨w, hw⟩ => compileCborTreeAutDescriptor_sound A hBnd logT logD hTraceLt v hFit w hw,
   fun hAcc => ⟨honestCborTreeWitness A logT v,
     compileCborTreeAutDescriptor_complete A hBnd logT logD hTraceLt hDeltaFit v hFit hAcc⟩⟩

/-- Source language of bounded-size `Dcbor.Cbor` ASTs accepted by hedge automaton `A`. -/
def cborTreeAutLang (A : CborTreeAut) (logTraceRows : Nat) : Lang where
  Stmt := { v : Dcbor.Cbor // (linearizeCborFrom A 0 v).length ≤ 1 <<< logTraceRows }
  Wit := CborRun
  Rel := fun s run => validCborRun A s.1 run = true

/-- **Verified Compiler `Pass` (`cborTreeAutToSatPass`)**:
    Lowers witnessed `CborTreeAut` runs over `Dcbor.Cbor` ASTs directly to `CanonicalDescriptor` `Sat`,
    using `annotateCbor_complete` (`back`) and `honestCborTreeWitness` (`wit`)! -/
def cborTreeAutToSatPass (A : CborTreeAut) (hBnd : A.BoundedFp61)
    (logTraceRows logDeltaRows : Nat)
    (hTraceLt : 1 <<< logTraceRows < p61)
    (hDeltaFit : (cborAutTransitionRows A).length ≤ 1 <<< logDeltaRows) :
    Pass (cborTreeAutLang A logTraceRows) descriptorSatLang where
  fwd s := (compileCborTreeAutDescriptor A logTraceRows logDeltaRows, cborTreePub A logTraceRows s.1)
  wit s _ := honestCborTreeWitness A logTraceRows s.1
  back s _ := annotateCbor A s.1
  grade := {}
  complete s run hValid := by
    have hAcc : acceptsCbor A s.1 = true := (acceptsCbor_iff_validCborRun A s.1).mpr ⟨run, hValid⟩
    exact compileCborTreeAutDescriptor_complete A hBnd logTraceRows logDeltaRows
      hTraceLt hDeltaFit s.1 s.2 hAcc
  sound s w' hSat := by
    have hAcc := compileCborTreeAutDescriptor_sound A hBnd logTraceRows logDeltaRows
      hTraceLt s.1 s.2 w' hSat
    unfold acceptsCbor at hAcc
    cases hEv : evalCbor A s.1 <;> rw [hEv] at hAcc
    · cases hAcc
    · rename_i q
      unfold cborTreeAutLang validCborRun; dsimp only
      rw [annotateCbor_complete A s.1 q hEv]
      exact hAcc

/-! ## 4. `#tooth` Falsifier Against Forged `Dcbor.Cbor` Packet ASTs -/

/-- Sample `CborTreeAut` validating `[uint (< 10), text]` DCBOR packets:
    - leaf classes: `0` for `.uint n` (`n < 10`), `1` for `.text _`, `2` otherwise (rejected!),
    - array hedge: `0 --(q=0)--> 1 --(q=1)--> 2`, closing `2 ↦ q=2` (`acc 2 = true`). -/
def sampleCborPacketAut : CborTreeAut where
  numQ := 3
  numH := 3
  numLeafSym := 3
  acc q := q == 2
  leafClass
    | .uint n => if n < 10 then 0 else 2
    | .text _ => 1
    | _ => 2
  leafDelta
    | 0 => some 0
    | 1 => some 1
    | _ => none
  hstartArr := 0
  hstepArr
    | 0, 0 => some 1
    | 1, 1 => some 2
    | _, _ => none
  hfinalArr
    | 2 => some 2
    | _ => none
  hstartMap := 0
  hstepMap _ _ _ := none
  hfinalMap _ := none

theorem sampleCborPacketAut_bounded : sampleCborPacketAut.BoundedFp61 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by decide, by decide, by decide⟩
  · intro v; cases v <;> simp [sampleCborPacketAut] <;> split <;> omega
  · intro s hs q hd
    match s with
    | 0 | 1 | 2 => simp [sampleCborPacketAut] at hd; subst hd; decide
    | s + 3 => simp [sampleCborPacketAut] at hs; omega
  · intro h hh q hq h' hst
    match h, q with
    | 0, 0 | 1, 1 => simp [sampleCborPacketAut] at hst; subst hst; decide
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 | 2, 2 => simp [sampleCborPacketAut] at hst
    | h + 3, _ => simp [sampleCborPacketAut] at hh; omega
    | _, q + 3 => simp [sampleCborPacketAut] at hq; omega
  · intro h hh q hf
    match h with
    | 2 => simp [sampleCborPacketAut] at hf; subst hf; decide
    | 0 | 1 => simp [sampleCborPacketAut] at hf
    | h + 3 => simp [sampleCborPacketAut] at hh; omega
  · intro _ _ _ _ _ _ _ hst; simp [sampleCborPacketAut] at hst
  · intro _ _ _ hf; simp [sampleCborPacketAut] at hf

/-- `#tooth` (`tooth_forged_cbor_ast_rejected`):
    1. `compileCborTreeAutDescriptor sampleCborPacketAut 3 4` passes `validateDescriptor`,
    2. Valid DCBOR packet `[7, "ok"]` roundtrips on the wire (`Dcbor.decode (Dcbor.enc ...)`),
       is accepted by `sampleCborPacketAut`, and satisfies `checkSatBool = true`,
    3. Forged DCBOR packet `[99, "ok"]` (`99 ≥ 10`) is **rejected for EVERY witness `anyWit`**! -/
#tooth tooth_forged_cbor_ast_rejected :
    let d := compileCborTreeAutDescriptor sampleCborPacketAut 3 4
    let validPkt : Dcbor.Cbor := .array [.uint 7, .text [111, 107]]
    let forgedPkt : Dcbor.Cbor := .array [.uint 99, .text [111, 107]]
    (validateDescriptor d).isOk = true ∧
    Dcbor.WF validPkt = true ∧
    ((Dcbor.decode (Dcbor.enc validPkt)).map (acceptsCbor sampleCborPacketAut) == some true) = true ∧
    checkSatBool d (cborTreePub sampleCborPacketAut 3 validPkt)
      (honestCborTreeWitness sampleCborPacketAut 3 validPkt) = true ∧
    (∀ anyWit : TableAssignment,
      ¬ Sat d (cborTreePub sampleCborPacketAut 3 forgedPkt) anyWit) := by
  refine ⟨by decide, by decide, by decide, by decide, fun anyWit hSat => ?_⟩
  let forgedPkt : Dcbor.Cbor := .array [.uint 99, .text [111, 107]]
  have hAcc := compileCborTreeAutDescriptor_sound sampleCborPacketAut sampleCborPacketAut_bounded
    3 4 (by decide) forgedPkt (by decide) anyWit hSat
  have hRej : acceptsCbor sampleCborPacketAut forgedPkt = false := by decide
  rw [hRej] at hAcc; cases hAcc

end Dsig.Automata
