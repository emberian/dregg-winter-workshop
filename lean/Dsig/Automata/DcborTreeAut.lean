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
  deriving Repr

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
  | .uint _, _ | .nint _, _ | .bytes _, _ | .text _, _ => by simp [linearizeCborFrom]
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
    simp only [allRefs, List.flatMap_nil, List.nil_append, List.length_nil,
      Nat.add_zero, List.count_cons, List.count_nil, beq_iff_eq]
    by_cases hk : hIdx = k <;> simp [hk, eq_comm] <;> omega
  | x :: xs, cur, hIdx, hLt => by
    dsimp only [linearizeArrFrom]
    have hSubPos : 1 ≤ (linearizeCborFrom A cur x).length := linearizeCborFrom_len_pos A x cur
    have hSubCnt := linearizeCborFrom_refs_count A x cur
    let stepIdx := cur + (linearizeCborFrom A cur x).length
    obtain ⟨hBndRest, hCntRest⟩ := linearizeArrFrom_spec A xs (stepIdx + 1) stepIdx (by omega)
    rcases hr : linearizeArrFrom A (stepIdx + 1) stepIdx xs with ⟨rest, hFinal⟩
    rw [hr] at hBndRest hCntRest
    dsimp only at hBndRest hCntRest ⊢
    refine ⟨?_, fun k => ?_⟩
    · rcases hBndRest with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
      · right; dsimp only [stepIdx]; simp
      · right; dsimp only [stepIdx] at h1 h2 ⊢; simp; omega
    · have hSplit : allRefs (linearizeCborFrom A cur x ++
          [{ tag := 2, in1 := some hIdx, in2 := some (cur + (linearizeCborFrom A cur x).length - 1) }] ++ rest) ++ [hFinal] =
          allRefs (linearizeCborFrom A cur x) ++
            [hIdx, cur + (linearizeCborFrom A cur x).length - 1] ++ (allRefs rest ++ [hFinal]) := by
        simp [allRefs, opRefs, Option.toList, List.append_assoc]
      rw [hSplit, List.count_append, List.count_append, hSubCnt k, hCntRest k]
      simp only [List.count_cons, List.count_nil, List.length_append, List.length_singleton, beq_iff_eq]
      dsimp only [stepIdx]
      repeat' split
      all_goals omega

theorem linearizeMapFrom_spec (A : CborTreeAut) :
    ∀ (kvs : List (Dcbor.Cbor × Dcbor.Cbor)) (cur hIdx : Nat),
      hIdx < cur →
      let (ops, hFinal) := linearizeMapFrom A cur hIdx kvs
      (hFinal = hIdx ∧ ops = [] ∨ cur ≤ hFinal ∧ hFinal < cur + ops.length) ∧
      ∀ k : Nat, (allRefs ops ++ [hFinal]).count k =
        (if k = hIdx then 1 else 0) + (if cur ≤ k ∧ k < cur + ops.length then 1 else 0)
  | [], cur, hIdx, _ => by
    refine ⟨.inl ⟨rfl, rfl⟩, fun k => ?_⟩
    simp only [allRefs, List.flatMap_nil, List.nil_append, List.length_nil,
      Nat.add_zero, List.count_cons, List.count_nil, beq_iff_eq]
    by_cases hk : hIdx = k <;> simp [hk, eq_comm] <;> omega
  | (key, val) :: kvs, cur, hIdx, hLt => by
    dsimp only [linearizeMapFrom]
    have hKPos : 1 ≤ (linearizeCborFrom A cur key).length := linearizeCborFrom_len_pos A key cur
    have hKCnt := linearizeCborFrom_refs_count A key cur
    let curV := cur + (linearizeCborFrom A cur key).length
    have hVPos : 1 ≤ (linearizeCborFrom A curV val).length := linearizeCborFrom_len_pos A val curV
    have hVCnt := linearizeCborFrom_refs_count A val curV
    let stepIdx := curV + (linearizeCborFrom A curV val).length
    obtain ⟨hBndRest, hCntRest⟩ := linearizeMapFrom_spec A kvs (stepIdx + 1) stepIdx (by omega)
    rcases hr : linearizeMapFrom A (stepIdx + 1) stepIdx kvs with ⟨rest, hFinal⟩
    rw [hr] at hBndRest hCntRest
    dsimp only at hBndRest hCntRest ⊢
    refine ⟨?_, fun k => ?_⟩
    · rcases hBndRest with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
      · right; dsimp only [stepIdx, curV] at *; simp; omega
      · right; dsimp only [stepIdx, curV] at *; simp; omega
    · have hSplit : allRefs (linearizeCborFrom A cur key ++ linearizeCborFrom A curV val ++
          [{ tag := 5, in1 := some hIdx, in2 := some (cur + (linearizeCborFrom A cur key).length - 1),
             in3 := some (curV + (linearizeCborFrom A curV val).length - 1) }] ++ rest) ++ [hFinal] =
          allRefs (linearizeCborFrom A cur key) ++ allRefs (linearizeCborFrom A curV val) ++
            [hIdx, cur + (linearizeCborFrom A cur key).length - 1,
             curV + (linearizeCborFrom A curV val).length - 1] ++ (allRefs rest ++ [hFinal]) := by
        simp [allRefs, opRefs, Option.toList, List.append_assoc, curV]
      change List.count k (allRefs (linearizeCborFrom A cur key ++ linearizeCborFrom A curV val ++
          [{ tag := 5, in1 := some hIdx, in2 := some (cur + (linearizeCborFrom A cur key).length - 1),
             in3 := some (curV + (linearizeCborFrom A curV val).length - 1) }] ++ rest) ++ [hFinal]) = _
      rw [hSplit, List.count_append, List.count_append, List.count_append, hKCnt k, hVCnt k, hCntRest k]
      simp only [List.count_cons, List.count_nil, List.length_append, List.length_singleton, beq_iff_eq]
      dsimp only [stepIdx, curV] at hVPos ⊢
      repeat' split
      all_goals omega

theorem linearizeCborFrom_refs_count (A : CborTreeAut) :
    ∀ (v : Dcbor.Cbor) (base : Nat) (k : Nat),
      (allRefs (linearizeCborFrom A base v)).count k =
        if base ≤ k ∧ k < base + (linearizeCborFrom A base v).length - 1 then 1 else 0
  | .uint _, base, k | .nint _, base, k | .bytes _, base, k | .text _, base, k => by
    simp only [linearizeCborFrom, allRefs, List.flatMap_cons, List.flatMap_nil, opRefs,
      Option.toList, List.append_nil, List.count_nil, List.length_singleton]
    simp [show ¬ (base ≤ k ∧ k < base) by omega]
  | .array xs, base, k => by
    obtain ⟨_, hCnt⟩ := linearizeArrFrom_spec A xs (base + 1) base (by omega)
    rcases hr : linearizeArrFrom A (base + 1) base xs with ⟨ops, hFinal⟩
    rw [hr] at hCnt
    simp only [linearizeCborFrom, hr]
    have hEq : allRefs ({ tag := 1 } :: (ops ++ [{ tag := 3, in1 := some hFinal }])) =
        allRefs ops ++ [hFinal] := by
      simp [allRefs, opRefs, Option.toList]
    rw [hEq, hCnt k]
    simp only [List.length_cons, List.length_append, List.length_nil]
    repeat' split
    all_goals omega
  | .map kvs, base, k => by
    obtain ⟨_, hCnt⟩ := linearizeMapFrom_spec A kvs (base + 1) base (by omega)
    rcases hr : linearizeMapFrom A (base + 1) base kvs with ⟨ops, hFinal⟩
    rw [hr] at hCnt
    simp only [linearizeCborFrom, hr]
    have hEq : allRefs ({ tag := 4 } :: (ops ++ [{ tag := 6, in1 := some hFinal }])) =
        allRefs ops ++ [hFinal] := by
      simp [allRefs, opRefs, Option.toList]
    rw [hEq, hCnt k]
    simp only [List.length_cons, List.length_append, List.length_nil]
    repeat' split
    all_goals omega
end

/-- Public assignment encoding a linearized `Dcbor.Cbor` AST `v` into `"cbor_step"`. -/
def cborTreePub (A : CborTreeAut) (_logTraceRows : Nat) (v : Dcbor.Cbor) : TableAssignment :=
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
      simp
  | .array xs, acc => by
    have hArr := evalStepOps_linearizeArr A xs (acc ++ [A.hstartArr]) acc.length A.hstartArr
      (by simp) (by simp)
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
        simp [hMidLast, hNone]
    · intro q hSome
      simp only [evalCbor, Option.bind_eq_some_iff] at hSome
      rcases hSome with ⟨hfin, hev, hFinal⟩
      obtain ⟨mid, hMid, hMidLen, hMidPfx, hMidLast⟩ := hArr.2 hfin hev
      refine ⟨mid ++ [q], ?_, ?_, ?_, ?_⟩
      · simp only [linearizeCborFrom, hr, evalStepOps, evalStepOps_append, hMid, Option.bind_some]
        simp [hMidLast, hFinal]
      · simp [linearizeCborFrom, hr] at hMidLen ⊢; omega
      · rcases hMidPfx with ⟨sfx, rfl⟩
        exact ⟨A.hstartArr :: (sfx ++ [q]), by simp [List.append_assoc]⟩
      · have hIdxEq : acc.length + (linearizeCborFrom A acc.length (.array xs)).length - 1 = mid.length := by
          simp [linearizeCborFrom, hr] at hMidLen ⊢; omega
        rw [hIdxEq]; simp
  | .map kvs, acc => by
    have hMap := evalStepOps_linearizeMap A kvs (acc ++ [A.hstartMap]) acc.length A.hstartMap
      (by simp) (by simp)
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
        simp [hMidLast, hNone]
    · intro q hSome
      simp only [evalCbor, Option.bind_eq_some_iff] at hSome
      rcases hSome with ⟨hfin, hev, hFinal⟩
      obtain ⟨mid, hMid, hMidLen, hMidPfx, hMidLast⟩ := hMap.2 hfin hev
      refine ⟨mid ++ [q], ?_, ?_, ?_, ?_⟩
      · simp only [linearizeCborFrom, hr, evalStepOps, evalStepOps_append, hMid, Option.bind_some]
        simp [hMidLast, hFinal]
      · simp [linearizeCborFrom, hr] at hMidLen ⊢; omega
      · rcases hMidPfx with ⟨sfx, rfl⟩
        exact ⟨A.hstartMap :: (sfx ++ [q]), by simp [List.append_assoc]⟩
      · have hIdxEq : acc.length + (linearizeCborFrom A acc.length (.map kvs)).length - 1 = mid.length := by
          simp [linearizeCborFrom, hr] at hMidLen ⊢; omega
        rw [hIdxEq]; simp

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
      cases hx : evalCbor A x <;> rw [hx] at hNone <;> dsimp only at hNone
      · rw [ihX.1 hx]; rfl
      · rename_i qx
        obtain ⟨acc1, hAcc1, hLen1, hPfx1, hLast1⟩ := ihX.2 qx hx
        rw [hAcc1, Option.bind_some, evalStepOps_append]
        have hGetH1 : acc1[hIdx]? = some hVal := (getElem?_of_isPrefix hPfx1 hLt).trans hGet
        cases hst : A.hstepArr hVal qx <;> rw [hst] at hNone <;> dsimp only at hNone
        · simp [evalStepOps, hGetH1, hLast1, hst]
        · rename_i h'
          simp only [evalStepOps, hGetH1, hLast1, hst, Option.bind_some]
          have hStepLen : (acc1 ++ [h']).length = stepIdx + 1 := by simp [stepIdx, sub, hLen1]
          have ihRest := evalStepOps_linearizeArr A xs (acc1 ++ [h']) stepIdx h'
            (by rw [hStepLen]; omega)
            (by rw [show stepIdx = acc1.length from hLen1.symm]; simp)
          rw [hStepLen, hr] at ihRest
          exact ihRest.1 hNone
    · intro hfin hSome
      simp only [evalCborArr] at hSome
      cases hx : evalCbor A x <;> rw [hx] at hSome <;> dsimp only at hSome
      · cases hSome
      · rename_i qx
        cases hst : A.hstepArr hVal qx <;> rw [hst] at hSome <;> dsimp only at hSome
        · cases hSome
        · rename_i h'
          obtain ⟨acc1, hAcc1, hLen1, hPfx1, hLast1⟩ := ihX.2 qx hx
          have hGetH1 : acc1[hIdx]? = some hVal := (getElem?_of_isPrefix hPfx1 hLt).trans hGet
          have hStepLen : (acc1 ++ [h']).length = stepIdx + 1 := by simp [stepIdx, sub, hLen1]
          have ihRest := evalStepOps_linearizeArr A xs (acc1 ++ [h']) stepIdx h'
            (by rw [hStepLen]; omega)
            (by rw [show stepIdx = acc1.length from hLen1.symm]; simp)
          rw [hStepLen, hr] at ihRest
          obtain ⟨out, hOut, hOutLen, hOutPfx, hOutLast⟩ := ihRest.2 hfin hSome
          refine ⟨out, ?_, ?_, ?_, hOutLast⟩
          · rw [List.append_assoc, evalStepOps_append, hAcc1, Option.bind_some, evalStepOps_append]
            simp [evalStepOps, hGetH1, hLast1, hst, hOut]
          · simp [stepIdx, sub] at hOutLen ⊢; omega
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
        cases hv : evalCbor A val <;> rw [hv] at hNone <;> dsimp only at hNone
        · rw [ihV.1 hv]; rfl
        · rename_i qv
          obtain ⟨acc2, hAcc2, hLen2, hPfx2, hLast2⟩ := ihV.2 qv hv
          rw [hAcc2, Option.bind_some, evalStepOps_append]
          have hGetH2 : acc2[hIdx]? = some hVal :=
            (getElem?_of_isPrefix hPfx2 (by omega)).trans ((getElem?_of_isPrefix hPfx1 hLt).trans hGet)
          have hGetK2 : acc2[acc.length + (linearizeCborFrom A acc.length key).length - 1]? = some qk :=
            (getElem?_of_isPrefix hPfx2 (by have := linearizeCborFrom_len_pos A key acc.length; omega)).trans hLast1
          cases hst : A.hstepMap hVal qk qv <;> rw [hst] at hNone <;> dsimp only at hNone
          · simp [evalStepOps, hGetH2, hGetK2, hLast2, hst]
          · rename_i h'
            simp only [evalStepOps, hGetH2, hGetK2, hLast2, hst, Option.bind_some]
            have hStepLen : (acc2 ++ [h']).length = stepIdx + 1 := by simp [stepIdx, curV, subK, subV, hLen2]
            have ihRest := evalStepOps_linearizeMap A kvs (acc2 ++ [h']) stepIdx h'
              (by rw [hStepLen]; omega)
              (by rw [show stepIdx = acc2.length from hLen2.symm]; simp)
            rw [hStepLen, hr] at ihRest
            exact ihRest.1 hNone
    · intro hfin hSome
      simp only [evalCborMap] at hSome
      cases hk : evalCbor A key <;> cases hv : evalCbor A val <;> rw [hk, hv] at hSome <;> dsimp only at hSome
      · cases hSome
      · cases hSome
      · cases hSome
      · rename_i qk qv
        cases hst : A.hstepMap hVal qk qv <;> rw [hst] at hSome <;> dsimp only at hSome
        · cases hSome
        · rename_i h'
          obtain ⟨acc1, hAcc1, hLen1, hPfx1, hLast1⟩ := ihK.2 qk hk
          have ihV := evalStepOps_linearize A val acc1
          rw [hLen1] at ihV
          obtain ⟨acc2, hAcc2, hLen2, hPfx2, hLast2⟩ := ihV.2 qv hv
          have hGetH2 : acc2[hIdx]? = some hVal :=
            (getElem?_of_isPrefix hPfx2 (by omega)).trans ((getElem?_of_isPrefix hPfx1 hLt).trans hGet)
          have hGetK2 : acc2[acc.length + (linearizeCborFrom A acc.length key).length - 1]? = some qk :=
            (getElem?_of_isPrefix hPfx2 (by have := linearizeCborFrom_len_pos A key acc.length; omega)).trans hLast1
          have hStepLen : (acc2 ++ [h']).length = stepIdx + 1 := by simp [stepIdx, curV, subK, subV, hLen2]
          have ihRest := evalStepOps_linearizeMap A kvs (acc2 ++ [h']) stepIdx h'
            (by rw [hStepLen]; omega)
            (by rw [show stepIdx = acc2.length from hLen2.symm]; simp)
          rw [hStepLen, hr] at ihRest
          obtain ⟨out, hOut, hOutLen, hOutPfx, hOutLast⟩ := ihRest.2 hfin hSome
          refine ⟨out, ?_, ?_, ?_, hOutLast⟩
          · rw [List.append_assoc, List.append_assoc, evalStepOps_append, hAcc1, Option.bind_some,
                evalStepOps_append, hAcc2, Option.bind_some, evalStepOps_append]
            simp [evalStepOps, hGetH2, hGetK2, hLast2, hst, hOut]
          · simp [stepIdx, curV, subK, subV] at hOutLen ⊢; omega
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
    dsimp only at hSpec hSub
    simp only [linearizeCborFrom, hr] at hLt hs
    cases i with
    | zero => simp [opRefs, Option.toList] at hs
    | succ j =>
      simp only [List.length_cons, List.length_append] at hLt
      simp only [List.getElem_cons_succ] at hs
      by_cases hj : j < ops.length
      · rw [List.getElem_append_left hj] at hs
        have := hSub j hj s hs
        omega
      · have hjEq : j = ops.length := by simp at hLt; omega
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
    dsimp only at hSpec hSub
    simp only [linearizeCborFrom, hr] at hLt hs
    cases i with
    | zero => simp [opRefs, Option.toList] at hs
    | succ j =>
      simp only [List.length_cons, List.length_append] at hLt
      simp only [List.getElem_cons_succ] at hs
      by_cases hj : j < ops.length
      · rw [List.getElem_append_left hj] at hs
        have := hSub j hj s hs
        omega
      · have hjEq : j = ops.length := by simp at hLt; omega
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
    have hSubPos := linearizeCborFrom_len_pos A x cur
    let sub := linearizeCborFrom A cur x
    let stepIdx := cur + sub.length
    have ihX := linearizeCborFrom_refs_lt A x cur
    have ihRest := linearizeArrFrom_refs_lt A xs (stepIdx + 1) stepIdx (by omega)
    rcases hr : linearizeArrFrom A (stepIdx + 1) stepIdx xs with ⟨rest, hFinal⟩
    rw [hr] at ihRest
    dsimp only at ihRest
    have hFstEq : (linearizeArrFrom A cur hIdx (x :: xs)).1 =
        sub ++ ({ tag := 2, in1 := some hIdx, in2 := some (cur + sub.length - 1) } :: rest) := by
      simp [linearizeArrFrom, sub, stepIdx, hr, List.append_assoc]
    simp only [hFstEq, List.length_append, List.length_cons] at hLt hs
    by_cases hi1 : i < sub.length
    · rw [List.getElem_append_left hi1] at hs
      exact ihX i hi1 s hs
    · rw [List.getElem_append_right (Nat.le_of_not_lt hi1)] at hs
      cases hk : i - sub.length with
      | zero =>
        simp only [hk, List.getElem_cons_zero, opRefs, Option.toList,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> omega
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
    let subK := linearizeCborFrom A cur key
    have hKPos : 1 ≤ subK.length := linearizeCborFrom_len_pos A key cur
    let curV := cur + subK.length
    let subV := linearizeCborFrom A curV val
    have hVPos : 1 ≤ subV.length := linearizeCborFrom_len_pos A val curV
    let stepIdx := curV + subV.length
    have ihK := linearizeCborFrom_refs_lt A key cur
    have ihV := linearizeCborFrom_refs_lt A val curV
    have ihRest := linearizeMapFrom_refs_lt A kvs (stepIdx + 1) stepIdx (by omega)
    rcases hr : linearizeMapFrom A (stepIdx + 1) stepIdx kvs with ⟨rest, hFinal⟩
    rw [hr] at ihRest
    dsimp only at ihRest
    have hFstEq : (linearizeMapFrom A cur hIdx ((key, val) :: kvs)).1 =
        subK ++ (subV ++ (({ tag := 5, in1 := some hIdx, in2 := some (cur + subK.length - 1),
                             in3 := some (curV + subV.length - 1) } : CborStepSpec) :: rest)) := by
      simp [linearizeMapFrom, subK, curV, subV, stepIdx, hr, List.append_assoc]
    simp only [hFstEq, List.length_append, List.length_cons] at hLt hs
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
          simp only [hk, List.getElem_cons_zero, opRefs, Option.toList,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hs
          have hcv : curV = cur + subK.length := rfl
          rcases hs with rfl | rfl | rfl <;> omega
        | succ j =>
          simp only [hk, List.getElem_cons_succ] at hs
          have hjLt : j < rest.length := by omega
          have := ihRest j hjLt s hs
          dsimp only [stepIdx, curV] at this; omega
end

theorem linearizeCborFrom_last_tag (A : CborTreeAut) (base : Nat) (v : Dcbor.Cbor) :
    ((linearizeCborFrom A base v)[(linearizeCborFrom A base v).length - 1]'(by
      have := linearizeCborFrom_len_pos A v base; omega)).tag = 0 ∨
    ((linearizeCborFrom A base v)[(linearizeCborFrom A base v).length - 1]'(by
      have := linearizeCborFrom_len_pos A v base; omega)).tag = 3 ∨
    ((linearizeCborFrom A base v)[(linearizeCborFrom A base v).length - 1]'(by
      have := linearizeCborFrom_len_pos A v base; omega)).tag = 6 := by
  cases v with
  | uint _ | nint _ | bytes _ | text _ => left; rfl
  | array xs =>
    right; left
    rcases hr : linearizeArrFrom A (base + 1) base xs with ⟨ops, hLast⟩
    simp [linearizeCborFrom, hr, List.getElem_cons_succ, List.getElem_append_right]
  | map kvs =>
    right; right
    rcases hr : linearizeMapFrom A (base + 1) base kvs with ⟨ops, hLast⟩
    simp [linearizeCborFrom, hr, List.getElem_cons_succ, List.getElem_append_right]

/-- Shape invariant of every step emitted by `linearizeCborFrom`: the tag fixes which of
    `sym`, `in1`, `in2`, `in3` are populated. -/
inductive ValidStepSpec (A : CborTreeAut) : CborStepSpec → Prop where
  | leaf (s : Nat) (hs : s < A.numLeafSym) : ValidStepSpec A { tag := 0, sym := s }
  | arrStart : ValidStepSpec A { tag := 1 }
  | arrStep (s1 s2 : Nat) : ValidStepSpec A { tag := 2, in1 := some s1, in2 := some s2 }
  | arrEnd (s1 : Nat) : ValidStepSpec A { tag := 3, in1 := some s1 }
  | mapStart : ValidStepSpec A { tag := 4 }
  | mapStep (s1 s2 s3 : Nat) :
      ValidStepSpec A { tag := 5, in1 := some s1, in2 := some s2, in3 := some s3 }
  | mapEnd (s1 : Nat) : ValidStepSpec A { tag := 6, in1 := some s1 }

mutual
theorem linearizeCborFrom_validStep (A : CborTreeAut) (hWF : A.WF) :
    ∀ (v : Dcbor.Cbor) (base : Nat) (op : CborStepSpec),
      op ∈ linearizeCborFrom A base v → ValidStepSpec A op
  | .uint _, _, op, h | .nint _, _, op, h | .bytes _, _, op, h | .text _, _, op, h => by
    simp only [linearizeCborFrom, List.mem_singleton] at h; subst h
    exact .leaf _ (hWF.2.2.2.2.2.1 _)
  | .array xs, base, op, h => by
    have ih := linearizeArrFrom_validStep A hWF xs (base + 1) base op
    rcases hr : linearizeArrFrom A (base + 1) base xs with ⟨ops, hLast⟩
    rw [hr] at ih
    simp [linearizeCborFrom, hr] at h
    rcases h with rfl | h | rfl
    · exact .arrStart
    · exact ih h
    · exact .arrEnd _
  | .map kvs, base, op, h => by
    have ih := linearizeMapFrom_validStep A hWF kvs (base + 1) base op
    rcases hr : linearizeMapFrom A (base + 1) base kvs with ⟨ops, hLast⟩
    rw [hr] at ih
    simp [linearizeCborFrom, hr] at h
    rcases h with rfl | h | rfl
    · exact .mapStart
    · exact ih h
    · exact .mapEnd _

theorem linearizeArrFrom_validStep (A : CborTreeAut) (hWF : A.WF) :
    ∀ (xs : List Dcbor.Cbor) (cur hIdx : Nat) (op : CborStepSpec),
      op ∈ (linearizeArrFrom A cur hIdx xs).1 → ValidStepSpec A op
  | [], _, _, _, h => by simp [linearizeArrFrom] at h
  | x :: xs, cur, hIdx, op, h => by
    have ihX := linearizeCborFrom_validStep A hWF x cur op
    have ihR := linearizeArrFrom_validStep A hWF xs (cur + (linearizeCborFrom A cur x).length + 1)
      (cur + (linearizeCborFrom A cur x).length) op
    rcases hr : linearizeArrFrom A (cur + (linearizeCborFrom A cur x).length + 1)
      (cur + (linearizeCborFrom A cur x).length) xs with ⟨rest, hFinal⟩
    rw [hr] at ihR
    simp [linearizeArrFrom, hr] at h
    rcases h with h | rfl | h
    · exact ihX h
    · exact .arrStep _ _
    · exact ihR h

theorem linearizeMapFrom_validStep (A : CborTreeAut) (hWF : A.WF) :
    ∀ (kvs : List (Dcbor.Cbor × Dcbor.Cbor)) (cur hIdx : Nat) (op : CborStepSpec),
      op ∈ (linearizeMapFrom A cur hIdx kvs).1 → ValidStepSpec A op
  | [], _, _, _, h => by simp [linearizeMapFrom] at h
  | (key, val) :: kvs, cur, hIdx, op, h => by
    have ihK := linearizeCborFrom_validStep A hWF key cur op
    have ihV := linearizeCborFrom_validStep A hWF val (cur + (linearizeCborFrom A cur key).length) op
    have ihR := linearizeMapFrom_validStep A hWF kvs
      (cur + (linearizeCborFrom A cur key).length +
        (linearizeCborFrom A (cur + (linearizeCborFrom A cur key).length) val).length + 1)
      (cur + (linearizeCborFrom A cur key).length +
        (linearizeCborFrom A (cur + (linearizeCborFrom A cur key).length) val).length) op
    rcases hr : linearizeMapFrom A
      (cur + (linearizeCborFrom A cur key).length +
        (linearizeCborFrom A (cur + (linearizeCborFrom A cur key).length) val).length + 1)
      (cur + (linearizeCborFrom A cur key).length +
        (linearizeCborFrom A (cur + (linearizeCborFrom A cur key).length) val).length) kvs
      with ⟨rest, hFinal⟩
    rw [hr] at ihR
    simp [linearizeMapFrom, hr] at h
    rcases h with h | h | rfl | h
    · exact ihK h
    · exact ihV h
    · exact .mapStep _ _ _
    · exact ihR h
end

theorem ValidStepSpec.refs_lt {op : CborStepSpec} {i : Nat}
    (hRef : ∀ s ∈ opRefs op, s < i) :
    (∀ s1, op.in1 = some s1 → s1 < i) ∧
    (∀ s2, op.in2 = some s2 → s2 < i) ∧
    (∀ s3, op.in3 = some s3 → s3 < i) := by
  refine ⟨fun s1 h1 => hRef s1 (by simp [opRefs, h1, Option.toList]),
          fun s2 h2 => hRef s2 (by simp [opRefs, h2, Option.toList]),
          fun s3 h3 => hRef s3 (by simp [opRefs, h3, Option.toList])⟩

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
  have hp61 : p61 = 2287828610704211969 := rfl
  obtain ⟨⟨_, _, _, hhA, hhM, _, hLD, hSA, hFA, hSM, hFM⟩, hQLt, hHLt, hSLt⟩ := hBnd
  intro row hMem
  have h01 : ∀ b : Bool, (if b then 1 else 0) < p61 := fun b => by cases b <;> decide
  rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
    ⟨s, hs, q, hd, rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
    rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩
  · have hq := hLD s hs q hd
    refine ⟨rfl, ?_⟩; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h01 _ | omega
  · refine ⟨rfl, ?_⟩; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hh' := hSA h hh q hq h' hst
    refine ⟨rfl, ?_⟩; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hq := hFA h hh q hf
    refine ⟨rfl, ?_⟩; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h01 _ | omega
  · refine ⟨rfl, ?_⟩; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hh' := hSM h hh qk hqk qv hqv h' hst
    refine ⟨rfl, ?_⟩; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have hq := hFM h hh q hf
    refine ⟨rfl, ?_⟩; intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h01 _ | omega

private theorem row_idx_eq {r1 r2 : List Nat} (h : r1 = r2) (i : Nat) : r1[i]? = r2[i]? := by
  rw [h]

theorem cborAutTransitionRows_nodup (A : CborTreeAut) :
    (cborAutTransitionRows A).Nodup := by
  unfold cborAutTransitionRows
  have hNd0 : ((List.range A.numLeafSym).filterMap fun s =>
      (A.leafDelta s).map fun q => [0, s, 0, 0, q, if A.acc q then 1 else 0]).Nodup :=
    nodup_filterMap_inj _ List.nodup_range fun a _ b _ _ h1 h2 => by
      simp only [Option.map_eq_some_iff] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩; have e := row_idx_eq hEq 1; simp at e; omega
  have hNd2 : ((List.range A.numH).flatMap fun h => (List.range A.numQ).filterMap fun q =>
      (A.hstepArr h q).map fun h' => [2, h, q, 0, h', 0]).Nodup :=
    nodup_flatMap_inj _ List.nodup_range
      (fun h _ => nodup_filterMap_inj _ List.nodup_range fun q1 _ q2 _ _ h1 h2 => by
        simp only [Option.map_eq_some_iff] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
        have e := row_idx_eq hEq 2; simp at e; omega)
      (fun h1 _ h2 _ _ m1 m2 => by
        simp only [List.mem_filterMap, Option.map_eq_some_iff] at m1 m2
        rcases m1 with ⟨_, _, _, _, rfl⟩; rcases m2 with ⟨_, _, _, _, hEq⟩
        have e := row_idx_eq hEq 1; simp at e; omega)
  have hNd3 : ((List.range A.numH).filterMap fun h =>
      (A.hfinalArr h).map fun q => [3, h, 0, 0, q, if A.acc q then 1 else 0]).Nodup :=
    nodup_filterMap_inj _ List.nodup_range fun a _ b _ _ h1 h2 => by
      simp only [Option.map_eq_some_iff] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩; have e := row_idx_eq hEq 1; simp at e; omega
  have hNd5 : ((List.range A.numH).flatMap fun h => (List.range A.numQ).flatMap fun qk =>
      (List.range A.numQ).filterMap fun qv => (A.hstepMap h qk qv).map fun h' => [5, h, qk, qv, h', 0]).Nodup :=
    nodup_flatMap_inj _ List.nodup_range
      (fun h _ => nodup_flatMap_inj _ List.nodup_range
        (fun qk _ => nodup_filterMap_inj _ List.nodup_range fun qv1 _ qv2 _ _ h1 h2 => by
          simp only [Option.map_eq_some_iff] at h1 h2
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
          have e := row_idx_eq hEq 3; simp at e; omega)
        (fun qk1 _ qk2 _ _ m1 m2 => by
          simp only [List.mem_filterMap, Option.map_eq_some_iff] at m1 m2
          rcases m1 with ⟨_, _, _, _, rfl⟩; rcases m2 with ⟨_, _, _, _, hEq⟩
          have e := row_idx_eq hEq 2; simp at e; omega))
      (fun h1 _ h2 _ _ m1 m2 => by
        simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at m1 m2
        rcases m1 with ⟨_, _, _, _, _, _, rfl⟩; rcases m2 with ⟨_, _, _, _, _, _, hEq⟩
        have e := row_idx_eq hEq 1; simp at e; omega)
  have hNd6 : ((List.range A.numH).filterMap fun h =>
      (A.hfinalMap h).map fun q => [6, h, 0, 0, q, if A.acc q then 1 else 0]).Nodup :=
    nodup_filterMap_inj _ List.nodup_range fun a _ b _ _ h1 h2 => by
      simp only [Option.map_eq_some_iff] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩; have e := row_idx_eq hEq 1; simp at e; omega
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
  have hNd1 : ([[1, 0, 0, 0, A.hstartArr, 0]] : List (List Nat)).Nodup := by simp
  have hNd4 : ([[4, 0, 0, 0, A.hstartMap, 0]] : List (List Nat)).Nodup := by simp
  apply nodup_append_of_disj ?_ hNd6 ?_
  · apply nodup_append_of_disj ?_ hNd5 ?_
    · apply nodup_append_of_disj ?_ hNd4 ?_
      · apply nodup_append_of_disj ?_ hNd3 ?_
        · apply nodup_append_of_disj ?_ hNd2 ?_
          · exact nodup_append_of_disj hNd0 hNd1 fun r hL hR => by
              have e := (hT0 r hL).symm.trans (hT1 r hR); cases e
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


private theorem take_succ_append {α : Type} :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length), xs.take (k + 1) = xs.take k ++ [xs[k]]
  | [], _, hk => by cases hk
  | x :: _, 0, _ => rfl
  | x :: xs, k + 1, hk => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
    exact congrArg (x :: ·) (take_succ_append xs k (Nat.lt_of_succ_lt_succ hk))

private theorem evalStepOps_from_steps (A : CborTreeAut) (ops : List CborStepSpec) (wVals : List Nat)
    (hLen : wVals.length = ops.length)
    (hStep : ∀ (r : Nat) (hr : r < ops.length),
      evalStepOps A [ops[r]] (wVals.take r) = some (wVals.take r ++ [wVals[r]'(by omega)])) :
    evalStepOps A ops [] = some wVals := by
  suffices ∀ k ≤ ops.length, evalStepOps A (ops.take k) [] = some (wVals.take k) by
    have hFull := this ops.length (Nat.le_refl _)
    rwa [List.take_length, ← hLen, List.take_length] at hFull
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkLt : k < ops.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
    rw [take_succ_append ops k hkLt, take_succ_append wVals k (by omega),
        evalStepOps_append, ih (Nat.le_of_lt hkLt), Option.bind_some]
    exact hStep k hkLt

/-! ### Small `Fp61` facts used by the gate arguments -/

private theorem fp61_ofNat_zero : (Fp61.ofNat 0 : Fp61) = CommRingOps.zero := by
  apply Fp61.ext; decide

private theorem fp61_ofNat_one : (Fp61.ofNat 1 : Fp61) = CommRingOps.one := by
  apply Fp61.ext; decide

private theorem fp61_val_of_ofNat_eq {q : Nat} {x : Fp61} (hq : q < p61) (h : Fp61.ofNat q = x) :
    x.val = q := by
  rw [← h]; exact Nat.mod_eq_of_lt hq

private theorem fp61_bool_ite (c : Prop) [Decidable c] :
    Fp61.ofNat (if c then 1 else 0) = Fp61.ofNat 0 ∨ Fp61.ofNat (if c then 1 else 0) = Fp61.ofNat 1 := by
  by_cases h : c
  · exact .inr (by rw [ite_eq_left h])
  · exact .inl (by rw [ite_eq_right h])

private theorem fp61_bool_gate {x : Fp61} (hx : x = Fp61.ofNat 0 ∨ x = Fp61.ofNat 1) :
    CommRingOps.mul x (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) x) CommRingOps.one) =
      Fp61.ofNat 0 := by
  rcases hx with rfl | rfl <;> decide

private theorem fp61_zero_mul (b : Fp61) : CommRingOps.mul (Fp61.ofNat 0) b = Fp61.ofNat 0 := by
  rw [fp61_ofNat_zero, LawfulCommRing.zero_mul]

private theorem fp61_mul_sub_one_one (a c : Fp61) :
    CommRingOps.mul a (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (Fp61.ofNat 1)) c) =
      Fp61.ofNat 0 := by
  rw [fp61_ofNat_zero, LawfulCommRing.sub_self, LawfulCommRing.zero_mul, LawfulCommRing.mul_zero]

private theorem fp61_mul_mul_sub_self (a b x : Fp61) :
    CommRingOps.mul a (CommRingOps.mul b (CommRingOps.mul (CommRingOps.sub x x) CommRingOps.one)) =
      Fp61.ofNat 0 := by
  rw [fp61_ofNat_zero, LawfulCommRing.sub_self, LawfulCommRing.zero_mul, LawfulCommRing.mul_zero,
    LawfulCommRing.mul_zero]

private theorem fp61_mul_mul_zero (a b : Fp61) :
    CommRingOps.mul a (CommRingOps.mul b (CommRingOps.mul (Fp61.ofNat 0) CommRingOps.one)) =
      Fp61.ofNat 0 := by
  rw [fp61_ofNat_zero, LawfulCommRing.zero_mul, LawfulCommRing.mul_zero, LawfulCommRing.mul_zero]

private theorem fp61_leaf_gate_inv {x y : Fp61}
    (h : CommRingOps.mul (Fp61.ofNat 1) (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) (Fp61.ofNat 0))
      (CommRingOps.mul (CommRingOps.sub x y) CommRingOps.one)) = Fp61.ofNat 0) : x = y := by
  rw [fp61_ofNat_one, fp61_ofNat_zero, LawfulCommRing.sub_zero, LawfulCommRing.one_mul,
    LawfulCommRing.one_mul, LawfulCommRing.mul_one] at h
  exact LawfulCommRing.eq_of_sub_eq_zero h

private theorem fp61_root_gate_inv {y : Fp61}
    (h : CommRingOps.mul (Fp61.ofNat 1) (CommRingOps.mul (CommRingOps.sub (Fp61.ofNat 1) y)
      CommRingOps.one) = Fp61.ofNat 0) : y = Fp61.ofNat 1 := by
  rw [fp61_ofNat_one, fp61_ofNat_zero, LawfulCommRing.one_mul, LawfulCommRing.mul_one] at h
  rw [fp61_ofNat_one]
  exact (LawfulCommRing.eq_of_sub_eq_zero h).symm

/-! ### Generic `LinMem` collection lemmas -/

private theorem linmemTermCollect_mem {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} {term : EmitLinMemTerm} {tups : List (List Fp61)}
    (h : linmemTermCollect d pub w term = some tups) (tup : List Fp61) :
    tup ∈ tups ↔ ∃ t, d.tables.find? (fun t' => t'.name == term.table) = some t ∧
      ∃ r, r < 1 <<< t.logRows ∧
        evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity = Fp61.ofNat 1 ∧
        tup = evalEmitTuple (evalEmitColAt pub w t r) term.tuple := by
  unfold linmemTermCollect at h
  cases hF : d.tables.find? (fun t' => t'.name == term.table) with
  | none => rw [hF] at h; cases h
  | some t =>
    rw [hF] at h
    dsimp only at h
    split at h
    · injection h with h; subst h
      simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq, Option.some.injEq]
      constructor
      · rintro ⟨r, ⟨hr, hm⟩, rfl⟩; exact ⟨t, rfl, r, hr, hm, rfl⟩
      · rintro ⟨t', rfl, r, hr, hm, rfl⟩; exact ⟨r, ⟨hr, hm⟩, rfl⟩
    · cases h

private theorem linmemTermCollect_eq {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} {term : EmitLinMemTerm} {t : EmitTable}
    (hFind : d.tables.find? (fun t' => t'.name == term.table) = some t)
    (hBool : ∀ r, r < 1 <<< t.logRows →
      evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity = Fp61.ofNat 0 ∨
      evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity = Fp61.ofNat 1) :
    linmemTermCollect d pub w term = some (((List.range (1 <<< t.logRows)).filter (fun r =>
      evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity == Fp61.ofNat 1)).map
      (fun r => evalEmitTuple (evalEmitColAt pub w t r) term.tuple)) := by
  unfold linmemTermCollect
  rw [hFind]
  dsimp only
  split
  · rfl
  · rename_i hneg
    exact absurd (List.all_eq_true.mpr fun r hr => by
      rcases hBool r (List.mem_range.mp hr) with h | h <;> simp [h]) hneg

private theorem collectLinMemOp_mem {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} (op : String) :
    ∀ (terms : List EmitLinMemTerm) (L : List (List Fp61)),
      collectLinMemOp d pub w op terms = some L → ∀ tup : List Fp61, tup ∈ L ↔
        ∃ term, term ∈ terms ∧ term.op = op ∧
          ∃ t, d.tables.find? (fun t' => t'.name == term.table) = some t ∧
            ∃ r, r < 1 <<< t.logRows ∧
              evalEmitExpr (evalEmitColAt pub w t r) term.multiplicity = Fp61.ofNat 1 ∧
              tup = evalEmitTuple (evalEmitColAt pub w t r) term.tuple
  | [], L, h, tup => by
    simp only [collectLinMemOp, Option.some.injEq] at h; subst h; simp
  | term :: rest, L, h, tup => by
    simp only [collectLinMemOp] at h
    cases hT : linmemTermCollect d pub w term <;>
      cases hR : collectLinMemOp d pub w op rest <;> rw [hT, hR] at h
    · cases h
    · cases h
    · cases h
    · rename_i tups restTups
      dsimp only at h
      have ih := collectLinMemOp_mem op rest restTups hR tup
      have hQ := linmemTermCollect_mem hT tup
      by_cases hop : term.op = op
      · have hb : (term.op == op) = true := beq_iff_eq.mpr hop
        rw [ite_eq_left hb] at h; injection h with h; subst h
        rw [List.mem_append, ih, hQ]
        constructor
        · rintro (hq | ⟨t2, ht2, hop2, hq2⟩)
          · exact ⟨term, List.mem_cons_self, hop, hq⟩
          · exact ⟨t2, List.mem_cons_of_mem _ ht2, hop2, hq2⟩
        · rintro ⟨t2, ht2, hop2, hq2⟩
          rcases List.mem_cons.mp ht2 with heq | ht2
          · subst heq; exact .inl hq2
          · exact .inr ⟨t2, ht2, hop2, hq2⟩
      · have hb : ¬ (term.op == op) = true := fun hc => hop (beq_iff_eq.mp hc)
        rw [ite_eq_right hb] at h; injection h with h; subst h
        rw [ih]
        constructor
        · rintro ⟨t2, ht2, hop2, hq2⟩
          exact ⟨t2, List.mem_cons_of_mem _ ht2, hop2, hq2⟩
        · rintro ⟨t2, ht2, hop2, hq2⟩
          rcases List.mem_cons.mp ht2 with heq | ht2
          · subst heq; exact absurd hop2 hop
          · exact ⟨t2, ht2, hop2, hq2⟩

private theorem collectLinMemOp_cons_pos {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} {op : String} {term : EmitLinMemTerm} {rest : List EmitLinMemTerm}
    {tups restTups : List (List Fp61)}
    (hT : linmemTermCollect d pub w term = some tups)
    (hR : collectLinMemOp d pub w op rest = some restTups) (hop : term.op = op) :
    collectLinMemOp d pub w op (term :: rest) = some (tups ++ restTups) := by
  simp only [collectLinMemOp, hT, hR]
  rw [ite_eq_left (beq_iff_eq.mpr hop)]

private theorem collectLinMemOp_cons_neg {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} {op : String} {term : EmitLinMemTerm} {rest : List EmitLinMemTerm}
    {tups restTups : List (List Fp61)}
    (hT : linmemTermCollect d pub w term = some tups)
    (hR : collectLinMemOp d pub w op rest = some restTups) (hop : term.op ≠ op) :
    collectLinMemOp d pub w op (term :: rest) = some restTups := by
  simp only [collectLinMemOp, hT, hR]
  rw [ite_eq_right (fun hc => hop (beq_iff_eq.mp hc))]

private theorem linmemBusSat_of_counts {d : CanonicalDescriptor} {pub : PublicAssign d}
    {w : WitnessAssign d} {b : EmitLinMemBus} {pushes pops : List (List Fp61)}
    (hOps : b.terms.all (fun tm => tm.op == "push" || tm.op == "pop") = true)
    (hPush : collectLinMemOp d pub w "push" b.terms = some pushes)
    (hPop : collectLinMemOp d pub w "pop" b.terms = some pops)
    (hCnt : ∀ tup : List Fp61, pushes.count tup = pops.count tup) :
    linmemBusSat d pub w b = true := by
  unfold linmemBusSat
  rw [hOps, hPush, hPop]
  exact (Bool.true_and _).trans (List.all_eq_true.mpr fun tup _ => decide_eq_true (hCnt tup))

/-! ### Named pieces of `compileCborTreeAutDescriptor` -/

private def cborStepTbl (A : CborTreeAut) (logT logD : Nat) : EmitTable :=
  (compileCborTreeAutDescriptor A logT logD).tables[0]'(by simp [compileCborTreeAutDescriptor])

private def cborDeltaTbl (A : CborTreeAut) (logT logD : Nat) : EmitTable :=
  (compileCborTreeAutDescriptor A logT logD).tables[1]'(by simp [compileCborTreeAutDescriptor])

private theorem cbor_find_step (A : CborTreeAut) (logT logD : Nat) :
    (compileCborTreeAutDescriptor A logT logD).tables.find? (fun t => t.name == "cbor_step") = some (cborStepTbl A logT logD) := rfl

private theorem cbor_find_delta (A : CborTreeAut) (logT logD : Nat) :
    (compileCborTreeAutDescriptor A logT logD).tables.find? (fun t => t.name == "aut_delta") = some (cborDeltaTbl A logT logD) := rfl

private theorem cborStepTbl_logRows (A : CborTreeAut) (logT logD : Nat) : (cborStepTbl A logT logD).logRows = logT := rfl

private theorem cborDeltaTbl_logRows (A : CborTreeAut) (logT logD : Nat) : (cborDeltaTbl A logT logD).logRows = logD := rfl

/-- Column-by-column evaluation of the `"cbor_step"` table at row `r`. -/
private structure CborStepColSpec (d : CanonicalDescriptor) (pub w : TableAssignment) (t : EmitTable)
    (r : Nat) : Prop where
  idx : evalEmitColAt (d := d) pub w t r "idx" = Fp61.ofNat r
  live : evalEmitColAt (d := d) pub w t r "live" = pub "cbor_step" "live" r
  is_root : evalEmitColAt (d := d) pub w t r "is_root" = pub "cbor_step" "is_root" r
  push_wire : evalEmitColAt (d := d) pub w t r "push_wire" = pub "cbor_step" "push_wire" r
  tag : evalEmitColAt (d := d) pub w t r "tag" = pub "cbor_step" "tag" r
  sym : evalEmitColAt (d := d) pub w t r "sym" = pub "cbor_step" "sym" r
  has1 : evalEmitColAt (d := d) pub w t r "has1" = pub "cbor_step" "has1" r
  src1 : evalEmitColAt (d := d) pub w t r "src1" = pub "cbor_step" "src1" r
  has2 : evalEmitColAt (d := d) pub w t r "has2" = pub "cbor_step" "has2" r
  src2 : evalEmitColAt (d := d) pub w t r "src2" = pub "cbor_step" "src2" r
  has3 : evalEmitColAt (d := d) pub w t r "has3" = pub "cbor_step" "has3" r
  src3 : evalEmitColAt (d := d) pub w t r "src3" = pub "cbor_step" "src3" r
  arg1 : evalEmitColAt (d := d) pub w t r "arg1" = w "cbor_step" "arg1" r
  arg2 : evalEmitColAt (d := d) pub w t r "arg2" = w "cbor_step" "arg2" r
  arg3 : evalEmitColAt (d := d) pub w t r "arg3" = w "cbor_step" "arg3" r
  out_val : evalEmitColAt (d := d) pub w t r "out_val" = w "cbor_step" "out_val" r
  out_acc : evalEmitColAt (d := d) pub w t r "out_acc" = w "cbor_step" "out_acc" r

private theorem cbor_step_col_eval (A : CborTreeAut) (logT logD : Nat)
    (pub w : TableAssignment) (r : Nat) : CborStepColSpec (compileCborTreeAutDescriptor A logT logD) pub w (cborStepTbl A logT logD) r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def cborPaddedRows (A : CborTreeAut) (logD : Nat) : List (List Nat) :=
  (List.range (1 <<< logD)).map fun idx =>
    (cborAutTransitionRows A)[idx]?.getD [1, 0, 0, 0, A.hstartArr, 0]

private theorem cborPaddedRows_getElem? (A : CborTreeAut) (logD j : Nat) (hj : j < 1 <<< logD) :
    ∃ row, (cborPaddedRows A logD)[j]? = some row ∧ row ∈ cborAutTransitionRows A ∧
      (j < (cborAutTransitionRows A).length → (cborAutTransitionRows A)[j]? = some row) := by
  by_cases hLt : j < (cborAutTransitionRows A).length
  · refine ⟨(cborAutTransitionRows A)[j], ?_, List.getElem_mem hLt,
      fun _ => List.getElem?_eq_getElem hLt⟩
    simp [cborPaddedRows, List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem hLt]
  · refine ⟨[1, 0, 0, 0, A.hstartArr, 0], ?_,
      (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inl rfl)), fun h => absurd h hLt⟩
    simp [cborPaddedRows, List.getElem?_map, List.getElem?_range hj,
      List.getElem?_eq_none (Nat.le_of_not_lt hLt)]

private theorem cbor_delta_col_eval (A : CborTreeAut) (logT logD : Nat)
    (pub w : TableAssignment) (j : Nat) :
    evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborDeltaTbl A logT logD) j "tag" =
      Fp61.ofNat (((cborPaddedRows A logD).map fun r => r[0]?.getD 0)[j]?.getD 0) ∧
    evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborDeltaTbl A logT logD) j "a1" =
      Fp61.ofNat (((cborPaddedRows A logD).map fun r => r[1]?.getD 0)[j]?.getD 0) ∧
    evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborDeltaTbl A logT logD) j "a2" =
      Fp61.ofNat (((cborPaddedRows A logD).map fun r => r[2]?.getD 0)[j]?.getD 0) ∧
    evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborDeltaTbl A logT logD) j "a3" =
      Fp61.ofNat (((cborPaddedRows A logD).map fun r => r[3]?.getD 0)[j]?.getD 0) ∧
    evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborDeltaTbl A logT logD) j "out_val" =
      Fp61.ofNat (((cborPaddedRows A logD).map fun r => r[4]?.getD 0)[j]?.getD 0) ∧
    evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborDeltaTbl A logT logD) j "out_acc" =
      Fp61.ofNat (((cborPaddedRows A logD).map fun r => r[5]?.getD 0)[j]?.getD 0) ∧
    evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborDeltaTbl A logT logD) j "m" = w "aut_delta" "m" j :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def cborPull : EmitLogUpPull :=
  { name := "cbor_aut_delta"
    source := "cbor_step"
    target := "aut_delta"
    selector := .col "live"
    multiplicity := "m"
    sourceTuple := [.col "tag", .col "arg1", .col "arg2", .col "arg3", .col "out_val", .col "out_acc"]
    targetTuple := [.col "tag", .col "a1", .col "a2", .col "a3", .col "out_val", .col "out_acc"] }

private theorem cborPull_mem (A : CborTreeAut) (logT logD : Nat) : cborPull ∈ (compileCborTreeAutDescriptor A logT logD).logupPulls :=
  List.mem_singleton.mpr rfl

private theorem cbor_delta_tuple_eval (A : CborTreeAut) (hBnd : A.BoundedFp61) (logT logD : Nat)
    (pub w : TableAssignment) (j : Nat) (hj : j < 1 <<< logD) :
    ∃ row, row ∈ cborAutTransitionRows A ∧
      (j < (cborAutTransitionRows A).length → (cborAutTransitionRows A)[j]? = some row) ∧
      evalEmitTuple (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborDeltaTbl A logT logD) j) cborPull.targetTuple =
        row.map Fp61.ofNat := by
  obtain ⟨row, hGet, hMem, hRaw⟩ := cborPaddedRows_getElem? A logD j hj
  obtain ⟨hLen6, _⟩ := cborAutTransitionRows_bounds hBnd row hMem
  obtain ⟨e0, e1, e2, e3, e4, e5, _⟩ := cbor_delta_col_eval A logT logD pub w j
  refine ⟨row, hMem, hRaw, ?_⟩
  simp only [cborPull, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr]
  rw [e0, e1, e2, e3, e4, e5]
  rcases row with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, tl⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hLen6
  simp [List.getElem?_map, hGet]

private def cborLeafGate : EmitPolyGate :=
  { name := "leaf_sym_bind"
    table := "cbor_step"
    expr := .mul [.col "live", .sub (.const 1) (.col "has1"), .sub (.col "arg1") (.col "sym")] }

private def cborRootGate : EmitPolyGate :=
  { name := "root_accepts"
    table := "cbor_step"
    expr := .mul [.col "is_root", .sub (.const 1) (.col "out_acc")] }

private theorem cborLeafGate_mem (A : CborTreeAut) (logT logD : Nat) :
    cborLeafGate ∈ (compileCborTreeAutDescriptor A logT logD).polyGates := by
  simp [compileCborTreeAutDescriptor, cborLeafGate]

private theorem cborRootGate_mem (A : CborTreeAut) (logT logD : Nat) :
    cborRootGate ∈ (compileCborTreeAutDescriptor A logT logD).polyGates := by
  simp [compileCborTreeAutDescriptor, cborRootGate]

private theorem cbor_gate_row {A : CborTreeAut} {logT logD : Nat} {pub w : TableAssignment}
    {g : EmitPolyGate} (hSat : Sat (compileCborTreeAutDescriptor A logT logD) pub w) (hg : g ∈ (compileCborTreeAutDescriptor A logT logD).polyGates)
    (hTbl : g.table = "cbor_step") (r : Nat) (hr : r < 1 <<< logT) :
    evalEmitExpr (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborStepTbl A logT logD) r) g.expr = Fp61.ofNat 0 := by
  have h := hSat.1 g hg
  unfold polyGateSat at h
  rw [hTbl, cbor_find_step] at h
  exact beq_iff_eq.mp (List.all_eq_true.mp h r (List.mem_range.mpr hr))

private theorem cbor_gate_sat_of_rows {A : CborTreeAut} {logT logD : Nat} {pub w : TableAssignment}
    {g : EmitPolyGate} (hTbl : g.table = "cbor_step")
    (h : ∀ r, r < 1 <<< logT →
      evalEmitExpr (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborStepTbl A logT logD) r) g.expr = Fp61.ofNat 0) :
    polyGateSat (compileCborTreeAutDescriptor A logT logD) pub w g = true := by
  unfold polyGateSat
  rw [hTbl, cbor_find_step]
  exact List.all_eq_true.mpr fun r hr => beq_iff_eq.mpr (h r (List.mem_range.mp hr))

private def cborPushTerm : EmitLinMemTerm :=
  { op := "push"
    table := "cbor_step"
    multiplicity := .col "push_wire"
    tuple := [.col "idx", .col "out_val"] }

private def cborPopTerm (colH colS colA : String) : EmitLinMemTerm :=
  { op := "pop"
    table := "cbor_step"
    multiplicity := .col colH
    tuple := [.col colS, .col colA] }

private def cborWireBus : EmitLinMemBus :=
  { name := "tree_wires"
    terms := [cborPushTerm, cborPopTerm "has1" "src1" "arg1", cborPopTerm "has2" "src2" "arg2",
      cborPopTerm "has3" "src3" "arg3"] }

private theorem cborWireBus_mem (A : CborTreeAut) (logT logD : Nat) :
    cborWireBus ∈ (compileCborTreeAutDescriptor A logT logD).linmemBuses :=
  List.mem_singleton.mpr rfl

private theorem cbor_push_mult (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitExpr (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborStepTbl A logT logD) r) cborPushTerm.multiplicity =
      pub "cbor_step" "push_wire" r := by
  simp only [cborPushTerm, evalEmitExpr]
  exact (cbor_step_col_eval A logT logD pub w r).push_wire

private theorem cbor_push_tup (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitTuple (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborStepTbl A logT logD) r) cborPushTerm.tuple =
      [Fp61.ofNat r, w "cbor_step" "out_val" r] := by
  simp only [cborPushTerm, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr]
  rw [(cbor_step_col_eval A logT logD pub w r).idx, (cbor_step_col_eval A logT logD pub w r).out_val]

private theorem cbor_pop1_mult (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitExpr (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborStepTbl A logT logD) r)
      (cborPopTerm "has1" "src1" "arg1").multiplicity = pub "cbor_step" "has1" r := by
  simp only [cborPopTerm, evalEmitExpr]
  exact (cbor_step_col_eval A logT logD pub w r).has1

private theorem cbor_pop1_tup (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitTuple (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborStepTbl A logT logD) r)
      (cborPopTerm "has1" "src1" "arg1").tuple =
      [pub "cbor_step" "src1" r, w "cbor_step" "arg1" r] := by
  simp only [cborPopTerm, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr]
  rw [(cbor_step_col_eval A logT logD pub w r).src1, (cbor_step_col_eval A logT logD pub w r).arg1]

private theorem cbor_pop1_mem {A : CborTreeAut} {logT logD : Nat} {pub w : TableAssignment}
    {pops : List (List Fp61)}
    (hPop : collectLinMemOp (compileCborTreeAutDescriptor A logT logD) pub w "pop" cborWireBus.terms = some pops)
    (r : Nat) (hr : r < 1 <<< logT) (hH : pub "cbor_step" "has1" r = Fp61.ofNat 1) :
    [pub "cbor_step" "src1" r, w "cbor_step" "arg1" r] ∈ pops := by
  refine (collectLinMemOp_mem "pop" _ _ hPop _).mpr
    ⟨cborPopTerm "has1" "src1" "arg1", ?_, rfl, (cborStepTbl A logT logD), cbor_find_step A logT logD, r, hr, ?_, ?_⟩
  · simp [cborWireBus]
  · rw [cbor_pop1_mult]; exact hH
  · rw [cbor_pop1_tup]

private theorem cbor_pop2_mult (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitExpr (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborStepTbl A logT logD) r)
      (cborPopTerm "has2" "src2" "arg2").multiplicity = pub "cbor_step" "has2" r := by
  simp only [cborPopTerm, evalEmitExpr]
  exact (cbor_step_col_eval A logT logD pub w r).has2

private theorem cbor_pop2_tup (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitTuple (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborStepTbl A logT logD) r)
      (cborPopTerm "has2" "src2" "arg2").tuple =
      [pub "cbor_step" "src2" r, w "cbor_step" "arg2" r] := by
  simp only [cborPopTerm, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr]
  rw [(cbor_step_col_eval A logT logD pub w r).src2, (cbor_step_col_eval A logT logD pub w r).arg2]

private theorem cbor_pop2_mem {A : CborTreeAut} {logT logD : Nat} {pub w : TableAssignment}
    {pops : List (List Fp61)}
    (hPop : collectLinMemOp (compileCborTreeAutDescriptor A logT logD) pub w "pop" cborWireBus.terms = some pops)
    (r : Nat) (hr : r < 1 <<< logT) (hH : pub "cbor_step" "has2" r = Fp61.ofNat 1) :
    [pub "cbor_step" "src2" r, w "cbor_step" "arg2" r] ∈ pops := by
  refine (collectLinMemOp_mem "pop" _ _ hPop _).mpr
    ⟨cborPopTerm "has2" "src2" "arg2", ?_, rfl, (cborStepTbl A logT logD), cbor_find_step A logT logD, r, hr, ?_, ?_⟩
  · simp [cborWireBus]
  · rw [cbor_pop2_mult]; exact hH
  · rw [cbor_pop2_tup]

private theorem cbor_pop3_mult (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitExpr (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborStepTbl A logT logD) r)
      (cborPopTerm "has3" "src3" "arg3").multiplicity = pub "cbor_step" "has3" r := by
  simp only [cborPopTerm, evalEmitExpr]
  exact (cbor_step_col_eval A logT logD pub w r).has3

private theorem cbor_pop3_tup (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitTuple (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborStepTbl A logT logD) r)
      (cborPopTerm "has3" "src3" "arg3").tuple =
      [pub "cbor_step" "src3" r, w "cbor_step" "arg3" r] := by
  simp only [cborPopTerm, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr]
  rw [(cbor_step_col_eval A logT logD pub w r).src3, (cbor_step_col_eval A logT logD pub w r).arg3]

private theorem cbor_pop3_mem {A : CborTreeAut} {logT logD : Nat} {pub w : TableAssignment}
    {pops : List (List Fp61)}
    (hPop : collectLinMemOp (compileCborTreeAutDescriptor A logT logD) pub w "pop" cborWireBus.terms = some pops)
    (r : Nat) (hr : r < 1 <<< logT) (hH : pub "cbor_step" "has3" r = Fp61.ofNat 1) :
    [pub "cbor_step" "src3" r, w "cbor_step" "arg3" r] ∈ pops := by
  refine (collectLinMemOp_mem "pop" _ _ hPop _).mpr
    ⟨cborPopTerm "has3" "src3" "arg3", ?_, rfl, (cborStepTbl A logT logD), cbor_find_step A logT logD, r, hr, ?_, ?_⟩
  · simp [cborWireBus]
  · rw [cbor_pop3_mult]; exact hH
  · rw [cbor_pop3_tup]

private theorem cbor_push_mem_inv {A : CborTreeAut} {logT logD : Nat} {pub w : TableAssignment}
    {pushes : List (List Fp61)}
    (hPush : collectLinMemOp (compileCborTreeAutDescriptor A logT logD) pub w "push" cborWireBus.terms = some pushes)
    {tup : List Fp61} (h : tup ∈ pushes) :
    ∃ k, k < 1 <<< logT ∧ tup = [Fp61.ofNat k, w "cbor_step" "out_val" k] := by
  obtain ⟨term, hMem, hOp, t, hFind, k, hk, _, hTup⟩ := (collectLinMemOp_mem "push" _ _ hPush tup).mp h
  simp only [cborWireBus, List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl
  · have hT : t = (cborStepTbl A logT logD) := Option.some.inj (hFind.symm.trans (cbor_find_step A logT logD))
    subst hT
    exact ⟨k, hk, hTup.trans (cbor_push_tup A logT logD pub w k)⟩
  · exact absurd hOp (by decide)
  · exact absurd hOp (by decide)
  · exact absurd hOp (by decide)

/-! ### Row-level facts about `cborTreePub` and `honestCborTreeWitness` -/

private structure CborPubRowSpec (pub : TableAssignment) (ops : List CborStepSpec) (r : Nat) : Prop where
  live : pub "cbor_step" "live" r = Fp61.ofNat 1
  is_root : pub "cbor_step" "is_root" r = Fp61.ofNat (if r + 1 = ops.length then 1 else 0)
  push_wire : pub "cbor_step" "push_wire" r = Fp61.ofNat (if r + 1 < ops.length then 1 else 0)
  tag : pub "cbor_step" "tag" r = Fp61.ofNat (ops[r]?.getD { tag := 0 }).tag
  sym : pub "cbor_step" "sym" r = Fp61.ofNat (ops[r]?.getD { tag := 0 }).sym
  has1 : pub "cbor_step" "has1" r = Fp61.ofNat (if (ops[r]?.getD { tag := 0 }).in1.isSome then 1 else 0)
  src1 : pub "cbor_step" "src1" r = Fp61.ofNat ((ops[r]?.getD { tag := 0 }).in1.getD 0)
  has2 : pub "cbor_step" "has2" r = Fp61.ofNat (if (ops[r]?.getD { tag := 0 }).in2.isSome then 1 else 0)
  src2 : pub "cbor_step" "src2" r = Fp61.ofNat ((ops[r]?.getD { tag := 0 }).in2.getD 0)
  has3 : pub "cbor_step" "has3" r = Fp61.ofNat (if (ops[r]?.getD { tag := 0 }).in3.isSome then 1 else 0)
  src3 : pub "cbor_step" "src3" r = Fp61.ofNat ((ops[r]?.getD { tag := 0 }).in3.getD 0)

private theorem cborTreePub_in (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor) (r : Nat)
    (hr : r < (linearizeCborFrom A 0 v).length) : CborPubRowSpec (cborTreePub A logT v) (linearizeCborFrom A 0 v) r := by
  constructor <;> simp [cborTreePub, hr]

private theorem cborTreePub_out (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor) (r : Nat)
    (hr : ¬ r < (linearizeCborFrom A 0 v).length) (col : String) : (cborTreePub A logT v) "cbor_step" col r = Fp61.ofNat 0 := by
  simp [cborTreePub, hr]

private theorem cborOpAt_eq (ops : List CborStepSpec) (r : Nat) (hr : r < ops.length) :
    (ops[r]?.getD { tag := 0 }) = ops[r] := by
  rw [List.getElem?_eq_getElem hr, Option.getD_some]

/-- Soundness-side reading of `cbor_wire_eq`: popped `(src, arg)` pairs are pushed `(idx, out_val)` pairs. -/
private theorem cbor_wire_eq (A : CborTreeAut) (logT logD : Nat) (hTraceLt : 1 <<< logT < p61)
    (v : Dcbor.Cbor) (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT) (w : TableAssignment)
    (hSat : Sat (compileCborTreeAutDescriptor A logT logD) (cborTreePub A logT v) w) :
    ∀ (r : Nat) (hr : r < (linearizeCborFrom A 0 v).length) (s : Nat),
      ((linearizeCborFrom A 0 v)[r].in1 = some s → w "cbor_step" "arg1" r = w "cbor_step" "out_val" s) ∧
      ((linearizeCborFrom A 0 v)[r].in2 = some s → w "cbor_step" "arg2" r = w "cbor_step" "out_val" s) ∧
      ((linearizeCborFrom A 0 v)[r].in3 = some s → w "cbor_step" "arg3" r = w "cbor_step" "out_val" s) := by
  obtain ⟨pushes, pops, hPush, hPop, hCnt, _⟩ :=
    linmemBusSat_sound_counts (hSat.2.2.1 cborWireBus (cborWireBus_mem A logT logD))
  have key : ∀ (a : Nat) (b : Fp61), a < p61 → [Fp61.ofNat a, b] ∈ pops →
      b = w "cbor_step" "out_val" a := by
    intro a b ha hIn
    have hInPush : [Fp61.ofNat a, b] ∈ pushes :=
      List.count_pos_iff.mp (by rw [hCnt]; exact List.count_pos_iff.mpr hIn)
    obtain ⟨k, hk, hEq⟩ := cbor_push_mem_inv hPush hInPush
    simp only [List.cons.injEq, and_true] at hEq
    have hak : a = k := fp61_ofNat_inj_lt ha (Nat.lt_trans hk hTraceLt) hEq.1
    rw [hEq.2, hak]
  intro r hr s
  have hr2 : r < 1 <<< logT := Nat.lt_of_lt_of_le hr hFit
  have hp := cborTreePub_in A logT v r hr
  have hOp := cborOpAt_eq (linearizeCborFrom A 0 v) r hr
  have hRefs := ValidStepSpec.refs_lt (linearizeCborFrom_refs_lt A v 0 r hr)
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · have hsLt : s < p61 := by have := hRefs.1 s h1; omega
    have hIn := cbor_pop1_mem hPop r hr2 (by rw [hp.has1, hOp, h1]; rfl)
    rw [hp.src1, hOp, h1] at hIn
    exact key s _ hsLt hIn
  · have hsLt : s < p61 := by have := hRefs.2.1 s h2; omega
    have hIn := cbor_pop2_mem hPop r hr2 (by rw [hp.has2, hOp, h2]; rfl)
    rw [hp.src2, hOp, h2] at hIn
    exact key s _ hsLt hIn
  · have hsLt : s < p61 := by have := hRefs.2.2 s h3; omega
    have hIn := cbor_pop3_mem hPop r hr2 (by rw [hp.has3, hOp, h3]; rfl)
    rw [hp.src3, hOp, h3] at hIn
    exact key s _ hsLt hIn

private theorem cbor_row_delta (A : CborTreeAut) (hBnd : A.BoundedFp61) (logT logD : Nat)
    (hTraceLt : 1 <<< logT < p61) (v : Dcbor.Cbor) (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT)
    (w : TableAssignment) (hSat : Sat (compileCborTreeAutDescriptor A logT logD) (cborTreePub A logT v) w) :
    ∀ (r : Nat) (hr : r < (linearizeCborFrom A 0 v).length), ∃ row ∈ cborAutTransitionRows A,
      row.map Fp61.ofNat = [Fp61.ofNat (linearizeCborFrom A 0 v)[r].tag, w "cbor_step" "arg1" r,
        w "cbor_step" "arg2" r, w "cbor_step" "arg3" r, w "cbor_step" "out_val" r,
        w "cbor_step" "out_acc" r] := by
  intro r hr
  have hr2 : r < 1 <<< logT := Nat.lt_of_lt_of_le hr hFit
  have hp := cborTreePub_in A logT v r hr
  have hc := cbor_step_col_eval A logT logD (cborTreePub A logT v) w r
  have hAct : evalEmitExpr (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) (cborTreePub A logT v) w (cborStepTbl A logT logD) r) cborPull.selector =
      Fp61.ofNat 1 := by
    simp only [cborPull, evalEmitExpr]; rw [hc.live, hp.live]
  obtain ⟨j, hj, hTupEq, _⟩ := logupPullSat_sound_row (p := cborPull) (cbor_find_step A logT logD)
    (cbor_find_delta A logT logD) hTraceLt (hSat.2.1 cborPull (cborPull_mem A logT logD)) r hr2 hAct
  obtain ⟨row, hMem, _, hTgt⟩ := cbor_delta_tuple_eval A hBnd logT logD (cborTreePub A logT v) w j hj
  refine ⟨row, hMem, ?_⟩
  rw [← hTgt, hTupEq]
  simp only [cborPull, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr]
  rw [hc.tag, hc.arg1, hc.arg2, hc.arg3, hc.out_val, hc.out_acc, hp.tag, cborOpAt_eq _ r hr]

private theorem cbor_leaf_bind (A : CborTreeAut) (logT logD : Nat) (v : Dcbor.Cbor)
    (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT) (w : TableAssignment) (hSat : Sat (compileCborTreeAutDescriptor A logT logD) (cborTreePub A logT v) w) :
    ∀ (r : Nat) (hr : r < (linearizeCborFrom A 0 v).length), (linearizeCborFrom A 0 v)[r].in1 = none →
      w "cbor_step" "arg1" r = Fp61.ofNat (linearizeCborFrom A 0 v)[r].sym := by
  intro r hr hin
  have hp := cborTreePub_in A logT v r hr
  have hc := cbor_step_col_eval A logT logD (cborTreePub A logT v) w r
  have hg := cbor_gate_row hSat (cborLeafGate_mem A logT logD) rfl r (Nat.lt_of_lt_of_le hr hFit)
  simp only [cborLeafGate, evalEmitExpr, evalEmitMul] at hg
  rw [hc.live, hc.has1, hc.arg1, hc.sym, hp.live, hp.has1, hp.sym, cborOpAt_eq _ r hr, hin] at hg
  exact fp61_leaf_gate_inv hg

private theorem cbor_root_gate (A : CborTreeAut) (logT logD : Nat) (v : Dcbor.Cbor)
    (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT) (w : TableAssignment) (hSat : Sat (compileCborTreeAutDescriptor A logT logD) (cborTreePub A logT v) w) :
    w "cbor_step" "out_acc" ((linearizeCborFrom A 0 v).length - 1) = Fp61.ofNat 1 := by
  have hMPos := linearizeCborFrom_len_pos A v 0
  have hr : (linearizeCborFrom A 0 v).length - 1 < (linearizeCborFrom A 0 v).length := by omega
  have hp := cborTreePub_in A logT v ((linearizeCborFrom A 0 v).length - 1) hr
  have hc := cbor_step_col_eval A logT logD (cborTreePub A logT v) w ((linearizeCborFrom A 0 v).length - 1)
  have hg := cbor_gate_row hSat (cborRootGate_mem A logT logD) rfl ((linearizeCborFrom A 0 v).length - 1)
    (Nat.lt_of_lt_of_le hr hFit)
  simp only [cborRootGate, evalEmitExpr, evalEmitMul] at hg
  rw [hc.is_root, hc.out_acc, hp.is_root,
    ite_eq_left (by omega : (linearizeCborFrom A 0 v).length - 1 + 1 = (linearizeCborFrom A 0 v).length)] at hg
  exact fp61_root_gate_inv hg

/-- Combinatorial core of soundness: wire equalities, per-row transition-table membership and the
    leaf symbol binding force the committed `out_val` column to be the `evalStepOps` trace. -/
private theorem cbor_steps_sound_core (A : CborTreeAut) (hBnd : A.BoundedFp61)
    (ops : List CborStepSpec) (out a1 a2 a3 acc : Nat → Fp61)
    (hValid : ∀ (r : Nat) (hr : r < ops.length), ValidStepSpec A ops[r])
    (hRefs : ∀ (r : Nat) (hr : r < ops.length) (s : Nat), s ∈ opRefs ops[r] → s < r)
    (hWire : ∀ (r : Nat) (hr : r < ops.length) (s : Nat),
      (ops[r].in1 = some s → a1 r = out s) ∧ (ops[r].in2 = some s → a2 r = out s) ∧
      (ops[r].in3 = some s → a3 r = out s))
    (hRow : ∀ (r : Nat) (hr : r < ops.length), ∃ row ∈ cborAutTransitionRows A,
      row.map Fp61.ofNat = [Fp61.ofNat ops[r].tag, a1 r, a2 r, a3 r, out r, acc r])
    (hLeaf : ∀ (r : Nat) (hr : r < ops.length), ops[r].in1 = none → a1 r = Fp61.ofNat ops[r].sym) :
    evalStepOps A ops [] = some ((List.range ops.length).map fun i => (out i).val) ∧
    ∀ (r : Nat) (hr : r < ops.length),
      (ops[r].tag = 0 ∨ ops[r].tag = 3 ∨ ops[r].tag = 6) →
      acc r = Fp61.ofNat (if A.acc (out r).val then 1 else 0) := by
  obtain ⟨⟨_, _, _, hSA, hSM, _, hLD, hStA, hFA, hStM, hFM⟩, hQP, hHP, hSP⟩ := hBnd
  refine ⟨?_, ?_⟩
  · refine evalStepOps_from_steps A ops _ (by simp) ?_
    intro r hr
    have hIdx : ((List.range ops.length).map fun i => (out i).val)[r]'(by simpa using hr) =
        (out r).val := by simp
    have hTakeAt : ∀ (s : Nat), s < r →
        (((List.range ops.length).map fun i => (out i).val).take r)[s]? = some (out s).val := by
      intro s hs
      simp [hs, List.getElem?_range (Nat.lt_trans hs hr)]
    rw [hIdx]
    generalize ((List.range ops.length).map fun i => (out i).val).take r = T at hTakeAt ⊢
    obtain ⟨row, hMem, hMapEq⟩ := hRow r hr
    have hV := hValid r hr
    have hRf := ValidStepSpec.refs_lt (hRefs r hr)
    have hWr := hWire r hr
    have hLf := hLeaf r hr
    generalize ops[r] = op at hMapEq hV hRf hWr hLf ⊢
    cases hV with
    | leaf s hs =>
      have hArg : a1 r = Fp61.ofNat s := hLf rfl
      rw [hArg] at hMapEq
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨s', hs', q', hd', rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
        rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      all_goals first
        | exact absurd hMapEq.1 (by decide)
        | (have hsEq := fp61_ofNat_inj_lt (Nat.lt_trans hs' hSP) (Nat.lt_trans hs hSP) hMapEq.2.1
           have hv := fp61_val_of_ofNat_eq (Nat.lt_trans (hLD s' hs' q' hd') hQP) hMapEq.2.2.2.2.1
           subst hsEq
           rw [hv]
           simp [evalStepOps, hd'])
    | arrStart =>
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨s', hs', q', hd', rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
        rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      all_goals first
        | exact absurd hMapEq.1 (by decide)
        | (have hv := fp61_val_of_ofNat_eq (Nat.lt_trans hSA hHP) hMapEq.2.2.2.2.1
           rw [hv]
           simp [evalStepOps])
    | arrStep s1 s2 =>
      have hs1 : s1 < r := hRf.1 s1 rfl
      have hs2 : s2 < r := hRf.2.1 s2 rfl
      have hw1 : a1 r = out s1 := (hWr s1).1 rfl
      have hw2 : a2 r = out s2 := (hWr s2).2.1 rfl
      rw [hw1, hw2] at hMapEq
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨s', hs', q', hd', rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
        rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      all_goals first
        | exact absurd hMapEq.1 (by decide)
        | (have e1 := fp61_val_of_ofNat_eq (Nat.lt_trans hh hHP) hMapEq.2.1
           have e2 := fp61_val_of_ofNat_eq (Nat.lt_trans hq hQP) hMapEq.2.2.1
           have e3 := fp61_val_of_ofNat_eq (Nat.lt_trans (hStA h hh q hq h' hst) hHP) hMapEq.2.2.2.2.1
           rw [e3]
           simp [evalStepOps, hTakeAt s1 hs1, hTakeAt s2 hs2, e1, e2, hst])
    | arrEnd s1 =>
      have hs1 : s1 < r := hRf.1 s1 rfl
      have hw1 : a1 r = out s1 := (hWr s1).1 rfl
      rw [hw1] at hMapEq
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨s', hs', q', hd', rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
        rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      all_goals first
        | exact absurd hMapEq.1 (by decide)
        | (have e1 := fp61_val_of_ofNat_eq (Nat.lt_trans hh hHP) hMapEq.2.1
           have e2 := fp61_val_of_ofNat_eq (Nat.lt_trans (hFA h hh q hf) hQP) hMapEq.2.2.2.2.1
           rw [e2]
           simp [evalStepOps, hTakeAt s1 hs1, e1, hf])
    | mapStart =>
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨s', hs', q', hd', rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
        rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      all_goals first
        | exact absurd hMapEq.1 (by decide)
        | (have hv := fp61_val_of_ofNat_eq (Nat.lt_trans hSM hHP) hMapEq.2.2.2.2.1
           rw [hv]
           simp [evalStepOps])
    | mapStep s1 s2 s3 =>
      have hs1 : s1 < r := hRf.1 s1 rfl
      have hs2 : s2 < r := hRf.2.1 s2 rfl
      have hs3 : s3 < r := hRf.2.2 s3 rfl
      have hw1 : a1 r = out s1 := (hWr s1).1 rfl
      have hw2 : a2 r = out s2 := (hWr s2).2.1 rfl
      have hw3 : a3 r = out s3 := (hWr s3).2.2 rfl
      rw [hw1, hw2, hw3] at hMapEq
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨s', hs', q', hd', rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
        rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      all_goals first
        | exact absurd hMapEq.1 (by decide)
        | (have e1 := fp61_val_of_ofNat_eq (Nat.lt_trans hh hHP) hMapEq.2.1
           have e2 := fp61_val_of_ofNat_eq (Nat.lt_trans hqk hQP) hMapEq.2.2.1
           have e3 := fp61_val_of_ofNat_eq (Nat.lt_trans hqv hQP) hMapEq.2.2.2.1
           have e4 := fp61_val_of_ofNat_eq (Nat.lt_trans (hStM h hh qk hqk qv hqv h' hst) hHP) hMapEq.2.2.2.2.1
           rw [e4]
           simp [evalStepOps, hTakeAt s1 hs1, hTakeAt s2 hs2, hTakeAt s3 hs3, e1, e2, e3, hst])
    | mapEnd s1 =>
      have hs1 : s1 < r := hRf.1 s1 rfl
      have hw1 : a1 r = out s1 := (hWr s1).1 rfl
      rw [hw1] at hMapEq
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨s', hs', q', hd', rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
        rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      all_goals first
        | exact absurd hMapEq.1 (by decide)
        | (have e1 := fp61_val_of_ofNat_eq (Nat.lt_trans hh hHP) hMapEq.2.1
           have e2 := fp61_val_of_ofNat_eq (Nat.lt_trans (hFM h hh q hf) hQP) hMapEq.2.2.2.2.1
           rw [e2]
           simp [evalStepOps, hTakeAt s1 hs1, e1, hf])
  · intro r hr hTag
    obtain ⟨row, hMem, hMapEq⟩ := hRow r hr
    have hV := hValid r hr
    generalize ops[r] = op at hMapEq hV hTag
    cases hV with
    | leaf s hs =>
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨s', hs', q', hd', rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
        rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      all_goals first
        | exact absurd hMapEq.1 (by decide)
        | (rw [← hMapEq.2.2.2.2.2.1,
           fp61_val_of_ofNat_eq (Nat.lt_trans (hLD s' hs' q' hd') hQP) hMapEq.2.2.2.2.1])
    | arrStart => exact absurd hTag (by decide)
    | arrStep s1 s2 => exact absurd hTag (by simp)
    | arrEnd s1 =>
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨s', hs', q', hd', rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
        rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      all_goals first
        | exact absurd hMapEq.1 (by decide)
        | (rw [← hMapEq.2.2.2.2.2.1,
           fp61_val_of_ofNat_eq (Nat.lt_trans (hFA h hh q hf) hQP) hMapEq.2.2.2.2.1])
    | mapStart => exact absurd hTag (by decide)
    | mapStep s1 s2 s3 => exact absurd hTag (by simp)
    | mapEnd s1 =>
      rcases (mem_cborAutTransitionRows_iff A row).mp hMem with
        ⟨s', hs', q', hd', rfl⟩ | rfl | ⟨h, hh, q, hq, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ |
        rfl | ⟨h, hh, qk, hqk, qv, hqv, h', hst, rfl⟩ | ⟨h, hh, q, hf, rfl⟩ <;>
        simp only [List.map_cons, List.cons.injEq] at hMapEq
      all_goals first
        | exact absurd hMapEq.1 (by decide)
        | (rw [← hMapEq.2.2.2.2.2.1,
           fp61_val_of_ofNat_eq (Nat.lt_trans (hFM h hh q hf) hQP) hMapEq.2.2.2.2.1])

/-- **Soundness of `compileCborTreeAutDescriptor`**:
    Any witness `w` satisfying `Sat (compileCborTreeAutDescriptor A logT logD) (cborTreePub A logT v) w`
    implies `acceptsCbor A v = true`! -/
theorem compileCborTreeAutDescriptor_sound (A : CborTreeAut) (hBnd : A.BoundedFp61)
    (logT logD : Nat) (hTraceLt : 1 <<< logT < p61)
    (v : Dcbor.Cbor) (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT)
    (w : TableAssignment)
    (hSat : Sat (compileCborTreeAutDescriptor A logT logD) (cborTreePub A logT v) w) :
    acceptsCbor A v = true := by
  have hMPos : 1 ≤ (linearizeCborFrom A 0 v).length := linearizeCborFrom_len_pos A v 0
  obtain ⟨hEvalOps, hAccAll⟩ := cbor_steps_sound_core A hBnd (linearizeCborFrom A 0 v)
    (w "cbor_step" "out_val") (w "cbor_step" "arg1") (w "cbor_step" "arg2") (w "cbor_step" "arg3")
    (w "cbor_step" "out_acc")
    (fun r hr => linearizeCborFrom_validStep A hBnd.1 v 0 _ (List.getElem_mem hr))
    (fun r hr s hs => by have := linearizeCborFrom_refs_lt A v 0 r hr s hs; omega)
    (cbor_wire_eq A logT logD hTraceLt v hFit w hSat)
    (cbor_row_delta A hBnd logT logD hTraceLt v hFit w hSat)
    (cbor_leaf_bind A logT logD v hFit w hSat)
  have hLin := evalStepOps_linearize A v []
  cases hEv : evalCbor A v with
  | none =>
    have hNone : evalStepOps A (linearizeCborFrom A 0 v) [] = none := hLin.1 hEv
    rw [hEvalOps] at hNone; cases hNone
  | some qRoot =>
    obtain ⟨outL, hOut, _, _, hLastOut⟩ := hLin.2 qRoot hEv
    have hOut' : evalStepOps A (linearizeCborFrom A 0 v) [] = some outL := hOut
    have hLast' : outL[(linearizeCborFrom A 0 v).length - 1]? = some qRoot := by simpa using hLastOut
    rw [hEvalOps] at hOut'; injection hOut' with hOut'; subst hOut'
    have hrLast : (linearizeCborFrom A 0 v).length - 1 < (linearizeCborFrom A 0 v).length := by omega
    rw [List.getElem?_map, List.getElem?_range hrLast] at hLast'
    have hq : (w "cbor_step" "out_val" ((linearizeCborFrom A 0 v).length - 1)).val = qRoot := Option.some.inj hLast'
    have hAccFp := hAccAll ((linearizeCborFrom A 0 v).length - 1) hrLast (linearizeCborFrom_last_tag A 0 v)
    rw [cbor_root_gate A logT logD v hFit w hSat, hq] at hAccFp
    unfold acceptsCbor
    rw [hEv]
    show A.acc qRoot = true
    cases hA : A.acc qRoot
    · rw [hA] at hAccFp; exact absurd hAccFp (by decide)
    · rfl

private def isHedgeTag (t : Nat) : Bool := t == 1 || t == 2 || t == 4 || t == 5
private def isStateTag (t : Nat) : Bool := t == 0 || t == 3 || t == 6

/-- Row `i` of `ops` exists and its tag satisfies `p`. -/
private def TagAt (p : Nat → Bool) (ops : List CborStepSpec) (i : Nat) : Prop :=
  (ops[i]?.map fun o => p o.tag) = some true

private theorem TagAt_lt {p : Nat → Bool} {ops : List CborStepSpec} {i : Nat} (h : TagAt p ops i) :
    i < ops.length := by
  rcases Nat.lt_or_ge i ops.length with hlt | hge
  · exact hlt
  · unfold TagAt at h; rw [List.getElem?_eq_none hge] at h; cases h

private theorem TagAt_append {p : Nat → Bool} {ops : List CborStepSpec} {i : Nat}
    (ext : List CborStepSpec) (h : TagAt p ops i) : TagAt p (ops ++ ext) i := by
  have hi := TagAt_lt h
  unfold TagAt at h ⊢
  rw [List.getElem?_append_left hi]; exact h

private theorem TagAt_concat (p : Nat → Bool) (ops : List CborStepSpec) (op : CborStepSpec) (i : Nat)
    (hi : i = ops.length) (h : p op.tag = true) : TagAt p (ops ++ [op]) i := by
  subst hi; simp [TagAt, h]

private theorem TagAt_get {p : Nat → Bool} {ops : List CborStepSpec} {i : Nat} (h : TagAt p ops i)
    (hi : i < ops.length) : p ops[i].tag = true := by
  unfold TagAt at h
  rw [List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

/-- Sort discipline of the references of step `op` sitting at row `r` of `ops`:
    `in1` points at an earlier hedge-valued step, `in2`/`in3` at earlier state-valued steps. -/
private structure RefOK (ops : List CborStepSpec) (r : Nat) (op : CborStepSpec) : Prop where
  in1 : ∀ s, op.in1 = some s → s < r ∧ TagAt isHedgeTag ops s
  in2 : ∀ s, op.in2 = some s → s < r ∧ TagAt isStateTag ops s
  in3 : ∀ s, op.in3 = some s → s < r ∧ TagAt isStateTag ops s

private def StepRefSorts (ops : List CborStepSpec) : Prop :=
  ∀ (r : Nat) (op : CborStepSpec), ops[r]? = some op → RefOK ops r op

private theorem RefOK_mono {ops : List CborStepSpec} {r : Nat} {op : CborStepSpec}
    (ext : List CborStepSpec) (h : RefOK ops r op) : RefOK (ops ++ ext) r op :=
  ⟨fun s e => ⟨(h.in1 s e).1, TagAt_append ext (h.in1 s e).2⟩,
   fun s e => ⟨(h.in2 s e).1, TagAt_append ext (h.in2 s e).2⟩,
   fun s e => ⟨(h.in3 s e).1, TagAt_append ext (h.in3 s e).2⟩⟩

private theorem StepRefSorts_snoc {ops : List CborStepSpec} {op : CborStepSpec}
    (h : StepRefSorts ops) (hOp : RefOK ops ops.length op) : StepRefSorts (ops ++ [op]) := by
  intro r o hr
  rcases Nat.lt_trichotomy r ops.length with hlt | heq | hgt
  · rw [List.getElem?_append_left hlt] at hr
    exact RefOK_mono [op] (h r o hr)
  · subst heq
    have hAt : (ops ++ [op])[ops.length]? = some op := by simp
    rw [hAt] at hr
    have hEq : op = o := Option.some.inj hr
    subst hEq
    exact RefOK_mono [op] hOp
  · have hLe : (ops ++ [op]).length ≤ r := by
      rw [List.length_append, List.length_singleton]; omega
    rw [List.getElem?_eq_none hLe] at hr; cases hr

private theorem RefOK_noRefs (ops : List CborStepSpec) (r : Nat) (op : CborStepSpec)
    (h1 : op.in1 = none) (h2 : op.in2 = none) (h3 : op.in3 = none) : RefOK ops r op :=
  ⟨fun s e => (by rw [h1] at e; cases e), fun s e => (by rw [h2] at e; cases e),
   fun s e => (by rw [h3] at e; cases e)⟩

mutual
private theorem linearizeCborFrom_sorts (A : CborTreeAut) :
    ∀ (v : Dcbor.Cbor) (base : Nat) (pfx : List CborStepSpec),
      pfx.length = base → StepRefSorts pfx →
      StepRefSorts (pfx ++ linearizeCborFrom A base v) ∧
      TagAt isStateTag (pfx ++ linearizeCborFrom A base v)
        (base + (linearizeCborFrom A base v).length - 1)
  | .uint n, base, pfx, hLen, hP | .nint n, base, pfx, hLen, hP | .bytes n, base, pfx, hLen, hP | .text n, base, pfx, hLen, hP => by
    subst hLen
    simp only [linearizeCborFrom]
    exact ⟨StepRefSorts_snoc hP (RefOK_noRefs _ _ _ rfl rfl rfl),
      TagAt_concat _ _ _ _ (by simp) rfl⟩
  | .array xs, base, pfx, hLen, hP => by
    subst hLen
    have hP1 : StepRefSorts (pfx ++ [({ tag := 1 } : CborStepSpec)]) :=
      StepRefSorts_snoc hP (RefOK_noRefs _ _ _ rfl rfl rfl)
    have ih := linearizeArrFrom_sorts A xs (pfx.length + 1) pfx.length (pfx ++ [{ tag := 1 }])
      (by simp) (TagAt_concat _ _ _ _ rfl rfl) hP1
    rcases hr : linearizeArrFrom A (pfx.length + 1) pfx.length xs with ⟨ops, hLast⟩
    rw [hr] at ih
    obtain ⟨ihS, ihT⟩ := ih
    have hShape : pfx ++ linearizeCborFrom A pfx.length (.array xs) =
        ((pfx ++ [{ tag := 1 }]) ++ ops) ++ [{ tag := 3, in1 := some hLast }] := by
      simp [linearizeCborFrom, hr]
    have hLenEq : pfx.length + (linearizeCborFrom A pfx.length (.array xs)).length - 1 =
        ((pfx ++ [({ tag := 1 } : CborStepSpec)]) ++ ops).length := by
      simp only [linearizeCborFrom, hr, List.length_cons, List.length_append, List.length_nil]
      omega
    rw [hShape, hLenEq]
    exact ⟨StepRefSorts_snoc ihS
      ⟨fun s e => (by
          have e' : hLast = s := Option.some.inj e
          subst e'; exact ⟨TagAt_lt ihT, ihT⟩),
       fun s e => (by cases e), fun s e => (by cases e)⟩,
      TagAt_concat _ _ _ _ rfl rfl⟩
  | .map kvs, base, pfx, hLen, hP => by
    subst hLen
    have hP1 : StepRefSorts (pfx ++ [({ tag := 4 } : CborStepSpec)]) :=
      StepRefSorts_snoc hP (RefOK_noRefs _ _ _ rfl rfl rfl)
    have ih := linearizeMapFrom_sorts A kvs (pfx.length + 1) pfx.length (pfx ++ [{ tag := 4 }])
      (by simp) (TagAt_concat _ _ _ _ rfl rfl) hP1
    rcases hr : linearizeMapFrom A (pfx.length + 1) pfx.length kvs with ⟨ops, hLast⟩
    rw [hr] at ih
    obtain ⟨ihS, ihT⟩ := ih
    have hShape : pfx ++ linearizeCborFrom A pfx.length (.map kvs) =
        ((pfx ++ [{ tag := 4 }]) ++ ops) ++ [{ tag := 6, in1 := some hLast }] := by
      simp [linearizeCborFrom, hr]
    have hLenEq : pfx.length + (linearizeCborFrom A pfx.length (.map kvs)).length - 1 =
        ((pfx ++ [({ tag := 4 } : CborStepSpec)]) ++ ops).length := by
      simp only [linearizeCborFrom, hr, List.length_cons, List.length_append, List.length_nil]
      omega
    rw [hShape, hLenEq]
    exact ⟨StepRefSorts_snoc ihS
      ⟨fun s e => (by
          have e' : hLast = s := Option.some.inj e
          subst e'; exact ⟨TagAt_lt ihT, ihT⟩),
       fun s e => (by cases e), fun s e => (by cases e)⟩,
      TagAt_concat _ _ _ _ rfl rfl⟩

private theorem linearizeArrFrom_sorts (A : CborTreeAut) :
    ∀ (xs : List Dcbor.Cbor) (cur hIdx : Nat) (pfx : List CborStepSpec),
      pfx.length = cur → TagAt isHedgeTag pfx hIdx → StepRefSorts pfx →
      StepRefSorts (pfx ++ (linearizeArrFrom A cur hIdx xs).1) ∧
      TagAt isHedgeTag (pfx ++ (linearizeArrFrom A cur hIdx xs).1) (linearizeArrFrom A cur hIdx xs).2
  | [], cur, hIdx, pfx, _, hH, hP => by
    simp only [linearizeArrFrom, List.append_nil]
    exact ⟨hP, hH⟩
  | x :: xs, cur, hIdx, pfx, hLen, hH, hP => by
    subst hLen
    obtain ⟨ihS, ihT⟩ := linearizeCborFrom_sorts A x pfx.length pfx rfl hP
    have hStep : StepRefSorts ((pfx ++ (linearizeCborFrom A pfx.length x)) ++
        [({ tag := 2, in1 := some hIdx, in2 := some (pfx.length + (linearizeCborFrom A pfx.length x).length - 1) } : CborStepSpec)]) :=
      StepRefSorts_snoc ihS
        ⟨fun s e => (by
            have e' : hIdx = s := Option.some.inj e
            subst e'
            exact ⟨Nat.lt_of_lt_of_le (TagAt_lt hH) (by simp), TagAt_append _ hH⟩),
         fun s e => (by
            have e' : pfx.length + (linearizeCborFrom A pfx.length x).length - 1 = s := Option.some.inj e
            subst e'
            exact ⟨TagAt_lt ihT, ihT⟩),
         fun s e => (by cases e)⟩
    have ih := linearizeArrFrom_sorts A xs (pfx.length + (linearizeCborFrom A pfx.length x).length + 1) (pfx.length + (linearizeCborFrom A pfx.length x).length)
      ((pfx ++ (linearizeCborFrom A pfx.length x)) ++
        [({ tag := 2, in1 := some hIdx, in2 := some (pfx.length + (linearizeCborFrom A pfx.length x).length - 1) } : CborStepSpec)])
      (by simp <;> omega) (TagAt_concat _ _ _ _ (by simp <;> omega) rfl) hStep
    rcases hr : linearizeArrFrom A (pfx.length + (linearizeCborFrom A pfx.length x).length + 1) (pfx.length + (linearizeCborFrom A pfx.length x).length) xs with
      ⟨rest, hFinal⟩
    rw [hr] at ih
    have hShape : pfx ++ (linearizeArrFrom A pfx.length hIdx (x :: xs)).1 =
        ((pfx ++ (linearizeCborFrom A pfx.length x)) ++
          [({ tag := 2, in1 := some hIdx, in2 := some (pfx.length + (linearizeCborFrom A pfx.length x).length - 1) } : CborStepSpec)]) ++
          rest := by
      simp [linearizeArrFrom, hr]
    have hSnd : (linearizeArrFrom A pfx.length hIdx (x :: xs)).2 = hFinal := by
      simp [linearizeArrFrom, hr]
    rw [hShape, hSnd]
    exact ih

private theorem linearizeMapFrom_sorts (A : CborTreeAut) :
    ∀ (kvs : List (Dcbor.Cbor × Dcbor.Cbor)) (cur hIdx : Nat) (pfx : List CborStepSpec),
      pfx.length = cur → TagAt isHedgeTag pfx hIdx → StepRefSorts pfx →
      StepRefSorts (pfx ++ (linearizeMapFrom A cur hIdx kvs).1) ∧
      TagAt isHedgeTag (pfx ++ (linearizeMapFrom A cur hIdx kvs).1) (linearizeMapFrom A cur hIdx kvs).2
  | [], cur, hIdx, pfx, _, hH, hP => by
    simp only [linearizeMapFrom, List.append_nil]
    exact ⟨hP, hH⟩
  | (key, val) :: kvs, cur, hIdx, pfx, hLen, hH, hP => by
    subst hLen
    obtain ⟨ihKS, ihKT⟩ := linearizeCborFrom_sorts A key pfx.length pfx rfl hP
    obtain ⟨ihVS, ihVT⟩ := linearizeCborFrom_sorts A val (pfx.length + (linearizeCborFrom A pfx.length key).length) (pfx ++ (linearizeCborFrom A pfx.length key))
      (by simp <;> omega) ihKS
    have hStep : StepRefSorts (((pfx ++ (linearizeCborFrom A pfx.length key)) ++ (linearizeCborFrom A (pfx.length + (linearizeCborFrom A pfx.length key).length) val)) ++ [({ tag := 5, in1 := some hIdx, in2 := some (pfx.length + (linearizeCborFrom A pfx.length key).length - 1), in3 := some (pfx.length + (linearizeCborFrom A pfx.length key).length + (linearizeCborFrom A (pfx.length + (linearizeCborFrom A pfx.length key).length) val).length - 1) } : CborStepSpec)]) :=
      StepRefSorts_snoc ihVS
        ⟨fun s e => (by
            have e' : hIdx = s := Option.some.inj e
            subst e'
            exact ⟨Nat.lt_of_lt_of_le (TagAt_lt hH) (by simp <;> omega),
              TagAt_append _ (TagAt_append _ hH)⟩),
         fun s e => (by
            have e' : pfx.length + (linearizeCborFrom A pfx.length key).length - 1 = s := Option.some.inj e
            subst e'
            exact ⟨Nat.lt_of_lt_of_le (TagAt_lt ihKT) (by simp), TagAt_append _ ihKT⟩),
         fun s e => (by
            have e' : pfx.length + (linearizeCborFrom A pfx.length key).length + (linearizeCborFrom A (pfx.length + (linearizeCborFrom A pfx.length key).length) val).length - 1 = s := Option.some.inj e
            subst e'
            exact ⟨TagAt_lt ihVT, ihVT⟩)⟩
    have ih := linearizeMapFrom_sorts A kvs (pfx.length + (linearizeCborFrom A pfx.length key).length + (linearizeCborFrom A (pfx.length + (linearizeCborFrom A pfx.length key).length) val).length + 1)
      (pfx.length + (linearizeCborFrom A pfx.length key).length + (linearizeCborFrom A (pfx.length + (linearizeCborFrom A pfx.length key).length) val).length) (((pfx ++ (linearizeCborFrom A pfx.length key)) ++ (linearizeCborFrom A (pfx.length + (linearizeCborFrom A pfx.length key).length) val)) ++ [({ tag := 5, in1 := some hIdx, in2 := some (pfx.length + (linearizeCborFrom A pfx.length key).length - 1), in3 := some (pfx.length + (linearizeCborFrom A pfx.length key).length + (linearizeCborFrom A (pfx.length + (linearizeCborFrom A pfx.length key).length) val).length - 1) } : CborStepSpec)])
      (by simp <;> omega) (TagAt_concat _ _ _ _ (by simp <;> omega) rfl) hStep
    rcases hr : linearizeMapFrom A (pfx.length + (linearizeCborFrom A pfx.length key).length + (linearizeCborFrom A (pfx.length + (linearizeCborFrom A pfx.length key).length) val).length + 1)
      (pfx.length + (linearizeCborFrom A pfx.length key).length + (linearizeCborFrom A (pfx.length + (linearizeCborFrom A pfx.length key).length) val).length) kvs with ⟨rest, hFinal⟩
    rw [hr] at ih
    have hShape : pfx ++ (linearizeMapFrom A pfx.length hIdx ((key, val) :: kvs)).1 =
        (((pfx ++ (linearizeCborFrom A pfx.length key)) ++ (linearizeCborFrom A (pfx.length + (linearizeCborFrom A pfx.length key).length) val)) ++ [({ tag := 5, in1 := some hIdx, in2 := some (pfx.length + (linearizeCborFrom A pfx.length key).length - 1), in3 := some (pfx.length + (linearizeCborFrom A pfx.length key).length + (linearizeCborFrom A (pfx.length + (linearizeCborFrom A pfx.length key).length) val).length - 1) } : CborStepSpec)]) ++ rest := by
      simp [linearizeMapFrom, hr]
    have hSnd : (linearizeMapFrom A pfx.length hIdx ((key, val) :: kvs)).2 = hFinal := by
      simp [linearizeMapFrom, hr]
    rw [hShape, hSnd]
    exact ih
end

/-- Argument value read by a step: the referenced earlier output, or `dflt` when unreferenced. -/
private def cborArgVal (outVals : List Nat) (dflt : Nat) : Option Nat → Nat
  | some s => outVals[s]?.getD 0
  | none => dflt

private theorem cborStepSrcTuple_eq (A : CborTreeAut) (ops : List CborStepSpec) (outVals : List Nat)
    (r : Nat) :
    cborStepSrcTuple A ops outVals r =
      [Fp61.ofNat (ops[r]?.getD { tag := 0 }).tag,
       Fp61.ofNat (cborArgVal outVals (ops[r]?.getD { tag := 0 }).sym (ops[r]?.getD { tag := 0 }).in1),
       Fp61.ofNat (cborArgVal outVals 0 (ops[r]?.getD { tag := 0 }).in2),
       Fp61.ofNat (cborArgVal outVals 0 (ops[r]?.getD { tag := 0 }).in3),
       Fp61.ofNat (outVals[r]?.getD 0),
       Fp61.ofNat (if ((ops[r]?.getD { tag := 0 }).tag == 0 || (ops[r]?.getD { tag := 0 }).tag == 3 || (ops[r]?.getD { tag := 0 }).tag == 6) &&
         A.acc (outVals[r]?.getD 0) then 1 else 0)] := by
  unfold cborStepSrcTuple
  dsimp only
  cases (ops[r]?.getD { tag := 0 }).in1 <;> cases (ops[r]?.getD { tag := 0 }).in2 <;> cases (ops[r]?.getD { tag := 0 }).in3 <;> rfl

private theorem getElem?_some_getD (xs : List Nat) (s : Nat) (h : s < xs.length) :
    xs[s]? = some (xs[s]?.getD 0) := by
  simp [List.getElem?_eq_getElem h]

/-- Converse of `evalStepOps_from_steps`: a successful run decomposes into single steps. -/
private theorem evalStepOps_step_at (A : CborTreeAut) (ops : List CborStepSpec) (out : List Nat)
    (hEval : evalStepOps A ops [] = some out) (r : Nat) (hr : r < ops.length) :
    ∃ (pre : List Nat) (v : Nat), evalStepOps A [ops[r]] pre = some (pre ++ [v]) ∧
      pre.length = r ∧ (∀ s, s < r → pre[s]? = out[s]?) ∧ out[r]? = some v := by
  have hSplit : ops = ops.take r ++ ([ops[r]] ++ ops.drop (r + 1)) := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hr, List.take_append_drop]
  have h1 : evalStepOps A (ops.take r ++ ([ops[r]] ++ ops.drop (r + 1))) [] = some out := by
    rw [← hSplit]; exact hEval
  rw [evalStepOps_append] at h1
  obtain ⟨pre, hPre, h2⟩ := Option.bind_eq_some_iff.mp h1
  rw [evalStepOps_append] at h2
  obtain ⟨mid, hMid, h3⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨hPreLen, _⟩ := evalStepOps_len_ge A _ _ _ hPre
  obtain ⟨hMidLen, hMidPfx⟩ := evalStepOps_len_ge A _ _ _ hMid
  obtain ⟨_, hOutPfx⟩ := evalStepOps_len_ge A _ _ _ h3
  rw [List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left (Nat.le_of_lt hr)] at hPreLen
  obtain ⟨sfx, rfl⟩ := hMidPfx
  rw [List.length_append, List.length_singleton] at hMidLen
  have hSfx : sfx.length = 1 := by omega
  rcases sfx with _ | ⟨v, _ | ⟨_, _⟩⟩ <;> simp at hSfx
  refine ⟨pre, v, hMid, hPreLen, fun s hs => ?_, ?_⟩
  · exact (getElem?_of_isPrefix ((List.prefix_append pre [v]).trans hOutPfx) (by omega)).symm
  · rw [getElem?_of_isPrefix hOutPfx (by rw [List.length_append, List.length_singleton]; omega)]
    subst hPreLen; simp

/-- Completeness core: along a successful `evalStepOps` run of sort-disciplined valid steps, hedge
    steps produce hedge states, state steps produce automaton states, and every row's source tuple
    is a row of the static transition table. -/
private theorem evalStepOps_rows_core (A : CborTreeAut) (hBnd : A.BoundedFp61)
    (ops : List CborStepSpec) (outVals : List Nat)
    (hValid : ∀ (r : Nat) (hr : r < ops.length), ValidStepSpec A ops[r])
    (hSorts : StepRefSorts ops) (hEval : evalStepOps A ops [] = some outVals) :
    ∀ (r : Nat) (hr : r < ops.length),
      (isHedgeTag ops[r].tag = true → outVals[r]?.getD 0 < A.numH) ∧
      (isStateTag ops[r].tag = true → outVals[r]?.getD 0 < A.numQ) ∧
      cborStepSrcTuple A ops outVals r ∈ (cborAutTransitionRows A).map fun rw => rw.map Fp61.ofNat := by
  obtain ⟨⟨_, _, _, hSA, hSM, _, hLD, hStA, hFA, hStM, hFM⟩, _, _, _⟩ := hBnd
  have hLen : outVals.length = ops.length := by
    have := (evalStepOps_len_ge A ops [] outVals hEval).1
    rw [List.length_nil, Nat.zero_add] at this; exact this
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    obtain ⟨pre, stepV, hStep, _, hPreAt, hOutR⟩ := evalStepOps_step_at A ops outVals hEval r hr
    have hOutR' : outVals[r]?.getD 0 = stepV := by rw [hOutR]; rfl
    have hPre : ∀ s, s < r → pre[s]? = some (outVals[s]?.getD 0) := fun s hs =>
      (hPreAt s hs).trans (getElem?_some_getD outVals s (by omega))
    have hV := hValid r hr
    have hSo := hSorts r ops[r] (List.getElem?_eq_getElem hr)
    rw [cborStepSrcTuple_eq, cborOpAt_eq ops r hr, hOutR']
    generalize ops[r] = op at hV hSo hStep ⊢
    cases hV with
    | leaf s hs =>
      cases hd : A.leafDelta s with
      | none => simp [evalStepOps, hd] at hStep
      | some q =>
        simp [evalStepOps, hd] at hStep
        subst hStep
        exact ⟨fun h => by simp [isHedgeTag] at h, fun _ => hLD s hs q hd,
          List.mem_map.mpr ⟨[0, s, 0, 0, q, if A.acc q then 1 else 0],
            (mem_cborAutTransitionRows_iff A _).mpr (.inl ⟨s, hs, q, hd, rfl⟩), by simp [cborArgVal]⟩⟩
    | arrStart =>
      simp [evalStepOps] at hStep
      subst hStep
      exact ⟨fun _ => hSA, fun h => by simp [isStateTag] at h,
        List.mem_map.mpr ⟨[1, 0, 0, 0, A.hstartArr, 0], (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inl rfl)),
          by simp [cborArgVal]⟩⟩
    | arrStep s1 s2 =>
      obtain ⟨hs1, hT1⟩ := hSo.in1 s1 rfl
      obtain ⟨hs2, hT2⟩ := hSo.in2 s2 rfl
      have hh := (ih s1 hs1 (by omega)).1 (TagAt_get hT1 (by omega))
      have hq := (ih s2 hs2 (by omega)).2.1 (TagAt_get hT2 (by omega))
      cases hd : A.hstepArr (outVals[s1]?.getD 0) (outVals[s2]?.getD 0) with
      | none => simp [evalStepOps, hPre s1 hs1, hPre s2 hs2, hd] at hStep
      | some h' =>
        simp [evalStepOps, hPre s1 hs1, hPre s2 hs2, hd] at hStep
        subst hStep
        exact ⟨fun _ => hStA _ hh _ hq _ hd, fun h => by simp [isStateTag] at h,
          List.mem_map.mpr ⟨[2, outVals[s1]?.getD 0, outVals[s2]?.getD 0, 0, h', 0],
            (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inr (.inl ⟨_, hh, _, hq, h', hd, rfl⟩))), by simp [cborArgVal]⟩⟩
    | arrEnd s1 =>
      obtain ⟨hs1, hT1⟩ := hSo.in1 s1 rfl
      have hh := (ih s1 hs1 (by omega)).1 (TagAt_get hT1 (by omega))
      cases hd : A.hfinalArr (outVals[s1]?.getD 0) with
      | none => simp [evalStepOps, hPre s1 hs1, hd] at hStep
      | some q =>
        simp [evalStepOps, hPre s1 hs1, hd] at hStep
        subst hStep
        exact ⟨fun h => by simp [isHedgeTag] at h, fun _ => hFA _ hh q hd,
          List.mem_map.mpr ⟨[3, outVals[s1]?.getD 0, 0, 0, q, if A.acc q then 1 else 0],
            (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inr (.inr (.inl ⟨_, hh, q, hd, rfl⟩)))), by simp [cborArgVal]⟩⟩
    | mapStart =>
      simp [evalStepOps] at hStep
      subst hStep
      exact ⟨fun _ => hSM, fun h => by simp [isStateTag] at h,
        List.mem_map.mpr ⟨[4, 0, 0, 0, A.hstartMap, 0], (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inr (.inr (.inr (.inl rfl))))),
          by simp [cborArgVal]⟩⟩
    | mapStep s1 s2 s3 =>
      obtain ⟨hs1, hT1⟩ := hSo.in1 s1 rfl
      obtain ⟨hs2, hT2⟩ := hSo.in2 s2 rfl
      obtain ⟨hs3, hT3⟩ := hSo.in3 s3 rfl
      have hh := (ih s1 hs1 (by omega)).1 (TagAt_get hT1 (by omega))
      have hqk := (ih s2 hs2 (by omega)).2.1 (TagAt_get hT2 (by omega))
      have hqv := (ih s3 hs3 (by omega)).2.1 (TagAt_get hT3 (by omega))
      cases hd : A.hstepMap (outVals[s1]?.getD 0) (outVals[s2]?.getD 0) (outVals[s3]?.getD 0) with
      | none => simp [evalStepOps, hPre s1 hs1, hPre s2 hs2, hPre s3 hs3, hd] at hStep
      | some h' =>
        simp [evalStepOps, hPre s1 hs1, hPre s2 hs2, hPre s3 hs3, hd] at hStep
        subst hStep
        exact ⟨fun _ => hStM _ hh _ hqk _ hqv _ hd, fun h => by simp [isStateTag] at h,
          List.mem_map.mpr
            ⟨[5, outVals[s1]?.getD 0, outVals[s2]?.getD 0, outVals[s3]?.getD 0, h', 0],
             (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, hh, _, hqk, _, hqv, h', hd, rfl⟩)))))),
             by simp [cborArgVal]⟩⟩
    | mapEnd s1 =>
      obtain ⟨hs1, hT1⟩ := hSo.in1 s1 rfl
      have hh := (ih s1 hs1 (by omega)).1 (TagAt_get hT1 (by omega))
      cases hd : A.hfinalMap (outVals[s1]?.getD 0) with
      | none => simp [evalStepOps, hPre s1 hs1, hd] at hStep
      | some q =>
        simp [evalStepOps, hPre s1 hs1, hd] at hStep
        subst hStep
        exact ⟨fun h => by simp [isHedgeTag] at h, fun _ => hFM _ hh q hd,
          List.mem_map.mpr ⟨[6, outVals[s1]?.getD 0, 0, 0, q, if A.acc q then 1 else 0],
            (mem_cborAutTransitionRows_iff A _).mpr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, hh, q, hd, rfl⟩)))))),
            by simp [cborArgVal]⟩⟩

private theorem evalStepOps_step_in_delta (A : CborTreeAut) (hBnd : A.BoundedFp61)
    (v : Dcbor.Cbor) (outVals : List Nat)
    (hEval : evalStepOps A (linearizeCborFrom A 0 v) [] = some outVals)
    (r : Nat) (hr : r < (linearizeCborFrom A 0 v).length) :
    cborStepSrcTuple A (linearizeCborFrom A 0 v) outVals r ∈
      (cborAutTransitionRows A).map fun rw => rw.map Fp61.ofNat := by
  have hSorts : StepRefSorts (linearizeCborFrom A 0 v) := by
    have h := (linearizeCborFrom_sorts A v 0 [] rfl (fun r o h => by simp at h)).1
    rw [List.nil_append] at h; exact h
  exact ((evalStepOps_rows_core A hBnd _ outVals
    (fun r hr => linearizeCborFrom_validStep A hBnd.1 v 0 _ (List.getElem_mem hr)) hSorts hEval) r hr).2.2

/-! ### Completeness-side list combinatorics -/

private theorem fp61_zero_beq_one : (Fp61.ofNat 0 == Fp61.ofNat 1) = false := by decide

private theorem filter_range_restrict :
    ∀ (N M : Nat) (p q : Nat → Bool), M ≤ N → (∀ r, p r = (decide (r < M) && q r)) →
      (List.range N).filter p = (List.range M).filter q
  | 0, M, p, q, h, _ => by
    have hM : M = 0 := by omega
    subst hM; rfl
  | N + 1, M, p, q, h, hp => by
    by_cases hM : M ≤ N
    · have hpN : p N = false := by
        have := hp N
        rw [decide_eq_false (by omega : ¬ N < M), Bool.false_and] at this; exact this
      rw [List.range_succ, List.filter_append, filter_range_restrict N M p q hM hp]
      simp [hpN]
    · have hEq : M = N + 1 := by omega
      subst hEq
      have h1 : (List.range N).filter p = (List.range N).filter q :=
        List.filter_congr fun r hr => by
          have := hp r
          rw [decide_eq_true (by have := List.mem_range.mp hr; omega : r < N + 1),
            Bool.true_and] at this
          exact this
      have h2 : p N = q N := by
        have := hp N
        rw [decide_eq_true (Nat.lt_succ_self N), Bool.true_and] at this; exact this
      rw [List.range_succ, List.filter_append, List.filter_append, h1]
      simp only [List.filter_cons, List.filter_nil, h2]

private theorem map_range_getD {α : Type} (xs : List α) (d : α) :
    (List.range xs.length).map (fun r => xs[r]?.getD d) = xs := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

private theorem filter_map_range_eq {α β : Type} (xs : List α) (d : α) (proj : α → Option Nat)
    (F : Nat → β) :
    ((List.range xs.length).filter (fun r => (proj (xs[r]?.getD d)).isSome)).map
      (fun r => F ((proj (xs[r]?.getD d)).getD 0)) = (xs.filterMap proj).map F := by
  have h2 : ∀ ys : List α, ((ys.filter (fun x => (proj x).isSome)).map
      (fun x => F ((proj x).getD 0))) = (ys.filterMap proj).map F := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih => cases hy : proj y <;> simp [hy, ih]
  have h3 : ((List.range xs.length).filter (fun r => (proj (xs[r]?.getD d)).isSome)).map
      (fun r => F ((proj (xs[r]?.getD d)).getD 0)) =
      (((List.range xs.length).map (fun r => xs[r]?.getD d)).filter (fun x => (proj x).isSome)).map
        (fun x => F ((proj x).getD 0)) := by
    simp only [List.filter_map, List.map_map, Function.comp_def]
  rw [h3, map_range_getD, h2]

private theorem count_range_eq (k : Nat) : ∀ n : Nat, (List.range n).count k = if k < n then 1 else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.count_append, count_range_eq k n]
    by_cases h1 : k < n
    · have hne : ¬ n = k := by omega
      simp [h1, hne, show k < n + 1 by omega]
    · by_cases h2 : k = n
      · subst h2; simp
      · have hne : ¬ n = k := fun h => h2 h.symm
        simp [h1, hne, show ¬ k < n + 1 by omega]

private theorem filterMap_refs_count :
    ∀ (ops : List CborStepSpec) (k : Nat),
      (ops.filterMap (·.in1) ++ (ops.filterMap (·.in2) ++ ops.filterMap (·.in3))).count k =
        (allRefs ops).count k
  | [], _ => rfl
  | op :: rest, k => by
    have hA : allRefs (op :: rest) = opRefs op ++ allRefs rest := by simp [allRefs]
    have ih := filterMap_refs_count rest k
    rw [hA]
    simp only [List.count_append] at ih ⊢
    rw [← ih]
    cases h1 : op.in1 <;> cases h2 : op.in2 <;> cases h3 : op.in3 <;>
      simp [opRefs, h1, h2, h3, List.count_cons] <;> omega

/-! ### Honest witness row facts -/

private structure CborWitRowSpec (A : CborTreeAut) (w : TableAssignment) (ops : List CborStepSpec)
    (outVals : List Nat) (r : Nat) : Prop where
  arg1 : w "cbor_step" "arg1" r = Fp61.ofNat (cborArgVal outVals (ops[r]?.getD { tag := 0 }).sym (ops[r]?.getD { tag := 0 }).in1)
  arg2 : w "cbor_step" "arg2" r = Fp61.ofNat (cborArgVal outVals 0 (ops[r]?.getD { tag := 0 }).in2)
  arg3 : w "cbor_step" "arg3" r = Fp61.ofNat (cborArgVal outVals 0 (ops[r]?.getD { tag := 0 }).in3)
  out_val : w "cbor_step" "out_val" r = Fp61.ofNat (outVals[r]?.getD 0)
  out_acc : w "cbor_step" "out_acc" r = Fp61.ofNat
    (if ((ops[r]?.getD { tag := 0 }).tag == 0 || (ops[r]?.getD { tag := 0 }).tag == 3 || (ops[r]?.getD { tag := 0 }).tag == 6) && A.acc (outVals[r]?.getD 0) then 1 else 0)

private theorem honestCborTreeWitness_in (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor) (r : Nat)
    (hr : r < (linearizeCborFrom A 0 v).length) : CborWitRowSpec A (honestCborTreeWitness A logT v) (linearizeCborFrom A 0 v) ((evalStepOps A (linearizeCborFrom A 0 v) []).getD []) r := by
  constructor
  · rw [cborOpAt_eq (linearizeCborFrom A 0 v) r hr]
    cases h : (linearizeCborFrom A 0 v)[r].in1 <;> simp [honestCborTreeWitness, hr, h, cborArgVal]
  · rw [cborOpAt_eq (linearizeCborFrom A 0 v) r hr]
    cases h : (linearizeCborFrom A 0 v)[r].in2 <;> simp [honestCborTreeWitness, hr, h, cborArgVal]
  · rw [cborOpAt_eq (linearizeCborFrom A 0 v) r hr]
    cases h : (linearizeCborFrom A 0 v)[r].in3 <;> simp [honestCborTreeWitness, hr, h, cborArgVal]
  · simp [honestCborTreeWitness, hr]
  · simp [honestCborTreeWitness, hr]

private theorem honestCborTreeWitness_m (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor) (j : Nat) :
    (honestCborTreeWitness A logT v) "aut_delta" "m" j =
      if hj : j < ((cborAutTransitionRows A).map fun rw => rw.map Fp61.ofNat).length then
        Fp61.ofNat (((List.range (1 <<< logT)).filter fun i =>
          decide (i < (linearizeCborFrom A 0 v).length) && cborStepSrcTuple A (linearizeCborFrom A 0 v) ((evalStepOps A (linearizeCborFrom A 0 v) []).getD []) i == ((cborAutTransitionRows A).map fun rw => rw.map Fp61.ofNat)[j]).length)
      else Fp61.ofNat 0 := rfl

private structure CborPubBoolSpec (pub : TableAssignment) (r : Nat) : Prop where
  live : pub "cbor_step" "live" r = Fp61.ofNat 0 ∨ pub "cbor_step" "live" r = Fp61.ofNat 1
  is_root : pub "cbor_step" "is_root" r = Fp61.ofNat 0 ∨ pub "cbor_step" "is_root" r = Fp61.ofNat 1
  push_wire : pub "cbor_step" "push_wire" r = Fp61.ofNat 0 ∨ pub "cbor_step" "push_wire" r = Fp61.ofNat 1
  has1 : pub "cbor_step" "has1" r = Fp61.ofNat 0 ∨ pub "cbor_step" "has1" r = Fp61.ofNat 1
  has2 : pub "cbor_step" "has2" r = Fp61.ofNat 0 ∨ pub "cbor_step" "has2" r = Fp61.ofNat 1
  has3 : pub "cbor_step" "has3" r = Fp61.ofNat 0 ∨ pub "cbor_step" "has3" r = Fp61.ofNat 1

private theorem cborTreePub_bool (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor) (r : Nat) :
    CborPubBoolSpec (cborTreePub A logT v) r := by
  by_cases hr : r < (linearizeCborFrom A 0 v).length
  · have hp := cborTreePub_in A logT v r hr
    exact ⟨.inr hp.live, (by rw [hp.is_root]; exact fp61_bool_ite _),
      (by rw [hp.push_wire]; exact fp61_bool_ite _), (by rw [hp.has1]; exact fp61_bool_ite _),
      (by rw [hp.has2]; exact fp61_bool_ite _), (by rw [hp.has3]; exact fp61_bool_ite _)⟩
  · exact ⟨.inl (cborTreePub_out A logT v r hr _), .inl (cborTreePub_out A logT v r hr _),
      .inl (cborTreePub_out A logT v r hr _), .inl (cborTreePub_out A logT v r hr _),
      .inl (cborTreePub_out A logT v r hr _), .inl (cborTreePub_out A logT v r hr _)⟩

private theorem cborTreePub_push_beq (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor) (r : Nat) :
    ((cborTreePub A logT v) "cbor_step" "push_wire" r == Fp61.ofNat 1) = decide (r < (linearizeCborFrom A 0 v).length - 1) := by
  by_cases hr : r < (linearizeCborFrom A 0 v).length
  · rw [(cborTreePub_in A logT v r hr).push_wire]
    by_cases h1 : r + 1 < (linearizeCborFrom A 0 v).length
    · simp [h1, show r < (linearizeCborFrom A 0 v).length - 1 by omega]
    · simp [h1, show ¬ r < (linearizeCborFrom A 0 v).length - 1 by omega, fp61_zero_beq_one]
  · rw [cborTreePub_out A logT v r hr]
    simp [show ¬ r < (linearizeCborFrom A 0 v).length - 1 by omega, fp61_zero_beq_one]

private theorem cborTreePub_has1_beq (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor) (r : Nat) :
    ((cborTreePub A logT v) "cbor_step" "has1" r == Fp61.ofNat 1) =
      (decide (r < (linearizeCborFrom A 0 v).length) && ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in1.isSome) := by
  by_cases hr : r < (linearizeCborFrom A 0 v).length
  · rw [(cborTreePub_in A logT v r hr).has1, decide_eq_true hr, Bool.true_and]
    cases ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in1 <;> simp [fp61_zero_beq_one]
  · rw [cborTreePub_out A logT v r hr, decide_eq_false hr, Bool.false_and]
    exact fp61_zero_beq_one

private theorem cbor_pop1_collect (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment)
    (hB : ∀ r, r < 1 <<< logT →
      pub "cbor_step" "has1" r = Fp61.ofNat 0 ∨ pub "cbor_step" "has1" r = Fp61.ofNat 1) :
    linmemTermCollect (compileCborTreeAutDescriptor A logT logD) pub w (cborPopTerm "has1" "src1" "arg1") =
      some (((List.range (1 <<< logT)).filter fun r => pub "cbor_step" "has1" r == Fp61.ofNat 1).map
        fun r => [pub "cbor_step" "src1" r, w "cbor_step" "arg1" r]) := by
  rw [linmemTermCollect_eq (term := cborPopTerm "has1" "src1" "arg1") (cbor_find_step A logT logD)
    (fun r hr => by rw [cbor_pop1_mult]; exact hB r hr)]
  simp only [cbor_pop1_mult, cbor_pop1_tup, cborStepTbl_logRows]

private theorem cbor_pop1_list (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor)
    (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT) (outVals : List Nat)
    (hW : ∀ (r : Nat), r < (linearizeCborFrom A 0 v).length → CborWitRowSpec A (honestCborTreeWitness A logT v) (linearizeCborFrom A 0 v) outVals r) :
    ((List.range (1 <<< logT)).filter fun r => (cborTreePub A logT v) "cbor_step" "has1" r == Fp61.ofNat 1).map
        (fun r => [(cborTreePub A logT v) "cbor_step" "src1" r, (honestCborTreeWitness A logT v) "cbor_step" "arg1" r]) =
      ((linearizeCborFrom A 0 v).filterMap (·.in1)).map (fun k => [Fp61.ofNat k, (honestCborTreeWitness A logT v) "cbor_step" "out_val" k]) := by
  rw [filter_range_restrict (1 <<< logT) (linearizeCborFrom A 0 v).length _
      (fun r => ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in1.isSome) hFit (fun r => cborTreePub_has1_beq A logT v r),
    ← filter_map_range_eq (linearizeCborFrom A 0 v) { tag := 0 } (·.in1) (fun k => [Fp61.ofNat k, (honestCborTreeWitness A logT v) "cbor_step" "out_val" k])]
  apply List.map_congr_left
  intro r hrF
  obtain ⟨hrR, hIs⟩ := List.mem_filter.mp hrF
  have hr : r < (linearizeCborFrom A 0 v).length := List.mem_range.mp hrR
  have hIs' : ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in1.isSome = true := hIs
  have hp := cborTreePub_in A logT v r hr
  have hw := hW r hr
  have hOpEq := cborOpAt_eq (linearizeCborFrom A 0 v) r hr
  cases h : ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in1 with
  | none => rw [h] at hIs'; cases hIs'
  | some s =>
    have hsLt : s < r := by
      have := (ValidStepSpec.refs_lt (linearizeCborFrom_refs_lt A v 0 r hr)).1 s
        (by rw [← hOpEq]; exact h)
      omega
    have hws := hW s (by omega)
    rw [hp.src1, hw.arg1, h]
    show [Fp61.ofNat s, Fp61.ofNat (outVals[s]?.getD 0)] = [Fp61.ofNat s, (honestCborTreeWitness A logT v) "cbor_step" "out_val" s]
    rw [hws.out_val]

private theorem cborTreePub_has2_beq (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor) (r : Nat) :
    ((cborTreePub A logT v) "cbor_step" "has2" r == Fp61.ofNat 1) =
      (decide (r < (linearizeCborFrom A 0 v).length) && ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in2.isSome) := by
  by_cases hr : r < (linearizeCborFrom A 0 v).length
  · rw [(cborTreePub_in A logT v r hr).has2, decide_eq_true hr, Bool.true_and]
    cases ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in2 <;> simp [fp61_zero_beq_one]
  · rw [cborTreePub_out A logT v r hr, decide_eq_false hr, Bool.false_and]
    exact fp61_zero_beq_one

private theorem cbor_pop2_collect (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment)
    (hB : ∀ r, r < 1 <<< logT →
      pub "cbor_step" "has2" r = Fp61.ofNat 0 ∨ pub "cbor_step" "has2" r = Fp61.ofNat 1) :
    linmemTermCollect (compileCborTreeAutDescriptor A logT logD) pub w (cborPopTerm "has2" "src2" "arg2") =
      some (((List.range (1 <<< logT)).filter fun r => pub "cbor_step" "has2" r == Fp61.ofNat 1).map
        fun r => [pub "cbor_step" "src2" r, w "cbor_step" "arg2" r]) := by
  rw [linmemTermCollect_eq (term := cborPopTerm "has2" "src2" "arg2") (cbor_find_step A logT logD)
    (fun r hr => by rw [cbor_pop2_mult]; exact hB r hr)]
  simp only [cbor_pop2_mult, cbor_pop2_tup, cborStepTbl_logRows]

private theorem cbor_pop2_list (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor)
    (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT) (outVals : List Nat)
    (hW : ∀ (r : Nat), r < (linearizeCborFrom A 0 v).length → CborWitRowSpec A (honestCborTreeWitness A logT v) (linearizeCborFrom A 0 v) outVals r) :
    ((List.range (1 <<< logT)).filter fun r => (cborTreePub A logT v) "cbor_step" "has2" r == Fp61.ofNat 1).map
        (fun r => [(cborTreePub A logT v) "cbor_step" "src2" r, (honestCborTreeWitness A logT v) "cbor_step" "arg2" r]) =
      ((linearizeCborFrom A 0 v).filterMap (·.in2)).map (fun k => [Fp61.ofNat k, (honestCborTreeWitness A logT v) "cbor_step" "out_val" k]) := by
  rw [filter_range_restrict (1 <<< logT) (linearizeCborFrom A 0 v).length _
      (fun r => ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in2.isSome) hFit (fun r => cborTreePub_has2_beq A logT v r),
    ← filter_map_range_eq (linearizeCborFrom A 0 v) { tag := 0 } (·.in2) (fun k => [Fp61.ofNat k, (honestCborTreeWitness A logT v) "cbor_step" "out_val" k])]
  apply List.map_congr_left
  intro r hrF
  obtain ⟨hrR, hIs⟩ := List.mem_filter.mp hrF
  have hr : r < (linearizeCborFrom A 0 v).length := List.mem_range.mp hrR
  have hIs' : ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in2.isSome = true := hIs
  have hp := cborTreePub_in A logT v r hr
  have hw := hW r hr
  have hOpEq := cborOpAt_eq (linearizeCborFrom A 0 v) r hr
  cases h : ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in2 with
  | none => rw [h] at hIs'; cases hIs'
  | some s =>
    have hsLt : s < r := by
      have := (ValidStepSpec.refs_lt (linearizeCborFrom_refs_lt A v 0 r hr)).2.1 s
        (by rw [← hOpEq]; exact h)
      omega
    have hws := hW s (by omega)
    rw [hp.src2, hw.arg2, h]
    show [Fp61.ofNat s, Fp61.ofNat (outVals[s]?.getD 0)] = [Fp61.ofNat s, (honestCborTreeWitness A logT v) "cbor_step" "out_val" s]
    rw [hws.out_val]

private theorem cborTreePub_has3_beq (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor) (r : Nat) :
    ((cborTreePub A logT v) "cbor_step" "has3" r == Fp61.ofNat 1) =
      (decide (r < (linearizeCborFrom A 0 v).length) && ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in3.isSome) := by
  by_cases hr : r < (linearizeCborFrom A 0 v).length
  · rw [(cborTreePub_in A logT v r hr).has3, decide_eq_true hr, Bool.true_and]
    cases ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in3 <;> simp [fp61_zero_beq_one]
  · rw [cborTreePub_out A logT v r hr, decide_eq_false hr, Bool.false_and]
    exact fp61_zero_beq_one

private theorem cbor_pop3_collect (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment)
    (hB : ∀ r, r < 1 <<< logT →
      pub "cbor_step" "has3" r = Fp61.ofNat 0 ∨ pub "cbor_step" "has3" r = Fp61.ofNat 1) :
    linmemTermCollect (compileCborTreeAutDescriptor A logT logD) pub w (cborPopTerm "has3" "src3" "arg3") =
      some (((List.range (1 <<< logT)).filter fun r => pub "cbor_step" "has3" r == Fp61.ofNat 1).map
        fun r => [pub "cbor_step" "src3" r, w "cbor_step" "arg3" r]) := by
  rw [linmemTermCollect_eq (term := cborPopTerm "has3" "src3" "arg3") (cbor_find_step A logT logD)
    (fun r hr => by rw [cbor_pop3_mult]; exact hB r hr)]
  simp only [cbor_pop3_mult, cbor_pop3_tup, cborStepTbl_logRows]

private theorem cbor_pop3_list (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor)
    (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT) (outVals : List Nat)
    (hW : ∀ (r : Nat), r < (linearizeCborFrom A 0 v).length → CborWitRowSpec A (honestCborTreeWitness A logT v) (linearizeCborFrom A 0 v) outVals r) :
    ((List.range (1 <<< logT)).filter fun r => (cborTreePub A logT v) "cbor_step" "has3" r == Fp61.ofNat 1).map
        (fun r => [(cborTreePub A logT v) "cbor_step" "src3" r, (honestCborTreeWitness A logT v) "cbor_step" "arg3" r]) =
      ((linearizeCborFrom A 0 v).filterMap (·.in3)).map (fun k => [Fp61.ofNat k, (honestCborTreeWitness A logT v) "cbor_step" "out_val" k]) := by
  rw [filter_range_restrict (1 <<< logT) (linearizeCborFrom A 0 v).length _
      (fun r => ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in3.isSome) hFit (fun r => cborTreePub_has3_beq A logT v r),
    ← filter_map_range_eq (linearizeCborFrom A 0 v) { tag := 0 } (·.in3) (fun k => [Fp61.ofNat k, (honestCborTreeWitness A logT v) "cbor_step" "out_val" k])]
  apply List.map_congr_left
  intro r hrF
  obtain ⟨hrR, hIs⟩ := List.mem_filter.mp hrF
  have hr : r < (linearizeCborFrom A 0 v).length := List.mem_range.mp hrR
  have hIs' : ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in3.isSome = true := hIs
  have hp := cborTreePub_in A logT v r hr
  have hw := hW r hr
  have hOpEq := cborOpAt_eq (linearizeCborFrom A 0 v) r hr
  cases h : ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in3 with
  | none => rw [h] at hIs'; cases hIs'
  | some s =>
    have hsLt : s < r := by
      have := (ValidStepSpec.refs_lt (linearizeCborFrom_refs_lt A v 0 r hr)).2.2 s
        (by rw [← hOpEq]; exact h)
      omega
    have hws := hW s (by omega)
    rw [hp.src3, hw.arg3, h]
    show [Fp61.ofNat s, Fp61.ofNat (outVals[s]?.getD 0)] = [Fp61.ofNat s, (honestCborTreeWitness A logT v) "cbor_step" "out_val" s]
    rw [hws.out_val]

private theorem cbor_push_collect (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment)
    (hB : ∀ r, r < 1 <<< logT →
      pub "cbor_step" "push_wire" r = Fp61.ofNat 0 ∨ pub "cbor_step" "push_wire" r = Fp61.ofNat 1) :
    linmemTermCollect (compileCborTreeAutDescriptor A logT logD) pub w cborPushTerm =
      some (((List.range (1 <<< logT)).filter fun r =>
        pub "cbor_step" "push_wire" r == Fp61.ofNat 1).map
        fun r => [Fp61.ofNat r, w "cbor_step" "out_val" r]) := by
  rw [linmemTermCollect_eq (term := cborPushTerm) (cbor_find_step A logT logD)
    (fun r hr => by rw [cbor_push_mult]; exact hB r hr)]
  simp only [cbor_push_mult, cbor_push_tup, cborStepTbl_logRows]

private theorem cbor_push_list (A : CborTreeAut) (logT : Nat) (v : Dcbor.Cbor)
    (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT) :
    ((List.range (1 <<< logT)).filter fun r => (cborTreePub A logT v) "cbor_step" "push_wire" r == Fp61.ofNat 1).map
        (fun r => [Fp61.ofNat r, (honestCborTreeWitness A logT v) "cbor_step" "out_val" r]) =
      (List.range ((linearizeCborFrom A 0 v).length - 1)).map (fun k => [Fp61.ofNat k, (honestCborTreeWitness A logT v) "cbor_step" "out_val" k]) := by
  rw [filter_range_restrict (1 <<< logT) ((linearizeCborFrom A 0 v).length - 1) _ (fun _ => true) (by omega)
      (fun r => (cborTreePub_push_beq A logT v r).trans (Bool.and_true _).symm),
    List.filter_eq_self.mpr (fun _ _ => rfl)]

private theorem cbor_pull_sel (A : CborTreeAut) (logT logD : Nat) (pub w : TableAssignment) (r : Nat) :
    evalEmitExpr (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) pub w (cborStepTbl A logT logD) r) cborPull.selector =
      pub "cbor_step" "live" r := by
  simp only [cborPull, evalEmitExpr]
  exact (cbor_step_col_eval A logT logD pub w r).live

private theorem cbor_src_tuple_honest (A : CborTreeAut) (logT logD : Nat) (v : Dcbor.Cbor) (i : Nat)
    (hi : i < (linearizeCborFrom A 0 v).length) :
    evalEmitTuple (evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) (cborTreePub A logT v) (honestCborTreeWitness A logT v) (cborStepTbl A logT logD) i) cborPull.sourceTuple =
      cborStepSrcTuple A (linearizeCborFrom A 0 v) ((evalStepOps A (linearizeCborFrom A 0 v) []).getD []) i := by
  have hc := cbor_step_col_eval A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) i
  have hp := cborTreePub_in A logT v i hi
  have hw := honestCborTreeWitness_in A logT v i hi
  simp only [cborPull, evalEmitTuple, List.map_cons, List.map_nil, evalEmitExpr]
  rw [hc.tag, hc.arg1, hc.arg2, hc.arg3, hc.out_val, hc.out_acc, hp.tag, hw.arg1, hw.arg2, hw.arg3,
    hw.out_val, hw.out_acc, cborStepSrcTuple_eq]

/-- **Completeness of `compileCborTreeAutDescriptor`**:
    Whenever `acceptsCbor A v = true`, `honestCborTreeWitness A logT v` satisfies `Sat`! -/
theorem compileCborTreeAutDescriptor_complete (A : CborTreeAut) (hBnd : A.BoundedFp61)
    (logT logD : Nat) (_hTraceLt : 1 <<< logT < p61)
    (hDeltaFit : (cborAutTransitionRows A).length ≤ 1 <<< logD)
    (v : Dcbor.Cbor) (hFit : (linearizeCborFrom A 0 v).length ≤ 1 <<< logT)
    (hAcc : acceptsCbor A v = true) :
    Sat (compileCborTreeAutDescriptor A logT logD)
        (cborTreePub A logT v) (honestCborTreeWitness A logT v) := by
  have hMPos : 1 ≤ (linearizeCborFrom A 0 v).length := linearizeCborFrom_len_pos A v 0
  unfold acceptsCbor at hAcc
  cases hEv : evalCbor A v with
  | none => rw [hEv] at hAcc; cases hAcc
  | some qRoot =>
    rw [hEv] at hAcc
    have hAcc' : A.acc qRoot = true := hAcc
    obtain ⟨outVals, hEval0, _, _, hOutLast0⟩ := (evalStepOps_linearize A v []).2 qRoot hEv
    have hEval : evalStepOps A (linearizeCborFrom A 0 v) [] = some outVals := hEval0
    have hOutLast : outVals[(linearizeCborFrom A 0 v).length - 1]? = some qRoot := by simpa using hOutLast0
    have hGetD : ((evalStepOps A (linearizeCborFrom A 0 v) []).getD []) = outVals := by rw [hEval]; rfl
    have hW : ∀ (r : Nat), r < (linearizeCborFrom A 0 v).length → CborWitRowSpec A (honestCborTreeWitness A logT v) (linearizeCborFrom A 0 v) outVals r := fun r hr => by
      have h := honestCborTreeWitness_in A logT v r hr
      rw [hGetD] at h; exact h
    have hB := cborTreePub_bool A logT v
    refine ⟨?_, ?_, ?_, fun bb h => by simp [compileCborTreeAutDescriptor] at h⟩
    · -- 1. `polyGates`
      intro g hg
      simp only [compileCborTreeAutDescriptor, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine cbor_gate_sat_of_rows rfl fun r _ => ?_
        simp only [mkBoolGate, evalEmitExpr, evalEmitMul]
        rw [(cbor_step_col_eval A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) r).live]
        exact fp61_bool_gate (hB r).live
      · refine cbor_gate_sat_of_rows rfl fun r _ => ?_
        simp only [mkBoolGate, evalEmitExpr, evalEmitMul]
        rw [(cbor_step_col_eval A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) r).is_root]
        exact fp61_bool_gate (hB r).is_root
      · refine cbor_gate_sat_of_rows rfl fun r _ => ?_
        simp only [mkBoolGate, evalEmitExpr, evalEmitMul]
        rw [(cbor_step_col_eval A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) r).push_wire]
        exact fp61_bool_gate (hB r).push_wire
      · refine cbor_gate_sat_of_rows rfl fun r _ => ?_
        simp only [mkBoolGate, evalEmitExpr, evalEmitMul]
        rw [(cbor_step_col_eval A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) r).has1]
        exact fp61_bool_gate (hB r).has1
      · refine cbor_gate_sat_of_rows rfl fun r _ => ?_
        simp only [mkBoolGate, evalEmitExpr, evalEmitMul]
        rw [(cbor_step_col_eval A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) r).has2]
        exact fp61_bool_gate (hB r).has2
      · refine cbor_gate_sat_of_rows rfl fun r _ => ?_
        simp only [mkBoolGate, evalEmitExpr, evalEmitMul]
        rw [(cbor_step_col_eval A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) r).has3]
        exact fp61_bool_gate (hB r).has3
      · refine cbor_gate_sat_of_rows rfl fun r _ => ?_
        have hc := cbor_step_col_eval A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) r
        simp only [evalEmitExpr, evalEmitMul]
        rw [hc.live, hc.has1, hc.arg1, hc.sym]
        by_cases hr : r < (linearizeCborFrom A 0 v).length
        · have hp := cborTreePub_in A logT v r hr
          have hw := hW r hr
          rw [hp.has1, hp.sym, hw.arg1]
          cases ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in1 with
          | none => exact fp61_mul_mul_sub_self _ _ _
          | some s => exact fp61_mul_sub_one_one _ _
        · rw [cborTreePub_out A logT v r hr "live"]; exact fp61_zero_mul _
      · refine cbor_gate_sat_of_rows rfl fun r _ => ?_
        have hc := cbor_step_col_eval A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) r
        simp only [evalEmitExpr, evalEmitMul]
        rw [hc.live, hc.has2, hc.arg2]
        by_cases hr : r < (linearizeCborFrom A 0 v).length
        · have hp := cborTreePub_in A logT v r hr
          have hw := hW r hr
          rw [hp.has2, hw.arg2]
          cases ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in2 with
          | none => exact fp61_mul_mul_zero _ _
          | some s => exact fp61_mul_sub_one_one _ _
        · rw [cborTreePub_out A logT v r hr "live"]; exact fp61_zero_mul _
      · refine cbor_gate_sat_of_rows rfl fun r _ => ?_
        have hc := cbor_step_col_eval A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) r
        simp only [evalEmitExpr, evalEmitMul]
        rw [hc.live, hc.has3, hc.arg3]
        by_cases hr : r < (linearizeCborFrom A 0 v).length
        · have hp := cborTreePub_in A logT v r hr
          have hw := hW r hr
          rw [hp.has3, hw.arg3]
          cases ((linearizeCborFrom A 0 v)[r]?.getD { tag := 0 }).in3 with
          | none => exact fp61_mul_mul_zero _ _
          | some s => exact fp61_mul_sub_one_one _ _
        · rw [cborTreePub_out A logT v r hr "live"]; exact fp61_zero_mul _
      · refine cbor_gate_sat_of_rows rfl fun r _ => ?_
        have hc := cbor_step_col_eval A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) r
        simp only [evalEmitExpr, evalEmitMul]
        rw [hc.is_root, hc.out_acc]
        by_cases hr : r < (linearizeCborFrom A 0 v).length
        · have hp := cborTreePub_in A logT v r hr
          have hw := hW r hr
          rw [hp.is_root]
          by_cases hLast : r + 1 = (linearizeCborFrom A 0 v).length
          · have hrEq : r = (linearizeCborFrom A 0 v).length - 1 := by omega
            have hOV : outVals[r]?.getD 0 = qRoot := by simp [hrEq, hOutLast]
            have hAccOne : (honestCborTreeWitness A logT v) "cbor_step" "out_acc" r = Fp61.ofNat 1 := by
              rw [hw.out_acc, hOV, hAcc', cborOpAt_eq _ r hr]
              subst hrEq
              rcases linearizeCborFrom_last_tag A 0 v with h | h | h <;> simp [h]
            rw [hAccOne]; exact fp61_mul_sub_one_one _ _
          · simp only [hLast, ↓reduceIte]; exact fp61_zero_mul _
        · rw [cborTreePub_out A logT v r hr "is_root"]; exact fp61_zero_mul _
    · -- 2. `logupPulls`
      intro p hp
      have hpEq : p = cborPull := List.mem_singleton.mp hp
      subst hpEq
      refine logupPullSat_complete_of_rawRows ((cborAutTransitionRows A).map fun rw => rw.map Fp61.ofNat)
        (cbor_find_step A logT logD) (cbor_find_delta A logT logD)
        (cborAutTransitionRows_fp61_nodup hBnd) (by rw [List.length_map]; exact hDeltaFit) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' : j < (cborAutTransitionRows A).length := by simpa using hj
        obtain ⟨row, _, hRaw, hTgt⟩ := cbor_delta_tuple_eval A hBnd logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) j
          (Nat.lt_of_lt_of_le hj' hDeltaFit)
        have hRow := hRaw hj'
        rw [List.getElem?_eq_getElem hj'] at hRow
        rw [hTgt, List.getElem_map, Option.some.inj hRow]
      · intro j _
        simp only [evalEmitExpr]
        rw [show evalEmitColAt (d := (compileCborTreeAutDescriptor A logT logD)) (cborTreePub A logT v) (honestCborTreeWitness A logT v) (cborDeltaTbl A logT logD) j cborPull.multiplicity =
            (honestCborTreeWitness A logT v) "aut_delta" "m" j from (cbor_delta_col_eval A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) j).2.2.2.2.2.2,
          honestCborTreeWitness_m]
        by_cases hj : j < ((cborAutTransitionRows A).map fun rw => rw.map Fp61.ofNat).length
        · rw [dite_eq_left hj, dite_eq_left hj]
          congr 2
          rw [cborStepTbl_logRows]
          apply List.filter_congr
          intro i _
          rw [cbor_pull_sel]
          by_cases hi : i < (linearizeCborFrom A 0 v).length
          · simp only [(cborTreePub_in A logT v i hi).live, cbor_src_tuple_honest A logT logD v i hi,
              decide_eq_true hi, beq_self_eq_true, Bool.true_and]
          · simp only [cborTreePub_out A logT v i hi "live", decide_eq_false hi, fp61_zero_beq_one,
              Bool.false_and]
        · rw [dite_eq_right hj, dite_eq_right hj]
      · intro r _
        rw [cbor_pull_sel]
        exact (hB r).live
      · intro r _ hAct
        rw [cbor_pull_sel] at hAct
        by_cases hr : r < (linearizeCborFrom A 0 v).length
        · rw [cbor_src_tuple_honest A logT logD v r hr, hGetD]
          exact evalStepOps_step_in_delta A hBnd v outVals hEval r hr
        · rw [cborTreePub_out A logT v r hr "live"] at hAct
          exact absurd hAct (by decide)
    · -- 3. `linmemBuses`
      intro b hb
      have hbEq : b = cborWireBus := List.mem_singleton.mp hb
      subst hbEq
      have hC0 := cbor_push_collect A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) (fun r _ => (hB r).push_wire)
      have hC1 := cbor_pop1_collect A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) (fun r _ => (hB r).has1)
      have hC2 := cbor_pop2_collect A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) (fun r _ => (hB r).has2)
      have hC3 := cbor_pop3_collect A logT logD (cborTreePub A logT v) (honestCborTreeWitness A logT v) (fun r _ => (hB r).has3)
      refine linmemBusSat_of_counts (by decide)
        (collectLinMemOp_cons_pos hC0 (collectLinMemOp_cons_neg hC1 (collectLinMemOp_cons_neg hC2
          (collectLinMemOp_cons_neg hC3 rfl (by decide)) (by decide)) (by decide)) rfl)
        (collectLinMemOp_cons_neg hC0 (collectLinMemOp_cons_pos hC1 (collectLinMemOp_cons_pos hC2
          (collectLinMemOp_cons_pos hC3 rfl rfl) rfl) rfl) (by decide)) ?_
      intro tup
      have hCountNat : ∀ k : Nat, (List.range ((linearizeCborFrom A 0 v).length - 1)).count k =
          ((linearizeCborFrom A 0 v).filterMap (·.in1) ++ ((linearizeCborFrom A 0 v).filterMap (·.in2) ++ (linearizeCborFrom A 0 v).filterMap (·.in3))).count k := by
        intro k
        rw [count_range_eq, filterMap_refs_count, linearizeCborFrom_refs_count A v 0 k]
        simp
      rw [List.append_nil, List.append_nil, cbor_push_list A logT v hFit,
        cbor_pop1_list A logT v hFit outVals hW, cbor_pop2_list A logT v hFit outVals hW,
        cbor_pop3_list A logT v hFit outVals hW, ← List.map_append, ← List.map_append]
      exact ((perm_of_count_eq hCountNat).map _).count_eq tup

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
  · intro v; cases v <;> simp only [sampleCborPacketAut] <;> (try split) <;> decide
  · intro s hs q hd
    match s with
    | 0 | 1 => simp [sampleCborPacketAut] at hd; subst hd; decide
    | 2 => simp [sampleCborPacketAut] at hd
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
