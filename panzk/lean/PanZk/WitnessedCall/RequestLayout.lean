import PanZk.WitnessedCall.Statement
import PanZk.WitnessedCall.TextScan
import Dsig.Tactics.StdAxioms

/-! # `PanZk.WitnessedCall.RequestLayout` — a request as public literal bytes and hidden runs

A call template fixes every byte of the request except the hidden runs: the body's hidden holes
(each the escaped form of a string) and the credential header values. Given the length of each
run, the request is a list of pieces (`RPiece`): literal bytes at public positions, and runs at
public positions. A circuit checks the literal bytes against public constants and each run with
the scanner of `TextScan.lean`.

* `requestPieces_fill`: the pieces, filled with the strings' escaped forms and the credentials,
  are `requestBytes` of the template with its body rendered (`render`), when each hole's escaped
  form has the length the layout gives it. The body's `Content-Length` is a literal of the layout.
* `bytesAt_of_pieces`: a byte function whose literal positions hold the literal bytes and whose
  runs read back as escaped strings and header values is, over the whole layout, the filled
  pieces (`request_of_checks`: with the template's holes and credentials each used once, there
  are strings and credentials that make it `requestBytes` of the rendered template). -/

namespace PanZk.WitnessedCall

set_option autoImplicit false

/-- `len` bytes of `f` from position `o`. -/
def bytesAt (f : Nat → Nat) (o len : Nat) : Bytes := (List.range len).map fun t => f (o + t)

theorem bytesAt_add (f : Nat → Nat) (o m k : Nat) :
    bytesAt f o (m + k) = bytesAt f o m ++ bytesAt f (o + m) k := by
  simp only [bytesAt, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [Nat.add_assoc]

/-- A piece of a request: literal bytes, a body hole's escaped run, a credential value. -/
inductive RPiece where
  | lit (s : Bytes)
  | body (i len : Nat)
  | cred (i len : Nat)
  deriving DecidableEq, Repr

def RPiece.len : RPiece → Nat
  | .lit s => s.length
  | .body _ l => l
  | .cred _ l => l

/-- A piece's bytes: hole `i` holds `esc (σ i)`, credential `i` holds `cred i`. -/
def RPiece.fill (σ cred : Nat → Bytes) : RPiece → Bytes
  | .lit s => s
  | .body i _ => esc (σ i)
  | .cred i _ => cred i

def piecesLen (ps : List RPiece) : Nat := (ps.map RPiece.len).sum

def fillAll (σ cred : Nat → Bytes) (ps : List RPiece) : Bytes := ps.flatMap (RPiece.fill σ cred)

/-- Each piece with its position, from `o`. -/
def offsets : Nat → List RPiece → List (Nat × RPiece)
  | _, [] => []
  | o, p :: ps => (o, p) :: offsets (o + p.len) ps

/-- A body skeleton's pieces, hole `i` taking `lens i` bytes. -/
def bodyPieces (lens : Nat → Nat) : List Piece → List RPiece
  | [] => []
  | .lit s :: ps => .lit s :: bodyPieces lens ps
  | .hole i :: ps => .body i (lens i) :: bodyPieces lens ps

/-- The header lines after `Host`, a credential's value a run of `credLens i` bytes. -/
def headerPieces (credLens : Nat → Nat) : List (Bytes × HeaderValue) → List RPiece
  | [] => []
  | (n, .shown v) :: hs => .lit (n ++ ascii ": " ++ v ++ [13, 10]) :: headerPieces credLens hs
  | (n, .credential i) :: hs =>
    .lit (n ++ ascii ": ") :: .cred i (credLens i) :: .lit [13, 10] :: headerPieces credLens hs

/-- The whole request as pieces: request line and `Host`, the headers, `Content-Length` of the
body the layout gives, the body. -/
def requestPieces (method target host : Bytes) (headers : List (Bytes × HeaderValue))
    (skel : List Piece) (bodyLens credLens : Nat → Nat) : List RPiece :=
  let body := bodyPieces bodyLens skel
  [.lit (method ++ [32] ++ target ++ ascii " HTTP/1.1" ++ [13, 10] ++ ascii "Host" ++ ascii ": " ++
      host ++ [13, 10])] ++
    headerPieces credLens headers ++
    [.lit (ascii "Content-Length" ++ ascii ": " ++ decimal (piecesLen body) ++ [13, 10] ++ [13, 10])] ++
    body

/-! ## Filling the layout is the request -/

/-- The holes of a skeleton. -/
def skelHoles : List Piece → List Nat
  | [] => []
  | .lit _ :: ps => skelHoles ps
  | .hole i :: ps => i :: skelHoles ps

theorem fillAll_append (σ cred : Nat → Bytes) (a b : List RPiece) :
    fillAll σ cred (a ++ b) = fillAll σ cred a ++ fillAll σ cred b := by
  simp [fillAll, List.flatMap_append]

theorem bodyPieces_fill (σ cred : Nat → Bytes) (lens : Nat → Nat) :
    ∀ ps : List Piece, fillAll σ cred (bodyPieces lens ps) = render σ ps
  | [] => rfl
  | .lit s :: ps => by
    simp only [bodyPieces, fillAll, List.flatMap_cons, RPiece.fill, render_cons_lit]
    exact congrArg _ (bodyPieces_fill σ cred lens ps)
  | .hole i :: ps => by
    simp only [bodyPieces, fillAll, List.flatMap_cons, RPiece.fill, render_cons_hole]
    exact congrArg _ (bodyPieces_fill σ cred lens ps)

theorem bodyPieces_len (σ : Nat → Bytes) (lens : Nat → Nat) :
    ∀ ps : List Piece, (∀ i ∈ skelHoles ps, (esc (σ i)).length = lens i) →
      piecesLen (bodyPieces lens ps) = (render σ ps).length
  | [] => fun _ => rfl
  | .lit s :: ps => fun h => by
    have := bodyPieces_len σ lens ps h
    simp only [piecesLen, bodyPieces, List.map_cons, List.sum_cons, RPiece.len] at this ⊢
    rw [this, render_cons_lit, List.length_append]
  | .hole i :: ps => fun h => by
    have := bodyPieces_len σ lens ps (fun j hj => h j (by simp [skelHoles, hj]))
    simp only [piecesLen, bodyPieces, List.map_cons, List.sum_cons, RPiece.len] at this ⊢
    rw [this, render_cons_hole, List.length_append, h i (by simp [skelHoles])]

theorem headerPieces_fill (σ cred : Nat → Bytes) (credLens : Nat → Nat)
    (hs : List (Bytes × HeaderValue)) :
    fillAll σ cred (headerPieces credLens hs) =
      hs.flatMap fun (n, v) => match v with
        | .shown s => n ++ ascii ": " ++ s ++ [13, 10]
        | .credential i => n ++ ascii ": " ++ cred i ++ [13, 10] := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    obtain ⟨n, v⟩ := h
    simp only [fillAll] at ih
    cases v <;> simp [headerPieces, fillAll, RPiece.fill, List.append_assoc, ih]

/-- **The filled layout is the request.** -/
theorem requestPieces_fill (method target host : Bytes) (headers : List (Bytes × HeaderValue))
    (skel : List Piece) (bodyLens credLens : Nat → Nat) (σ cred : Nat → Bytes)
    (hlen : ∀ i ∈ skelHoles skel, (esc (σ i)).length = bodyLens i) :
    fillAll σ cred (requestPieces method target host headers skel bodyLens credLens) =
      requestBytes method target host headers cred (render σ skel) := by
  simp only [requestPieces, fillAll_append, headerPieces_fill, bodyPieces_fill,
    bodyPieces_len σ bodyLens skel hlen, requestBytes]
  simp [fillAll, RPiece.fill, List.append_assoc]
  rfl

/-! ## Reading the layout back from checked bytes -/

theorem bytesAt_of_pieces (f : Nat → Nat) (σ cred : Nat → Bytes) :
    ∀ (ps : List RPiece) (o : Nat),
      (∀ q ∈ offsets o ps, bytesAt f q.1 q.2.len = q.2.fill σ cred) →
      bytesAt f o (piecesLen ps) = fillAll σ cred ps
  | [], _, _ => rfl
  | p :: ps, o, h => by
    have h1 := h (o, p) (by simp [offsets])
    have h2 := bytesAt_of_pieces f σ cred ps (o + p.len) (fun q hq => h q (by simp [offsets, hq]))
    simp only [piecesLen, List.map_cons, List.sum_cons] at h2 ⊢
    rw [bytesAt_add, h1, h2]
    rfl

/-- Positions and bytes of the literal pieces. -/
def litBytes (o : Nat) (ps : List RPiece) : List (Nat × Nat) :=
  (offsets o ps).flatMap fun q => match q.2 with
    | .lit s => (List.range s.length).map fun j => (q.1 + j, s.getD j 0)
    | _ => []

theorem bytesAt_lit (f : Nat → Nat) (o : Nat) (s : Bytes) (h : ∀ j < s.length, f (o + j) = s.getD j 0) :
    bytesAt f o s.length = s := by
  apply List.ext_getElem (by simp [bytesAt])
  intro j h1 h2
  simp only [bytesAt, List.getElem_map, List.getElem_range]
  rw [h j h2]
  simp [List.getD_eq_getElem?_getD, h2]

/-- The body hole indices and credential indices of a layout. -/
def bodyIdx (ps : List RPiece) : List Nat :=
  ps.filterMap fun | .body i _ => some i | _ => none
def credIdx (ps : List RPiece) : List Nat :=
  ps.filterMap fun | .cred i _ => some i | _ => none

/-- Where body hole `i` is, from position `o`. -/
def findBody (i : Nat) : Nat → List RPiece → Option (Nat × Nat)
  | _, [] => none
  | o, p :: ps => match p with
    | .body j l => if j = i then some (o, l) else findBody i (o + l) ps
    | _ => findBody i (o + p.len) ps

def findCred (i : Nat) : Nat → List RPiece → Option (Nat × Nat)
  | _, [] => none
  | o, p :: ps => match p with
    | .cred j l => if j = i then some (o, l) else findCred i (o + l) ps
    | _ => findCred i (o + p.len) ps

theorem findBody_of_mem (i : Nat) :
    ∀ (ps : List RPiece) (o o' l : Nat), (bodyIdx ps).Nodup → (o', .body i l) ∈ offsets o ps →
      findBody i o ps = some (o', l)
  | [], _, _, _, _, h => by simp [offsets] at h
  | p :: ps, o, o', l, hnd, h => by
    simp only [offsets, List.mem_cons] at h
    cases p with
    | lit s =>
      rcases h with h | h
      · cases h
      · exact findBody_of_mem i ps _ o' l (by simpa [bodyIdx] using hnd) h
    | cred j l' =>
      rcases h with h | h
      · cases h
      · exact findBody_of_mem i ps _ o' l (by simpa [bodyIdx] using hnd) h
    | body j l' =>
      simp only [bodyIdx, List.filterMap_cons, List.nodup_cons] at hnd
      rcases h with h | h
      · simp only [Prod.mk.injEq, RPiece.body.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [findBody]
      · have hne : j ≠ i := by
          rintro rfl
          apply hnd.1
          have : ∀ (qs : List RPiece) (o : Nat), (o', RPiece.body j l) ∈ offsets o qs →
              j ∈ qs.filterMap (fun | .body i _ => some i | _ => none) := by
            intro qs
            induction qs with
            | nil => intro o h; simp [offsets] at h
            | cons q qs ih =>
              intro o h
              simp only [offsets, List.mem_cons] at h
              rcases h with h | h
              · simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; simp
              · have := ih _ h
                cases q <;> simp [this]
          exact this ps _ h
        simp only [findBody, hne, ite_false]
        exact findBody_of_mem i ps _ o' l hnd.2 h

theorem findCred_of_mem (i : Nat) :
    ∀ (ps : List RPiece) (o o' l : Nat), (credIdx ps).Nodup → (o', .cred i l) ∈ offsets o ps →
      findCred i o ps = some (o', l)
  | [], _, _, _, _, h => by simp [offsets] at h
  | p :: ps, o, o', l, hnd, h => by
    simp only [offsets, List.mem_cons] at h
    cases p with
    | lit s =>
      rcases h with h | h
      · cases h
      · exact findCred_of_mem i ps _ o' l (by simpa [credIdx] using hnd) h
    | body j l' =>
      rcases h with h | h
      · cases h
      · exact findCred_of_mem i ps _ o' l (by simpa [credIdx] using hnd) h
    | cred j l' =>
      simp only [credIdx, List.filterMap_cons, List.nodup_cons] at hnd
      rcases h with h | h
      · simp only [Prod.mk.injEq, RPiece.cred.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [findCred]
      · have hne : j ≠ i := by
          rintro rfl
          apply hnd.1
          have : ∀ (qs : List RPiece) (o : Nat), (o', RPiece.cred j l) ∈ offsets o qs →
              j ∈ qs.filterMap (fun | .cred i _ => some i | _ => none) := by
            intro qs
            induction qs with
            | nil => intro o h; simp [offsets] at h
            | cons q qs ih =>
              intro o h
              simp only [offsets, List.mem_cons] at h
              rcases h with h | h
              · simp only [Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; simp
              · have := ih _ h
                cases q <;> simp [this]
          exact this ps _ h
        simp only [findCred, hne, ite_false]
        exact findCred_of_mem i ps _ o' l hnd.2 h

theorem findBody_mem (i : Nat) :
    ∀ (ps : List RPiece) (o o' l : Nat), findBody i o ps = some (o', l) →
      (o', RPiece.body i l) ∈ offsets o ps
  | [], _, _, _, h => by simp [findBody] at h
  | p :: ps, o, o', l, h => by
    cases p with
    | lit s => exact List.mem_cons_of_mem _ (findBody_mem i ps _ o' l h)
    | cred j l' => exact List.mem_cons_of_mem _ (findBody_mem i ps _ o' l h)
    | body j l' =>
      simp only [findBody] at h
      split at h
      · rename_i hj; subst hj; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; simp [offsets]
      · exact List.mem_cons_of_mem _ (findBody_mem i ps _ o' l h)

theorem findCred_mem (i : Nat) :
    ∀ (ps : List RPiece) (o o' l : Nat), findCred i o ps = some (o', l) →
      (o', RPiece.cred i l) ∈ offsets o ps
  | [], _, _, _, h => by simp [findCred] at h
  | p :: ps, o, o', l, h => by
    cases p with
    | lit s => exact List.mem_cons_of_mem _ (findCred_mem i ps _ o' l h)
    | body j l' => exact List.mem_cons_of_mem _ (findCred_mem i ps _ o' l h)
    | cred j l' =>
      simp only [findCred] at h
      split at h
      · rename_i hj; subst hj; simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; simp [offsets]
      · exact List.mem_cons_of_mem _ (findCred_mem i ps _ o' l h)

/-- The string a run decodes to (`[]` when it is not an escaped string). -/
def decodeRun (b : Bytes) : Bytes := ((strBody (b ++ [34])).map Prod.fst).getD []

theorem decodeRun_esc (v : Bytes) : decodeRun (esc v) = v := by
  simp [decodeRun, strBody_esc]

/-- The strings and credentials a checked byte function holds in a layout. -/
def runsOf (f : Nat → Nat) (ps : List RPiece) : (Nat → Bytes) × (Nat → Bytes) :=
  (fun i => match findBody i 0 ps with
    | some (o, l) => decodeRun (bytesAt f o l)
    | none => [],
   fun i => match findCred i 0 ps with
    | some (o, l) => bytesAt f o l
    | none => [])

/-- **Checked bytes read as the filled layout.** If the literal positions of `f` hold the literal
bytes, every body run reads as an escaped string and every credential run is header-safe, and each
hole and credential index occurs once, then over the whole layout `f` is the layout filled with
the decoded strings and the credential runs, every string is valid UTF-8 and every credential is
header-safe. -/
theorem layout_of_checks (f : Nat → Nat) (ps : List RPiece)
    (hnd : (bodyIdx ps).Nodup ∧ (credIdx ps).Nodup)
    (hlit : ∀ q ∈ litBytes 0 ps, f q.1 = q.2)
    (hbody : ∀ o i l, (o, RPiece.body i l) ∈ offsets 0 ps → ∃ v, bytesAt f o l = esc v ∧ Utf8 v)
    (hcred : ∀ o i l, (o, RPiece.cred i l) ∈ offsets 0 ps → HeaderSafe (bytesAt f o l)) :
    bytesAt f 0 (piecesLen ps) = fillAll (runsOf f ps).1 (runsOf f ps).2 ps ∧
      (∀ i, Utf8 ((runsOf f ps).1 i)) ∧ (∀ i, HeaderSafe ((runsOf f ps).2 i)) ∧
      (∀ o i l, (o, RPiece.body i l) ∈ offsets 0 ps → (esc ((runsOf f ps).1 i)).length = l) := by
  have hb : ∀ o i l, (o, RPiece.body i l) ∈ offsets 0 ps →
      bytesAt f o l = esc ((runsOf f ps).1 i) ∧ Utf8 ((runsOf f ps).1 i) := by
    intro o i l h
    obtain ⟨v, hv, hu⟩ := hbody o i l h
    simp only [runsOf, findBody_of_mem i ps 0 o l hnd.1 h, hv, decodeRun_esc]
    exact ⟨by simp, hu⟩
  refine ⟨bytesAt_of_pieces f _ _ ps 0 ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨o, p⟩ := q
    cases p with
    | lit s =>
      apply bytesAt_lit
      intro j hj
      refine hlit (o + j, s.getD j 0) ?_
      simp only [litBytes, List.mem_flatMap]
      exact ⟨(o, .lit s), hq, by simp; exact ⟨j, hj, rfl, rfl⟩⟩
    | body i l => exact (hb o i l hq).1
    | cred i l =>
      show bytesAt f o l = (runsOf f ps).2 i
      simp only [runsOf, findCred_of_mem i ps 0 o l hnd.2 hq]
  · intro i
    simp only [runsOf]
    split
    · rename_i o l hf
      have := (hb o i l (findBody_mem i ps 0 o l hf)).2
      simpa [runsOf, hf] using this
    · simp [Utf8, utf8Run]
  · intro i
    simp only [runsOf]
    split
    · rename_i o l hf
      exact hcred o i l (findCred_mem i ps 0 o l hf)
    · intro x hx; simp at hx
  · intro o i l h
    rw [← (hb o i l h).1]; simp [bytesAt]

end PanZk.WitnessedCall

#assert_std_axioms PanZk.WitnessedCall.requestPieces_fill PanZk.WitnessedCall.layout_of_checks
