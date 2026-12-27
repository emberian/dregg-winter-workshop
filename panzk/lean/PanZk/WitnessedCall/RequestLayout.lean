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

/-- The piece a hole of the body becomes: a shown hole is the literal escaped value the verifier
is told, any other hole a run of `lens i` bytes. -/
def holePiece (views : Nat → HoleView) (lens : Nat → Nat) (i : Nat) : RPiece :=
  match views i with
  | .shown v => .lit (esc v)
  | _ => .body i (lens i)

/-- A body skeleton's pieces. -/
def bodyPieces (views : Nat → HoleView) (lens : Nat → Nat) : List Piece → List RPiece
  | [] => []
  | .lit s :: ps => .lit s :: bodyPieces views lens ps
  | .hole i :: ps => holePiece views lens i :: bodyPieces views lens ps

/-- Hole `i` filled with `σ i` fits the layout: a shown hole holds the shown value, any other hole's
escaped value has the layout's length. -/
def Fits (views : Nat → HoleView) (lens : Nat → Nat) (σ : Nat → Bytes) (i : Nat) : Prop :=
  match views i with
  | .shown v => σ i = v
  | _ => (esc (σ i)).length = lens i

/-- The header lines after `Host`, a credential's value a run of `credLens i` bytes. -/
def headerPieces (credLens : Nat → Nat) : List (Bytes × HeaderValue) → List RPiece
  | [] => []
  | (n, .shown v) :: hs => .lit (n ++ ascii ": " ++ v ++ [13, 10]) :: headerPieces credLens hs
  | (n, .credential i) :: hs =>
    .lit (n ++ ascii ": ") :: .cred i (credLens i) :: .lit [13, 10] :: headerPieces credLens hs

/-- The whole request as pieces: request line and `Host`, the headers, `Content-Length` of the
body the layout gives, the body. -/
def requestPieces (method target host : Bytes) (headers : List (Bytes × HeaderValue))
    (skel : List Piece) (views : Nat → HoleView) (bodyLens credLens : Nat → Nat) : List RPiece :=
  let body := bodyPieces views bodyLens skel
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

theorem mem_skelHoles (i : Nat) : ∀ ps : List Piece, i ∈ skelHoles ps ↔ Piece.hole i ∈ ps
  | [] => by simp [skelHoles]
  | .lit _ :: ps => by simp [skelHoles, mem_skelHoles i ps]
  | .hole j :: ps => by simp [skelHoles, mem_skelHoles i ps]

theorem fillAll_append (σ cred : Nat → Bytes) (a b : List RPiece) :
    fillAll σ cred (a ++ b) = fillAll σ cred a ++ fillAll σ cred b := by
  simp [fillAll, List.flatMap_append]

theorem holePiece_fill (views : Nat → HoleView) (lens : Nat → Nat) (σ cred : Nat → Bytes) (i : Nat)
    (h : Fits views lens σ i) :
    (holePiece views lens i).fill σ cred = esc (σ i) ∧ (holePiece views lens i).len = (esc (σ i)).length := by
  unfold Fits at h
  unfold holePiece
  split
  · rename_i v hv; rw [hv] at h; simp [RPiece.fill, RPiece.len, h]
  · rename_i hv; split at h
    · rename_i v hv'; exact absurd hv' (hv v)
    · simp [RPiece.fill, RPiece.len, h]

theorem bodyPieces_fill (views : Nat → HoleView) (σ cred : Nat → Bytes) (lens : Nat → Nat) :
    ∀ ps : List Piece, (∀ i ∈ skelHoles ps, Fits views lens σ i) →
      fillAll σ cred (bodyPieces views lens ps) = render σ ps
  | [] => fun _ => rfl
  | .lit s :: ps => fun h => by
    simp only [bodyPieces, fillAll, List.flatMap_cons, RPiece.fill, render_cons_lit]
    exact congrArg _ (bodyPieces_fill views σ cred lens ps h)
  | .hole i :: ps => fun h => by
    simp only [bodyPieces, fillAll, List.flatMap_cons, render_cons_hole]
    rw [(holePiece_fill views lens σ cred i (h i (by simp [skelHoles]))).1]
    exact congrArg _ (bodyPieces_fill views σ cred lens ps (fun j hj => h j (by simp [skelHoles, hj])))

theorem bodyPieces_len (views : Nat → HoleView) (σ : Nat → Bytes) (lens : Nat → Nat) :
    ∀ ps : List Piece, (∀ i ∈ skelHoles ps, Fits views lens σ i) →
      piecesLen (bodyPieces views lens ps) = (render σ ps).length
  | [] => fun _ => rfl
  | .lit s :: ps => fun h => by
    have := bodyPieces_len views σ lens ps h
    simp only [piecesLen, bodyPieces, List.map_cons, List.sum_cons, RPiece.len] at this ⊢
    rw [this, render_cons_lit, List.length_append]
  | .hole i :: ps => fun h => by
    have := bodyPieces_len views σ lens ps (fun j hj => h j (by simp [skelHoles, hj]))
    simp only [piecesLen, bodyPieces, List.map_cons, List.sum_cons] at this ⊢
    rw [this, render_cons_hole, List.length_append,
      (holePiece_fill views lens σ σ i (h i (by simp [skelHoles]))).2]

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
    (skel : List Piece) (views : Nat → HoleView) (bodyLens credLens : Nat → Nat) (σ cred : Nat → Bytes)
    (hfit : ∀ i ∈ skelHoles skel, Fits views bodyLens σ i) :
    fillAll σ cred (requestPieces method target host headers skel views bodyLens credLens) =
      requestBytes method target host headers cred (render σ skel) := by
  simp only [requestPieces, fillAll_append, headerPieces_fill, bodyPieces_fill views σ cred bodyLens skel hfit,
    bodyPieces_len views σ bodyLens skel hfit, requestBytes]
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

/-- The positions and bytes one piece at `o` adds to `litBytes`. -/
def litHere (o : Nat) : RPiece → List (Nat × Nat)
  | .lit s => (List.range s.length).map fun j => (o + j, s.getD j 0)
  | _ => []

theorem litBytes_nil (o : Nat) : litBytes o [] = [] := rfl

theorem litBytes_cons (o : Nat) (p : RPiece) (ps : List RPiece) :
    litBytes o (p :: ps) = litHere o p ++ litBytes (o + p.len) ps := by
  cases p <;> simp [litBytes, offsets, litHere, List.flatMap_cons]

theorem litHere_bounds (o : Nat) (p : RPiece) : ∀ x ∈ (litHere o p).map (·.1), o ≤ x ∧ x < o + p.len := by
  intro x hx
  cases p with
  | lit s =>
    simp only [litHere, List.map_map, List.mem_map, List.mem_range, Function.comp_def] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [RPiece.len]
    omega
  | body _ _ => simp [litHere] at hx
  | cred _ _ => simp [litHere] at hx

theorem litHere_sorted (o : Nat) (p : RPiece) : ((litHere o p).map (·.1)).Pairwise (· < ·) := by
  cases p with
  | lit s =>
    simp only [litHere, List.map_map, Function.comp_def]
    exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by omega)
  | body _ _ => simp [litHere]
  | cred _ _ => simp [litHere]

theorem litBytes_bounds : ∀ (ps : List RPiece) (o : Nat), ∀ x ∈ (litBytes o ps).map (·.1),
    o ≤ x ∧ x < o + piecesLen ps
  | [], o, x, hx => by simp [litBytes_nil] at hx
  | p :: ps, o, x, hx => by
    rw [litBytes_cons, List.map_append, List.mem_append] at hx
    have hl : piecesLen (p :: ps) = p.len + piecesLen ps := by simp [piecesLen]
    rw [hl]
    rcases hx with hx | hx
    · have := litHere_bounds o p x hx
      omega
    · have := litBytes_bounds ps (o + p.len) x hx
      omega

/-- **The literal positions of every layout increase**, so they are distinct. -/
theorem litBytes_sorted : ∀ (ps : List RPiece) (o : Nat), ((litBytes o ps).map (·.1)).Pairwise (· < ·)
  | [], _ => by simp [litBytes_nil]
  | p :: ps, o => by
    rw [litBytes_cons, List.map_append, List.pairwise_append]
    refine ⟨litHere_sorted o p, litBytes_sorted ps (o + p.len), fun a ha b hb => ?_⟩
    have h1 := litHere_bounds o p a ha
    have h2 := litBytes_bounds ps (o + p.len) b hb
    omega

theorem litBytes_nodup (o : Nat) (ps : List RPiece) : ((litBytes o ps).map (·.1)).Nodup :=
  (litBytes_sorted ps o).imp Nat.ne_of_lt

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
header-safe, and each body run holds its string escaped. -/
theorem layout_of_checks (f : Nat → Nat) (ps : List RPiece) (hf : ∀ k, f k < 256)
    (hnd : (bodyIdx ps).Nodup ∧ (credIdx ps).Nodup)
    (hlit : ∀ q ∈ litBytes 0 ps, f q.1 = q.2)
    (hbody : ∀ o i l, (o, RPiece.body i l) ∈ offsets 0 ps → ∃ v, bytesAt f o l = esc v ∧ Utf8 v)
    (hcred : ∀ o i l, (o, RPiece.cred i l) ∈ offsets 0 ps → HeaderSafe (bytesAt f o l)) :
    bytesAt f 0 (piecesLen ps) = fillAll (runsOf f ps).1 (runsOf f ps).2 ps ∧
      (∀ i, Utf8 ((runsOf f ps).1 i)) ∧ (∀ i, ByteRange ((runsOf f ps).1 i)) ∧
      (∀ i, HeaderSafe ((runsOf f ps).2 i)) ∧
      (∀ o i l, (o, RPiece.body i l) ∈ offsets 0 ps → bytesAt f o l = esc ((runsOf f ps).1 i)) := by
  have hb : ∀ o i l, (o, RPiece.body i l) ∈ offsets 0 ps →
      bytesAt f o l = esc ((runsOf f ps).1 i) ∧ Utf8 ((runsOf f ps).1 i) := by
    intro o i l h
    obtain ⟨v, hv, hu⟩ := hbody o i l h
    simp only [runsOf, findBody_of_mem i ps 0 o l hnd.1 h, hv, decodeRun_esc]
    exact ⟨by simp, hu⟩
  refine ⟨bytesAt_of_pieces f _ _ ps 0 ?_, ?_, ?_, ?_, ?_⟩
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
    · rename_i o l hf'
      have := (hb o i l (findBody_mem i ps 0 o l hf')).1
      apply byteRange_of_esc
      simp only [runsOf, hf'] at this
      rw [← this]
      intro x hx
      simp only [bytesAt, List.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx
      exact hf _
    · intro x hx; simp at hx
  · intro i
    simp only [runsOf]
    split
    · rename_i o l hf
      exact hcred o i l (findCred_mem i ps 0 o l hf)
    · intro x hx; simp at hx
  · intro o i l h
    exact (hb o i l h).1

/-! ## The request a checked layout holds -/

theorem mem_offsets_of_mem (p : RPiece) : ∀ (ps : List RPiece) (o : Nat), p ∈ ps → ∃ o', (o', p) ∈ offsets o ps
  | [], _, h => by simp at h
  | q :: ps, o, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨o, by simp [offsets]⟩
    · obtain ⟨o', h'⟩ := mem_offsets_of_mem p ps (o + q.len) h
      exact ⟨o', by simp [offsets, h']⟩

/-- The strings with every shown hole set to its shown value. -/
def withShown (views : Nat → HoleView) (σ : Nat → Bytes) (i : Nat) : Bytes :=
  match views i with
  | .shown v => v
  | _ => σ i

/-- What the template tells the verifier about a hole is well formed (decided on the template): a
shown value is UTF-8 text of bytes, a commitment is 32 bytes. -/
def ViewOk (views : Nat → HoleView) (i : Nat) : Prop :=
  match views i with
  | .shown v => Utf8 v ∧ ByteRange v
  | .hidden => True
  | .committed c => c.length = 32 ∧ ByteRange c

instance (views : Nat → HoleView) (i : Nat) : Decidable (ViewOk views i) := by
  unfold ViewOk
  cases views i with
  | shown v => exact decidable_of_iff (utf8Run 0 v = 0 ∧ ∀ b ∈ v, b < 256) Iff.rfl
  | hidden => exact instDecidableTrue
  | committed c => exact decidable_of_iff (c.length = 32 ∧ ∀ b ∈ c, b < 256) Iff.rfl

theorem fillAll_congr (σ σ' cred : Nat → Bytes) :
    ∀ ps : List RPiece, (∀ i l, RPiece.body i l ∈ ps → σ i = σ' i) →
      fillAll σ cred ps = fillAll σ' cred ps
  | [], _ => rfl
  | p :: ps, h => by
    have ih := fillAll_congr σ σ' cred ps (fun i l hm => h i l (List.mem_cons_of_mem _ hm))
    simp only [fillAll, List.flatMap_cons] at ih ⊢
    rw [ih]
    cases p with
    | body i l => simp [RPiece.fill, h i l List.mem_cons_self]
    | _ => rfl

theorem body_of_bodyPieces (views : Nat → HoleView) (lens : Nat → Nat) (i l : Nat) :
    ∀ skel : List Piece, RPiece.body i l ∈ bodyPieces views lens skel →
      i ∈ skelHoles skel ∧ l = lens i ∧ ∀ v, views i ≠ .shown v
  | [], h => by simp [bodyPieces] at h
  | .lit _ :: ps, h => by
    simp only [bodyPieces, List.mem_cons] at h
    rcases h with h | h
    · cases h
    · obtain ⟨h1, h2, h3⟩ := body_of_bodyPieces views lens i l ps h
      exact ⟨by simpa [skelHoles] using h1, h2, h3⟩
  | .hole j :: ps, h => by
    simp only [bodyPieces, List.mem_cons] at h
    rcases h with h | h
    · unfold holePiece at h
      split at h
      · cases h
      · rename_i hv
        simp only [RPiece.body.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp [skelHoles], rfl, hv⟩
    · obtain ⟨h1, h2, h3⟩ := body_of_bodyPieces views lens i l ps h
      exact ⟨by simp [skelHoles, h1], h2, h3⟩

theorem headerPieces_no_body (credLens : Nat → Nat) (i l : Nat) :
    ∀ hs : List (Bytes × HeaderValue), RPiece.body i l ∉ headerPieces credLens hs
  | [] => by simp [headerPieces]
  | (_, .shown _) :: hs => by
    simp only [headerPieces, List.mem_cons, reduceCtorEq, false_or]
    exact headerPieces_no_body credLens i l hs
  | (_, .credential _) :: hs => by
    simp only [headerPieces, List.mem_cons, reduceCtorEq, false_or]
    exact headerPieces_no_body credLens i l hs

theorem body_of_requestPieces (method target host : Bytes) (headers : List (Bytes × HeaderValue))
    (skel : List Piece) (views : Nat → HoleView) (bodyLens credLens : Nat → Nat) (i l : Nat)
    (h : RPiece.body i l ∈ requestPieces method target host headers skel views bodyLens credLens) :
    i ∈ skelHoles skel ∧ l = bodyLens i ∧ ∀ v, views i ≠ .shown v := by
  simp only [requestPieces, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · simp at h
  · exact absurd h (headerPieces_no_body credLens i l headers)
  · simp at h
  · exact body_of_bodyPieces views bodyLens i l skel h

/-- A hole of the skeleton that is not shown is a run of the layout, of its layout length. -/
theorem hole_run (method target host : Bytes) (headers : List (Bytes × HeaderValue))
    (skel : List Piece) (views : Nat → HoleView) (bodyLens credLens : Nat → Nat) (i : Nat)
    (hi : i ∈ skelHoles skel) (hv : ∀ v, views i ≠ .shown v) :
    ∃ o, (o, RPiece.body i (bodyLens i)) ∈
      offsets 0 (requestPieces method target host headers skel views bodyLens credLens) := by
  have hmem : RPiece.body i (bodyLens i) ∈ requestPieces method target host headers skel views bodyLens credLens := by
    simp only [requestPieces, List.mem_append]
    refine Or.inr ?_
    induction skel with
    | nil => simp [skelHoles] at hi
    | cons q qs ih =>
      cases q with
      | lit s => exact List.mem_cons_of_mem _ (ih (by simpa [skelHoles] using hi))
      | hole j =>
        simp only [skelHoles, List.mem_cons] at hi
        rcases hi with rfl | hi
        · have hp : holePiece views bodyLens i = .body i (bodyLens i) := by
            unfold holePiece; split
            · rename_i v hv'; exact absurd hv' (hv v)
            · rfl
          simp only [bodyPieces, hp]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hi)
  exact mem_offsets_of_mem _ _ 0 hmem

/-- **A checked layout of a request is the request of the template.** If the bytes `b` are the
pieces of a request layout filled with strings `σ` (each body run's escaped string of its layout
length) and credentials `cred`, they are `requestBytes` of the template with its body rendered
from `withShown views σ`: shown holes hold their shown values, every other hole its string. -/
theorem request_of_layout (method target host : Bytes) (headers : List (Bytes × HeaderValue))
    (skel : List Piece) (views : Nat → HoleView) (bodyLens credLens : Nat → Nat) (σ cred : Nat → Bytes)
    (b : Bytes)
    (hfill : b = fillAll σ cred (requestPieces method target host headers skel views bodyLens credLens))
    (hlen : ∀ o i l, (o, RPiece.body i l) ∈
      offsets 0 (requestPieces method target host headers skel views bodyLens credLens) →
        (esc (σ i)).length = l) :
    b = requestBytes method target host headers cred (render (withShown views σ) skel) ∧
      ∀ i, (∀ v, views i = .shown v → withShown views σ i = v) ∧
        ((∀ v, views i ≠ .shown v) → withShown views σ i = σ i) := by
  have hsh : ∀ i, (∀ v, views i = .shown v → withShown views σ i = v) ∧
      ((∀ v, views i ≠ .shown v) → withShown views σ i = σ i) := by
    intro i
    refine ⟨fun v hv => by simp [withShown, hv], fun hv => ?_⟩
    unfold withShown; split
    · rename_i v hv'; exact absurd hv' (hv v)
    · rfl
  refine ⟨?_, hsh⟩
  rw [hfill, fillAll_congr σ (withShown views σ) cred _ (fun i l hm =>
    ((hsh i).2 (body_of_requestPieces method target host headers skel views bodyLens credLens i l hm).2.2).symm)]
  apply requestPieces_fill
  intro i hi
  unfold Fits
  split
  · rename_i v hv; simp [withShown, hv]
  · rename_i hv
    rw [(hsh i).2 hv]
    obtain ⟨o, ho⟩ := hole_run method target host headers skel views bodyLens credLens i hi hv
    exact hlen o i _ ho

/-- Executable check for `ViewOk`. -/
def checkViewOk (views : Nat → HoleView) (i : Nat) : Bool :=
  match views i with
  | .shown v => decide (utf8Run 0 v = 0) && v.all (fun b => decide (b < 256))
  | .hidden => true
  | .committed c => decide (c.length = 32) && c.all (fun b => decide (b < 256))

theorem checkViewOk_ok {views : Nat → HoleView} {i : Nat} (h : checkViewOk views i = true) :
    ViewOk views i := by
  unfold checkViewOk at h
  unfold ViewOk
  cases hv : views i with
  | hidden => trivial
  | shown v =>
    rw [hv] at h
    dsimp only at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, fun b hb => h.2 b hb⟩
  | committed c =>
    rw [hv] at h
    dsimp only at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, fun b hb => h.2 b hb⟩

end PanZk.WitnessedCall

#assert_std_axioms PanZk.WitnessedCall.requestPieces_fill PanZk.WitnessedCall.layout_of_checks
  PanZk.WitnessedCall.request_of_layout PanZk.WitnessedCall.hole_run PanZk.WitnessedCall.mem_skelHoles
  PanZk.WitnessedCall.checkViewOk_ok
