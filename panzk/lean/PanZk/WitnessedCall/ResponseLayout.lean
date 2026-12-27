import PanZk.WitnessedCall.Statement
import Dsig.Tactics.StdAxioms

/-! # `PanZk.WitnessedCall.ResponseLayout` — a response as the pieces a circuit checks

The readers of `Statement.lean` (`readResponse`, `dechunk`, `sseData`) scan for separators. A
circuit checks pieces at positions the prover names: a status line, header lines, chunks, event
lines. This file says which checked pieces make a response the readers accept, and what they read.

* `readResponse_chunked`: a status line `HTTP/1.1 200 ` and a printable reason, header lines
  `name: value` (`HeaderOk`), the empty line, then a chunked body (`dechunk_chunks`: size lines that
  are hexadecimal numbers, each chunk's data of that length) read as status `200`, those headers and
  the chunks' data, when the first `Transfer-Encoding` is `chunked` and no `Content-Length` is
  present.
* `sseData_events`: events of printable lines that are no `data` field (`PreLine`), a line
  `data: ` followed by a JSON text as the provider wrote it, and an empty line, read as those
  texts; `responseView_events`: when the lexer rewrites each text to a value's canonical text
  (`EventOk`), the view of such a body is the array of the values. -/

namespace PanZk.WitnessedCall

set_option autoImplicit false

/-! ## Separators -/

theorem isPrefixOf_self_append (s r : Bytes) : s.isPrefixOf (s ++ r) = true := by
  induction s with
  | nil => simp
  | cons x s ih => simp

theorem drop_length_append (s r : Bytes) : (s ++ r).drop s.length = r := by simp

/-- A separator whose first byte does not occur before it splits there. -/
theorem splitOn_first (c : Nat) (sep' a r : Bytes) (h : c ∉ a) :
    splitOn (c :: sep') (a ++ (c :: sep') ++ r) = some (a, r) := by
  induction a with
  | nil =>
    have hp := isPrefixOf_self_append (c :: sep') r
    have hd := drop_length_append (c :: sep') r
    simp only [List.nil_append, List.cons_append] at hp hd ⊢
    rw [splitOn, hp]
    simp only [↓reduceIte, hd]
  | cons x a ih =>
    have hx : x ≠ c := fun e => h (by simp [e])
    have ih' := ih (fun hm => h (by simp [hm]))
    simp only [List.cons_append] at ih' ⊢
    rw [splitOn]
    have hnp : ∀ l : Bytes, (c :: sep').isPrefixOf (x :: l) = false := by
      intro l; simp [List.isPrefixOf, Ne.symm hx]
    rw [hnp, ih']
    rfl

theorem not_mem_of_all {p : Nat → Bool} {l : Bytes} {c : Nat} (h : l.all p = true) (hc : p c = false) :
    c ∉ l := by
  intro hm
  have := List.all_eq_true.mp h c hm
  rw [hc] at this; cases this

/-! ## The head -/

theorem readStatus_ok (reason : Bytes) (h : reason.all isPrint = true) :
    readStatus (ascii "HTTP/1.1 200 " ++ reason) = some 200 := by
  have e : ascii "HTTP/1.1 200 " = [72, 84, 84, 80, 47, 49, 46, 49, 32, 50, 48, 48, 32] := by decide +kernel
  have e9 : ascii "HTTP/1.1 " = [72, 84, 84, 80, 47, 49, 46, 49, 32] := by decide +kernel
  rw [e]; unfold readStatus; rw [e9]
  simp [h]

/-- A header line as it is sent. -/
def headerLine (h : Bytes × Bytes) : Bytes := h.1 ++ [58, 32] ++ h.2 ++ [13, 10]

/-- A header the reader accepts: a token for a name, a printable value. -/
def HeaderOk (h : Bytes × Bytes) : Prop := h.1 ≠ [] ∧ h.1.all isTchar = true ∧ h.2.all isPrint = true

theorem readHeader_line (n v : Bytes) (h : HeaderOk (n, v)) : readHeader (n ++ [58, 32] ++ v) = some (n, v) := by
  have e : ascii ": " = [58, 32] := by decide +kernel
  have hs := splitOn_first 58 [32] n v (not_mem_of_all h.2.1 (by decide))
  unfold readHeader
  rw [e, hs]
  have h1 := List.all_eq_true.mp h.2.1
  have h2 := List.all_eq_true.mp h.2.2
  simp [h.1]
  exact ⟨h1, h2⟩

theorem readHeaders_lines (hs : List (Bytes × Bytes)) (hok : ∀ h ∈ hs, HeaderOk h) (body : Bytes) :
    ∀ fuel, hs.length < fuel → readHeaders fuel (hs.flatMap headerLine ++ [13, 10] ++ body) = some (hs, body) := by
  induction hs with
  | nil =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have := splitOn_first 13 [10] [] body (by simp)
    simp only [List.nil_append, List.cons_append] at this
    simp [readHeaders, this]
  | cons h hs ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨n, v⟩ := h
    have hh := hok (n, v) (by simp)
    have h13 : 13 ∉ n ++ [58, 32] ++ v := by
      have h1 := not_mem_of_all hh.2.1 (c := 13) (by decide)
      have h2 := not_mem_of_all hh.2.2 (c := 13) (by decide)
      simp [h1, h2]
    have hsplit := splitOn_first 13 [10] (n ++ [58, 32] ++ v) (hs.flatMap headerLine ++ [13, 10] ++ body) h13
    have hbytes : (((n, v) :: hs).flatMap headerLine ++ [13, 10] ++ body) =
        n ++ [58, 32] ++ v ++ [13, 10] ++ (hs.flatMap headerLine ++ [13, 10] ++ body) := by
      simp [headerLine, List.flatMap_cons]
    have hne : n ++ [58, 32] ++ v ≠ [] := by simp
    rw [hbytes, readHeaders, hsplit]
    simp only [Option.bind_eq_bind, Option.bind_some, hne, ↓reduceIte, readHeader_line n v hh,
      ih (fun h hm => hok h (by simp [hm])) f (by simp at hf; omega)]

theorem length_le_flatMap_headerLine (hs : List (Bytes × Bytes)) : hs.length ≤ (hs.flatMap headerLine).length := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    have : 1 ≤ (headerLine h).length := by simp [headerLine]; omega
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-! ## Chunks -/

/-- A chunk as it is sent: its size line, CRLF, its data, CRLF. -/
def chunkEnc (c : Bytes × Bytes) : Bytes := c.1 ++ [13, 10] ++ c.2 ++ [13, 10]

/-- A chunk the reader accepts: the size line is the hexadecimal length of the data, not zero. -/
def ChunkOk (c : Bytes × Bytes) : Prop := 13 ∉ c.1 ∧ hexNat c.1 = some c.2.length ∧ c.2 ≠ []

theorem drop_append_two (d t : Bytes) (a b : Nat) : (d ++ a :: b :: t).drop (d.length + 2) = t := by
  induction d with
  | nil => rfl
  | cons x d ih => simp

theorem dechunk_chunks (cs : List (Bytes × Bytes)) (zl : Bytes) (hok : ∀ c ∈ cs, ChunkOk c)
    (hz : 13 ∉ zl) (hz0 : hexNat zl = some 0) :
    ∀ fuel, cs.length < fuel →
      dechunk fuel (cs.flatMap chunkEnc ++ zl ++ [13, 10, 13, 10]) = some (cs.flatMap (·.2)) := by
  induction cs with
  | nil =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have := splitOn_first 13 [10] zl [13, 10] hz
    have hb : ([] : List (Bytes × Bytes)).flatMap chunkEnc ++ zl ++ [13, 10, 13, 10] = zl ++ [13, 10] ++ [13, 10] := by
      simp
    rw [hb, dechunk, this]
    simp [hz0]
  | cons c cs ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨sl, d⟩ := c
    obtain ⟨h13, hhex, hne⟩ := hok (sl, d) (by simp)
    simp only at h13 hhex hne
    obtain ⟨T, hT⟩ : ∃ T, T = cs.flatMap chunkEnc ++ zl ++ [13, 10, 13, 10] := ⟨_, rfl⟩
    have hb : ((sl, d) :: cs).flatMap chunkEnc ++ zl ++ [13, 10, 13, 10] = sl ++ [13, 10] ++ (d ++ 13 :: 10 :: T) := by
      simp [chunkEnc, List.flatMap_cons, hT]
    have hsplit := splitOn_first 13 [10] sl (d ++ 13 :: 10 :: T) h13
    have hdl : d.length ≠ 0 := by
      intro h; exact hne (List.eq_nil_of_length_eq_zero h)
    have hslice : slice (d ++ 13 :: 10 :: T) d.length 2 = [13, 10] := by
      unfold slice; rw [drop_length_append]; rfl
    have hlen : ¬ ((d ++ 13 :: 10 :: T).length < d.length + 2) := by simp
    have htake : (d ++ 13 :: 10 :: T).take d.length = d := by simp
    have ih' := ih (fun c hm => hok c (by simp [hm])) f (by simp at hf; omega)
    rw [← hT] at ih'
    rw [hb, dechunk, hsplit]
    simp only [Option.bind_eq_bind, Option.bind_some, hhex, hdl, ↓reduceIte, hslice, hlen, ne_eq,
      not_true_eq_false, or_self, drop_append_two, ih', htake, Option.map_some, List.flatMap_cons]

theorem length_le_flatMap_chunkEnc (cs : List (Bytes × Bytes)) : cs.length ≤ (cs.flatMap chunkEnc).length := by
  induction cs with
  | nil => simp
  | cons h hs ih =>
    have : 1 ≤ (chunkEnc h).length := by simp [chunkEnc]; omega
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-! ## A chunked response -/

/-- **A response in checked pieces is one `readResponse` accepts.** -/
theorem readResponse_chunked (reason : Bytes) (hs : List (Bytes × Bytes)) (cs : List (Bytes × Bytes))
    (zl te : Bytes)
    (hr : reason.all isPrint = true) (hok : ∀ h ∈ hs, HeaderOk h)
    (hte : (hs.find? fun h => lower h.1 = ascii "transfer-encoding").map (·.2) = some te)
    (hch : lower te = ascii "chunked")
    (hcl : hs.find? (fun h => lower h.1 = ascii "content-length") = none)
    (hcs : ∀ c ∈ cs, ChunkOk c) (hz : 13 ∉ zl) (hz0 : hexNat zl = some 0) :
    readResponse (ascii "HTTP/1.1 200 " ++ reason ++ [13, 10] ++ hs.flatMap headerLine ++ [13, 10] ++
        (cs.flatMap chunkEnc ++ zl ++ [13, 10, 13, 10])) =
      some { status := 200, headers := hs, body := cs.flatMap (·.2) } := by
  obtain ⟨rest, hrest⟩ : ∃ rest, rest = cs.flatMap chunkEnc ++ zl ++ [13, 10, 13, 10] := ⟨_, rfl⟩
  have hbody : dechunk (rest.length + 1) rest = some (cs.flatMap (·.2)) := by
    rw [hrest]
    refine dechunk_chunks cs zl hcs hz hz0 _ ?_
    have := length_le_flatMap_chunkEnc cs
    simp only [List.length_append]; omega
  rw [← hrest]
  have h13 : 13 ∉ ascii "HTTP/1.1 200 " ++ reason := by
    have e : ascii "HTTP/1.1 200 " = [72, 84, 84, 80, 47, 49, 46, 49, 32, 50, 48, 48, 32] := by decide +kernel
    have := not_mem_of_all hr (c := 13) (by decide)
    rw [e]; simp [this]
  have hsplit := splitOn_first 13 [10] (ascii "HTTP/1.1 200 " ++ reason) (hs.flatMap headerLine ++ [13, 10] ++ rest) h13
  have hb : ascii "HTTP/1.1 200 " ++ reason ++ [13, 10] ++ hs.flatMap headerLine ++ [13, 10] ++ rest =
      ascii "HTTP/1.1 200 " ++ reason ++ [13, 10] ++ (hs.flatMap headerLine ++ [13, 10] ++ rest) := by
    simp only [List.append_assoc]
  have hh := readHeaders_lines hs hok rest ((hs.flatMap headerLine ++ [13, 10] ++ rest).length + 1) (by
    have := length_le_flatMap_headerLine hs
    simp only [List.length_append]; omega)
  rw [hb]
  unfold readResponse
  simp only [hsplit, Option.bind_eq_bind, Option.bind_some, readStatus_ok reason hr, hh, hte, hcl,
    Option.map_none, hch, ↓reduceIte, hbody]

theorem iteF' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

/-! ## Events -/

/-- A line before an event's data: not empty, printable, and not starting with `d` (so no `data`
field: `event:`, `id:`, `retry:`, a comment). -/
def PreLine (l : Bytes) : Prop := l ≠ [] ∧ l.all isPrint = true ∧ l.head? ≠ some 100

/-- An event as it is sent: its lines before the data, the value of its `data: ` line as the
provider wrote it, and the JSON value that text is. -/
structure Event where
  pre : List Bytes
  raw : Bytes
  val : JVal

/-- What the body check establishes of an event: its lines before the data are `PreLine`s, its data
value has no line feed or carriage return, and the lexer rewrites it to `val`'s canonical text
(`JsonRead.jsonLex`). -/
def EventOk (e : Event) : Prop :=
  (∀ l ∈ e.pre, PreLine l) ∧ 10 ∉ e.raw ∧ 13 ∉ e.raw ∧ jsonLex e.raw = some (ser e.val)

/-- An event's bytes: the lines before the data, `data: ` and the value, the empty line. -/
def eventEnc (e : Event) : Bytes :=
  e.pre.flatMap (· ++ [10]) ++ (ascii "data: " ++ e.raw ++ [10]) ++ [10]

/-- An event's lines. -/
def eventLines (e : Event) : List Bytes := e.pre ++ [ascii "data: " ++ e.raw, []]

theorem dataPrefix : ascii "data: " = [100, 97, 116, 97, 58, 32] := by decide +kernel

theorem eventEnc_lines (e : Event) : eventEnc e = (eventLines e).flatMap (· ++ [10]) := by
  simp [eventEnc, eventLines, List.flatMap_append]

theorem events_lines (evs : List Event) :
    evs.flatMap eventEnc = (evs.flatMap eventLines).flatMap (· ++ [10]) := by
  induction evs with
  | nil => rfl
  | cons e evs ih => rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, ih, eventEnc_lines]

theorem lfLines_line (l rest : Bytes) (h : 10 ∉ l) (f : Nat) :
    lfLines (f + 1) (l ++ [10] ++ rest) = (lfLines f rest).map (l :: ·) := by
  have hs := splitOn_first 10 [] l rest h
  cases l with
  | nil => simp only [List.nil_append, List.cons_append] at hs ⊢; simp [lfLines, hs]
  | cons x l =>
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hs ⊢
    simp [lfLines, hs]

theorem lfLines_lines (ls : List Bytes) (h : ∀ l ∈ ls, 10 ∉ l) :
    ∀ fuel, ls.length < fuel → lfLines fuel (ls.flatMap (· ++ [10])) = some ls := by
  induction ls with
  | nil =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [lfLines]
  | cons l ls ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    rw [List.flatMap_cons, lfLines_line l _ (h l (by simp)) f,
      ih (fun l' hm => h l' (by simp [hm])) f (by simp at hf; omega)]
    rfl

theorem length_le_flatMap_lines (ls : List Bytes) : ls.length ≤ (ls.flatMap (· ++ [10])).length := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]; omega

theorem isDataField_preLine (l : Bytes) (h : PreLine l) : isDataField l = false := by
  have e4 : ascii "data" = [100, 97, 116, 97] := by decide +kernel
  have e5 : ascii "data:" = [100, 97, 116, 97, 58] := by decide +kernel
  obtain ⟨hne, _, hh⟩ := h
  cases l with
  | nil => exact absurd rfl hne
  | cons x l =>
    have hx : x ≠ 100 := fun e => hh (by simp [e])
    simp [isDataField, e4, e5, hx]

/-- Lines before an event's data are skipped. -/
theorem sseGo_pre (ls rest : List Bytes) (h : ∀ l ∈ ls, PreLine l) : sseGo false (ls ++ rest) = sseGo false rest := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hl := h l (by simp)
    simp only [List.cons_append, sseGo, hl.1, ↓reduceIte, isDataField_preLine l hl, Bool.false_eq_true]
    exact ih (fun l' hm => h l' (by simp [hm]))

theorem sseGo_data (raw : Bytes) (rest : List Bytes) :
    sseGo false ((ascii "data: " ++ raw) :: [] :: rest) = (sseGo false rest).map (raw :: ·) := by
  have e4 : ascii "data" = [100, 97, 116, 97] := by decide +kernel
  have e5 : ascii "data:" = [100, 97, 116, 97, 58] := by decide +kernel
  rw [sseGo, dataPrefix]
  simp [isDataField, e4, e5, sseGo]

theorem sseGo_events (evs : List Event) (h : ∀ e ∈ evs, EventOk e) :
    sseGo false (evs.flatMap eventLines) = some (evs.map (·.raw)) := by
  induction evs with
  | nil => simp [sseGo]
  | cons e evs ih =>
    rw [List.flatMap_cons, eventLines, List.append_assoc, sseGo_pre _ _ (h e (by simp)).1]
    simp only [List.cons_append, List.nil_append]
    rw [sseGo_data, ih (fun e' hm => h e' (by simp [hm]))]
    rfl

theorem preLine_bytes (l : Bytes) (h : PreLine l) : ∀ x ∈ l, 32 ≤ x ∧ x ≤ 126 := by
  intro x hx
  have := List.all_eq_true.mp h.2.1 x hx
  simpa [isPrint] using this

theorem eventEnc_no13 (e : Event) (hok : EventOk e) : 13 ∉ eventEnc e := by
  intro hm
  simp only [eventEnc, dataPrefix, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with ((⟨l, hl, hx | hx⟩ | (hx | hx) | hx) | hx)
  · have := preLine_bytes l (hok.1 l hl) 13 hx; omega
  · omega
  · simp at hx
  · exact hok.2.2.1 hx
  · omega
  · omega

theorem eventEnc_head (e : Event) (hok : EventOk e) : ∃ x t, eventEnc e = x :: t ∧ x ≤ 126 := by
  unfold eventEnc
  cases hpre : e.pre with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, dataPrefix, List.cons_append]
    exact ⟨100, _, rfl, by omega⟩
  | cons l ls =>
    have hl := hok.1 l (by rw [hpre]; simp)
    cases l with
    | nil => exact absurd rfl hl.1
    | cons x l =>
      have := preLine_bytes _ hl x (by simp)
      rw [List.flatMap_cons]
      exact ⟨x, _, rfl, this.2⟩

theorem eventLines_noLf (e : Event) (hok : EventOk e) : ∀ l ∈ eventLines e, 10 ∉ l := by
  intro l hl
  simp only [eventLines, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with hl | rfl | rfl
  · intro hm; have := preLine_bytes l (hok.1 l hl) 10 hm; omega
  · intro hm
    simp only [dataPrefix, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · omega
    · exact hok.2.1 hm
  · simp

/-- **Events in checked pieces are what `sseData` reads**: the data values as sent. -/
theorem sseData_events (evs : List Event) (hok : ∀ e ∈ evs, EventOk e) :
    sseData (evs.flatMap eventEnc) = some (evs.map (·.raw)) := by
  have h13 : 13 ∉ evs.flatMap eventEnc := by
    intro hm
    simp only [List.mem_flatMap] at hm
    obtain ⟨e, he, hm⟩ := hm
    exact eventEnc_no13 e (hok e he) hm
  have hbom : (evs.flatMap eventEnc).take 3 ≠ [239, 187, 191] := by
    cases evs with
    | nil => simp
    | cons e evs =>
      obtain ⟨x, t, hxt, hx⟩ := eventEnc_head e (hok e (by simp))
      rw [List.flatMap_cons, hxt]
      intro h
      simp only [List.cons_append, List.take_succ_cons, List.cons.injEq] at h
      omega
  have hlines : ∀ l ∈ evs.flatMap eventLines, 10 ∉ l := by
    intro l hl
    simp only [List.mem_flatMap] at hl
    obtain ⟨e, he, hl⟩ := hl
    exact eventLines_noLf e (hok e he) l hl
  unfold sseData
  rw [iteF' (by simp [h13, hbom])]
  rw [events_lines, lfLines_lines _ hlines _ (by have := length_le_flatMap_lines (evs.flatMap eventLines); omega)]
  exact sseGo_events evs hok

/-- The array of a list of values. -/
def toJList (vs : List JVal) : JList := vs.foldr .cons .nil

theorem mapM_readJson_events (evs : List Event) (hok : ∀ e ∈ evs, EventOk e) (hnum : ∀ e ∈ evs, e.val.NumsOk) :
    (evs.map (·.raw)).mapM readJson = some (evs.map (·.val)) := by
  induction evs with
  | nil => rfl
  | cons e evs ih =>
    have hr : readJson e.raw = some e.val := by
      simp [readJson, (hok e (by simp)).2.2.2, parse_ser e.val (hnum e (by simp))]
    simp [List.mapM_cons, hr, ih (fun e' hm => hok e' (by simp [hm])) (fun e' hm => hnum e' (by simp [hm]))]

/-- **The view of a checked event stream is the array of its events' values**, each read from its
data line as the provider wrote it. -/
theorem responseView_events (evs : List Event) (hok : ∀ e ∈ evs, EventOk e) (hnum : ∀ e ∈ evs, e.val.NumsOk) :
    responseView .eventStream (evs.flatMap eventEnc) = some (.arr (toJList (evs.map (·.val)))) := by
  simp only [responseView, sseData_events evs hok, Option.bind_some, mapM_readJson_events evs hok hnum]
  rfl

/-- Executable checker for `HeaderOk`. -/
def checkHeaderOk (h : Bytes × Bytes) : Bool :=
  !h.1.isEmpty && h.1.all isTchar && h.2.all isPrint

theorem checkHeaderOk_ok {h : Bytes × Bytes} (hc : checkHeaderOk h = true) : HeaderOk h := by
  simp only [checkHeaderOk, Bool.and_eq_true, Bool.not_eq_true'] at hc
  refine ⟨?_, hc.1.2, hc.2⟩
  intro he
  rw [he] at hc
  simp at hc

theorem readHeader_line_of_check (n v : Bytes) (h : checkHeaderOk (n, v) = true) :
    readHeader (n ++ [58, 32] ++ v) = some (n, v) :=
  readHeader_line n v (checkHeaderOk_ok h)

/-- Executable checker for `ChunkOk`. -/
def checkChunkOk (c : Bytes × Bytes) : Bool :=
  !(c.1.any fun b => decide (b = 13)) && decide (hexNat c.1 = some c.2.length) && !c.2.isEmpty

theorem checkChunkOk_ok {c : Bytes × Bytes} (hc : checkChunkOk c = true) : ChunkOk c := by
  simp only [checkChunkOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  refine ⟨?_, hc.1.2, ?_⟩
  · intro h13
    have htrue : c.1.any (fun b => decide (b = 13)) = true :=
      List.any_eq_true.mpr ⟨13, h13, by decide⟩
    rw [htrue] at hc
    cases hc.1.1
  · intro he
    rw [he] at hc
    simp at hc

theorem dechunk_chunks_of_check (cs : List (Bytes × Bytes)) (zl : Bytes)
    (hok : cs.all checkChunkOk = true) (hz : 13 ∉ zl) (hz0 : hexNat zl = some 0)
    (fuel : Nat) (hf : cs.length < fuel) :
    dechunk fuel (cs.flatMap chunkEnc ++ zl ++ [13, 10, 13, 10]) = some (cs.flatMap (·.2)) :=
  dechunk_chunks cs zl (fun c hc => checkChunkOk_ok (List.all_eq_true.mp hok c hc)) hz hz0 fuel hf

/-- Executable checker for `PreLine`. -/
def checkPreLine (l : Bytes) : Bool :=
  !l.isEmpty && l.all isPrint && decide (l.head? ≠ some 100)

theorem checkPreLine_ok {l : Bytes} (hc : checkPreLine l = true) : PreLine l := by
  simp only [checkPreLine, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
  refine ⟨?_, hc.1.2, hc.2⟩
  intro he
  rw [he] at hc
  simp at hc

/-- Executable checker for `EventOk`. -/
def checkEventOk (e : Event) : Bool :=
  e.pre.all checkPreLine &&
  !(e.raw.any fun b => decide (b = 10)) &&
  !(e.raw.any fun b => decide (b = 13)) &&
  decide (jsonLex e.raw = some (ser e.val))

theorem checkEventOk_ok {e : Event} (hc : checkEventOk e = true) : EventOk e := by
  simp only [checkEventOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq] at hc
  refine ⟨fun l hl => checkPreLine_ok (hc.1.1.1 l hl), ?_, ?_, hc.2⟩
  · intro h10
    have htrue : e.raw.any (fun b => decide (b = 10)) = true :=
      List.any_eq_true.mpr ⟨10, h10, by decide⟩
    rw [htrue] at hc
    cases hc.1.1.2
  · intro h13
    have htrue : e.raw.any (fun b => decide (b = 13)) = true :=
      List.any_eq_true.mpr ⟨13, h13, by decide⟩
    rw [htrue] at hc
    cases hc.1.2

theorem eventEnc_no13_of_check (e : Event) (h : checkEventOk e = true) : 13 ∉ eventEnc e :=
  eventEnc_no13 e (checkEventOk_ok h)

end PanZk.WitnessedCall

#assert_std_axioms PanZk.WitnessedCall.readResponse_chunked PanZk.WitnessedCall.sseData_events
  PanZk.WitnessedCall.responseView_events PanZk.WitnessedCall.dechunk_chunks
  PanZk.WitnessedCall.checkHeaderOk_ok PanZk.WitnessedCall.readHeader_line_of_check
  PanZk.WitnessedCall.checkChunkOk_ok PanZk.WitnessedCall.dechunk_chunks_of_check
  PanZk.WitnessedCall.checkEventOk_ok PanZk.WitnessedCall.eventEnc_no13_of_check
