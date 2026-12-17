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
* `sseData_events`: events of an optional printable line that is no `data` field, a line
  `data: ` followed by a serialized JSON value, and an empty line, read as those values'
  serializations; `responseView_events`: the view of such a body is the array of the values. -/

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

theorem hexDigit_ge (n : Nat) : 48 ≤ hexDigit n := by unfold hexDigit; split <;> omega

theorem escByte_ge (b : Nat) : ∀ x ∈ escByte b, 32 ≤ x := by
  have h1 := hexDigit_ge (b / 16)
  have h2 := hexDigit_ge (b % 16)
  intro x hx
  unfold escByte at hx
  repeat' (split at hx)
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  all_goals omega

/-- No byte below `32`. -/
def Ge32 (l : Bytes) : Prop := ∀ b ∈ l, 32 ≤ b

theorem ge32_nil : Ge32 [] ↔ True := by simp [Ge32]
theorem ge32_cons (x : Nat) (l : Bytes) : Ge32 (x :: l) ↔ 32 ≤ x ∧ Ge32 l := by simp [Ge32]
theorem ge32_append (a b : Bytes) : Ge32 (a ++ b) ↔ Ge32 a ∧ Ge32 b := by
  simp only [Ge32, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem esc_ge (s : Bytes) : Ge32 (esc s) := by
  intro x hx
  simp only [esc, List.mem_flatMap] at hx
  obtain ⟨b, _, hb⟩ := hx
  exact escByte_ge b x hb

theorem numLex_ge (l : Bytes) (h : numLexOk l = true) : Ge32 l := by
  intro x hx
  unfold numLexOk at h
  simp only [Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.1 x hx
  simp [isNumByte] at this
  omega

mutual
/-- A serialized value has no control byte: no line end inside it. -/
theorem ser_ge : ∀ (v : JVal), v.NumsOk → Ge32 (ser v)
  | .null, _ => by simp [ser, ge32_cons, ge32_nil]
  | .bool true, _ => by simp [ser, ge32_cons, ge32_nil]
  | .bool false, _ => by simp [ser, ge32_cons, ge32_nil]
  | .num l, h => numLex_ge l h
  | .str s, _ => by simp [ser, ge32_cons, ge32_append, ge32_nil, esc_ge s]
  | .arr .nil, _ => by simp [ser, ge32_cons, ge32_nil]
  | .arr (.cons v rest), h => by
    simp only [JVal.NumsOk, JList.NumsOk] at h
    simp [ser, ge32_cons, ge32_append, ser_ge v h.1, serTail_ge rest h.2]
  | .obj .nil, _ => by simp [ser, ge32_cons, ge32_nil]
  | .obj (.cons k v rest), h => by
    simp only [JVal.NumsOk, JObj.NumsOk] at h
    simp [ser, ge32_cons, ge32_append, esc_ge k, ser_ge v h.1, serMembers_ge rest h.2]
theorem serTail_ge : ∀ (xs : JList), xs.NumsOk → Ge32 (serTail xs)
  | .nil, _ => by simp [serTail, ge32_cons, ge32_nil]
  | .cons v rest, h => by
    simp only [JList.NumsOk] at h
    simp [serTail, ge32_cons, ge32_append, ser_ge v h.1, serTail_ge rest h.2]
theorem serMembers_ge : ∀ (ms : JObj), ms.NumsOk → Ge32 (serMembers ms)
  | .nil, _ => by simp [serMembers, ge32_cons, ge32_nil]
  | .cons k v rest, h => by
    simp only [JObj.NumsOk] at h
    simp [serMembers, ge32_cons, ge32_append, esc_ge k, ser_ge v h.1, serMembers_ge rest h.2]
end

/-- An event's line before its data: nothing, or a printable line that is no `data` field. -/
def PreOk (pre : Bytes) : Prop := pre.all isPrint = true ∧ pre.head? ≠ some 100

/-- An event as it is sent: the line before the data (if any), `data: ` and a serialized value,
the empty line. -/
def eventEnc (e : Bytes × JVal) : Bytes :=
  (if e.1 = [] then [] else e.1 ++ [10]) ++ (ascii "data: " ++ ser e.2 ++ [10]) ++ [10]

/-- An event's lines. -/
def eventLines (e : Bytes × JVal) : List Bytes :=
  (if e.1 = [] then [] else [e.1]) ++ [ascii "data: " ++ ser e.2, []]

theorem dataPrefix : ascii "data: " = [100, 97, 116, 97, 58, 32] := by decide +kernel

theorem eventEnc_lines (e : Bytes × JVal) : eventEnc e = (eventLines e).flatMap (· ++ [10]) := by
  unfold eventEnc eventLines
  split <;> simp

theorem events_lines (evs : List (Bytes × JVal)) :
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

theorem sseGo_data (v : JVal) (rest : List Bytes) :
    sseGo false ((ascii "data: " ++ ser v) :: [] :: rest) = (sseGo false rest).map (ser v :: ·) := by
  have e4 : ascii "data" = [100, 97, 116, 97] := by decide +kernel
  have e5 : ascii "data:" = [100, 97, 116, 97, 58] := by decide +kernel
  rw [sseGo, dataPrefix]
  simp [isDataField, e4, e5, dataPrefix, sseGo]

theorem sseGo_events (evs : List (Bytes × JVal)) (h : ∀ e ∈ evs, PreOk e.1) :
    sseGo false (evs.flatMap eventLines) = some (evs.map fun e => ser e.2) := by
  induction evs with
  | nil => simp [sseGo]
  | cons e evs ih =>
    have ih' := ih (fun e' hm => h e' (by simp [hm]))
    obtain ⟨pre, v⟩ := e
    have hp := h (pre, v) (by simp)
    rw [List.flatMap_cons]
    by_cases hpre : pre = []
    · have hl : eventLines (pre, v) = [ascii "data: " ++ ser v, []] := by simp [eventLines, hpre]
      rw [hl]
      simp only [List.cons_append, List.nil_append]
      rw [sseGo_data, ih']; rfl
    · have e4 : ascii "data" = [100, 97, 116, 97] := by decide +kernel
      have e5 : ascii "data:" = [100, 97, 116, 97, 58] := by decide +kernel
      obtain ⟨x, p', rfl⟩ : ∃ x p', pre = x :: p' := by
        cases pre with
        | nil => exact absurd rfl hpre
        | cons x p' => exact ⟨x, p', rfl⟩
      have hx : x ≠ 100 := by
        intro e; exact hp.2 (by simp [e])
      have hl : eventLines (x :: p', v) = [x :: p', ascii "data: " ++ ser v, []] := by simp [eventLines]
      rw [hl]
      simp only [List.cons_append, List.nil_append]
      rw [sseGo]
      have hnd : isDataField (x :: p') = false := by
        simp [isDataField, e4, e5, hx]
      simp only [hnd, List.cons_ne_nil, ↓reduceIte, Bool.false_eq_true]
      rw [sseGo_data, ih']; rfl

theorem eventEnc_bytes (e : Bytes × JVal) (hp : PreOk e.1) (hn : e.2.NumsOk) :
    ∀ x ∈ eventEnc e, x = 10 ∨ 32 ≤ x := by
  intro x hx
  unfold eventEnc at hx
  rw [dataPrefix] at hx
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  have hpre : ∀ y ∈ e.1, 32 ≤ y := by
    intro y hy
    have := List.all_eq_true.mp hp.1 y hy
    simp [isPrint] at this; omega
  rcases hx with (hx | hx) | hx
  · split at hx
    · cases hx
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx
      · exact Or.inr (hpre x hx)
      · exact Or.inl hx
  · rcases hx with (hx | hx) | hx
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by omega)
    · exact Or.inr (ser_ge e.2 hn x hx)
    · exact Or.inl hx
  · exact Or.inl hx

theorem eventEnc_head (e : Bytes × JVal) (hp : PreOk e.1) : ∃ x t, eventEnc e = x :: t ∧ x ≤ 126 := by
  unfold eventEnc
  rw [dataPrefix]
  by_cases hpre : e.1 = []
  · simp only [hpre, ↓reduceIte, List.nil_append, List.cons_append]
    exact ⟨100, _, rfl, by omega⟩
  · obtain ⟨x, p', hx⟩ : ∃ x p', e.1 = x :: p' := by
      cases h : e.1 with
      | nil => exact absurd h hpre
      | cons x p' => exact ⟨x, p', rfl⟩
    have := List.all_eq_true.mp hp.1 x (by rw [hx]; simp)
    rw [hx]
    simp only [List.cons_ne_nil, ↓reduceIte, List.cons_append]
    refine ⟨x, _, rfl, ?_⟩
    simp [isPrint] at this; omega

theorem eventLines_noLf (e : Bytes × JVal) (hp : PreOk e.1) (hn : e.2.NumsOk) : ∀ l ∈ eventLines e, 10 ∉ l := by
  intro l hl
  unfold eventLines at hl
  rw [dataPrefix] at hl
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with hl | rfl | rfl
  · split at hl
    · cases hl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      exact not_mem_of_all hp.1 (by decide)
  · intro hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | hm
    · omega
    · have := ser_ge e.2 hn 10 hm; omega
  · simp

/-- **Events in checked pieces are what `sseData` reads.** -/
theorem sseData_events (evs : List (Bytes × JVal)) (hpre : ∀ e ∈ evs, PreOk e.1)
    (hnum : ∀ e ∈ evs, e.2.NumsOk) :
    sseData (evs.flatMap eventEnc) = some (evs.map fun e => ser e.2) := by
  have hbytes : ∀ x ∈ evs.flatMap eventEnc, x = 10 ∨ 32 ≤ x := by
    intro x hx
    simp only [List.mem_flatMap] at hx
    obtain ⟨e, he, hx⟩ := hx
    exact eventEnc_bytes e (hpre e he) (hnum e he) x hx
  have h13 : 13 ∉ evs.flatMap eventEnc := fun hm => by have := hbytes 13 hm; omega
  have hbom : (evs.flatMap eventEnc).take 3 ≠ [239, 187, 191] := by
    cases evs with
    | nil => simp
    | cons e evs =>
      obtain ⟨x, t, hxt, hx⟩ := eventEnc_head e (hpre e (by simp))
      rw [List.flatMap_cons, hxt]
      intro h
      simp only [List.cons_append, List.take_succ_cons, List.cons.injEq] at h
      omega
  have hlines : ∀ l ∈ evs.flatMap eventLines, 10 ∉ l := by
    intro l hl
    simp only [List.mem_flatMap] at hl
    obtain ⟨e, he, hl⟩ := hl
    exact eventLines_noLf e (hpre e he) (hnum e he) l hl
  unfold sseData
  rw [iteF' (by simp [h13, hbom])]
  rw [events_lines, lfLines_lines _ hlines _ (by have := length_le_flatMap_lines (evs.flatMap eventLines); omega)]
  exact sseGo_events evs hpre

/-- The array of a list of values. -/
def toJList (vs : List JVal) : JList := vs.foldr .cons .nil

theorem mapM_readJson_ser (vs : List JVal) (h : ∀ v ∈ vs, v.NumsOk) : (vs.map ser).mapM readJson = some vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp [List.mapM_cons, readJson_ser v (h v (by simp)), ih (fun v' hm => h v' (by simp [hm]))]

/-- **The view of a checked event stream is the array of its events' values.** -/
theorem responseView_events (evs : List (Bytes × JVal)) (hpre : ∀ e ∈ evs, PreOk e.1)
    (hnum : ∀ e ∈ evs, e.2.NumsOk) :
    responseView .eventStream (evs.flatMap eventEnc) = some (.arr (toJList (evs.map (·.2)))) := by
  have hm := mapM_readJson_ser (evs.map (·.2)) (by
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨e, he, rfl⟩ := hv
    exact hnum e he)
  rw [List.map_map] at hm
  simp only [responseView, sseData_events evs hpre hnum, Option.bind_some]
  have he : (evs.map fun e => ser e.2) = evs.map (ser ∘ fun e => e.2) := rfl
  rw [he, hm]
  rfl

end PanZk.WitnessedCall

#assert_std_axioms PanZk.WitnessedCall.readResponse_chunked PanZk.WitnessedCall.sseData_events
  PanZk.WitnessedCall.responseView_events PanZk.WitnessedCall.dechunk_chunks
