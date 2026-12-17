import PanZk.WitnessedCall.LayoutC
import PanZk.WitnessedCall.RequestRegions
import Dsig.Tactics.StdAxioms

/-! # The compiled request layout computes `esc`, `requestPieces` and `layoutBlocks`

`PanZk.WitnessedCall.LayoutC` is the scalar code `dregg-toolcall` links (`lean-c-link`): three exports
over a word input `tl_word` and an output `tl_push` reached through tokens. Here the operations act on
a list (`instModel`): word `i` of the input is `UInt64.ofNat` of entry `i` of a list of naturals `L`
(zero past its end), and a push appends. The encodings below are the ones in `LayoutC`'s module doc,
written as functions of the Lean values (`encStr`, `encHeader`, `encSkel`, `encTemplate`, `encPiece`,
`encPieces`), so each theorem is about every template and every piece list:

* `esc_eq`: on `encStr s` of a byte string, `tl_esc`'s body pushes `esc s`.
* `pieces_eq`: on `encTemplate …` of any template, `tl_pieces`'s body pushes `encPieces` of
  `requestPieces …`.
* `layout_eq`: on `encPieces views ps` of any pieces, `tl_layout`'s body pushes the words of
  `layoutBlocks views ps`, block after block.
* `layout_of_pieces`: `tl_layout` run on the words `tl_pieces` pushed (from the empty output) pushes
  the words of `layoutBlocks` of `requestPieces`: what a caller running the two in turn gets.

Each loop of `LayoutC` is a structural recursion here over the list it reads (`At L P M`: the words
`M` stand in `L` from position `P`), its position and counter `UInt64`s tracked by their `toNat`.
Every value the code compares, divides or uses as a position is below `2 ^ 64` because it is a length
in the input or a position in the request; words that are only copied (hole and credential indices,
run lengths) may be any natural, as `UInt64.ofNat` commutes with `+` and `*`. The literal rows are the
cells `c < (N + 15) / 16` whose mask is not zero, and these are `litBlocks`' cells: the cells of the
strictly increasing literal positions (`litBytes_sorted`), deduplicated (`cells_eq`). -/

namespace PanZk.WitnessedCall.LayoutCSound
open PanZk.WitnessedCall PanZk.WitnessedCall.Text PanZk.WitnessedCall.LayoutC

set_option autoImplicit false

/-- The model's output token: the words pushed so far. -/
abbrev Out (_ : List Nat) : Type := List UInt64

/-- The model: the input is the list `L` (zero past its end), a push appends. -/
instance instModel (L : List Nat) : Ops (Out L) :=
  ⟨fun i => UInt64.ofNat (L.getD i.toNat 0), fun t w => t ++ [w]⟩

/-- A string: its length, then one byte a word. -/
def encStr (s : Bytes) : List Nat := s.length :: s
/-- A header: its name, then `0` and the shown value, or `1`, the credential's index and length. -/
def encHeader (credLens : Nat → Nat) : Bytes × HeaderValue → List Nat
  | (n, .shown v) => encStr n ++ 0 :: encStr v
  | (n, .credential i) => encStr n ++ [1, i, credLens i]
/-- A hole's view: `0` and the shown value, `1` and the run's length, or `2`, the length and the four
commitment words. -/
def encView (views : Nat → HoleView) (bodyLens : Nat → Nat) (i : Nat) : List Nat :=
  match views i with
  | .shown v => 0 :: encStr v
  | .hidden => [1, bodyLens i]
  | .committed c => [2, bodyLens i] ++ (leWords4 c).map (·.toNat)
/-- A skeleton piece: `0` and a literal string, or `1`, the hole's index and its view. -/
def encSkel (views : Nat → HoleView) (bodyLens : Nat → Nat) : Piece → List Nat
  | .lit s => 0 :: encStr s
  | .hole i => 1 :: i :: encView views bodyLens i
/-- The encoded template `tl_pieces` reads. -/
def encTemplate (method target host : Bytes) (headers : List (Bytes × HeaderValue)) (skel : List Piece)
    (views : Nat → HoleView) (bodyLens credLens : Nat → Nat) : List Nat :=
  encStr method ++ encStr target ++ encStr host ++ headers.length :: headers.flatMap (encHeader credLens) ++
    skel.length :: skel.flatMap (encSkel views bodyLens)
/-- A piece of a request: a literal, a body run with its kind and commitment words, a credential run. -/
def encPiece (views : Nat → HoleView) : RPiece → List Nat
  | .lit s => 0 :: encStr s
  | .body i l => [1, i, l, kindOf views i] ++ (commitOf views i).map (·.toNat)
  | .cred i l => [2, i, l]
/-- The encoded pieces `tl_pieces` writes and `tl_layout` reads. -/
def encPieces (views : Nat → HoleView) (ps : List RPiece) : List Nat := ps.length :: ps.flatMap (encPiece views)

theorem ascii_colon : ascii ": " = [58, 32] := by decide +kernel

/-- Positions and lengths: `toNat` of sums that stay below `2 ^ 64`, by `omega` over the context. -/
macro "lcpos" : tactic => `(tactic| first | omega | (simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat,
  UInt64.toNat_ofNat', List.length_append, List.length_cons, List.length_nil, ascii_colon] <;> omega))

/-- A numeral is `UInt64.ofNat` of it. -/
theorem ofNat_lit (n : Nat) : UInt64.ofNat (no_index (OfNat.ofNat n)) = (OfNat.ofNat n : UInt64) := rfl

section model
variable {L : List Nat}

@[simp] theorem rd_def (w : UInt64) : rd (Out L) w = UInt64.ofNat (L.getD w.toNat 0) := rfl
@[simp] theorem push_def (t : Out L) (w : UInt64) :
    push t w = t ++ [w] := rfl

/-- The words `M` stand in the input from position `p`. -/
def At (L : List Nat) (p : Nat) (M : List Nat) : Prop := ∃ r, L.drop p = M ++ r ∧ p ≤ L.length

theorem At.bound {p : Nat} {M : List Nat} (h : At L p M) : p + M.length ≤ L.length := by
  obtain ⟨r, hr, hp⟩ := h
  have := congrArg List.length hr
  simp at this; omega

theorem At.dropN {p : Nat} {M : List Nat} (h : At L p M) (k : Nat) (hk : k ≤ M.length) :
    At L (p + k) (M.drop k) := by
  have hb := h.bound
  obtain ⟨r, hr, hp⟩ := h
  refine ⟨r, ?_, by omega⟩
  rw [← List.drop_drop, hr, List.drop_append_of_le_length hk]

theorem At.app {p : Nat} {A B : List Nat} (h : At L p (A ++ B)) : At L (p + A.length) B := by
  simpa using h.dropN A.length (by simp)

theorem At.pre {p : Nat} {A B : List Nat} (h : At L p (A ++ B)) : At L p A := by
  obtain ⟨r, hr, hp⟩ := h
  exact ⟨B ++ r, by simp [hr], hp⟩

theorem At.cons {p x : Nat} {M : List Nat} (h : At L p (x :: M)) : At L (p + 1) M :=
  h.app (A := [x])

theorem At.getD {p : Nat} {M : List Nat} (h : At L p M) (k : Nat) (hk : k < M.length) :
    L.getD (p + k) 0 = M.getD k 0 := by
  obtain ⟨r, hr, _⟩ := h.dropN k (by omega)
  have e : M.drop k = M[k] :: M.drop (k + 1) := List.drop_eq_getElem_cons hk
  rw [e] at hr
  have := congrArg (fun l => l[0]?) hr
  simp only [List.getElem?_drop, List.cons_append, List.getElem?_cons_zero, Nat.add_zero] at this
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, this]

/-- Reading word `k` of `M`. -/
theorem rdAt {p : Nat} {M : List Nat} (h : At L p M) (k : Nat)
    (hk : k < M.length) (w : UInt64) (hw : w.toNat = p + k) :
    rd (Out L) w = UInt64.ofNat (M.getD k 0) := by
  rw [rd_def, hw, h.getD k hk]

theorem tn_add {a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B) (h : A + B < 2 ^ 64) :
    (a + b).toNat = A + B := by
  rw [UInt64.toNat_add, ha, hb]; exact Nat.mod_eq_of_lt h

theorem tn_ofNat {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by
  simp; omega

theorem tn_lit (n : Nat) (h : n < 2 ^ 64) : (no_index (OfNat.ofNat n : UInt64)).toNat = n := tn_ofNat h

theorem tn_sub1 {n : UInt64} {N : Nat} (h : n.toNat = N + 1) : (n - 1).toNat = N := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp; omega

theorem ne0 {n : UInt64} {N : Nat} (h : n.toNat = N + 1) : ¬ n = 0 := by
  intro e; subst e; simp at h

theorem eq_of_tn {a : UInt64} {A : Nat} (h : a.toNat = A) (hA : A < 2 ^ 64) : a = UInt64.ofNat A := by
  apply UInt64.toNat_inj.1; rw [h, tn_ofNat hA]

/-! ## Copying -/

theorem copy_eq (hL : L.length < 2 ^ 64) :
    ∀ (s : List Nat) (n p : UInt64) (P : Nat) (t : Out L), n.toNat = s.length → p.toNat = P → At L P s →
      copy (T := Out L) n p t = t ++ s.map UInt64.ofNat
  | [], n, p, P, t, hn, hp, h => by
    have : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [copy.eq_1, dite_eq_left this]; simp
  | x :: s, n, p, P, t, hn, hp, h => by
    have hb := h.bound
    simp only [List.length_cons] at hn hb
    rw [copy.eq_1, dite_eq_right (ne0 hn)]
    rw [copy_eq hL s _ _ (P + 1) _ (tn_sub1 hn) (tn_add hp (tn_lit 1 (by decide)) (by omega)) h.cons]
    rw [rdAt h 0 (by simp) p (by omega)]
    simp

/-! ## Escaping -/

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a = UInt64.ofNat b ↔ a = b := by
  constructor
  · intro e; have := congrArg UInt64.toNat e; rwa [tn_ofNat ha, tn_ofNat hb] at this
  · rintro rfl; rfl

theorem ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    UInt64.ofNat a < UInt64.ofNat b ↔ a < b := UInt64.ofNat_lt_iff_lt ha hb

theorem hexD_eq (n : Nat) (h : n < 16) : hexD (UInt64.ofNat n) = UInt64.ofNat (hexDigit n) := by
  unfold hexD hexDigit
  have e := ofNat_lt_iff (a := n) (b := 10) (by omega) (by omega)
  simp only [show (10 : UInt64) = UInt64.ofNat 10 from rfl, e]
  split <;> simp

theorem pushEscByte_eq (t : Out L) (b : Nat) (hb : b < 256) :
    pushEscByte (T := Out L) t (UInt64.ofNat b) = t ++ (escByte b).map UInt64.ofNat := by
  have e : ∀ c : Nat, c < 256 → (UInt64.ofNat b = (no_index (OfNat.ofNat c : UInt64)) ↔ b = c) :=
    fun c hc => ofNat_eq_iff (by omega) (by omega)
  unfold pushEscByte escByte
  have e32 := ofNat_lt_iff (a := b) (b := 32) (by omega) (by omega)
  simp only [e 34 (by omega), e 92 (by omega), e 8 (by omega), e 9 (by omega), e 10 (by omega),
    e 12 (by omega), e 13 (by omega), show (32 : UInt64) = UInt64.ofNat 32 from rfl, e32]
  have h16 : UInt64.ofNat b / 16 = UInt64.ofNat (b / 16) := by
    rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, UInt64.ofNat_div (by omega) (by omega)]
  have h16' : UInt64.ofNat b % 16 = UInt64.ofNat (b % 16) := by
    rw [show (16 : UInt64) = UInt64.ofNat 16 from rfl, UInt64.ofNat_mod (by omega) (by omega)]
  rw [h16, h16', hexD_eq _ (by omega), hexD_eq _ (by omega)]
  repeat' split
  all_goals simp_all

/-- The length of `escByte b`, as `escLenByte` gives it. -/
theorem escLenByte_eq (b : Nat) (hb : b < 256) :
    escLenByte (UInt64.ofNat b) = UInt64.ofNat (escByte b).length := by
  have e : ∀ c : Nat, c < 256 → (UInt64.ofNat b = (no_index (OfNat.ofNat c : UInt64)) ↔ b = c) :=
    fun c hc => ofNat_eq_iff (by omega) (by omega)
  unfold escLenByte escByte
  have e32 := ofNat_lt_iff (a := b) (b := 32) (by omega) (by omega)
  simp only [e 34 (by omega), e 92 (by omega), e 8 (by omega), e 9 (by omega), e 10 (by omega),
    e 12 (by omega), e 13 (by omega), show (32 : UInt64) = UInt64.ofNat 32 from rfl, e32]
  repeat' split
  all_goals simp_all

theorem pushEsc_eq (hL : L.length < 2 ^ 64) :
    ∀ (s : List Nat) (n p : UInt64) (P : Nat) (t : Out L), ByteRange s → n.toNat = s.length →
      p.toNat = P → At L P s →
      pushEsc (T := Out L) n p t = t ++ (esc s).map UInt64.ofNat
  | [], n, p, P, t, _, hn, hp, h => by
    have : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [pushEsc.eq_1, dite_eq_left this]; simp
  | x :: s, n, p, P, t, hs, hn, hp, h => by
    have hb := h.bound
    simp only [List.length_cons] at hn hb
    rw [pushEsc.eq_1, dite_eq_right (ne0 hn)]
    rw [pushEsc_eq hL s _ _ (P + 1) _ (fun b hb => hs b (List.mem_cons_of_mem _ hb)) (tn_sub1 hn)
      (tn_add hp (tn_lit 1 (by decide)) (by omega)) h.cons]
    rw [rdAt h 0 (by simp) p (by omega)]
    simp only [List.getD_cons_zero]
    rw [pushEscByte_eq _ x (hs x List.mem_cons_self)]
    simp

theorem escLen_eq (hL : L.length < 2 ^ 64) :
    ∀ (s : List Nat) (n p acc : UInt64) (P : Nat), ByteRange s → n.toNat = s.length →
      p.toNat = P → At L P s →
      escLen (Out L) n p acc = acc + UInt64.ofNat (esc s).length
  | [], n, p, acc, P, _, hn, hp, h => by
    have : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [escLen.eq_1, dite_eq_left this]; simp
  | x :: s, n, p, acc, P, hs, hn, hp, h => by
    have hb := h.bound
    simp only [List.length_cons] at hn hb
    rw [escLen.eq_1, dite_eq_right (ne0 hn)]
    rw [escLen_eq hL s _ _ _ (P + 1) (fun b hb => hs b (List.mem_cons_of_mem _ hb)) (tn_sub1 hn)
      (tn_add hp (tn_lit 1 (by decide)) (by omega)) h.cons]
    rw [rdAt h 0 (by simp) p (by omega)]
    simp only [List.getD_cons_zero]
    rw [escLenByte_eq x (hs x List.mem_cons_self)]
    simp [UInt64.add_assoc]


/-! ## Decimal digits -/

theorem digitChar_toNat (d : Nat) (h : d < 10) : (Nat.digitChar d).toNat = 48 + d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem decimal_eq (n : Nat) :
    decimal n = if n < 10 then [48 + n] else decimal (n / 10) ++ [48 + n % 10] := by
  unfold decimal
  rw [Nat.toDigits_eq_ite (by decide)]
  split
  · simp [digitChar_toNat n (by omega)]
  · simp [digitChar_toNat (n % 10) (by omega)]

theorem ofNat_div10 (n : Nat) (h : n < 2 ^ 64) : UInt64.ofNat n / 10 = UInt64.ofNat (n / 10) := by
  rw [show (10 : UInt64) = UInt64.ofNat 10 from rfl, UInt64.ofNat_div h (by omega)]

theorem ofNat_mod10 (n : Nat) (h : n < 2 ^ 64) : UInt64.ofNat n % 10 = UInt64.ofNat (n % 10) := by
  rw [show (10 : UInt64) = UInt64.ofNat 10 from rfl, UInt64.ofNat_mod h (by omega)]

theorem ofNat_lt10 (n : Nat) (h : n < 2 ^ 64) : UInt64.ofNat n < 10 ↔ n < 10 :=
  ofNat_lt_iff (b := 10) h (by omega)

theorem pushDec_eq (n : Nat) (hn : n < 2 ^ 64) (t : Out L) :
    pushDec (T := Out L) (UInt64.ofNat n) t = t ++ (decimal n).map UInt64.ofNat := by
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    rw [pushDec.eq_1, decimal_eq n]
    by_cases h : n < 10
    · rw [dite_eq_left ((ofNat_lt10 n hn).2 h), ite_eq_left h]; simp
    · rw [dite_eq_right (fun e => h ((ofNat_lt10 n hn).1 e)), ite_eq_right h, ofNat_div10 n hn,
        ofNat_mod10 n hn, ih (n / 10) (by omega) (by omega)]
      simp

theorem decLen_eq (n : Nat) (hn : n < 2 ^ 64) :
    decLen (UInt64.ofNat n) = UInt64.ofNat (decimal n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [decLen.eq_1, decimal_eq n]
    by_cases h : n < 10
    · rw [dite_eq_left ((ofNat_lt10 n hn).2 h), ite_eq_left h]; rfl
    · rw [dite_eq_right (fun e => h ((ofNat_lt10 n hn).1 e)), ite_eq_right h, ofNat_div10 n hn,
        ih (n / 10) (by omega) (by omega)]
      simp


/-! ## Headers -/

theorem hdrNext_eq (hL : L.length < 2 ^ 64) (credLens : Nat → Nat) (hd : Bytes × HeaderValue)
    (p : UInt64) (P : Nat) (hp : p.toNat = P) (h : At L P (encHeader credLens hd)) :
    (hdrNext (Out L) p).toNat = P + (encHeader credLens hd).length := by
  have hb := h.bound
  obtain ⟨nm, v⟩ := hd
  cases v with
  | shown v =>
    simp only [encHeader, encStr, List.cons_append, List.length_cons, List.length_append] at h hb ⊢
    have h1 := h.cons.app
    have r0 : rd (Out L) p = UInt64.ofNat nm.length := rdAt h 0 (by simp) p (by omega)
    have r1 : rd (Out L) (p + 1 + UInt64.ofNat nm.length) = 0 :=
      rdAt h1 0 (by simp) _ (by simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', hp]; omega)
    have r2 : rd (Out L) (p + 1 + UInt64.ofNat nm.length + 1) = UInt64.ofNat v.length :=
      rdAt h1 1 (by simp) _ (by simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', hp]; omega)
    unfold hdrNext
    simp only [r0, r1, r2, ite_true]
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', hp]; omega
  | credential i =>
    simp only [encHeader, encStr, List.cons_append, List.length_cons, List.length_append] at h hb ⊢
    have h1 := h.cons.app
    have r0 : rd (Out L) p = UInt64.ofNat nm.length := rdAt h 0 (by simp) p (by omega)
    have r1 : rd (Out L) (p + 1 + UInt64.ofNat nm.length) = 1 :=
      rdAt h1 0 (by simp) _ (by simp only [UInt64.toNat_add, UInt64.toNat_ofNat, UInt64.toNat_ofNat', hp]; omega)
    unfold hdrNext
    simp only [r0, r1]
    rw [ite_eq_right (by decide)]
    lcpos


theorem hdrEnd_eq (hL : L.length < 2 ^ 64) (credLens : Nat → Nat) :
    ∀ (hs : List (Bytes × HeaderValue)) (n p : UInt64) (P : Nat), n.toNat = hs.length → p.toNat = P →
      At L P (hs.flatMap (encHeader credLens)) →
      (hdrEnd (Out L) n p).toNat = P + (hs.flatMap (encHeader credLens)).length
  | [], n, p, P, hn, hp, _ => by
    have : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [hdrEnd.eq_1, dite_eq_left this]; simpa using hp
  | hd :: hs, n, p, P, hn, hp, h => by
    simp only [List.flatMap_cons, List.length_cons, List.length_append] at h hn ⊢
    rw [hdrEnd.eq_1, dite_eq_right (ne0 hn),
      hdrEnd_eq hL credLens hs _ _ _ (tn_sub1 hn) (hdrNext_eq hL credLens hd p P hp h.pre) h.app]
    omega

theorem hdrCount_eq (hL : L.length < 2 ^ 64) (credLens : Nat → Nat) :
    ∀ (hs : List (Bytes × HeaderValue)) (n p acc : UInt64) (P : Nat), n.toNat = hs.length → p.toNat = P →
      At L P (hs.flatMap (encHeader credLens)) →
      hdrCount (Out L) n p acc = acc + UInt64.ofNat (headerPieces credLens hs).length
  | [], n, p, acc, P, hn, hp, _ => by
    have : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [hdrCount.eq_1, dite_eq_left this]; simp [headerPieces]
  | hd :: hs, n, p, acc, P, hn, hp, h => by
    simp only [List.flatMap_cons, List.length_cons] at h hn
    have hb := h.bound
    rw [hdrCount.eq_1, dite_eq_right (ne0 hn),
      hdrCount_eq hL credLens hs _ _ _ _ (tn_sub1 hn) (hdrNext_eq hL credLens hd p P hp h.pre) h.app]
    have h0 := h.pre
    obtain ⟨nm, v⟩ := hd
    cases v with
    | shown v =>
      simp only [encHeader, encStr, List.cons_append, List.length_cons, List.length_append] at h0 hb
      have r0 : rd (Out L) p = UInt64.ofNat nm.length := rdAt h0 0 (by simp) p (by omega)
      have r1 : rd (Out L) (p + 1 + UInt64.ofNat nm.length) = 0 :=
        rdAt h0.cons.app 0 (by simp) _ (by lcpos)
      simp only [r0, r1, ite_true, headerPieces, List.length_cons, UInt64.ofNat_add, ofNat_lit]
      ac_rfl
    | credential i =>
      simp only [encHeader, encStr, List.cons_append, List.length_cons, List.length_append] at h0 hb
      have r0 : rd (Out L) p = UInt64.ofNat nm.length := rdAt h0 0 (by simp) p (by omega)
      have r1 : rd (Out L) (p + 1 + UInt64.ofNat nm.length) = 1 :=
        rdAt h0.cons.app 0 (by simp) _ (by lcpos)
      simp only [r0, r1, headerPieces, List.length_cons]
      rw [ite_eq_right (by decide)]
      simp only [UInt64.ofNat_add, ofNat_lit]
      ac_rfl

theorem pushHeaders_eq (hL : L.length < 2 ^ 64) (views : Nat → HoleView) (credLens : Nat → Nat) :
    ∀ (hs : List (Bytes × HeaderValue)) (n p : UInt64) (P : Nat) (t : Out L), n.toNat = hs.length →
      p.toNat = P → At L P (hs.flatMap (encHeader credLens)) →
      pushHeaders (T := Out L) n p t =
        t ++ ((headerPieces credLens hs).flatMap (encPiece views)).map UInt64.ofNat
  | [], n, p, P, t, hn, hp, _ => by
    have : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [pushHeaders.eq_1, dite_eq_left this]; simp [headerPieces]
  | hd :: hs, n, p, P, t, hn, hp, h => by
    simp only [List.flatMap_cons, List.length_cons] at h hn
    have hb := h.bound
    rw [pushHeaders.eq_1, dite_eq_right (ne0 hn)]
    dsimp only
    rw [pushHeaders_eq hL views credLens hs _ _ _ _ (tn_sub1 hn) (hdrNext_eq hL credLens hd p P hp h.pre) h.app]
    have h0 := h.pre
    obtain ⟨nm, v⟩ := hd
    cases v with
    | shown v =>
      simp only [encHeader, encStr, List.cons_append, List.length_cons, List.length_append] at h0 hb
      have h1 := h0.cons.app
      have r0 : rd (Out L) p = UInt64.ofNat nm.length := rdAt h0 0 (by simp) p (by omega)
      have r1 : rd (Out L) (p + 1 + UInt64.ofNat nm.length) = 0 :=
        rdAt h1 0 (by simp) _ (by lcpos)
      have r2 : rd (Out L) (p + 1 + UInt64.ofNat nm.length + 1) = UInt64.ofNat v.length :=
        rdAt h1 1 (by simp) _ (by lcpos)
      simp only [r0, r1, r2, ite_true]
      rw [copy_eq hL nm _ (p + 1) (P + 1) _ (by lcpos) (by lcpos) h0.cons.pre,
        copy_eq hL v _ _ (P + 1 + nm.length + 2) _ (by lcpos) (by lcpos) h1.cons.cons]
      have w : UInt64.ofNat nm.length + 2 + UInt64.ofNat v.length + 2 =
          UInt64.ofNat (nm ++ ascii ": " ++ v ++ [13, 10]).length := by
        simp [UInt64.ofNat_add, ascii_colon]; ac_rfl
      simp only [headerPieces, List.flatMap_cons, encPiece, encStr, List.map_cons, List.map_append,
        List.cons_append]
      rw [← w]
      simp [ascii_colon, ofNat_lit]
    | credential i =>
      simp only [encHeader, encStr, List.cons_append, List.length_cons, List.length_append] at h0 hb
      have h1 := h0.cons.app
      have r0 : rd (Out L) p = UInt64.ofNat nm.length := rdAt h0 0 (by simp) p (by omega)
      have r1 : rd (Out L) (p + 1 + UInt64.ofNat nm.length) = 1 :=
        rdAt h1 0 (by simp) _ (by lcpos)
      have r2 : rd (Out L) (p + 1 + UInt64.ofNat nm.length + 1) = UInt64.ofNat i :=
        rdAt h1 1 (by simp) _ (by lcpos)
      have r3 : rd (Out L) (p + 1 + UInt64.ofNat nm.length + 2) = UInt64.ofNat (credLens i) :=
        rdAt h1 2 (by simp) _ (by lcpos)
      simp only [r0, r1, r2, r3]
      rw [ite_eq_right (by decide)]
      rw [copy_eq hL nm _ (p + 1) (P + 1) _ (by lcpos) (by lcpos) h0.cons.pre]
      have w : UInt64.ofNat nm.length + 2 = UInt64.ofNat (nm ++ ascii ": ").length := by
        simp [UInt64.ofNat_add, ascii_colon]
      simp only [headerPieces, List.flatMap_cons, encPiece, encStr, List.map_cons, List.map_append,
        List.cons_append]
      rw [← w]
      simp [ascii_colon, ofNat_lit]


/-! ## The body skeleton -/

/-- The piece a skeleton piece becomes in `bodyPieces`. -/
def pieceOf (views : Nat → HoleView) (lens : Nat → Nat) : Piece → RPiece
  | .lit s => .lit s
  | .hole i => holePiece views lens i

omit L in
theorem bodyPieces_cons (views : Nat → HoleView) (lens : Nat → Nat) (q : Piece) (qs : List Piece) :
    bodyPieces views lens (q :: qs) = pieceOf views lens q :: bodyPieces views lens qs := by
  cases q <;> rfl

omit L in
theorem bodyPieces_length (views : Nat → HoleView) (lens : Nat → Nat) :
    ∀ qs : List Piece, (bodyPieces views lens qs).length = qs.length
  | [] => rfl
  | q :: qs => by rw [bodyPieces_cons, List.length_cons, List.length_cons, bodyPieces_length views lens qs]

omit L in
theorem leWords4_length (c : Bytes) : ((leWords4 c).map (·.toNat)).length = 4 := by simp [leWords4]

omit L in
theorem words4 (c : Bytes) : ∃ a b d e : Nat, (leWords4 c).map (·.toNat) = [a, b, d, e] := by
  have h := leWords4_length c
  generalize (leWords4 c).map (·.toNat) = l at h ⊢
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, d, e, rfl⟩

theorem u10 : ((1 : UInt64) = 0) ↔ False := by decide
theorem u20 : ((2 : UInt64) = 0) ↔ False := by decide
theorem u21 : ((2 : UInt64) = 1) ↔ False := by decide

theorem skelNext_eq (hL : L.length < 2 ^ 64) (views : Nat → HoleView) (bodyLens : Nat → Nat) (q : Piece)
    (p : UInt64) (P : Nat) (hp : p.toNat = P) (h : At L P (encSkel views bodyLens q)) :
    (skelNext (Out L) p).toNat = P + (encSkel views bodyLens q).length := by
  have hb := h.bound
  cases q with
  | lit s =>
    simp only [encSkel, encStr, List.length_cons] at h hb ⊢
    have r0 : rd (Out L) p = 0 := rdAt h 0 (by simp) p (by omega)
    have r1 : rd (Out L) (p + 1) = UInt64.ofNat s.length := rdAt h 1 (by simp) _ (by lcpos)
    unfold skelNext
    simp only [r0, r1, ↓reduceIte]
    lcpos
  | hole i =>
    have r0 : rd (Out L) p = 1 := rdAt h 0 (by simp [encSkel]) p (by omega)
    cases hvi : views i with
    | shown v =>
      simp only [encSkel, encView, hvi, encStr, List.length_cons] at h hb ⊢
      have r2 : rd (Out L) (p + 2) = 0 := rdAt h 2 (by simp) _ (by lcpos)
      have r3 : rd (Out L) (p + 3) = UInt64.ofNat v.length := rdAt h 3 (by simp) _ (by lcpos)
      unfold skelNext
      simp only [r0, r2, r3, u10, ↓reduceIte]
      lcpos
    | hidden =>
      simp only [encSkel, encView, hvi, List.length_cons] at h hb ⊢
      have r2 : rd (Out L) (p + 2) = 1 := rdAt h 2 (by simp) _ (by lcpos)
      unfold skelNext
      simp only [r0, r2, u10, ↓reduceIte]
      lcpos
    | committed c =>
      obtain ⟨a, b, d, e, hw⟩ := words4 c
      simp only [encSkel, encView, hvi, hw, List.length_cons, List.cons_append, List.nil_append] at h hb ⊢
      have r2 : rd (Out L) (p + 2) = 2 := rdAt h 2 (by simp) _ (by lcpos)
      unfold skelNext
      simp only [r0, r2, u10, u20, u21, ↓reduceIte]
      lcpos

theorem skelLen_eq (hL : L.length < 2 ^ 64) (views : Nat → HoleView) (bodyLens : Nat → Nat)
    (hv : ∀ i v, views i = .shown v → ByteRange v) (q : Piece)
    (p : UInt64) (P : Nat) (hp : p.toNat = P) (h : At L P (encSkel views bodyLens q)) :
    skelLen (Out L) p = UInt64.ofNat (pieceOf views bodyLens q).len := by
  have hb := h.bound
  cases q with
  | lit s =>
    simp only [encSkel, encStr, List.length_cons] at h hb ⊢
    have r0 : rd (Out L) p = 0 := rdAt h 0 (by simp) p (by omega)
    have r1 : rd (Out L) (p + 1) = UInt64.ofNat s.length := rdAt h 1 (by simp) _ (by lcpos)
    unfold skelLen
    simp only [r0, r1, ↓reduceIte, pieceOf, RPiece.len]
  | hole i =>
    have r0 : rd (Out L) p = 1 := rdAt h 0 (by simp [encSkel]) p (by omega)
    cases hvi : views i with
    | shown v =>
      simp only [encSkel, encView, hvi, encStr, List.length_cons] at h hb ⊢
      have r2 : rd (Out L) (p + 2) = 0 := rdAt h 2 (by simp) _ (by lcpos)
      have r3 : rd (Out L) (p + 3) = UInt64.ofNat v.length := rdAt h 3 (by simp) _ (by lcpos)
      unfold skelLen
      simp only [r0, r2, r3, u10, ↓reduceIte, pieceOf, holePiece, hvi, RPiece.len]
      rw [escLen_eq hL v _ _ 0 (P + 4) (hv i v hvi) (by lcpos) (by lcpos)
        (by simpa using (h.dropN 4 (by simp)))]
      simp
    | hidden =>
      simp only [encSkel, encView, hvi, List.length_cons] at h hb ⊢
      have r2 : rd (Out L) (p + 2) = 1 := rdAt h 2 (by simp) _ (by lcpos)
      have r3 : rd (Out L) (p + 3) = UInt64.ofNat (bodyLens i) := rdAt h 3 (by simp) _ (by lcpos)
      unfold skelLen
      simp only [r0, r2, r3, u10, ↓reduceIte, pieceOf, holePiece, hvi, RPiece.len]
    | committed c =>
      obtain ⟨a, b, d, e, hw⟩ := words4 c
      simp only [encSkel, encView, hvi, hw, List.length_cons, List.cons_append, List.nil_append] at h hb ⊢
      have r2 : rd (Out L) (p + 2) = 2 := rdAt h 2 (by simp) _ (by lcpos)
      have r3 : rd (Out L) (p + 3) = UInt64.ofNat (bodyLens i) := rdAt h 3 (by simp) _ (by lcpos)
      unfold skelLen
      simp only [r0, r2, r3, u10, u20, ↓reduceIte, pieceOf, holePiece, hvi, RPiece.len]

theorem bodyLen_eq (hL : L.length < 2 ^ 64) (views : Nat → HoleView) (bodyLens : Nat → Nat)
    (hv : ∀ i v, views i = .shown v → ByteRange v) :
    ∀ (qs : List Piece) (n p acc : UInt64) (P : Nat), n.toNat = qs.length → p.toNat = P →
      At L P (qs.flatMap (encSkel views bodyLens)) →
      bodyLen (Out L) n p acc = acc + UInt64.ofNat (piecesLen (bodyPieces views bodyLens qs))
  | [], n, p, acc, P, hn, hp, _ => by
    have : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [bodyLen.eq_1, dite_eq_left this]; simp [bodyPieces, piecesLen]
  | q :: qs, n, p, acc, P, hn, hp, h => by
    simp only [List.flatMap_cons, List.length_cons] at h hn
    rw [bodyLen.eq_1, dite_eq_right (ne0 hn),
      bodyLen_eq hL views bodyLens hv qs _ _ _ _ (tn_sub1 hn)
        (skelNext_eq hL views bodyLens q p P hp h.pre) h.app,
      skelLen_eq hL views bodyLens hv q p P hp h.pre, bodyPieces_cons]
    simp only [piecesLen, List.map_cons, List.sum_cons, UInt64.ofNat_add]
    ac_rfl

theorem pushSkel_eq (hL : L.length < 2 ^ 64) (views : Nat → HoleView) (bodyLens : Nat → Nat)
    (hv : ∀ i v, views i = .shown v → ByteRange v) :
    ∀ (qs : List Piece) (n p : UInt64) (P : Nat) (t : Out L), n.toNat = qs.length → p.toNat = P →
      At L P (qs.flatMap (encSkel views bodyLens)) →
      pushSkel (T := Out L) n p t =
        t ++ ((bodyPieces views bodyLens qs).flatMap (encPiece views)).map UInt64.ofNat
  | [], n, p, P, t, hn, hp, _ => by
    have : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [pushSkel.eq_1, dite_eq_left this]; simp [bodyPieces]
  | q :: qs, n, p, P, t, hn, hp, h => by
    simp only [List.flatMap_cons, List.length_cons] at h hn
    rw [pushSkel.eq_1, dite_eq_right (ne0 hn)]
    dsimp only
    rw [pushSkel_eq hL views bodyLens hv qs _ _ _ _ (tn_sub1 hn)
        (skelNext_eq hL views bodyLens q p P hp h.pre) h.app, bodyPieces_cons, List.flatMap_cons,
      List.map_append, ← List.append_assoc]
    congr 1
    have h0 := h.pre
    have hb := h0.bound
    cases q with
    | lit s =>
      simp only [encSkel, encStr, List.length_cons] at h0 hb
      have r0 : rd (Out L) p = 0 := rdAt h0 0 (by simp) p (by omega)
      have r1 : rd (Out L) (p + 1) = UInt64.ofNat s.length := rdAt h0 1 (by simp) _ (by lcpos)
      simp only [r0, r1, ↓reduceIte]
      rw [copy_eq hL s _ _ (P + 2) _ (by lcpos) (by lcpos) (by simpa using h0.dropN 2 (by simp))]
      simp [pieceOf, encPiece, encStr, ofNat_lit]
    | hole i =>
      have r0 : rd (Out L) p = 1 := rdAt h0 0 (by simp [encSkel]) p (by omega)
      have r1 : rd (Out L) (p + 1) = UInt64.ofNat i :=
        rdAt h0 1 (by simp [encSkel]) _ (by simp only [encSkel, List.length_cons] at hb; lcpos)
      cases hvi : views i with
      | shown v =>
        simp only [encSkel, encView, hvi, encStr, List.length_cons] at h0 hb
        have r2 : rd (Out L) (p + 2) = 0 := rdAt h0 2 (by simp) _ (by lcpos)
        have r3 : rd (Out L) (p + 3) = UInt64.ofNat v.length := rdAt h0 3 (by simp) _ (by lcpos)
        have h4 : At L (P + 4) v := by simpa using h0.dropN 4 (by simp)
        simp only [r0, r2, r3, u10, ↓reduceIte]
        rw [escLen_eq hL v _ _ 0 (P + 4) (hv i v hvi) (by lcpos) (by lcpos) h4,
          pushEsc_eq hL v _ _ (P + 4) _ (hv i v hvi) (by lcpos) (by lcpos) h4]
        simp [pieceOf, holePiece, hvi, encPiece, encStr, ofNat_lit]
      | hidden =>
        simp only [encSkel, encView, hvi, List.length_cons] at h0 hb
        have r2 : rd (Out L) (p + 2) = 1 := rdAt h0 2 (by simp) _ (by lcpos)
        have r3 : rd (Out L) (p + 3) = UInt64.ofNat (bodyLens i) := rdAt h0 3 (by simp) _ (by lcpos)
        simp only [r0, r1, r2, r3, u10, ↓reduceIte]
        simp [pieceOf, holePiece, hvi, encPiece, kindOf, commitOf, ofNat_lit]
      | committed c =>
        obtain ⟨a, b, d, e, hw⟩ := words4 c
        simp only [encSkel, encView, hvi, hw, List.length_cons, List.cons_append, List.nil_append] at h0 hb
        have r2 : rd (Out L) (p + 2) = 2 := rdAt h0 2 (by simp) _ (by lcpos)
        have r3 : rd (Out L) (p + 3) = UInt64.ofNat (bodyLens i) := rdAt h0 3 (by simp) _ (by lcpos)
        have r4 : rd (Out L) (p + 4) = UInt64.ofNat a := rdAt h0 4 (by simp) _ (by lcpos)
        have r5 : rd (Out L) (p + 5) = UInt64.ofNat b := rdAt h0 5 (by simp) _ (by lcpos)
        have r6 : rd (Out L) (p + 6) = UInt64.ofNat d := rdAt h0 6 (by simp) _ (by lcpos)
        have r7 : rd (Out L) (p + 7) = UInt64.ofNat e := rdAt h0 7 (by simp) _ (by lcpos)
        simp only [r0, r1, r2, r3, r4, r5, r6, r7, u10, u20, u21, ↓reduceIte]
        simp [pieceOf, holePiece, hvi, encPiece, kindOf, commitOf, hw, ofNat_lit]


/-! ## The pieces of a request -/

theorem ascii_http : ascii " HTTP/1.1" = [32, 72, 84, 84, 80, 47, 49, 46, 49] := by decide +kernel
theorem ascii_host : ascii "Host" = [72, 111, 115, 116] := by decide +kernel
theorem ascii_cl : ascii "Content-Length" =
    [67, 111, 110, 116, 101, 110, 116, 45, 76, 101, 110, 103, 116, 104] := by decide +kernel

theorem pushHttpHost_eq (t : Out L) :
    pushHttpHost t = t ++ (ascii " HTTP/1.1" ++ [13, 10] ++ ascii "Host" ++ ascii ": ").map UInt64.ofNat := by
  simp [pushHttpHost, ascii_http, ascii_host, ascii_colon, ofNat_lit]

theorem pushContentLength_eq (t : Out L) :
    pushContentLength t = t ++ (ascii "Content-Length" ++ ascii ": ").map UInt64.ofNat := by
  simp [pushContentLength, ascii_cl, ascii_colon, ofNat_lit]

omit L in
theorem length_le_flatMap {α : Type} (f : α → List Nat) (hf : ∀ x, 1 ≤ (f x).length) :
    ∀ l : List α, l.length ≤ (l.flatMap f).length
  | [] => by simp
  | x :: l => by
    have := length_le_flatMap f hf l; have := hf x
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem At.mv {p q : Nat} {M : List Nat} (h : At L p M) (e : p = q) : At L q M := e ▸ h

theorem pieces_at (method target host : Bytes) (headers : List (Bytes × HeaderValue)) (skel : List Piece)
    (views : Nat → HoleView) (bodyLens credLens : Nat → Nat)
    (hv : ∀ i v, views i = .shown v → ByteRange v) (hL : L.length < 2 ^ 64)
    (hbody : piecesLen (bodyPieces views bodyLens skel) < 2 ^ 64)
    (h : At L 0 (encTemplate method target host headers skel views bodyLens credLens)) (t : Out L) :
    pieces t = t ++ (encPieces views (requestPieces method target host headers skel views bodyLens credLens)).map
      UInt64.ofNat := by
  have hb := h.bound
  simp only [encTemplate, List.length_append, List.length_cons, encStr] at hb
  have hHl := length_le_flatMap (encHeader credLens) (fun x => by
    obtain ⟨n, v⟩ := x; cases v <;> simp [encHeader, encStr]) headers
  have hKl := length_le_flatMap (encSkel views bodyLens) (fun x => by cases x <;> simp [encSkel]) skel
  unfold encTemplate at h
  have hM : At L 0 (encStr method) := h.pre.pre.pre.pre
  have hT : At L (1 + method.length) (encStr target) :=
    h.pre.pre.pre.app.mv (by simp [encStr]; omega)
  have hH : At L (1 + method.length + 1 + target.length) (encStr host) :=
    h.pre.pre.app.mv (by simp [encStr]; omega)
  have hHd : At L (1 + method.length + 1 + target.length + 1 + host.length)
      (headers.length :: headers.flatMap (encHeader credLens)) :=
    h.pre.app.mv (by simp [encStr]; omega)
  have hS : At L (1 + method.length + 1 + target.length + 1 + host.length + 1 +
      (headers.flatMap (encHeader credLens)).length) (skel.length :: skel.flatMap (encSkel views bodyLens)) :=
    h.app.mv (by simp [encStr]; omega)
  have hbS := hS.bound
  simp only [List.length_cons] at hbS
  have r0 : rd (Out L) 0 = UInt64.ofNat method.length := rdAt hM 0 (by simp [encStr]) 0 (by simp)
  have rT : rd (Out L) (1 + UInt64.ofNat method.length) = UInt64.ofNat target.length :=
    rdAt hT 0 (by simp [encStr]) _ (by lcpos)
  have rH : rd (Out L) (1 + UInt64.ofNat method.length + 1 + UInt64.ofNat target.length) =
      UInt64.ofNat host.length := rdAt hH 0 (by simp [encStr]) _ (by lcpos)
  have rHd : rd (Out L) (1 + UInt64.ofNat method.length + 1 + UInt64.ofNat target.length + 1 +
      UInt64.ofNat host.length) = UInt64.ofNat headers.length := rdAt hHd 0 (by simp) _ (by lcpos)
  have eS := hdrEnd_eq hL credLens headers (UInt64.ofNat headers.length)
    (1 + UInt64.ofNat method.length + 1 + UInt64.ofNat target.length + 1 + UInt64.ofNat host.length + 1)
    _ (by lcpos) (by lcpos) hHd.cons
  unfold pieces
  dsimp only
  simp only [r0, rT, rH, rHd]
  generalize hdrEnd (Out L) (UInt64.ofNat headers.length)
    (1 + UInt64.ofNat method.length + 1 + UInt64.ofNat target.length + 1 + UInt64.ofNat host.length + 1) = pS
    at eS ⊢
  have rS : rd (Out L) pS = UInt64.ofNat skel.length := rdAt hS 0 (by simp) _ (by omega)
  simp only [rS]
  rw [bodyLen_eq hL views bodyLens hv skel _ (pS + 1) 0 _ (by lcpos) (by lcpos) hS.cons,
    hdrCount_eq hL credLens headers _ _ 0 _ (by lcpos) (by lcpos) hHd.cons, UInt64.zero_add, UInt64.zero_add,
    decLen_eq _ hbody, pushSkel_eq hL views bodyLens hv skel _ (pS + 1) _ _ (by lcpos) (by lcpos) hS.cons,
    pushDec_eq _ hbody, pushContentLength_eq,
    pushHeaders_eq hL views credLens headers _ _ _ _ (by lcpos) (by lcpos) hHd.cons,
    copy_eq hL host _ _ (1 + method.length + 1 + target.length + 1) _ (by lcpos) (by lcpos) hH.cons,
    pushHttpHost_eq,
    copy_eq hL target _ _ (1 + method.length + 1) _ (by lcpos) (by lcpos) hT.cons,
    copy_eq hL method _ _ 1 _ (by lcpos) (by lcpos) hM.cons]
  have wC : 1 + UInt64.ofNat (headerPieces credLens headers).length + 1 + UInt64.ofNat skel.length =
      UInt64.ofNat (requestPieces method target host headers skel views bodyLens credLens).length := by
    simp only [requestPieces, List.length_append, List.length_cons, List.length_nil, bodyPieces_length,
      UInt64.ofNat_add, ofNat_lit]
    ac_rfl
  have eA : (method ++ [32] ++ target ++ ascii " HTTP/1.1" ++ [13, 10] ++ ascii "Host" ++ ascii ": " ++
      host ++ [13, 10]).length = method.length + 1 + target.length + 17 + host.length + 2 := by
    simp [ascii_http, ascii_host, ascii_colon]; omega
  have eB : (ascii "Content-Length" ++ ascii ": " ++ decimal (piecesLen (bodyPieces views bodyLens skel)) ++
      [13, 10] ++ [13, 10]).length = 16 + (decimal (piecesLen (bodyPieces views bodyLens skel))).length + 4 := by
    simp [ascii_cl, ascii_colon]; omega
  simp only [encPieces, List.map_cons]
  rw [← wC]
  simp only [requestPieces, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, encPiece, encStr,
    List.map_append, List.map_cons, List.cons_append, List.nil_append, List.append_nil]
  rw [eA, eB]
  simp [UInt64.ofNat_add, ofNat_lit, ascii_http, ascii_host, ascii_colon, ascii_cl]


/-! ## Reading encoded pieces -/

omit L in
theorem commit4 (views : Nat → HoleView) (i : Nat) :
    ∃ a b d e : Nat, (commitOf views i).map (·.toNat) = [a, b, d, e] := by
  unfold commitOf
  split
  · exact words4 _
  · exact ⟨0, 0, 0, 0, rfl⟩

omit L in
theorem encPiece_length (views : Nat → HoleView) : ∀ q : RPiece, (encPiece views q).length =
    match q with | .lit s => 2 + s.length | .body _ _ => 8 | .cred _ _ => 3
  | .lit s => by simp [encPiece, encStr]; omega
  | .body i l => by
    obtain ⟨a, b, d, e, hw⟩ := commit4 views i
    simp [encPiece, hw]
  | .cred i l => rfl

theorem recLen_eq (views : Nat → HoleView) (q : RPiece) (p : UInt64) (P : Nat) (hp : p.toNat = P)
    (h : At L P (encPiece views q)) (hL : L.length < 2 ^ 64) : recLen (Out L) p = UInt64.ofNat q.len := by
  have hb := h.bound
  cases q with
  | lit s =>
    simp only [encPiece, encStr, List.length_cons] at h hb
    have r0 : rd (Out L) p = 0 := rdAt h 0 (by simp) p (by omega)
    have r1 : rd (Out L) (p + 1) = UInt64.ofNat s.length := rdAt h 1 (by simp) _ (by lcpos)
    simp only [recLen, r0, r1, ↓reduceIte, RPiece.len]
  | body i l =>
    obtain ⟨a, b, d, e, hw⟩ := commit4 views i
    simp only [encPiece, hw, List.cons_append, List.nil_append, List.length_cons] at h hb
    have r0 : rd (Out L) p = 1 := rdAt h 0 (by simp) p (by omega)
    have r2 : rd (Out L) (p + 2) = UInt64.ofNat l := rdAt h 2 (by simp) _ (by lcpos)
    simp only [recLen, r0, r2, u10, ↓reduceIte, RPiece.len]
  | cred i l =>
    simp only [encPiece, List.length_cons] at h hb
    have r0 : rd (Out L) p = 2 := rdAt h 0 (by simp) p (by omega)
    have r2 : rd (Out L) (p + 2) = UInt64.ofNat l := rdAt h 2 (by simp) _ (by lcpos)
    simp only [recLen, r0, r2, u20, ↓reduceIte, RPiece.len]

theorem recNext_eq (views : Nat → HoleView) (q : RPiece) (p : UInt64) (P : Nat) (hp : p.toNat = P)
    (h : At L P (encPiece views q)) (hL : L.length < 2 ^ 64) :
    (recNext (Out L) p).toNat = P + (encPiece views q).length := by
  have hb := h.bound
  rw [encPiece_length] at hb ⊢
  cases q with
  | lit s =>
    dsimp only at hb ⊢
    simp only [encPiece, encStr] at h
    have r0 : rd (Out L) p = 0 := rdAt h 0 (by simp) p (by omega)
    have r1 : rd (Out L) (p + 1) = UInt64.ofNat s.length := rdAt h 1 (by simp) _ (by lcpos)
    simp only [recNext, r0, r1, ↓reduceIte]
    lcpos
  | body i l =>
    dsimp only at hb ⊢
    have r0 : rd (Out L) p = 1 := rdAt h 0 (by simp [encPiece]) p (by omega)
    simp only [recNext, r0, u10, ↓reduceIte]
    lcpos
  | cred i l =>
    dsimp only at hb ⊢
    have r0 : rd (Out L) p = 2 := rdAt h 0 (by simp [encPiece]) p (by omega)
    simp only [recNext, r0, u20, u21, ↓reduceIte]
    lcpos

theorem totLen_eq (views : Nat → HoleView) (hL : L.length < 2 ^ 64) :
    ∀ (ps : List RPiece) (n p acc : UInt64) (P : Nat), n.toNat = ps.length → p.toNat = P →
      At L P (ps.flatMap (encPiece views)) → totLen (Out L) n p acc = acc + UInt64.ofNat (piecesLen ps)
  | [], n, p, acc, P, hn, hp, _ => by
    have : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [totLen.eq_1, dite_eq_left this]; simp [piecesLen]
  | q :: qs, n, p, acc, P, hn, hp, h => by
    simp only [List.flatMap_cons, List.length_cons] at h hn
    rw [totLen.eq_1, dite_eq_right (ne0 hn),
      totLen_eq views hL qs _ _ _ _ (tn_sub1 hn) (recNext_eq views q p P hp h.pre hL) h.app,
      recLen_eq views q p P hp h.pre hL]
    simp only [piecesLen, List.map_cons, List.sum_cons, UInt64.ofNat_add]
    ac_rfl

/-- `runPairs`' function of a piece and its position. -/
def runF (views : Nat → HoleView) (q : Nat × RPiece) : Option (List (BitVec 64) × List (BitVec 64)) :=
  match q.2 with
    | .body i l => some ([BitVec.ofNat 64 q.1, BitVec.ofNat 64 l, 0#64, BitVec.ofNat 64 (kindOf views i)],
        commitOf views i)
    | .cred _ l => some ([BitVec.ofNat 64 q.1, BitVec.ofNat 64 l, 14#64, 0#64], [0#64, 0#64, 0#64, 0#64])
    | .lit _ => none

omit L in
theorem runPairs_eq (views : Nat → HoleView) (ps : List RPiece) :
    runPairs views ps = (offsets 0 ps).filterMap (runF views) := rfl

theorem runCount_eq (views : Nat → HoleView) (hL : L.length < 2 ^ 64) :
    ∀ (ps : List RPiece) (n p acc : UInt64) (P O : Nat), n.toNat = ps.length → p.toNat = P →
      At L P (ps.flatMap (encPiece views)) →
      runCount (Out L) n p acc = acc + UInt64.ofNat ((offsets O ps).filterMap (runF views)).length
  | [], n, p, acc, P, O, hn, hp, _ => by
    have : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [runCount.eq_1, dite_eq_left this]; simp [offsets]
  | q :: qs, n, p, acc, P, O, hn, hp, h => by
    simp only [List.flatMap_cons, List.length_cons] at h hn
    rw [runCount.eq_1, dite_eq_right (ne0 hn),
      runCount_eq views hL qs _ _ _ _ (O + q.len) (tn_sub1 hn) (recNext_eq views q p P hp h.pre hL) h.app]
    have h0 := h.pre
    have hb := h0.bound
    rw [encPiece_length] at hb
    simp only [offsets, List.filterMap_cons]
    cases q with
    | lit s =>
      have r0 : rd (Out L) p = 0 := rdAt h0 0 (by simp [encPiece]) p (by omega)
      simp [r0, runF]
    | body i l =>
      have r0 : rd (Out L) p = 1 := rdAt h0 0 (by simp [encPiece]) p (by omega)
      simp only [r0, u10, ↓reduceIte, runF, List.length_cons, UInt64.ofNat_add, ofNat_lit]
      ac_rfl
    | cred i l =>
      have r0 : rd (Out L) p = 2 := rdAt h0 0 (by simp [encPiece]) p (by omega)
      simp only [r0, u20, ↓reduceIte, runF, List.length_cons, UInt64.ofNat_add, ofNat_lit]
      ac_rfl

omit L in
theorem wd_ofNat (x : Nat) : UInt64.ofNat (BitVec.ofNat 64 x).toNat = UInt64.ofNat x := by
  rw [BitVec.toNat_ofNat, UInt64.ofNat_mod_size]


theorem pushRuns_eq (views : Nat → HoleView) (hL : L.length < 2 ^ 64) :
    ∀ (ps : List RPiece) (n p o : UInt64) (P O : Nat) (t : Out L), n.toNat = ps.length → p.toNat = P →
      o = UInt64.ofNat O → At L P (ps.flatMap (encPiece views)) →
      pushRuns (T := Out L) n p o t =
        t ++ (((offsets O ps).filterMap (runF views)).flatMap pairBlocks).flatten.map
          (fun w => UInt64.ofNat w.toNat)
  | [], n, p, o, P, O, t, hn, hp, _, _ => by
    have : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [pushRuns.eq_1, dite_eq_left this]; simp [offsets]
  | q :: qs, n, p, o, P, O, t, hn, hp, ho, h => by
    simp only [List.flatMap_cons, List.length_cons] at h hn
    rw [pushRuns.eq_1, dite_eq_right (ne0 hn)]
    dsimp only
    rw [pushRuns_eq views hL qs _ _ _ _ (O + q.len) _ (tn_sub1 hn) (recNext_eq views q p P hp h.pre hL)
      (by rw [recLen_eq views q p P hp h.pre hL, ho, UInt64.ofNat_add]) h.app]
    have h0 := h.pre
    have hb := h0.bound
    rw [encPiece_length] at hb
    simp only [offsets, List.filterMap_cons]
    cases q with
    | lit s =>
      have r0 : rd (Out L) p = 0 := rdAt h0 0 (by simp [encPiece]) p (by omega)
      simp [r0, runF]
    | body i l =>
      dsimp only at hb
      obtain ⟨a, b, d, e, hw⟩ := commit4 views i
      simp only [encPiece, hw, List.cons_append, List.nil_append] at h0
      have r0 : rd (Out L) p = 1 := rdAt h0 0 (by simp) p (by omega)
      have r2 : rd (Out L) (p + 2) = UInt64.ofNat l := rdAt h0 2 (by simp) _ (by lcpos)
      have r3 : rd (Out L) (p + 3) = UInt64.ofNat (kindOf views i) := rdAt h0 3 (by simp) _ (by lcpos)
      have r4 : rd (Out L) (p + 4) = UInt64.ofNat a := rdAt h0 4 (by simp) _ (by lcpos)
      have r5 : rd (Out L) (p + 5) = UInt64.ofNat b := rdAt h0 5 (by simp) _ (by lcpos)
      have r6 : rd (Out L) (p + 6) = UInt64.ofNat d := rdAt h0 6 (by simp) _ (by lcpos)
      have r7 : rd (Out L) (p + 7) = UInt64.ofNat e := rdAt h0 7 (by simp) _ (by lcpos)
      have hc : (commitOf views i).map (fun w => UInt64.ofNat w.toNat) =
          [UInt64.ofNat a, UInt64.ofNat b, UInt64.ofNat d, UInt64.ofNat e] := by
        rw [show (fun w : BitVec 64 => UInt64.ofNat w.toNat) = UInt64.ofNat ∘ (·.toNat) from rfl,
          ← List.map_map, hw]; rfl
      simp only [r0, r2, r3, r4, r5, r6, r7, u10, ↓reduceIte, runF, ho]
      simp only [pairBlocks, List.flatMap_cons, List.flatten_cons, List.map_append, List.map_cons, wd_ofNat,
        hc, List.append_assoc, List.cons_append, List.nil_append, push_def, ofNat_lit]
    | cred i l =>
      dsimp only at hb
      simp only [encPiece] at h0
      have r0 : rd (Out L) p = 2 := rdAt h0 0 (by simp) p (by omega)
      have r2 : rd (Out L) (p + 2) = UInt64.ofNat l := rdAt h0 2 (by simp) _ (by lcpos)
      simp only [r0, r2, u20, u21, ↓reduceIte, runF, ho]
      simp only [pairBlocks, List.flatMap_cons, List.flatten_cons, List.map_cons, wd_ofNat, List.append_assoc,
        List.cons_append, List.nil_append, push_def, ofNat_lit]


/-! ## Literal bytes -/

omit L in
theorem litAt_skip (A B : List (Nat × Nat)) (x : Nat) (h : ∀ q ∈ A, q.1 ≠ x) :
    litAt (A ++ B) x = litAt B x := by
  unfold litAt
  rw [List.find?_append, List.find?_eq_none.2 (fun q hq => by simpa using h q hq)]
  simp

theorem litIs_eq (views : Nat → HoleView) (hL : L.length < 2 ^ 64) (xw : UInt64) (X : Nat)
    (hx : xw.toNat = X) :
    ∀ (ps : List RPiece) (n p o : UInt64) (P O : Nat), n.toNat = ps.length → p.toNat = P → o.toNat = O →
      O + piecesLen ps < 2 ^ 64 → At L P (ps.flatMap (encPiece views)) →
      litIs (Out L) xw n p o = (litAt (litBytes O ps) X).isSome ∧
        litByte (Out L) xw n p o = UInt64.ofNat ((litAt (litBytes O ps) X).getD 0)
  | [], n, p, o, P, O, hn, hp, ho, _, _ => by
    have : n = 0 := UInt64.toNat_inj.1 (by simpa using hn)
    rw [litIs.eq_1, litByte.eq_1, dite_eq_left this, dite_eq_left this]
    simp [litBytes_nil, litAt]
  | q :: qs, n, p, o, P, O, hn, hp, ho, hO, h => by
    simp only [List.flatMap_cons, List.length_cons] at h hn
    have h0 := h.pre
    have hb := h0.bound
    have hpl : piecesLen (q :: qs) = q.len + piecesLen qs := by simp [piecesLen]
    rw [hpl] at hO
    have ih := litIs_eq views hL xw X hx qs (n - 1) (recNext (Out L) p) (o + recLen (Out L) p) _ (O + q.len)
      (tn_sub1 hn)
      (recNext_eq views q p P hp h0 hL)
      (by rw [recLen_eq views q p P hp h0 hL]; lcpos) (by omega) h.app
    rw [litIs.eq_1, litByte.eq_1, dite_eq_right (ne0 hn), dite_eq_right (ne0 hn), litBytes_cons]
    cases q with
    | lit s =>
      simp only [encPiece, encStr, List.length_cons] at h0 hb
      simp only [RPiece.len] at hO ih
      have r0 : rd (Out L) p = 0 := rdAt h0 0 (by simp) p (by omega)
      have r1 : rd (Out L) (p + 1) = UInt64.ofNat s.length := rdAt h0 1 (by simp) _ (by lcpos)
      have e1 : (o ≤ xw) ↔ O ≤ X := by rw [UInt64.le_iff_toNat_le, ho, hx]
      have e2 : (xw < o + UInt64.ofNat s.length) ↔ X < O + s.length := by
        rw [UInt64.lt_iff_toNat_lt, hx]
        have : (o + UInt64.ofNat s.length).toNat = O + s.length := by lcpos
        rw [this]
      simp only [r0, r1, e1, e2, decide_true, Bool.true_and]
      by_cases hc : O ≤ X ∧ X < O + s.length
      · have hmem : (X, s.getD (X - O) 0) ∈ litHere O (.lit s) ++ litBytes (O + (RPiece.lit s).len) qs := by
          refine List.mem_append_left _ ?_
          simp only [litHere, List.mem_map, List.mem_range]
          exact ⟨X - O, by omega, by simp; omega⟩
        have hl := litAt_of_mem X _ _ (by rw [← litBytes_cons]; exact litBytes_nodup O _) hmem
        have hdec : (decide (O ≤ X) && decide (X < O + s.length)) = true := by simp [hc.1, hc.2]
        simp only [hdec, ↓reduceIte, hl, Option.isSome_some, Option.getD_some, true_and]
        have h2 : At L (P + 2) s := by simpa using h0.dropN 2 (by simp)
        exact rdAt h2 (X - O) (by omega) _ (by
          have : (xw - o).toNat = X - O := by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), hx, ho]
          lcpos)
      · have hdec : (decide (O ≤ X) && decide (X < O + s.length)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
        rw [litAt_skip _ _ X (fun q hq => by
          have := litHere_bounds O (.lit s) q.1 (List.mem_map_of_mem hq)
          simp only [RPiece.len] at this; omega)]
        exact ih
    | body i l =>
      have r0 : rd (Out L) p = 1 := rdAt h0 0 (by simp [encPiece]) p (by omega)
      simp only [r0, u10, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, litHere,
        List.nil_append]
      exact ih
    | cred i l =>
      have r0 : rd (Out L) p = 2 := rdAt h0 0 (by simp [encPiece]) p (by omega)
      simp only [r0, u20, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, litHere,
        List.nil_append]
      exact ih


/-! ## Literal rows -/

/-- Which bytes of cell `c` are literal. -/
def cellBits (lits : List (Nat × Nat)) (c : Nat) : List Bool :=
  (List.range 16).map fun j => (litAt lits (16 * c + j)).isSome

/-- Cell `c` holds a literal byte. -/
def cellHas (lits : List (Nat × Nat)) (c : Nat) : Bool := bitsOf (cellBits lits c) != 0

omit L in
theorem range16 : List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := rfl

omit L in
theorem ofNat_bit (b : Bool) : UInt64.ofNat (if b then 1 else 0) = if b then 1 else 0 := by
  cases b <;> rfl

theorem cell_eq (views : Nat → HoleView) (hL : L.length < 2 ^ 64) (ps : List RPiece) (n : UInt64)
    (hn : n.toNat = ps.length) (hN : piecesLen ps < 2 ^ 60) (hat : At L 1 (ps.flatMap (encPiece views)))
    (c : UInt64) (C : Nat) (hc : c.toNat = C) (hC : 16 * C + 16 ≤ 2 ^ 61) (j : UInt64) (hj : j.toNat < 16) :
    litIs (Out L) (16 * c + j) n 1 0 = (litAt (litBytes 0 ps) (16 * C + j.toNat)).isSome ∧
      litByte (Out L) (16 * c + j) n 1 0 = UInt64.ofNat ((litAt (litBytes 0 ps) (16 * C + j.toNat)).getD 0) :=
  litIs_eq views hL _ _ (by lcpos) ps n 1 0 1 0 hn rfl rfl (by omega) hat

theorem cellMask_eq (views : Nat → HoleView) (hL : L.length < 2 ^ 64) (ps : List RPiece) (n : UInt64)
    (hn : n.toNat = ps.length) (hN : piecesLen ps < 2 ^ 60) (hat : At L 1 (ps.flatMap (encPiece views)))
    (c : UInt64) (C : Nat) (hc : c.toNat = C) (hC : 16 * C + 16 ≤ 2 ^ 61) :
    cellMask (Out L) n c = UInt64.ofNat (bitsOf (cellBits (litBytes 0 ps) C)) := by
  have hIs := fun j hj => (cell_eq views hL ps n hn hN hat c C hc hC j hj).1
  unfold LayoutC.cellMask LayoutC.cellBit
  simp (disch := decide) only [hIs]
  simp only [cellBits, range16, List.map_cons, List.map_nil, bitsOf, UInt64.ofNat_add, UInt64.ofNat_mul,
    ofNat_bit, ofNat_lit, UInt64.reduceToNat, Nat.add_zero, UInt64.mul_zero, UInt64.add_zero]

theorem cellWord_eq (views : Nat → HoleView) (hL : L.length < 2 ^ 64) (ps : List RPiece) (n : UInt64)
    (hn : n.toNat = ps.length) (hN : piecesLen ps < 2 ^ 60) (hat : At L 1 (ps.flatMap (encPiece views)))
    (c : UInt64) (C : Nat) (hc : c.toNat = C) (hC : 16 * C + 16 ≤ 2 ^ 61) :
    cellWord (Out L) n c 0 = UInt64.ofNat (packN fun j => (litAt (litBytes 0 ps) (16 * C + j)).getD 0) ∧
      cellWord (Out L) n c 8 = UInt64.ofNat (packN fun j => (litAt (litBytes 0 ps) (16 * C + (8 + j))).getD 0) := by
  have hBy := fun j hj => (cell_eq views hL ps n hn hN hat c C hc hC j hj).2
  unfold LayoutC.cellWord LayoutC.cellByte
  simp (disch := decide) only [hBy]
  simp only [packN, UInt64.ofNat_add, UInt64.ofNat_mul, ofNat_lit, UInt64.reduceToNat, UInt64.reduceAdd,
    Nat.add_zero, Nat.reduceAdd]
  refine ⟨?_, ?_⟩ <;> first | trivial | rfl

omit L in
theorem bitsOf_eq_zero : ∀ bs : List Bool, bitsOf bs = 0 ↔ ∀ b ∈ bs, b = false
  | [] => by simp [bitsOf]
  | b :: bs => by
    have := bitsOf_eq_zero bs
    simp only [bitsOf, List.mem_cons, forall_eq_or_imp]
    rw [← this]
    cases b <;> simp <;> omega

omit L in
theorem cellBits_length (lits : List (Nat × Nat)) (c : Nat) : (cellBits lits c).length = 16 := by
  simp [cellBits]

theorem mask_zero (lits : List (Nat × Nat)) (C : Nat) :
    (UInt64.ofNat (bitsOf (cellBits lits C)) = 0) ↔ cellHas lits C = false := by
  have h := bitsOf_lt (cellBits lits C)
  rw [cellBits_length] at h
  have := ofNat_eq_iff (a := bitsOf (cellBits lits C)) (b := 0) (by omega) (by omega)
  rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, this]
  simp [cellHas]

theorem pushRows_eq (views : Nat → HoleView) (hL : L.length < 2 ^ 64) (ps : List RPiece) (n : UInt64)
    (hn : n.toNat = ps.length) (hN : piecesLen ps < 2 ^ 60) (hat : At L 1 (ps.flatMap (encPiece views))) :
    ∀ (k : Nat) (kw c : UInt64) (C : Nat) (t : Out L), kw.toNat = k → c.toNat = C → 16 * (C + k) ≤ 2 ^ 61 →
      pushRows (T := Out L) n kw c t =
        t ++ (((List.range' C k).filter (cellHas (litBytes 0 ps))).map (litRow (litBytes 0 ps))).flatten.map
          (fun w => UInt64.ofNat w.toNat)
  | 0, kw, c, C, t, hk, hc, _ => by
    have : kw = 0 := UInt64.toNat_inj.1 (by simpa using hk)
    rw [pushRows.eq_1, dite_eq_left this]; simp
  | k + 1, kw, c, C, t, hk, hc, hC => by
    rw [pushRows.eq_1, dite_eq_right (ne0 hk)]
    dsimp only
    rw [pushRows_eq views hL ps n hn hN hat k _ (c + 1) (C + 1) _ (tn_sub1 hk) (by lcpos) (by omega),
      cellMask_eq views hL ps n hn hN hat c C hc (by omega),
      (cellWord_eq views hL ps n hn hN hat c C hc (by omega)).1,
      (cellWord_eq views hL ps n hn hN hat c C hc (by omega)).2, List.range'_succ, List.filter_cons]
    by_cases hz : cellHas (litBytes 0 ps) C = true
    · have hm : ¬ UInt64.ofNat (bitsOf (cellBits (litBytes 0 ps) C)) = 0 := by
        rw [mask_zero]; simp [hz]
      rw [eq_of_tn hc (by omega), ite_eq_right hm]
      simp only [hz, ↓reduceIte, List.map_cons, List.flatten_cons, litRow, wd_ofNat, packW, cellBits,
        push_def, List.append_assoc, List.cons_append, List.nil_append]
    · have hm : UInt64.ofNat (bitsOf (cellBits (litBytes 0 ps) C)) = 0 := by
        rw [mask_zero]; simpa using hz
      rw [ite_eq_left hm]
      simp only [hz, Bool.false_eq_true, ↓reduceIte]

theorem rowCount_eq (views : Nat → HoleView) (hL : L.length < 2 ^ 64) (ps : List RPiece) (n : UInt64)
    (hn : n.toNat = ps.length) (hN : piecesLen ps < 2 ^ 60) (hat : At L 1 (ps.flatMap (encPiece views))) :
    ∀ (k : Nat) (kw c acc : UInt64) (C : Nat), kw.toNat = k → c.toNat = C → 16 * (C + k) ≤ 2 ^ 61 →
      rowCount (Out L) n kw c acc =
        acc + UInt64.ofNat ((List.range' C k).filter (cellHas (litBytes 0 ps))).length
  | 0, kw, c, acc, C, hk, hc, _ => by
    have : kw = 0 := UInt64.toNat_inj.1 (by simpa using hk)
    rw [rowCount.eq_1, dite_eq_left this]; simp
  | k + 1, kw, c, acc, C, hk, hc, hC => by
    rw [rowCount.eq_1, dite_eq_right (ne0 hk),
      rowCount_eq views hL ps n hn hN hat k _ (c + 1) _ (C + 1) (tn_sub1 hk) (by lcpos) (by omega),
      cellMask_eq views hL ps n hn hN hat c C hc (by omega), List.range'_succ, List.filter_cons]
    by_cases hz : cellHas (litBytes 0 ps) C = true
    · have hm : ¬ UInt64.ofNat (bitsOf (cellBits (litBytes 0 ps) C)) = 0 := by
        rw [mask_zero]; simp [hz]
      simp only [hm, ↓reduceIte, hz, List.length_cons, UInt64.ofNat_add, ofNat_lit]
      ac_rfl
    · have hm : UInt64.ofNat (bitsOf (cellBits (litBytes 0 ps) C)) = 0 := by
        rw [mask_zero]; simpa using hz
      simp only [hm, ↓reduceIte, hz, Bool.false_eq_true]

/-! ## The cells holding literal bytes -/

omit L in
theorem pairwise_eraseDups : ∀ (l : List Nat), l.Pairwise (· ≤ ·) → l.eraseDups.Pairwise (· < ·)
  | [], _ => by simp
  | a :: as, h => by
    rw [List.eraseDups_cons]
    have hs : (as.filter fun b => !b == a).Pairwise (· ≤ ·) :=
      (List.pairwise_cons.1 h).2.sublist List.filter_sublist
    have := List.length_filter_le (fun b => !b == a) as
    have ih := pairwise_eraseDups _ hs
    refine List.pairwise_cons.2 ⟨fun b hb => ?_, ih⟩
    rw [List.mem_eraseDups, List.mem_filter] at hb
    have h1 := (List.pairwise_cons.1 h).1 b hb.1
    have h2 : b ≠ a := by simpa using hb.2
    omega
termination_by l => l.length

omit L in
theorem eq_of_sorted : ∀ (l₁ l₂ : List Nat), l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).2 (by simp)
  | a :: _, [], _, _, h => by simpa using (h a).1 (by simp)
  | a :: as, b :: bs, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      have ha := (h a).1 (by simp)
      have hb := (h b).2 (by simp)
      simp only [List.mem_cons] at ha hb
      rcases ha with ha | ha
      · exact ha
      · rcases hb with hb | hb
        · exact hb.symm
        · have := h₂.1 a ha; have := h₁.1 b hb; omega
    subst hab
    congr 1
    refine eq_of_sorted as bs h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · have := (h x).1 (by simp [hx])
      simp only [List.mem_cons] at this
      rcases this with rfl | h'
      · exact absurd (h₁.1 _ hx) (Nat.lt_irrefl _)
      · exact h'
    · have := (h x).2 (by simp [hx])
      simp only [List.mem_cons] at this
      rcases this with rfl | h'
      · exact absurd (h₂.1 _ hx) (Nat.lt_irrefl _)
      · exact h'

omit L in
theorem isSome_litAt (lits : List (Nat × Nat)) (x : Nat) :
    (litAt lits x).isSome = true ↔ ∃ q ∈ lits, q.1 = x := by
  simp [litAt, List.find?_isSome]

omit L in
theorem cellHas_iff (lits : List (Nat × Nat)) (c : Nat) :
    cellHas lits c = true ↔ ∃ q ∈ lits, q.1 / 16 = c := by
  simp only [cellHas, bne_iff_ne, ne_eq, bitsOf_eq_zero, cellBits, List.mem_map, List.mem_range]
  constructor
  · intro h
    refine Classical.byContradiction fun hne => h fun b ⟨j, hj, hb⟩ => ?_
    subst hb
    cases hs : (litAt lits (16 * c + j)).isSome
    · rfl
    · obtain ⟨q, hq, hq1⟩ := (isSome_litAt lits _).1 hs
      exact absurd ⟨q, hq, by omega⟩ hne
  · rintro ⟨q, hq, hq1⟩ h
    have := h _ ⟨q.1 % 16, Nat.mod_lt _ (by decide), rfl⟩
    rw [show 16 * c + q.1 % 16 = q.1 by omega] at this
    simp only [Bool.eq_false_iff, ne_eq, isSome_litAt, not_exists, not_and] at this
    exact this q hq rfl

omit L in
theorem cells_eq (ps : List RPiece) :
    ((litBytes 0 ps).map (·.1 / 16)).eraseDups =
      (List.range ((piecesLen ps + 15) / 16)).filter (cellHas (litBytes 0 ps)) := by
  apply eq_of_sorted
  · apply pairwise_eraseDups
    have := List.pairwise_map.1 (litBytes_sorted ps 0)
    exact List.pairwise_map.2 (this.imp fun h => Nat.div_le_div_right (Nat.le_of_lt h))
  · exact List.pairwise_lt_range.sublist List.filter_sublist
  · intro x
    rw [List.mem_eraseDups, List.mem_filter, List.mem_range, cellHas_iff, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have := litBytes_bounds ps 0 q.1 (List.mem_map_of_mem hq)
      exact ⟨by omega, q, hq, rfl⟩
    · rintro ⟨_, q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩


/-! ## The layout -/

omit L in
theorem tag_eq : UInt64.ofNat layoutTag.toNat = tag := by decide +kernel

omit L in
theorem litBlocks_eq (ps : List RPiece) :
    litBlocks ps = ((List.range' 0 ((piecesLen ps + 15) / 16)).filter (cellHas (litBytes 0 ps))).map
      (litRow (litBytes 0 ps)) := by
  rw [← List.range_eq_range', ← cells_eq]; rfl

theorem layout_at (views : Nat → HoleView) (ps : List RPiece) (hL : L.length < 2 ^ 64)
    (hN : piecesLen ps < 2 ^ 60) (h : At L 0 (encPieces views ps)) (t : Out L) :
    layout t = t ++ (layoutBlocks views ps).flatten.map (fun w => UInt64.ofNat w.toNat) := by
  unfold encPieces at h
  have hat : At L 1 (ps.flatMap (encPiece views)) := h.cons
  have hb := hat.bound
  have hpl := length_le_flatMap (encPiece views) (fun q => by rw [encPiece_length]; cases q <;> simp; omega) ps
  have r0 : rd (Out L) 0 = UInt64.ofNat ps.length := rdAt h 0 (by simp) 0 (by simp)
  have hn : (UInt64.ofNat ps.length).toNat = ps.length := tn_ofNat (by omega)
  have hk : ((UInt64.ofNat (piecesLen ps) + 15) / 16).toNat = (piecesLen ps + 15) / 16 := by
    have : (UInt64.ofNat (piecesLen ps) + 15).toNat = piecesLen ps + 15 := by lcpos
    rw [UInt64.toNat_div, this]; rfl
  unfold layout
  dsimp only
  simp only [r0]
  rw [totLen_eq views hL ps _ 1 0 1 hn rfl hat, UInt64.zero_add,
    rowCount_eq views hL ps _ hn hN hat _ _ 0 0 0 hk rfl (by omega),
    runCount_eq views hL ps _ 1 0 1 0 hn rfl hat, UInt64.zero_add, UInt64.zero_add,
    pushRows_eq views hL ps _ hn hN hat _ _ 0 0 _ hk rfl (by omega),
    pushRuns_eq views hL ps _ 1 0 1 0 _ hn rfl rfl hat]
  simp only [layoutBlocks, litBlocks_eq, ← runPairs_eq, List.flatten_cons, List.flatten_append,
    List.map_append, List.map_cons, List.length_map, tag_eq, wd_ofNat, push_def, List.append_assoc,
    List.cons_append, List.nil_append]

end model

/-- The layout reads its input only through `UInt64.ofNat`. -/
theorem layout_congr (L₁ L₂ : List Nat) (h : ∀ i, UInt64.ofNat (L₁.getD i 0) = UInt64.ofNat (L₂.getD i 0))
    (t : List UInt64) : layout (T := Out L₁) t = layout (T := Out L₂) t := by
  have e : instModel L₁ = instModel L₂ := by
    unfold instModel; congr 1; funext i; exact h i.toNat
  show @layout (Out L₂) (instModel L₁) t = @layout (Out L₂) (instModel L₂) t
  rw [e]

/-- **`tl_esc` computes `esc`.** On the input `[len, b0, …]` of a byte string, the export's body pushes
the words of `esc s` after the token. `hs` (the values are bytes) holds of the caller's `&[u8]`, and
`hl` of any input the caller holds as words. -/
theorem esc_eq (s : Bytes) (hs : ByteRange s) (hl : s.length + 1 < 2 ^ 64) (t : Out (encStr s)) :
    pushEsc (T := Out (encStr s)) (rd (Out (encStr s)) 0) 1 t = t ++ (esc s).map UInt64.ofNat := by
  have hL : (encStr s).length < 2 ^ 64 := by simpa [encStr] using hl
  have h0 : At (encStr s) 0 (encStr s) := ⟨[], by simp, by simp⟩
  rw [rdAt h0 0 (by simp [encStr]) 0 rfl]
  exact pushEsc_eq hL s _ 1 1 t hs (by simp [encStr]; omega) rfl (by simpa [encStr] using h0.cons)

/-- **`tl_pieces` computes `requestPieces`.** On the encoded template, the export's body pushes the
encoded pieces of `requestPieces`. `hv` (shown hole values are bytes) is part of `ViewOk`, decided on
the template; `hlen` holds of any input the caller holds as words; `hbody` (the body is shorter than
`2 ^ 64` bytes, so its `Content-Length` is a word) holds of any body the caller can hold. -/
theorem pieces_eq (method target host : Bytes) (headers : List (Bytes × HeaderValue)) (skel : List Piece)
    (views : Nat → HoleView) (bodyLens credLens : Nat → Nat)
    (hv : ∀ i v, views i = .shown v → ByteRange v)
    (hlen : (encTemplate method target host headers skel views bodyLens credLens).length < 2 ^ 64)
    (hbody : piecesLen (bodyPieces views bodyLens skel) < 2 ^ 64)
    (t : Out (encTemplate method target host headers skel views bodyLens credLens)) :
    pieces t = t ++ (encPieces views (requestPieces method target host headers skel views bodyLens credLens)).map
      UInt64.ofNat :=
  pieces_at method target host headers skel views bodyLens credLens hv hlen hbody ⟨[], by simp, by simp⟩ t

/-- **`tl_layout` computes `layoutBlocks`.** On encoded pieces, the export's body pushes the words of
`layoutBlocks views ps`, block after block. `hlen` holds of any input the caller holds as words; `hN`
(the request is shorter than `2 ^ 60` bytes) is the bound `RunRowOk` puts on run positions, and holds
of any request a caller holds in memory. -/
theorem layout_eq (views : Nat → HoleView) (ps : List RPiece)
    (hlen : (encPieces views ps).length < 2 ^ 64) (hN : piecesLen ps < 2 ^ 60)
    (t : Out (encPieces views ps)) :
    layout t = t ++ (layoutBlocks views ps).flatten.map (fun w => UInt64.ofNat w.toNat) :=
  layout_at views ps hlen hN ⟨[], by simp, by simp⟩ t

/-- **`tl_pieces` then `tl_layout`.** The layout of the words `tl_pieces` pushed from the empty output is
`layoutBlocks` of `requestPieces`. The hypotheses are those of `pieces_eq` and of `layout_eq` for
`requestPieces`, discharged as there. -/
theorem layout_of_pieces (method target host : Bytes) (headers : List (Bytes × HeaderValue))
    (skel : List Piece) (views : Nat → HoleView) (bodyLens credLens : Nat → Nat)
    (hv : ∀ i v, views i = .shown v → ByteRange v)
    (hlen : (encTemplate method target host headers skel views bodyLens credLens).length < 2 ^ 64)
    (hbody : piecesLen (bodyPieces views bodyLens skel) < 2 ^ 64)
    (hplen : (encPieces views (requestPieces method target host headers skel views bodyLens credLens)).length < 2 ^ 64)
    (hN : piecesLen (requestPieces method target host headers skel views bodyLens credLens) < 2 ^ 60) :
    layout (T := Out ((pieces (T := Out (encTemplate method target host headers skel views bodyLens credLens))
      []).map UInt64.toNat)) [] =
      (layoutBlocks views (requestPieces method target host headers skel views bodyLens credLens)).flatten.map
        (fun w => UInt64.ofNat w.toNat) := by
  rw [layout_congr _ (encPieces views (requestPieces method target host headers skel views bodyLens credLens)),
    layout_eq views _ hplen hN []]
  · simp
  · intro i
    rw [pieces_eq method target host headers skel views bodyLens credLens hv hlen hbody []]
    simp only [List.nil_append, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (encPieces views (requestPieces method target host headers skel views bodyLens credLens))[i]? <;>
      simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, Function.comp_apply,
        UInt64.ofNat_toNat]

end PanZk.WitnessedCall.LayoutCSound

#assert_std_axioms PanZk.WitnessedCall.LayoutCSound.esc_eq PanZk.WitnessedCall.LayoutCSound.pieces_eq
  PanZk.WitnessedCall.LayoutCSound.layout_eq PanZk.WitnessedCall.LayoutCSound.layout_of_pieces
