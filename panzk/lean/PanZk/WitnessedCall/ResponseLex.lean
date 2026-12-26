import PanZk.WitnessedCall.ResponseReveal

/-! # `PanZk.WitnessedCall.ResponseLex` — the JSON lexer as regions

The relation reads an event's JSON with `readJson` (`JsonRead`): `jsonLex` rewrites the
provider's text into canonical form and `parse` reads that. The tree regions (`ResponseJson`)
check canonical text. Two regions connect them, so a run reads every text the relation reads:

* `json_lex` on `(rp, cp)`, carried `[rb, cb, re, t, w, g, k, a, h, n]`: one lane a raw byte of
  the run `[rp, re)` of the stream at `rb`. The words `t .. h` hold where the lexer is (`lexDec`);
  the lane reads the byte, steps the lexer (`lexStep`) and lays what it writes in the stream at `cb`
  from `cp`: nothing, the byte, a backslash and the byte, or (at the end of a `\u` escape) a code
  point's canonical bytes through `json_cp`. In line mode (`n = 0`, an event's data line) a line
  feed or carriage return in the run is refused; in body mode (`n ≠ 0`, a JSON body) they are
  whitespace between tokens, as RFC 8259 has them. A raw control byte in a string is refused in
  both. At `re` the lexer must be outside a string. Its contract (`lexC`): the run and the canonical
  bytes from `cp` to the returned position are a run of the lexer (`LexRun`), so from the start
  state (all state words zero) `jsonLex raw = some C` in either mode (`jsonLex_of_lexRun`).
* `json_cp` on `(q, p)`, carried `[cb]`: the bytes from `q` to the returned position are
  `cpCanon p`, the code point's escape or UTF-8 bytes (`cpC`).

The lane's word program computes `laneW` of its words and byte; `lane_step` says that is
`lexStep` on the state the words hold. -/

namespace PanZk.WitnessedCall.Resp

open PanZk.Zkvm.WordCompile
open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRegionsEmit.SemReg
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.WitnessedCall
open PanZk.WitnessedCall.Text

set_option autoImplicit false

/-! ## 1. A run of the lexer -/

/-- The lexer from `st` reads the raw run `raw` to the canonical bytes `C`, ending outside a
string. In body mode (`nl`) line feeds and carriage returns are whitespace between tokens, as RFC
8259 has them; in line mode (an event's data line) there is none in the run. -/
def LexRun (nl : Bool) (st : LexSt) (raw C : Bytes) : Prop :=
  (nl = false → 10 ∉ raw ∧ 13 ∉ raw) ∧ ∃ w g, lexGo st raw = some (C, .out w g)

theorem lexRun_nil (nl w g : Bool) : LexRun nl (.out w g) [] [] := by
  refine ⟨fun _ => ⟨by simp, by simp⟩, w, g, rfl⟩

theorem lexRun_cons (nl : Bool) (st st' : LexSt) (x : Nat) (o raw C : Bytes)
    (hstep : lexStep st x = some (st', o)) (hx : nl = false → x ≠ 10 ∧ x ≠ 13) (h : LexRun nl st' raw C) :
    LexRun nl st (x :: raw) (o ++ C) := by
  obtain ⟨hn, w, g, hgo⟩ := h
  refine ⟨fun hl => ?_, w, g, ?_⟩
  · obtain ⟨n10, n13⟩ := hn hl
    obtain ⟨h10, h13⟩ := hx hl
    simp only [List.mem_cons, not_or]
    exact ⟨⟨fun e => h10 e.symm, n10⟩, fun e => h13 e.symm, n13⟩
  · simp [lexGo, hstep, hgo]

/-- **A run from the start state is the relation's reading**, in either mode. -/
theorem jsonLex_of_lexRun (nl : Bool) (raw C : Bytes) (h : LexRun nl (.out false false) raw C) :
    jsonLex raw = some C := by
  obtain ⟨_, w, g, hgo⟩ := h
  simp [jsonLex, hgo]

/-! ## 2. One lane on words -/

/-- The lexer state a lane's words hold: the tag `t` (`0` outside strings with the word and gap
flags `w ≠ 0`, `g ≠ 0`; `1` in a string; `2` after a backslash; `3` in a `\u` escape with `k`
digits of value `a` read, after the high surrogate `h` unless `h = 0`; `4` after a high surrogate
`h`, its low half's backslash due; above `4`, its `u` due). -/
def lexDec (t w g k a h : BitVec 64) : LexSt :=
  if t.toNat = 0 then .out (decide (w ≠ 0#64)) (decide (g ≠ 0#64))
  else if t.toNat = 1 then .str
  else if t.toNat = 2 then .bs
  else if t.toNat = 3 then .hex k.toNat a.toNat (if h.toNat = 0 then none else some h.toNat)
  else if t.toNat = 4 then .lowBs h.toNat
  else .lowU h.toNat

/-- What a lane computes: the next state's words, what it lays (`len` bytes: none, the byte, or
a backslash and the byte; or, when `cp`, the canonical bytes of the code point `p`), and whether
the byte is refused (`bad`). -/
structure LaneW where
  t : BitVec 64
  w : BitVec 64
  g : BitVec 64
  k : BitVec 64
  a : BitVec 64
  h : BitVec 64
  len : BitVec 64
  cp : Bool
  p : BitVec 64
  bad : Bool

/-- The value of a `\u` escape's digits so far and the next digit of `x`. -/
def cuW (a : BitVec 64) (x : Nat) : BitVec 64 := (a <<< 4) + BitVec.ofNat 64 ((hexAny x).getD 0)

/-- A lane on the state words `t .. h` and the raw byte `x`, as its word program computes it. -/
def laneW (t w g k a h n : BitVec 64) (x : Nat) : LaneW :=
  let tO := decide (t.toNat = 0)
  let tS := decide (t.toNat = 1)
  let tB := decide (t.toNat = 2)
  let tH := decide (t.toNat = 3)
  let tL := decide (t.toNat = 4)
  let tHi := decide (4 ≤ t.toNat)
  let tU := decide (5 ≤ t.toNat)
  let ws := decide (x ∈ [32, 9, 10, 13])
  let q := decide (x = 34)
  let bsl := decide (x = 92)
  let st := decide (x ∈ [91, 93, 123, 125, 58, 44])
  let ctl := decide (x < 32)
  let u := decide (x = 117)
  let sl := decide (x = 47)
  let sh := decide (x ∈ [34, 92, 98, 102, 110, 114, 116])
  let lf := decide (x ∈ [10, 13])
  let ln := decide (n = 0#64)
  let hd := (hexAny x).isSome
  let cu := cuW a x
  let wf := decide (w ≠ 0#64)
  let gf := decide (g ≠ 0#64)
  let kl := decide (k.toNat < 3)
  let hn := decide (h.toNat = 0)
  let cuHi := decide (0xD800 ≤ cu.toNat ∧ cu.toNat < 0xDC00)
  let cuLo := decide (0xDC00 ≤ cu.toNat ∧ cu.toNat < 0xE000)
  { t := if tO then (if q then 1#64 else 0#64)
      else if tS then (if q then 0#64 else if bsl then 2#64 else 1#64)
      else if tB then (if u then 3#64 else 1#64)
      else if tH then (if kl then 3#64 else if hn && cuHi then 4#64 else 1#64)
      else if tL then 5#64 else 3#64
    w := if tO then (if ws then w else if st || q then 0#64 else 1#64) else 0#64
    g := if tO && ws then 1#64 else 0#64
    k := if tH && kl then k + 1#64 else 0#64
    a := if tH && kl then cu else 0#64
    h := if tH then (if kl then h else if hn && cuHi then cu else 0#64) else if tHi then h else 0#64
    len := if tO then (if ws then 0#64 else 1#64)
      else if tS then (if bsl then 0#64 else 1#64)
      else if tB then (if sh then 2#64 else if sl then 1#64 else 0#64) else 0#64
    cp := tH && !kl && !(hn && cuHi)
    p := if hn then cu else (h <<< 10) + cu - 0x35FDC00#64
    bad := (lf && ln) || (tO && wf && gf && !(ws || q || st)) || (tS && ctl) || (tB && !(u || sl || sh)) ||
      (tH && (!hd || (!kl && ((hn && cuLo) || (!hn && !cuLo))))) || (tL && !bsl) || (tU && !u) }

/-- The canonical bytes a lane lays. -/
def laneOut (l : LaneW) (x : Nat) : Bytes :=
  if l.cp then cpCanon l.p.toNat
  else if l.len = 0#64 then [] else if l.len = 1#64 then [x] else [92, x]

theorem hexAny_lt (x d : Nat) (h : hexAny x = some d) : d < 16 := by
  unfold hexAny at h; split at h
  · cases h; omega
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · cases h

theorem cuW_toNat (a : BitVec 64) (x d : Nat) (ha : a.toNat < 4096) (hd : hexAny x = some d) :
    (cuW a x).toNat = 16 * a.toNat + d := by
  have hd16 := hexAny_lt x d hd
  unfold cuW
  rw [hd, Option.getD_some, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := d) (by omega), Nat.mod_eq_of_lt (a := a.toNat * 2 ^ 4) (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem sup_toNat (h cu : BitVec 64) (hh : 0xD800 ≤ h.toNat ∧ h.toNat < 0xDC00)
    (hc : 0xDC00 ≤ cu.toNat ∧ cu.toNat < 0xE000) :
    ((h <<< 10) + cu - 0x35FDC00#64).toNat = 0x10000 + (h.toNat - 0xD800) * 1024 + (cu.toNat - 0xDC00) := by
  have e1 : (h <<< 10).toNat = h.toNat * 1024 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have e2 : ((h <<< 10) + cu).toNat = h.toNat * 1024 + cu.toNat := by
    rw [BitVec.toNat_add, e1, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e2]; show 0x35FDC00 ≤ _; omega), e2]
  show h.toNat * 1024 + cu.toNat - 0x35FDC00 = _
  omega

theorem cpCanon_big (cp : Nat) (h : 0x80 ≤ cp) : cpCanon cp = utf8Enc cp := by
  simp [cpCanon, show ¬ cp < 0x80 by omega]

theorem escByte_length_le (b : Nat) : (escByte b).length ≤ 6 := by
  unfold escByte
  repeat' split
  all_goals simp

theorem utf8Enc_length_le (cp : Nat) : (utf8Enc cp).length ≤ 4 := by
  unfold utf8Enc
  repeat' split
  all_goals simp

theorem cpCanon_length_le (cp : Nat) : (cpCanon cp).length ≤ 6 := by
  unfold cpCanon
  split
  · exact escByte_length_le cp
  · exact Nat.le_trans (utf8Enc_length_le cp) (by decide)

/-- **A lane steps the lexer.** On words that hold a lexer state (the escape's value below
`4096`; the high surrogate word zero or a high surrogate, and a high surrogate after one), a byte
the lane does not refuse is one `lexStep` reads to the state the next words hold, writing what the
lane lays; and in line mode (`n = 0`) it is no line feed or carriage return. -/
theorem lane_step (t w g k a h n : BitVec 64) (x : Nat) (ha : a.toNat < 4096)
    (hh : (0xD800 ≤ h.toNat ∧ h.toNat < 0xDC00) ∨ (h.toNat = 0 ∧ t.toNat < 4))
    (hbad : (laneW t w g k a h n x).bad = false) :
    lexStep (lexDec t w g k a h) x =
      some (lexDec (laneW t w g k a h n x).t (laneW t w g k a h n x).w (laneW t w g k a h n x).g
        (laneW t w g k a h n x).k (laneW t w g k a h n x).a (laneW t w g k a h n x).h,
        laneOut (laneW t w g k a h n x) x) ∧ (decide (n ≠ 0#64) = false → x ≠ 10 ∧ x ≠ 13) := by
  simp only [laneW, Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq] at hbad
  obtain ⟨⟨⟨⟨⟨⟨hlf, hO⟩, hS⟩, hB⟩, hH⟩, hL⟩, hU⟩ := hbad
  have hside : decide (n ≠ 0#64) = false → x ≠ 10 ∧ x ≠ 13 := by
    intro hn
    have hn' : n = 0#64 := by simpa using hn
    simp only [hn'] at hlf
    simp at hlf
    omega
  refine ⟨?_, hside⟩
  have hws : isWs x = decide (x ∈ [32, 9, 10, 13]) := by
    rw [Bool.eq_iff_iff]; simp [isWs]; omega
  have hst : isStruct x = decide (x ∈ [91, 93, 123, 125, 58, 44]) := by
    rw [Bool.eq_iff_iff]; simp [isStruct]; omega
  rcases Nat.lt_or_ge t.toNat 5 with ht5 | ht5
  · obtain ht | ht | ht | ht | ht : t.toNat = 0 ∨ t.toNat = 1 ∨ t.toNat = 2 ∨ t.toNat = 3 ∨ t.toNat = 4 := by
      omega
    · -- outside strings
      simp only [lexDec, laneW, laneOut, ht, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Bool.true_and, Bool.false_and, Bool.false_or, Bool.not_true, Nat.reduceEqDiff] at hO ⊢
      simp only [lexStep, hws, hst]
      by_cases h1 : x ∈ [32, 9, 10, 13]
      · have hq : x ≠ 34 := by simp at h1; omega
        simp [h1, hq]
      · by_cases h2 : x = 34
        · subst h2; simp [lexStep]
        · by_cases h3 : x ∈ [91, 93, 123, 125, 58, 44]
          · have hq3 : x ≠ 34 := h2
            simp [h1, h2, h3]
          · have hwg := hO
            simp only [h1, h2, h3, decide_false, Bool.or_false, Bool.not_false] at hwg
            simp only [h1, h2, h3, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Bool.or_self,
              Option.some.injEq, Prod.mk.injEq, LexSt.out.injEq]
            by_cases hw : w = 0#64
            · simp [hw]
            · by_cases hg : g = 0#64
              · simp [hw, hg]
              · exact absurd (hwg (by simp [hw, hg])) (by simp)
    · -- in a string
      simp only [lexDec, laneW, laneOut, ht, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Bool.true_and, Bool.false_and, Bool.false_or, Nat.reduceEqDiff] at hS ⊢
      by_cases h2 : x = 34
      · subst h2; simp [lexStep]
      · by_cases h3 : x = 92
        · subst h3; simp [lexStep]
        · have hc : ¬ x < 32 := by simpa using hS
          simp [lexStep, h2, h3, hc]
    · -- after a backslash
      simp only [lexDec, laneW, laneOut, ht, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Bool.true_and, Bool.false_and, Bool.false_or, Nat.reduceEqDiff] at hB ⊢
      by_cases hu : x = 117
      · subst hu; simp [lexStep]
      · by_cases hs : x = 47
        · subst hs; simp [lexStep]
        · have hsh : x ∈ [34, 92, 98, 102, 110, 114, 116] := by simp [hu, hs] at hB; simp; omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsh
          rcases hsh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [lexStep]
    · -- in a `\u` escape
      simp only [lexDec, laneW, laneOut, ht, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Bool.true_and, Bool.false_and, Bool.false_or, Nat.reduceEqDiff] at hH ⊢
      obtain ⟨hdig, hdone⟩ := hH trivial
      cases hx : hexAny x with
      | none => simp [hx] at hdig
      | some d =>
        have hcu := cuW_toNat a x d ha hx
        simp only [lexStep, hx]
        by_cases hk : k.toNat < 3
        · have hk1 : (k + 1#64).toNat = k.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
          simp only [hk, ↓reduceIte, decide_true, Bool.not_true, Bool.false_and, Bool.true_and,
            Bool.false_eq_true]
          simp [hk1, hcu]
        · have hdone' := hdone (by simpa using hk)
          simp only [hk, ↓reduceIte, decide_false, Bool.not_false, Bool.true_and]
          unfold hexDone
          by_cases hn : h.toNat = 0
          · simp only [hn, ↓reduceIte, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
              Bool.or_false] at hdone' ⊢
            have hlo : ¬ (0xDC00 ≤ (cuW a x).toNat ∧ (cuW a x).toNat < 0xE000) := by simpa using hdone'
            rw [← hcu]
            by_cases hhi : 0xD800 ≤ (cuW a x).toNat ∧ (cuW a x).toNat < 0xDC00
            · simp [hhi]
            · simp [hhi, hlo]
          · have hr : 0xD800 ≤ h.toNat ∧ h.toNat < 0xDC00 := by omega
            simp only [hn, ↓reduceIte, decide_false, Bool.false_and, Bool.not_false, Bool.true_and,
              Bool.false_or] at hdone' ⊢
            have hlo : 0xDC00 ≤ (cuW a x).toNat ∧ (cuW a x).toNat < 0xE000 := by simpa using hdone'
            rw [← hcu]
            simp only [hlo, and_self, ↓reduceIte, Bool.not_false, Bool.true_and, Option.some.injEq,
              Prod.mk.injEq, true_and, Bool.false_eq_true]
            rw [sup_toNat h _ hr hlo, cpCanon_big _ (by omega)]
            simp
    · -- after a high surrogate, the backslash due
      simp only [lexDec, laneW, laneOut, ht, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        Bool.true_and, Bool.false_and, Bool.false_or, Nat.reduceEqDiff] at hL ⊢
      have hx : x = 92 := by simpa using hL
      subst hx
      simp [lexStep]
  · -- after a high surrogate and its backslash, the `u` due
    have hn0 : h.toNat ≠ 0 := by omega
    simp only [lexDec, laneW, laneOut, show t.toNat ≠ 0 by omega, show t.toNat ≠ 1 by omega,
      show t.toNat ≠ 2 by omega, show t.toNat ≠ 3 by omega, show t.toNat ≠ 4 by omega,
      show 4 ≤ t.toNat by omega, show 5 ≤ t.toNat by omega, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte, Bool.true_and, Bool.false_and, Bool.false_or] at hU ⊢
    have hx : x = 117 := by simpa using hU
    subst hx
    simp [lexStep, hn0]

/-! ## 3. Word programs the two regions share -/

/-- The mask of "`a` holds `c`". -/
def eqKW (a : W .u64) (c : Nat) : SemM (W .mask) := do
  let k ← constW (BitVec.ofNat 64 c)
  eqW a k

/-- The mask of "`a` holds less than `c`". -/
def ltKW (a : W .u64) (c : Nat) : SemM (W .mask) := do
  let k ← constW (BitVec.ofNat 64 c)
  ltW a k

/-- The mask of "`a` holds at least `c`". -/
def geKW (a : W .u64) (c : Nat) : SemM (W .mask) := do
  let m ← ltKW a c
  notW m

/-- The mask of "`a` holds a number in `[lo, hi)`". -/
def rangeW (a : W .u64) (lo hi : Nat) : SemM (W .mask) := do
  let m1 ← geKW a lo
  let m2 ← ltKW a hi
  andW m1 m2

/-- The mask of "`a` holds one of `cs`". -/
def inW (a : W .u64) : List Nat → SemM (W .mask)
  | [] => falseW
  | c :: cs => do
    let e ← eqKW a c
    let r ← inW a cs
    orW e r

/-- Whether the byte `x` is a hexadecimal digit of either case, and its value (`0` if not). -/
def hexW (x : W .u64) : SemM (W .mask × W .u64) := do
  let r1 ← rangeW x 48 58
  let r2 ← rangeW x 97 103
  let r3 ← rangeW x 65 71
  let o1 ← orW r1 r2
  let hd ← orW o1 r3
  let d1 ← subKW x 48#64
  let d2 ← subKW x 87#64
  let d3 ← subKW x 55#64
  let z ← constW 0#64
  let m3 ← muxW r3 d3 z
  let m2 ← muxW r2 d2 m3
  let d ← muxW r1 d1 m2
  pure (hd, d)

namespace LexBounds
open Lean Meta Elab Tactic

/-- The step hypotheses give the wire's initial bound followed by the strictly
increasing wire counts in program order. Chain just those inequalities once,
without sending all of the growing bit-vector context to arithmetic search.
This follows the first syntactically matching edge. Use it only for the
linear chain of wire counts, where no backtracking is needed. -/
scoped elab "lex_lt" : tactic => withMainContext do
  let goal ← getMainGoal
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``LT.lt 4 && target.getAppArgs[0]!.isConstOf ``Nat do
    throwError "expected a strict wire bound"
  let lhs := target.getAppArgs[2]!.consumeMData
  let rhs := target.getAppArgs[3]!.consumeMData
  let mut cur := lhs
  let mut path : Option Lean.Expr := none
  for decl in ← getLCtx do
    let ty := (← instantiateMVars decl.type).consumeMData
    unless ty.isAppOfArity ``LT.lt 4 && ty.getAppArgs[0]!.isConstOf ``Nat &&
        ty.getAppArgs[2]!.consumeMData == cur do continue
    let next := ty.getAppArgs[3]!.consumeMData
    let proof := match path with
      | none => decl.toExpr
      | some p => mkApp5 (mkConst ``Nat.lt_trans) lhs cur next p decl.toExpr
    if next == rhs then
      closeMainGoal `lex_lt proof
      return
    cur := next
    path := some proof
  throwError "no increasing wire-count chain for {target}"

end LexBounds

open scoped LexBounds

section Helpers

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64} {g : W .mask}

theorem bwp_eqKW {n : Nat} {es : ESt} {a : W .u64} (c : Nat) (hc : c < 2 ^ 64) (ha : a.id < n) :
    SemBWP mem sponge CallOk V g true n es (eqKW a c) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ (V o.id).getLsbD 0 = decide ((V a.id).toNat = c)) := by
  unfold eqKW
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k n1 _ _ ⟨hn1, hk, _, hkv⟩
  refine (SemBWP.of_semWP (wp_eqW (by lex_lt) (by lex_lt))).weaken ?_
  intro o n' _ _ ⟨hn', ho, _, hov⟩
  refine ⟨by lex_lt, ho, ?_⟩
  rw [hov, maskOf_getLsbD_zero, hkv]
  apply decide_eq_decide.mpr
  constructor
  · intro h; rw [h, toNat_ofNat_lt c hc]
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h, toNat_ofNat_lt c hc]

theorem bwp_ltKW {n : Nat} {es : ESt} {a : W .u64} (c : Nat) (hc : c < 2 ^ 64) (ha : a.id < n) :
    SemBWP mem sponge CallOk V g true n es (ltKW a c) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ (V o.id).getLsbD 0 = decide ((V a.id).toNat < c)) := by
  unfold ltKW
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k n1 _ _ ⟨hn1, hk, _, hkv⟩
  refine (SemBWP.of_semWP (wp_ltW (by lex_lt) (by lex_lt))).weaken ?_
  intro o n' _ _ ⟨hn', ho, _, hov⟩
  refine ⟨by lex_lt, ho, ?_⟩
  rw [hov, maskOf_getLsbD_zero, hkv, toNat_ofNat_lt c hc]

theorem bwp_geKW {n : Nat} {es : ESt} {a : W .u64} (c : Nat) (hc : c < 2 ^ 64) (ha : a.id < n) :
    SemBWP mem sponge CallOk V g true n es (geKW a c) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ (V o.id).getLsbD 0 = decide (c ≤ (V a.id).toNat)) := by
  unfold geKW
  refine (bwp_ltKW c hc ha).step ?_
  intro m n1 _ _ ⟨hn1, hm, hmv⟩
  refine (SemBWP.of_semWP (wp_notW (by lex_lt))).weaken ?_
  intro o n' _ _ ⟨hn', ho, _, hov⟩
  refine ⟨by lex_lt, ho, ?_⟩
  rw [hov, not_bit, hmv]
  by_cases h : (V a.id).toNat < c <;> simp [h] <;> omega

theorem bwp_rangeW {n : Nat} {es : ESt} {a : W .u64} (lo hi : Nat) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64)
    (ha : a.id < n) :
    SemBWP mem sponge CallOk V g true n es (rangeW a lo hi) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ (V o.id).getLsbD 0 = decide (lo ≤ (V a.id).toNat ∧ (V a.id).toNat < hi)) := by
  unfold rangeW
  refine (bwp_geKW lo hlo ha).step ?_
  intro m1 n1 _ _ ⟨hn1, hm1, hm1v⟩
  refine (bwp_ltKW hi hhi (by lex_lt)).step ?_
  intro m2 n2 _ _ ⟨hn2, hm2, hm2v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).weaken ?_
  intro o n' _ _ ⟨hn', ho, _, hov⟩
  refine ⟨by lex_lt, ho, ?_⟩
  rw [hov, BitVec.getLsbD_and, hm1v, hm2v, Bool.decide_and]

theorem bwp_inW {a : W .u64} : ∀ (cs : List Nat) (n : Nat) (es : ESt), (∀ c ∈ cs, c < 2 ^ 64) → a.id < n →
    SemBWP mem sponge CallOk V g true n es (inW a cs) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ (V o.id).getLsbD 0 = decide ((V a.id).toNat ∈ cs))
  | [], n, es, _, _ => by
    simp only [inW]
    refine (SemBWP.of_semWP wp_falseW).weaken ?_
    intro o n' _ _ ⟨hn', ho, _, hov⟩
    exact ⟨hn', ho, by rw [hov, maskOf_getLsbD_zero]; simp⟩
  | c :: cs, n, es, hcs, ha => by
    simp only [inW]
    refine (bwp_eqKW c (hcs c (by simp)) ha).step ?_
    intro e n1 es1 _ ⟨hn1, he, hev⟩
    refine (bwp_inW cs n1 es1 (fun c' h => hcs c' (by simp [h])) (by lex_lt)).step ?_
    intro r n2 _ _ ⟨hn2, hr, hrv⟩
    refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).weaken ?_
    intro o n' _ _ ⟨hn', ho, _, hov⟩
    refine ⟨by lex_lt, ho, ?_⟩
    rw [hov, BitVec.getLsbD_or, hev, hrv]
    simp [List.mem_cons]

theorem bwp_hexW {n : Nat} {es : ESt} {x : W .u64} (hx : x.id < n) :
    SemBWP mem sponge CallOk V g true n es (hexW x) (fun o n' _ =>
      n < n' ∧ o.1.id < n' ∧ o.2.id < n' ∧
      (V o.1.id).getLsbD 0 = (hexAny (V x.id).toNat).isSome ∧
      V o.2.id = BitVec.ofNat 64 ((hexAny (V x.id).toNat).getD 0)) := by
  unfold hexW
  refine (bwp_rangeW 48 58 (by decide) (by decide) hx).step ?_
  intro r1 n1 _ _ ⟨hn1, hr1, hr1v⟩
  refine (bwp_rangeW 97 103 (by decide) (by decide) (by lex_lt)).step ?_
  intro r2 n2 _ _ ⟨hn2, hr2, hr2v⟩
  refine (bwp_rangeW 65 71 (by decide) (by decide) (by lex_lt)).step ?_
  intro r3 n3 _ _ ⟨hn3, hr3, hr3v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro o1 n4 _ _ ⟨hn4, ho1, _, ho1v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro hd n5 _ _ ⟨hn5, hhd, _, hhdv⟩
  refine (SemBWP.of_semWP (wp_subKW (by lex_lt))).step ?_
  intro d1 n6 _ _ ⟨hn6, hd1, _, hd1v⟩
  refine (SemBWP.of_semWP (wp_subKW (by lex_lt))).step ?_
  intro d2 n7 _ _ ⟨hn7, hd2, _, hd2v⟩
  refine (SemBWP.of_semWP (wp_subKW (by lex_lt))).step ?_
  intro d3 n8 _ _ ⟨hn8, hd3, _, hd3v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro z n9 _ _ ⟨hn9, hz, _, hzv⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro m3 n10 _ _ ⟨hn10, hm3, _, hm3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro m2 n11 _ _ ⟨hn11, hm2, _, hm2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro d n12 _ _ ⟨hn12, hdd, _, hdv⟩
  refine SemBWP.pure (fun _ _ _ => ⟨by lex_lt, by show hd.id < _; lex_lt, by show d.id < _; lex_lt, ?_, ?_⟩)
  · show (V hd.id).getLsbD 0 = _
    rw [hhdv, BitVec.getLsbD_or, ho1v, BitVec.getLsbD_or, hr1v, hr2v, hr3v]
    unfold hexAny
    by_cases h1 : 48 ≤ (V x.id).toNat ∧ (V x.id).toNat ≤ 57
    · simp [h1, show (V x.id).toNat < 58 by omega]
    · by_cases h2 : 97 ≤ (V x.id).toNat ∧ (V x.id).toNat ≤ 102
      · simp [h1, h2, show (V x.id).toNat < 103 by omega]
      · by_cases h3 : 65 ≤ (V x.id).toNat ∧ (V x.id).toNat ≤ 70
        · simp [h1, h2, h3, show (V x.id).toNat < 71 by omega]
        · simp [h1, h2, h3]; omega
  · show V d.id = _
    rw [hdv, hm2v, hm3v, hr1v, hr2v, hr3v, hd1v, hd2v, hd3v, hzv]
    have hsub : ∀ c : Nat, c ≤ (V x.id).toNat → c < 2 ^ 64 →
        V x.id - BitVec.ofNat 64 c = BitVec.ofNat 64 ((V x.id).toNat - c) := by
      intro c hc hc64
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, toNat_ofNat_lt c hc64]; exact hc),
        toNat_ofNat_lt c hc64, toNat_ofNat_lt _ (by have := (V x.id).isLt; omega)]
    unfold hexAny
    by_cases h1 : 48 ≤ (V x.id).toNat ∧ (V x.id).toNat ≤ 57
    · simp only [show 48 ≤ (V x.id).toNat ∧ (V x.id).toNat < 58 by omega, decide_true, ↓reduceIte, h1,
        Option.getD_some]
      exact hsub 48 h1.1 (by decide)
    · by_cases h2 : 97 ≤ (V x.id).toNat ∧ (V x.id).toNat ≤ 102
      · simp only [show ¬ (48 ≤ (V x.id).toNat ∧ (V x.id).toNat < 58) by omega,
          show 97 ≤ (V x.id).toNat ∧ (V x.id).toNat < 103 by omega, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, h1, h2, Option.getD_some]
        exact hsub 87 (by omega) (by decide)
      · by_cases h3 : 65 ≤ (V x.id).toNat ∧ (V x.id).toNat ≤ 70
        · simp only [show ¬ (48 ≤ (V x.id).toNat ∧ (V x.id).toNat < 58) by omega,
            show ¬ (97 ≤ (V x.id).toNat ∧ (V x.id).toNat < 103) by omega,
            show 65 ≤ (V x.id).toNat ∧ (V x.id).toNat < 71 by omega, decide_true, decide_false,
            Bool.false_eq_true, ↓reduceIte, h1, h2, h3, Option.getD_some]
          exact hsub 55 (by omega) (by decide)
        · simp only [show ¬ (48 ≤ (V x.id).toNat ∧ (V x.id).toNat < 58) by omega,
            show ¬ (97 ≤ (V x.id).toNat ∧ (V x.id).toNat < 103) by omega,
            show ¬ (65 ≤ (V x.id).toNat ∧ (V x.id).toNat < 71) by omega, decide_false,
            Bool.false_eq_true, ↓reduceIte, h1, h2, h3, Option.getD_none]

end Helpers

/-! ## 4. A code point's canonical bytes -/

/-- How many canonical bytes `json_cp` lays for the code point `p`. -/
def cpLenW (p : BitVec 64) : BitVec 64 :=
  if 0x10000 ≤ p.toNat then 4#64 else if 0x800 ≤ p.toNat then 3#64 else if 0x80 ≤ p.toNat then 2#64
  else if p.toNat ∈ [34, 92, 8, 9, 10, 12, 13] then 2#64 else if p.toNat < 32 then 6#64 else 1#64

/-- The letter of a short escape. -/
def cpLetter (p : BitVec 64) : BitVec 64 :=
  if p.toNat = 8 then 98#64 else if p.toNat = 9 then 116#64 else if p.toNat = 10 then 110#64
  else if p.toNat = 12 then 102#64 else if p.toNat = 13 then 114#64 else p

/-- The six words `json_cp` compares with the stream: the first `cpLenW p` are the canonical
bytes of `p`. -/
def cpE (p : BitVec 64) : List (BitVec 64) :=
  let c4 := decide (0x10000 ≤ p.toNat)
  let c3 := decide (0x800 ≤ p.toNat)
  let c2 := decide (0x80 ≤ p.toNat)
  let cs := decide (p.toNat ∈ [34, 92, 8, 9, 10, 12, 13])
  let lt32 := decide (p.toNat < 32)
  let t0 := 0x80#64 + (p &&& 63#64)
  let t6 := 0x80#64 + ((p >>> 6) &&& 63#64)
  let t12 := 0x80#64 + ((p >>> 12) &&& 63#64)
  let lo := p &&& 15#64
  [if c4 then (p >>> 18) + 0xF0#64 else if c3 then (p >>> 12) + 0xE0#64 else if c2 then (p >>> 6) + 0xC0#64
    else if cs || lt32 then 92#64 else p,
   if c4 then t12 else if c3 then t6 else if c2 then t0 else if cs then cpLetter p else 117#64,
   if c4 then t6 else if c3 then t0 else 48#64,
   if c4 then t0 else 48#64,
   (p >>> 4) + 48#64,
   if lo.toNat < 10 then lo + 48#64 else lo + 87#64]

/-- The property `json_cp`'s words have: its length and bytes are `cpCanon`'s. -/
def CpOk (p : BitVec 64) : Prop :=
  (cpLenW p).toNat = (cpCanon p.toNat).length ∧
    ∀ i < (cpCanon p.toNat).length, ((cpE p).getD i 0#64).toNat = (cpCanon p.toNat).getD i 0

instance (p : BitVec 64) : Decidable (CpOk p) := by unfold CpOk; infer_instance

/-- Below `0x80` (the escapes and single bytes), checked on every code point. -/
theorem cpOk_small : ∀ v < 128, CpOk (BitVec.ofNat 64 v) := by decide +kernel

theorem shr_and_toNat (p : BitVec 64) (k : Nat) (m : Nat) (hm : m + 1 < 2 ^ 64) (hm2 : ∃ j, m + 1 = 2 ^ j) :
    ((p >>> k) &&& BitVec.ofNat 64 m).toNat = p.toNat / 2 ^ k % (m + 1) := by
  obtain ⟨j, hj⟩ := hm2
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ofNat_lt m (by omega),
    show m = 2 ^ j - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, ← hj, show m + 1 - 1 + 1 = m + 1 by omega]

theorem shr_toNat (p : BitVec 64) (k : Nat) : (p >>> k).toNat = p.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem add_small_toNat (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat :=
  toNat_add_lt a b h

/-- **`json_cp`'s words are the code point's canonical bytes**, for every code point. -/
theorem cpOk (p : BitVec 64) (hp : p.toNat < 0x110000) : CpOk p := by
  by_cases hs : p.toNat < 128
  · have := cpOk_small p.toNat hs
    rwa [ofNat_toNat_eq] at this
  have e0 : ((p &&& 63#64)).toNat = p.toNat % 64 := by
    have := shr_and_toNat p 0 63 (by decide) ⟨6, rfl⟩
    simpa using this
  have e6 := shr_and_toNat p 6 63 (by decide) ⟨6, rfl⟩
  have e12 := shr_and_toNat p 12 63 (by decide) ⟨6, rfl⟩
  have s6 := shr_toNat p 6
  have s12 := shr_toNat p 12
  have s18 := shr_toNat p 18
  have hpl := p.isLt
  have ht0 : (0x80#64 + (p &&& 63#64)).toNat = 0x80 + p.toNat % 64 := by
    rw [add_small_toNat _ _ (by rw [e0]; show 128 + _ < _; omega), e0]; rfl
  have ht6 : (0x80#64 + ((p >>> 6) &&& 63#64)).toNat = 0x80 + p.toNat / 64 % 64 := by
    rw [add_small_toNat _ _ (by rw [e6]; show 128 + _ < _; omega), e6]; rfl
  have ht12 : (0x80#64 + ((p >>> 12) &&& 63#64)).toNat = 0x80 + p.toNat / 4096 % 64 := by
    rw [add_small_toNat _ _ (by rw [e12]; show 128 + _ < _; omega), e12]; rfl
  unfold CpOk
  rw [cpCanon_big _ (by omega)]
  unfold cpLenW cpE utf8Enc
  by_cases h4 : 0x10000 ≤ p.toNat
  · have hl : ((p >>> 18) + 0xF0#64).toNat = 0xF0 + p.toNat / 262144 := by
      rw [add_small_toNat _ _ (by rw [s18]; show _ + 240 < _; omega), s18]; show _ + 240 = _; omega
    simp only [h4, decide_true, ↓reduceIte, show ¬ p.toNat < 0x80 by omega, show ¬ p.toNat < 0x800 by omega,
      show ¬ p.toNat < 0x10000 by omega, List.length_cons, List.length_nil]
    refine ⟨rfl, fun i hi => ?_⟩
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · simp [hl]
    · simp [ht12]
    · simp [ht6]
    · simp [ht0]
  · by_cases h3 : 0x800 ≤ p.toNat
    · have hl : ((p >>> 12) + 0xE0#64).toNat = 0xE0 + p.toNat / 4096 := by
        rw [add_small_toNat _ _ (by rw [s12]; show _ + 224 < _; omega), s12]; show _ + 224 = _; omega
      simp only [h4, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
        show ¬ p.toNat < 0x80 by omega, show ¬ p.toNat < 0x800 by omega,
        show p.toNat < 0x10000 by omega, List.length_cons, List.length_nil]
      refine ⟨rfl, fun i hi => ?_⟩
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · simp [hl]
      · simp [ht6]
      · simp [ht0]
    · have hl : ((p >>> 6) + 0xC0#64).toNat = 0xC0 + p.toNat / 64 := by
        rw [add_small_toNat _ _ (by rw [s6]; show _ + 192 < _; omega), s6]; show _ + 192 = _; omega
      simp only [h4, h3, show 0x80 ≤ p.toNat by omega, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte, show ¬ p.toNat < 0x80 by omega, show p.toNat < 0x800 by omega, List.length_cons,
        List.length_nil]
      refine ⟨rfl, fun i hi => ?_⟩
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp [hl]
      · simp [ht0]

/-- The mask of "byte `i` of the run from `q` is `e`, or the run is shorter than `i + 1`". -/
def chkW (cb q len : W .u64) (i : Nat) (e : W .u64) : SemM (W .mask) := do
  let qi ← addKW q (BitVec.ofNat 64 i)
  let b ← byteAtW cb qi
  let r ← ltKW len (i + 1)
  let x ← eqW b e
  orW r x

theorem bwp_chkW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {g : W .mask} {n : Nat} {es : ESt} {cb q len e : W .u64} (i : Nat) (hi : i < 16)
    (hcb : cb.id < n) (hq : q.id < n) (hlen : len.id < n) (he : e.id < n) (hq60 : (V q.id).toNat < 2 ^ 60) :
    SemBWP mem sponge CallOk V g true n es (chkW cb q len i e) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ ((V o.id).getLsbD 0 = true → i < (V len.id).toNat →
        streamByte mem (V cb.id) ((V q.id).toNat + i) = (V e.id).toNat)) := by
  unfold chkW
  refine (SemBWP.of_semWP (wp_addKW hq)).step ?_
  intro qi n1 _ _ ⟨hn1, hqi, _, hqiv⟩
  refine (bwp_byteAtW (by lex_lt) hqi).step ?_
  intro b n2 _ _ ⟨hn2, hb, hbv⟩
  refine (bwp_ltKW (i + 1) (by omega) (by lex_lt)).step ?_
  intro r n3 _ _ ⟨hn3, hr, hrv⟩
  refine (SemBWP.of_semWP (wp_eqW (by lex_lt) (by lex_lt))).step ?_
  intro x n4 _ _ ⟨hn4, hx, _, hxv⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).weaken ?_
  intro o n' _ _ ⟨hn', ho, _, hov⟩
  refine ⟨by lex_lt, ho, fun hbit hil => ?_⟩
  rw [hov, BitVec.getLsbD_or, hrv, hxv, maskOf_getLsbD_zero] at hbit
  simp only [show ¬ (V len.id).toNat < i + 1 by omega, decide_false, Bool.false_or, decide_eq_true_eq] at hbit
  rw [hbv, hqiv, toNat_addK _ i (by omega)] at hbit
  have := congrArg BitVec.toNat hbit
  rwa [toNat_ofNat_lt _ (by have := streamByte_lt mem (V cb.id) ((V q.id).toNat + i); omega)] at this

theorem streamBytes_of_getD (mem : Heap) (base : BitVec 64) :
    ∀ (l : Bytes) (q : Nat), (∀ i < l.length, streamByte mem base (q + i) = l.getD i 0) →
      streamBytes mem base q l.length = l
  | [], _, _ => rfl
  | x :: l, q, h => by
    rw [List.length_cons, streamBytes_succ]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getD_cons_zero] at h0
    rw [h0, streamBytes_of_getD mem base l (q + 1) (fun i hi => by
      have := h (i + 1) (by simp; omega)
      rw [show q + (i + 1) = q + 1 + i by omega] at this
      simpa using this)]

/-- The UTF-8 pieces of a code point: the lead bytes of a four-, three- and two-byte encoding and
the continuation bytes of bits `0 .. 5`, `6 .. 11`, `12 .. 17`. -/
structure Utf8Words where
  l4 : W .u64
  l3 : W .u64
  l2 : W .u64
  t0 : W .u64
  t6 : W .u64
  t12 : W .u64

def utf8W (p : W .u64) : SemM Utf8Words := do
  let s6 ← shrW p 6
  let s12 ← shrW p 12
  let s18 ← shrW p 18
  let m63 ← constW 63#64
  let p0 ← andW p m63
  let p6 ← andW s6 m63
  let p12 ← andW s12 m63
  let k80 ← constW 0x80#64
  let t0 ← addW k80 p0
  let t6 ← addW k80 p6
  let t12 ← addW k80 p12
  let l4 ← addKW s18 0xF0#64
  let l3 ← addKW s12 0xE0#64
  let l2 ← addKW s6 0xC0#64
  pure ⟨l4, l3, l2, t0, t6, t12⟩

theorem bwp_utf8W {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {g : W .mask} {n : Nat} {es : ESt} {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g true n es (utf8W p) (fun o n' _ =>
      n < n' ∧ o.l4.id < n' ∧ o.l3.id < n' ∧ o.l2.id < n' ∧ o.t0.id < n' ∧ o.t6.id < n' ∧ o.t12.id < n' ∧
      V o.l4.id = (V p.id >>> 18) + 0xF0#64 ∧ V o.l3.id = (V p.id >>> 12) + 0xE0#64 ∧
      V o.l2.id = (V p.id >>> 6) + 0xC0#64 ∧ V o.t0.id = 0x80#64 + (V p.id &&& 63#64) ∧
      V o.t6.id = 0x80#64 + ((V p.id >>> 6) &&& 63#64) ∧ V o.t12.id = 0x80#64 + ((V p.id >>> 12) &&& 63#64)) := by
  unfold utf8W
  refine (SemBWP.of_semWP (wp_shrW hp)).step ?_
  intro s6 n1 _ _ ⟨hn1, hs6, _, hs6v⟩
  refine (SemBWP.of_semWP (wp_shrW (by lex_lt))).step ?_
  intro s12 n2 _ _ ⟨hn2, hs12, _, hs12v⟩
  refine (SemBWP.of_semWP (wp_shrW (by lex_lt))).step ?_
  intro s18 n3 _ _ ⟨hn3, hs18, _, hs18v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro m63 n4 _ _ ⟨hn4, hm63, _, hm63v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro p0 n5 _ _ ⟨hn5, hp0, _, hp0v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro p6 n6 _ _ ⟨hn6, hp6, _, hp6v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro p12 n7 _ _ ⟨hn7, hp12, _, hp12v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k80 n8 _ _ ⟨hn8, hk80, _, hk80v⟩
  refine (SemBWP.of_semWP (wp_addW (by lex_lt) (by lex_lt))).step ?_
  intro t0 n9 _ _ ⟨hn9, ht0, _, ht0v⟩
  refine (SemBWP.of_semWP (wp_addW (by lex_lt) (by lex_lt))).step ?_
  intro t6 n10 _ _ ⟨hn10, ht6, _, ht6v⟩
  refine (SemBWP.of_semWP (wp_addW (by lex_lt) (by lex_lt))).step ?_
  intro t12 n11 _ _ ⟨hn11, ht12, _, ht12v⟩
  refine (SemBWP.of_semWP (wp_addKW (by lex_lt))).step ?_
  intro l4 n12 _ _ ⟨hn12, hl4, _, hl4v⟩
  refine (SemBWP.of_semWP (wp_addKW (by lex_lt))).step ?_
  intro l3 n13 _ _ ⟨hn13, hl3, _, hl3v⟩
  refine (SemBWP.of_semWP (wp_addKW (by lex_lt))).step ?_
  intro l2 n14 _ _ ⟨hn14, hl2, _, hl2v⟩
  refine SemBWP.pure (fun _ _ _ => ⟨by lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt,
    by dsimp only; lex_lt, by dsimp only; lex_lt,
    by dsimp only; lex_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;> dsimp only
  · rw [hl4v, hs18v]; rfl
  · rw [hl3v, hs12v]; rfl
  · rw [hl2v, hs6v]; rfl
  · rw [ht0v, hk80v, hp0v, hm63v]
  · rw [ht6v, hk80v, hp6v, hm63v, hs6v]; rfl
  · rw [ht12v, hk80v, hp12v, hm63v, hs12v]; rfl

/-- The letter of `p`'s short escape (`p` itself for `"` and `\`). -/
def letterW (p : W .u64) : SemM (W .u64) := do
  let x8 ← eqKW p 8
  let x9 ← eqKW p 9
  let x10 ← eqKW p 10
  let x12 ← eqKW p 12
  let x13 ← eqKW p 13
  let k98 ← constW 98#64
  let k116 ← constW 116#64
  let k110 ← constW 110#64
  let k102 ← constW 102#64
  let k114 ← constW 114#64
  let y5 ← muxW x13 k114 p
  let y4 ← muxW x12 k102 y5
  let y3 ← muxW x10 k110 y4
  let y2 ← muxW x9 k116 y3
  muxW x8 k98 y2

theorem bwp_letterW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {g : W .mask} {n : Nat} {es : ESt} {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g true n es (letterW p) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ V o.id = cpLetter (V p.id)) := by
  unfold letterW
  refine (bwp_eqKW 8 (by decide) hp).step ?_
  intro x8 n1 _ _ ⟨hn1, hx8, hx8v⟩
  refine (bwp_eqKW 9 (by decide) (by lex_lt)).step ?_
  intro x9 n2 _ _ ⟨hn2, hx9, hx9v⟩
  refine (bwp_eqKW 10 (by decide) (by lex_lt)).step ?_
  intro x10 n3 _ _ ⟨hn3, hx10, hx10v⟩
  refine (bwp_eqKW 12 (by decide) (by lex_lt)).step ?_
  intro x12 n4 _ _ ⟨hn4, hx12, hx12v⟩
  refine (bwp_eqKW 13 (by decide) (by lex_lt)).step ?_
  intro x13 n5 _ _ ⟨hn5, hx13, hx13v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k98 n6 _ _ ⟨hn6, hk98, _, hk98v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k116 n7 _ _ ⟨hn7, hk116, _, hk116v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k110 n8 _ _ ⟨hn8, hk110, _, hk110v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k102 n9 _ _ ⟨hn9, hk102, _, hk102v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k114 n10 _ _ ⟨hn10, hk114, _, hk114v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro y5 n11 _ _ ⟨hn11, hy5, _, hy5v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro y4 n12 _ _ ⟨hn12, hy4, _, hy4v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro y3 n13 _ _ ⟨hn13, hy3, _, hy3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro y2 n14 _ _ ⟨hn14, hy2, _, hy2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).weaken ?_
  intro o n' _ _ ⟨hn', ho, _, hov⟩
  refine ⟨by lex_lt, ho, ?_⟩
  rw [hov, hy2v, hy3v, hy4v, hy5v, hx8v, hx9v, hx10v, hx12v, hx13v, hk98v, hk116v, hk110v, hk102v, hk114v]
  simp only [cpLetter, decide_eq_true_eq]

/-- The six words and the length `json_cp` compares, as `cpE` and `cpLenW`. -/
structure CpWords where
  e0 : W .u64
  e1 : W .u64
  e2 : W .u64
  e3 : W .u64
  e4 : W .u64
  e5 : W .u64
  len : W .u64

def cpWordsW (p : W .u64) : SemM CpWords := do
  let c4 ← geKW p 0x10000
  let c3 ← geKW p 0x800
  let c2 ← geKW p 0x80
  let cs ← inW p [34, 92, 8, 9, 10, 12, 13]
  let lt32 ← ltKW p 32
  let u ← utf8W p
  let letter ← letterW p
  let k92 ← constW 92#64
  let k117 ← constW 117#64
  let k48 ← constW 48#64
  let esc ← orW cs lt32
  let a1 ← muxW esc k92 p
  let a2 ← muxW c2 u.l2 a1
  let a3 ← muxW c3 u.l3 a2
  let e0 ← muxW c4 u.l4 a3
  let f1 ← muxW cs letter k117
  let f2 ← muxW c2 u.t0 f1
  let f3 ← muxW c3 u.t6 f2
  let e1 ← muxW c4 u.t12 f3
  let g1 ← muxW c3 u.t0 k48
  let e2 ← muxW c4 u.t6 g1
  let e3 ← muxW c4 u.t0 k48
  let s4 ← shrW p 4
  let e4 ← addKW s4 48#64
  let m15 ← constW 15#64
  let lo ← andW p m15
  let lo10 ← ltKW lo 10
  let d1 ← addKW lo 48#64
  let d2 ← addKW lo 87#64
  let e5 ← muxW lo10 d1 d2
  let k1 ← constW 1#64
  let k2 ← constW 2#64
  let k3 ← constW 3#64
  let k4 ← constW 4#64
  let k6 ← constW 6#64
  let m1 ← muxW lt32 k6 k1
  let m2 ← muxW cs k2 m1
  let m3 ← muxW c2 k2 m2
  let m4 ← muxW c3 k3 m3
  let len ← muxW c4 k4 m4
  pure ⟨e0, e1, e2, e3, e4, e5, len⟩

theorem bwp_cpWordsW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {g : W .mask} {n : Nat} {es : ESt} {p : W .u64} (hp : p.id < n) :
    SemBWP mem sponge CallOk V g true n es (cpWordsW p) (fun o n' _ =>
      n < n' ∧ o.e0.id < n' ∧ o.e1.id < n' ∧ o.e2.id < n' ∧ o.e3.id < n' ∧ o.e4.id < n' ∧ o.e5.id < n' ∧
      o.len.id < n' ∧ [V o.e0.id, V o.e1.id, V o.e2.id, V o.e3.id, V o.e4.id, V o.e5.id] = cpE (V p.id) ∧
      V o.len.id = cpLenW (V p.id)) := by
  unfold cpWordsW
  refine (bwp_geKW 0x10000 (by decide) hp).step ?_
  intro c4 n1 _ _ ⟨hn1, hc4, hc4v⟩
  refine (bwp_geKW 0x800 (by decide) (by lex_lt)).step ?_
  intro c3 n2 _ _ ⟨hn2, hc3, hc3v⟩
  refine (bwp_geKW 0x80 (by decide) (by lex_lt)).step ?_
  intro c2 n3 _ _ ⟨hn3, hc2, hc2v⟩
  refine (bwp_inW _ _ _ (by decide) (by lex_lt)).step ?_
  intro cs n4 _ _ ⟨hn4, hcs, hcsv⟩
  refine (bwp_ltKW 32 (by decide) (by lex_lt)).step ?_
  intro lt32 n5 _ _ ⟨hn5, hlt32, hlt32v⟩
  refine (bwp_utf8W (by lex_lt)).step ?_
  intro u n6 _ _ ⟨hn6, hul4, hul3, hul2, hut0, hut6, hut12, hl4v, hl3v, hl2v, ht0v, ht6v, ht12v⟩
  refine (bwp_letterW (by lex_lt)).step ?_
  intro letter n7 _ _ ⟨hn7, hletter, hletterv⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k92 n8 _ _ ⟨hn8, hk92, _, hk92v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k117 n9 _ _ ⟨hn9, hk117, _, hk117v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k48 n10 _ _ ⟨hn10, hk48, _, hk48v⟩
  refine (SemBWP.of_semWP (wp_orW (by lex_lt) (by lex_lt))).step ?_
  intro esc n11 _ _ ⟨hn11, hesc, _, hescv⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro a1 n12 _ _ ⟨hn12, ha1, _, ha1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro a2 n13 _ _ ⟨hn13, ha2, _, ha2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro a3 n14 _ _ ⟨hn14, ha3, _, ha3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro e0 n15 _ _ ⟨hn15, he0, _, he0v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro f1 n16 _ _ ⟨hn16, hf1, _, hf1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro f2 n17 _ _ ⟨hn17, hf2, _, hf2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro f3 n18 _ _ ⟨hn18, hf3, _, hf3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro e1 n19 _ _ ⟨hn19, he1, _, he1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro g1 n20 _ _ ⟨hn20, hg1, _, hg1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro e2 n21 _ _ ⟨hn21, he2, _, he2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro e3 n22 _ _ ⟨hn22, he3, _, he3v⟩
  refine (SemBWP.of_semWP (wp_shrW (by lex_lt))).step ?_
  intro s4 n23 _ _ ⟨hn23, hs4, _, hs4v⟩
  refine (SemBWP.of_semWP (wp_addKW (by lex_lt))).step ?_
  intro e4 n24 _ _ ⟨hn24, he4, _, he4v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro m15 n25 _ _ ⟨hn25, hm15, _, hm15v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro lo n26 _ _ ⟨hn26, hlo, _, hlov⟩
  refine (bwp_ltKW 10 (by decide) (by lex_lt)).step ?_
  intro lo10 n27 _ _ ⟨hn27, hlo10, hlo10v⟩
  refine (SemBWP.of_semWP (wp_addKW (by lex_lt))).step ?_
  intro d1 n28 _ _ ⟨hn28, hd1, _, hd1v⟩
  refine (SemBWP.of_semWP (wp_addKW (by lex_lt))).step ?_
  intro d2 n29 _ _ ⟨hn29, hd2, _, hd2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro e5 n30 _ _ ⟨hn30, he5, _, he5v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k1 n31 _ _ ⟨hn31, hk1, _, hk1v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k2 n32 _ _ ⟨hn32, hk2, _, hk2v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k3 n33 _ _ ⟨hn33, hk3, _, hk3v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k4 n34 _ _ ⟨hn34, hk4, _, hk4v⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro k6 n35 _ _ ⟨hn35, hk6, _, hk6v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro m1 n36 _ _ ⟨hn36, hm1, _, hm1v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro m2 n37 _ _ ⟨hn37, hm2, _, hm2v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro m3 n38 _ _ ⟨hn38, hm3, _, hm3v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro m4 n39 _ _ ⟨hn39, hm4, _, hm4v⟩
  refine (SemBWP.of_semWP (wp_muxW (by lex_lt) (by lex_lt) (by lex_lt))).step ?_
  intro len n40 _ _ ⟨hn40, hlen, _, hlenv⟩
  refine SemBWP.pure (fun _ _ _ => ⟨by lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt,
    by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, by dsimp only; lex_lt, ?_, ?_⟩)
  · dsimp only
    rw [he0v, ha3v, ha2v, ha1v, hescv, he1v, hf3v, hf2v, hf1v, he2v, hg1v, he3v, he4v, hs4v, he5v, hd1v, hd2v,
      hlo10v, hlov, hm15v, hl4v, hl3v, hl2v, ht0v, ht6v, ht12v, hletterv, hk92v, hk117v, hk48v,
      BitVec.getLsbD_or, hc4v, hc3v, hc2v, hcsv, hlt32v]
    simp only [cpE, decide_eq_true_eq, Bool.or_eq_true, show (4 : UInt8).toNat = 4 from rfl]
  · dsimp only
    rw [hlenv, hm4v, hm3v, hm2v, hm1v, hk1v, hk2v, hk3v, hk4v, hk6v, hc4v, hc3v, hc2v, hcsv, hlt32v]
    simp only [cpLenW, decide_eq_true_eq]

/-- The mask of "the first `len` (at most six) bytes of the stream at `cb` from `q` are the words". -/
def cpChkW (cb q : W .u64) (w : CpWords) : SemM (W .mask) := do
  let o0 ← chkW cb q w.len 0 w.e0
  let o1 ← chkW cb q w.len 1 w.e1
  let o2 ← chkW cb q w.len 2 w.e2
  let o3 ← chkW cb q w.len 3 w.e3
  let o4 ← chkW cb q w.len 4 w.e4
  let o5 ← chkW cb q w.len 5 w.e5
  let u1 ← andW o0 o1
  let u2 ← andW u1 o2
  let u3 ← andW u2 o3
  let u4 ← andW u3 o4
  andW u4 o5

theorem bwp_cpChkW {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → BitVec 64}
    {g : W .mask} {n : Nat} {es : ESt} {cb q : W .u64} {w : CpWords}
    (hcb : cb.id < n) (hq : q.id < n) (h0 : w.e0.id < n) (h1 : w.e1.id < n) (h2 : w.e2.id < n)
    (h3 : w.e3.id < n) (h4 : w.e4.id < n) (h5 : w.e5.id < n) (hl : w.len.id < n)
    (hq60 : (V q.id).toNat < 2 ^ 60) :
    SemBWP mem sponge CallOk V g true n es (cpChkW cb q w) (fun o n' _ =>
      n < n' ∧ o.id < n' ∧ ((V o.id).getLsbD 0 = true → ∀ i < (V w.len.id).toNat, i < 6 →
        streamByte mem (V cb.id) ((V q.id).toNat + i) =
          ([V w.e0.id, V w.e1.id, V w.e2.id, V w.e3.id, V w.e4.id, V w.e5.id].getD i 0#64).toNat)) := by
  unfold cpChkW
  refine (bwp_chkW 0 (by decide) hcb hq hl h0 hq60).step ?_
  intro o0 n1 _ _ ⟨hn1, ho0, ho0v⟩
  refine (bwp_chkW 1 (by decide) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) hq60).step ?_
  intro o1 n2 _ _ ⟨hn2, ho1, ho1v⟩
  refine (bwp_chkW 2 (by decide) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) hq60).step ?_
  intro o2 n3 _ _ ⟨hn3, ho2, ho2v⟩
  refine (bwp_chkW 3 (by decide) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) hq60).step ?_
  intro o3 n4 _ _ ⟨hn4, ho3, ho3v⟩
  refine (bwp_chkW 4 (by decide) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) hq60).step ?_
  intro o4 n5 _ _ ⟨hn5, ho4, ho4v⟩
  refine (bwp_chkW 5 (by decide) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt) hq60).step ?_
  intro o5 n6 _ _ ⟨hn6, ho5, ho5v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro u1 n7 _ _ ⟨hn7, hu1, _, hu1v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro u2 n8 _ _ ⟨hn8, hu2, _, hu2v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro u3 n9 _ _ ⟨hn9, hu3, _, hu3v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).step ?_
  intro u4 n10 _ _ ⟨hn10, hu4, _, hu4v⟩
  refine (SemBWP.of_semWP (wp_andW (by lex_lt) (by lex_lt))).weaken ?_
  intro o n' _ _ ⟨hn', ho, _, hov⟩
  refine ⟨by lex_lt, ho, fun hall i hi hi6 => ?_⟩
  rw [hov, BitVec.getLsbD_and, hu4v, BitVec.getLsbD_and, hu3v, BitVec.getLsbD_and, hu2v, BitVec.getLsbD_and,
    hu1v, BitVec.getLsbD_and] at hall
  simp only [Bool.and_eq_true] at hall
  obtain ⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hall
  obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  · exact ho0v b0 hi
  · exact ho1v b1 hi
  · exact ho2v b2 hi
  · exact ho3v b3 hi
  · exact ho4v b4 hi
  · exact ho5v b5 hi

def cpProg : SemM (W .u64) := do
  let q ← arg0W
  let p ← arg1W
  let cb ← carryInW 0
  let l ← constW limit
  requireLtW q l
  let pm ← constW (BitVec.ofNat 64 0x110000)
  requireLtW p pm
  let w ← cpWordsW p
  let ok ← cpChkW cb q w
  requireW ok
  addW q w.len

def cpSrc (id : Nat) : SemSrc := SemM.regionC id "json_cp" 1 1 cpProg

/-- `json_cp` on `(q, p)`, carried `[cb]`: the bytes of the stream at `cb` from `q` to the returned
position are the canonical bytes of the code point `p`. -/
def cpC : RegionContract
  | mem, q, p, [cb], ret =>
    q.toNat ≤ ret.toNat ∧ streamBytes mem cb q.toNat (ret.toNat - q.toNat) = cpCanon p.toNat
  | _, _, _, _, _ => True

theorem cp_satisfies (book : SemBook) (id : Nat) (C : BookContracts book) (hC : C id = cpC)
    (sponge : SpongeRel) : RegionSatisfiesContract book sponge C (cpSrc id) := by
  refine region1 book sponge C id "json_cp" cpProg ?_
  intro mem a0 a1 cb V es h0 h1 h2
  simp only [cpProg, arg0W, arg1W, carryInW]
  rw [sem_pure_bind, sem_pure_bind, sem_pure_bind]
  simp only [Nat.reduceAdd, hC]
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro l n1 _ _ ⟨hn1, hl, _, hlv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by lex_lt))).step ?_
  intro _ n2 _ _ ⟨hn2, _, hqlt⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro pm n3 _ _ ⟨hn3, hpm, _, hpmv⟩
  refine (SemBWP.of_semWP (wp_requireLtW (by dsimp only; omega) (by lex_lt))).step ?_
  intro _ n4 _ _ ⟨hn4, _, hplt⟩
  have hq60 : a0.toNat < 2 ^ 60 := by have := hqlt rfl; simp only [h0, hlv, limit_toNat] at this; exact this
  have hp : a1.toNat < 0x110000 := by
    have := hplt rfl; simp only [h1, hpmv, toNat_ofNat_lt _ (show 0x110000 < 2 ^ 64 by decide)] at this; exact this
  refine (bwp_cpWordsW (by dsimp only; omega)).step ?_
  intro w n5 _ _ ⟨hn5, he0, he1, he2, he3, he4, he5, hlen, hE, hL⟩
  refine (bwp_cpChkW (by dsimp only; omega) (by dsimp only; omega) (by lex_lt) (by lex_lt) (by lex_lt) (by lex_lt)
    (by lex_lt) (by lex_lt) (by lex_lt) (by dsimp only; rw [h0]; exact hq60)).step ?_
  intro ok n6 _ _ ⟨hn6, hok, hokv⟩
  refine (SemBWP.of_semWP (wp_requireW (by lex_lt))).step ?_
  intro _ n7 _ _ ⟨hn7, _, hreq⟩
  refine (SemBWP.of_semWP (wp_addW (by dsimp only; omega) (by lex_lt))).weaken ?_
  intro ret n8 _ _ ⟨_, _, _, hretv⟩
  simp only [h0, h1, h2] at hE hL hokv hretv
  obtain ⟨hlen6, hbytes⟩ := cpOk a1 hp
  have hLt : (V w.len.id).toNat = (cpCanon a1.toNat).length := by rw [hL, hlen6]
  have hle6 : (cpCanon a1.toNat).length ≤ 6 := cpCanon_length_le _
  have hget : ∀ i < (cpCanon a1.toNat).length, streamByte mem cb (a0.toNat + i) = (cpCanon a1.toNat).getD i 0 := by
    intro i hi
    rw [← hbytes i hi, ← hE]
    exact hokv (hreq rfl) i (by omega) (by omega)
  have hretN : (V ret.id).toNat = a0.toNat + (cpCanon a1.toNat).length := by
    rw [hretv, toNat_add_lt _ _ (by omega), hLt]
  show a0.toNat ≤ (V ret.id).toNat ∧ streamBytes mem cb a0.toNat ((V ret.id).toNat - a0.toNat) = cpCanon a1.toNat
  refine ⟨by omega, ?_⟩
  rw [hretN, Nat.add_sub_cancel_left]
  exact streamBytes_of_getD mem cb _ _ hget


end PanZk.WitnessedCall.Resp

#assert_std_axioms PanZk.WitnessedCall.Resp.lane_step PanZk.WitnessedCall.Resp.jsonLex_of_lexRun
  PanZk.WitnessedCall.Resp.cpOk PanZk.WitnessedCall.Resp.cp_satisfies
