import PanZk.OpenTheory.Check

/-!
A streaming article checker.

`checkText` reads a whole article into a string, tokenizes every line into
one list, and then runs the commands. `checkLines` reads one line at a
time: `feed` lexes a line and runs it at once, so only the store the
commands build is kept, never the text or the token list. The first
tokens are held back only as far as `consumeVersion` looks ahead (a
number, then `version`).

`checkLines_ok`: on the lines of a text, `checkLines` accepts with a
report exactly when `checkText` accepts with that report. The two may
reject with different messages, since `checkText` lexes every line before
running any. So every theorem about articles `checkText` accepts holds
for articles `checkLines` accepts.
-/

namespace PanZk.OpenTheory
/-- One line of an article as `tokenize` reads it: nothing for a blank or
comment line. -/
def lineTok (l : String) : Except String (Option Token) :=
  let s := l.trimAscii.toString
  if s.isEmpty || s.front == '#' then .ok none else (classify s).map some
/-- `tokenize` on a list of lines, numbering from `n + 1`. -/
def tokLines : List String → Nat → Except String (List (Nat × Token))
  | [], _ => .ok []
  | l :: ls, n => do
    match ← lineTok l with
    | none => tokLines ls (n + 1)
    | some t => return (n + 1, t) :: (← tokLines ls (n + 1))

theorem forIn_tok (F : String → Nat × List (Nat × Token) →
      Except String (ForInStep (Nat × List (Nat × Token))))
    (hF : ∀ line r, F line r = (lineTok line).map fun o => match o with
      | none => ForInStep.yield (r.1 + 1, r.2)
      | some t => ForInStep.yield (r.1 + 1, (r.1 + 1, t) :: r.2)) :
    ∀ (ls : List String) (n : Nat) (acc : List (Nat × Token)),
      forIn ls (n, acc) F = (tokLines ls n).map fun ts => (n + ls.length, ts.reverse ++ acc)
  | [], n, acc => by simp [tokLines, Except.map, pure, Except.pure]
  | l :: ls, n, acc => by
    rw [List.forIn_cons, hF]
    simp only [tokLines]
    cases hl : lineTok l with
    | error e => simp [Except.map, bind, Except.bind]
    | ok o =>
      cases o with
      | none =>
        simp only [Except.map, bind, Except.bind]
        rw [forIn_tok F hF ls (n + 1) acc]
        cases tokLines ls (n + 1) <;> simp [Except.map] <;> omega
      | some t =>
        simp only [Except.map, bind, Except.bind]
        rw [forIn_tok F hF ls (n + 1) ((n + 1, t) :: acc)]
        cases tokLines ls (n + 1) <;> simp [Except.map, pure, Except.pure] <;> omega

theorem tokenize_eq (text : String) : tokenize text = tokLines (text.splitOn "\n") 0 := by
  unfold tokenize
  simp only [pure, Except.pure, bind, Except.bind]
  rw [forIn_tok _ (fun line r => by
    simp only [lineTok]
    split
    · rfl
    · cases classify line.trimAscii.toString <;> rfl)]
  cases tokLines (text.splitOn "\n") 0 <;> simp [Except.map]

/-! ## Running tokens one at a time -/

/-- How far the version check has got. -/
inductive Phase where
  | start
  | held (line : Nat) (n : Int)
  | run (s : Store)

/-- The store `drive` starts from. -/
def s0 (opt : CheckOptions) (v : Nat) : Store := { Store.empty opt with version := v }

def exec1 (l : Nat) (t : Token) (s : Store) : Except String Store :=
  match execToken l t s with
  | .ok _ s' => .ok s'
  | .error e _ => .error e

def report (s : Store) : Report where
  version := s.version
  commands := s.commands
  stackSize := s.stack.length
  termCount := s.tmCount
  typeCount := s.tyCount
  exports := s.exports.reverse

def stepTok (opt : CheckOptions) : Phase → Nat × Token → Except String Phase
  | .start, (l, t) =>
    match t with
    | .num n => .ok (.held l n)
    | _ => .run <$> exec1 l t (s0 opt 5)
  | .held l n, (l', t) =>
    match t with
    | .cmd "version" =>
      if n == 5 || n == 6 then .ok (.run (s0 opt n.toNat))
      else .error s!"line {l'}: unsupported article version {n}"
    | _ => do
      let s ← exec1 l (.num n) (s0 opt 5)
      .run <$> exec1 l' t s
  | .run s, (l, t) => .run <$> exec1 l t s

def finishPh (opt : CheckOptions) : Phase → Except String Report
  | .start => .ok (report (s0 opt 5))
  | .held l n => report <$> exec1 l (.num n) (s0 opt 5)
  | .run s => .ok (report s)

/-- The checker's state between lines. -/
structure Feed where
  line : Nat
  ph : Phase

/-- Lex one line and run it. -/
def feed (opt : CheckOptions) (st : Feed) (raw : String) : Except String Feed :=
  match lineTok raw with
  | .error e => .error e
  | .ok none => .ok { st with line := st.line + 1 }
  | .ok (some t) =>
    match stepTok opt st.ph (st.line + 1, t) with
    | .ok ph => .ok { line := st.line + 1, ph }
    | .error e => .error e

/-- Check an article given as a list of lines. -/
def checkLines (opt : CheckOptions) (ls : List String) : Except String Report :=
  match ls.foldlM (feed opt) { line := 0, ph := .start } with
  | .ok st => finishPh opt st.ph
  | .error e => .error e

/-! ## Equal to `checkText` -/

theorem exec1_eq (l : Nat) (t : Token) (s : Store) :
    exec1 l t s = match execToken l t s with
      | .ok _ s' => .ok s'
      | .error e _ => .error e := rfl

/-- The run phase is `drive`'s loop. -/
theorem forIn_exec (opt : CheckOptions) (F : Nat × Token → PUnit → M (ForInStep PUnit))
    (hF : ∀ x s, F x PUnit.unit s = match execToken x.1 x.2 s with
      | .ok _ s' => .ok (ForInStep.yield PUnit.unit) s'
      | .error e s' => .error e s') :
    ∀ (ts : List (Nat × Token)) (s : Store),
      (match forIn ts PUnit.unit F s with
        | .ok _ s' => (.ok (report s') : Except String Report)
        | .error e _ => .error e) =
      (match ts.foldlM (stepTok opt) (.run s) with
        | .ok ph => finishPh opt ph
        | .error e => .error e)
  | [], s => by rw [List.forIn_nil]; rfl
  | (l, t) :: ts, s => by
    rw [List.forIn_cons]
    simp only [List.foldlM_cons, bind, EStateM.bind, hF, stepTok, exec1_eq]
    cases h : execToken l t s with
    | ok u s' =>
      simp only [Functor.map, Except.map, Except.bind]
      exact forIn_exec opt F hF ts s'
    | error e s' => simp [Functor.map, Except.map, Except.bind]

/-- Lines lexed and run one at a time are lexed all at once, then run. -/
theorem foldl_feed (opt : CheckOptions) : ∀ (ls : List String) (st : Feed) (r : Report),
    (match ls.foldlM (feed opt) st with
      | .ok st' => finishPh opt st'.ph
      | .error e => .error e) = .ok r ↔
    ∃ ts, tokLines ls st.line = .ok ts ∧
      (match ts.foldlM (stepTok opt) st.ph with
        | .ok ph => finishPh opt ph
        | .error e => .error e) = .ok r
  | [], st, r => by simp [tokLines, pure, Except.pure]
  | l :: ls, st, r => by
    simp only [List.foldlM_cons, tokLines]
    cases hl : lineTok l with
    | error e =>
      simp [feed, hl, bind, Except.bind]
    | ok o =>
      cases o with
      | none =>
        simp only [feed, hl, bind, Except.bind]
        exact foldl_feed opt ls { st with line := st.line + 1 } r
      | some t =>
        simp only [feed, hl, bind, Except.bind]
        cases hs : stepTok opt st.ph (st.line + 1, t) with
        | error e =>
          simp only [Except.bind]
          constructor
          · intro h; cases h
          · rintro ⟨ts, hts, h⟩
            cases hr : tokLines ls (st.line + 1) with
            | error e' => rw [hr] at hts; cases hts
            | ok rest =>
              rw [hr] at hts
              simp only [pure, Except.pure, Except.ok.injEq] at hts
              subst hts
              simp [List.foldlM_cons, hs, bind, Except.bind] at h
        | ok ph =>
          simp only [Except.bind]
          rw [foldl_feed opt ls { line := st.line + 1, ph } r]
          constructor
          · rintro ⟨ts, hts, h⟩
            exact ⟨(st.line + 1, t) :: ts, by simp [hts, pure, Except.pure],
              by simp only [List.foldlM_cons, hs, bind, Except.bind]; exact h⟩
          · rintro ⟨ts, hts, h⟩
            cases hr : tokLines ls (st.line + 1) with
            | error e' => rw [hr] at hts; cases hts
            | ok rest =>
              rw [hr] at hts
              simp only [pure, Except.pure, Except.ok.injEq] at hts
              subst hts
              simp only [List.foldlM_cons, hs, bind, Except.bind] at h
              exact ⟨rest, rfl, h⟩

/-- `drive` from the empty store is the run phase from `s0`. -/
theorem drive_eq (opt : CheckOptions) (v : Nat) (ts : List (Nat × Token)) :
    (match EStateM.run (drive v ts) (Store.empty opt) with
      | .ok r _ => (.ok r : Except String Report)
      | .error e _ => .error e) =
    (match ts.foldlM (stepTok opt) (.run (s0 opt v)) with
      | .ok ph => finishPh opt ph
      | .error e => .error e) := by
  rw [← forIn_exec opt (fun x _ => EStateM.bind (execToken x.fst x.snd)
      fun _ => EStateM.pure (ForInStep.yield PUnit.unit)) (fun x s => by
        simp only [EStateM.bind, EStateM.pure]
        cases execToken x.1 x.2 s <;> rfl)]
  unfold drive
  simp only [EStateM.run, bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  split
  · rename_i r s h
    split at h
    · rename_i a s' h'
      cases h
      have e : s0 opt v = { Store.empty opt with version := v } := rfl
      rw [e, h']
      rfl
    · cases h
  · rename_i e s h
    split at h
    · cases h
    · rename_i e' s' h'
      cases h
      have e : s0 opt v = { Store.empty opt with version := v } := rfl
      rw [e, h']

/-- The version check, then `drive`, is the token machine from the start. -/
theorem start_eq (opt : CheckOptions) (ts : List (Nat × Token)) :
    (match ts.foldlM (stepTok opt) .start with
      | .ok ph => finishPh opt ph
      | .error e => .error e) =
    (match consumeVersion ts with
      | .ok (v, ts') =>
        (match EStateM.run (drive v ts') (Store.empty opt) with
          | .ok r _ => (.ok r : Except String Report)
          | .error e _ => .error e)
      | .error e => .error e) := by
  match ts with
  | [] =>
    simp only [consumeVersion, drive_eq, List.foldlM_nil, pure, Except.pure]
    rfl
  | (l, .num n) :: [] =>
    simp only [consumeVersion, drive_eq, List.foldlM_cons, List.foldlM_nil, stepTok, finishPh,
      bind, Except.bind, pure, Except.pure, exec1_eq]
    cases execToken l (.num n) (s0 opt 5) <;> rfl
  | (l, .num n) :: (l', t') :: rest =>
    by_cases hv : t' = .cmd "version"
    · subst hv
      simp only [consumeVersion, drive_eq, List.foldlM_cons, stepTok, bind, Except.bind]
      by_cases hn : (n == 5 || n == 6) = true
      · simp only [hn, ite_true]
      · simp only [hn, Bool.false_eq_true, ite_false]
    · have hcv : consumeVersion ((l, .num n) :: (l', t') :: rest) =
          .ok (5, (l, .num n) :: (l', t') :: rest) := by
        unfold consumeVersion
        split
        · rename_i _ _ _ _ h
          simp only [List.cons.injEq, Prod.mk.injEq] at h
          exact absurd h.2.1.2 hv
        · rfl
      rw [hcv]
      simp only [drive_eq, List.foldlM_cons, bind, Except.bind]
      have hst : stepTok opt (.held l n) (l', t') =
          (do let s ← exec1 l (.num n) (s0 opt 5); .run <$> exec1 l' t' s) := by
        cases t' with
        | cmd c =>
          by_cases hc : c = "version"
          · exact absurd (by rw [hc]) hv
          · simp only [stepTok]
        | num _ => rfl
        | name _ => rfl
      simp only [stepTok, hst, exec1_eq, bind, Except.bind]
      cases execToken l (.num n) (s0 opt 5) with
      | error e s => rfl
      | ok u s =>
        simp only [Functor.map, Except.map]
  | (l, .name x) :: rest =>
    simp only [consumeVersion, drive_eq, List.foldlM_cons, stepTok, bind, Except.bind]
  | (l, .cmd c) :: rest =>
    simp only [consumeVersion, drive_eq, List.foldlM_cons, stepTok, bind, Except.bind]

/-- The streaming checker accepts the lines of a text with a report exactly
when `checkText` accepts the text with that report. -/
theorem checkLines_ok (opt : CheckOptions) (text : String) (r : Report) :
    checkLines opt (text.splitOn "\n") = .ok r ↔ checkText text opt = .ok r := by
  have h := foldl_feed opt (text.splitOn "\n") { line := 0, ph := .start } r
  simp only [] at h
  unfold checkLines
  rw [h]
  unfold checkText
  rw [tokenize_eq]
  cases ht : tokLines (text.splitOn "\n") 0 with
  | error e => simp [bind, Except.bind]
  | ok ts =>
    simp only [Except.ok.injEq, exists_eq_left', bind, Except.bind]
    rw [start_eq]
    cases consumeVersion ts with
    | error e => simp
    | ok vt =>
      obtain ⟨v, ts'⟩ := vt
      simp only []
      cases EStateM.run (drive v ts') (Store.empty opt) <;> simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

/-! ## Reading a file -/

/-- Feed a file's lines as `String.splitOn "\n"` cuts its text: each line
without its newline, and an empty last piece when the text is empty or
ends in a newline. `pending` says a piece is still due at the end. -/
partial def feedHandle (opt : CheckOptions) (h : IO.FS.Handle) (st : Feed) (pending : Bool) :
    IO (Except String Feed) := do
  let raw ← h.getLine
  if raw.isEmpty then
    return if pending then feed opt st "" else .ok st
  let nl := raw.back == '\n'
  let l := if nl then (raw.dropEnd 1).toString else raw
  match feed opt st l with
  | .ok st' => feedHandle opt h st' nl
  | .error e => return .error e

/-- Check the article in a file, one line at a time. The lines fed are the
pieces `String.splitOn "\n"` cuts the file's text into, so by
`checkLines_ok` the result is `checkText`'s whenever either accepts.
Reading the file is not itself verified. -/
def checkFile (opt : CheckOptions) (path : System.FilePath) : IO (Except String Report) := do
  let h ← IO.FS.Handle.mk path .read
  match ← feedHandle opt h { line := 0, ph := .start } true with
  | .ok st => return finishPh opt st.ph
  | .error e => return .error e

end PanZk.OpenTheory
