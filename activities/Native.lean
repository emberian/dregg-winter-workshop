import Core

/-!
Each generated Rust function either returns a constant or calls the
host once with `?`, then calls one of two earlier functions. The indices
in `Code` are compile-time names. Linking substitutes the two function
denotations before supplying any host state. No lookup or integer
program counter is required by the executable.

An effect can change the state and then fail. Both continuations are
skipped on that path, even when an irreversible write has occurred.

`link` is the Lean meaning of those functions. The printer `Emit.direct`
in Main.lean that writes them as Rust text is tested by CheckRust.rs,
which recovers each function's call tree and compares it with the source.
-/
namespace Activity.Native

variable {Op S : Type}
abbrev Host (Op S : Type) := S → Op → Option Bool → S → Prop
abbrev Block (Op S : Type) := S → List (Op × Bool) → Stop Op → S → Prop

def ret (ok : Bool) : Block Op S :=
  fun s log z t => log = [] ∧ z = .completed ok ∧ t = s

def branch (host : Host Op S) (op : Op) (yes no : Block Op S) : Block Op S :=
  fun s log z t =>
    (host s op none t ∧ log = [] ∧ z = .interrupted op) ∨
    ∃ b next tail, host s op (some b) next ∧ log = (op,b) :: tail ∧
      (if b then yes else no) next tail z t

/-- Static name resolution. A missing or circular definition has no
behavior. The compiler's strict descent bound rules these out. -/
def link (host : Host Op S) (decls : List (Instr Op)) : Nat → Nat → Block Op S
  | 0, _ => fun _ _ _ _ => False
  | depth + 1, name =>
    match decls[name]? with
    | none => fun _ _ _ _ => False
    | some .done => ret true
    | some .refuse => ret false
    | some (.step op y n) =>
      branch host op (link host decls depth y) (link host decls depth n)

theorem link_correct (host : Host Op S) {rows : List (Instr Op)}
    {name depth : Nat} {p : Program Op} (real : Realizes rows name p) (bound : name < depth) :
    link host rows depth name = Attempts host p := by
  induction real generalizing depth with
  | done hit =>
    cases depth with
    | zero => omega
    | succ k =>
      rw [link, hit]
      funext s log z t
      apply propext
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; exact .done
      · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  | refuse hit =>
    cases depth with
    | zero => omega
    | succ k =>
      rw [link, hit]
      funext s log z t
      apply propext
      constructor
      · rintro ⟨rfl, rfl, rfl⟩; exact .refuse
      · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  | @step pc op a b y n hit ay bn _ _ ihy ihn =>
    cases depth with
    | zero => omega
    | succ k =>
      simp only [link, hit, ihy (depth := k) (by omega), ihn (depth := k) (by omega)]
      funext s log z t
      apply propext
      constructor
      · rintro (⟨act, rfl, rfl⟩ | ⟨bit, v, tail, act, rfl, rest⟩)
        · exact .interrupt act
        · exact .answer act (by cases bit <;> exact rest)
      · intro h
        cases h with
        | interrupt act => exact .inl ⟨act, rfl, rfl⟩
        | @answer _ _ bit v _ _ tail _ _ act rest =>
          exact .inr ⟨bit, v, tail, act, rfl, by cases bit <;> exact rest⟩

/-- All invocations of a closed graph, including an unanswered dispatch. -/
theorem native_correct [DecidableEq Op] (host : Host Op S) (p : Program Op) :
    link host (compile p).rows (compile p).rows.length (compile p).entry =
      Attempts host p :=
  link_correct host (compile_realizes p) (compile_wellFormed p).1

theorem native_execution [DecidableEq Op] (host : Host Op S) (p : Program Op)
    (s : S) (trace : List (Op × Bool)) (stop : Stop Op) (t : S) :
    link host (compile p).rows (compile p).rows.length (compile p).entry s trace stop t ↔
      Executes host (compile p).rows (compile p).entry s trace stop t := by
  rw [native_correct, compile_attempts_iff]

end Activity.Native
