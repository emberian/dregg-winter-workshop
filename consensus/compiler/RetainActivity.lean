import ReceiptActivity

/-!
Before replacing the retry slot, preserve a candidate covering every
outstanding receipt and run the receipt consumer from cold storage.
All four operations refer to the same proposed successor. The host must
bind this identity, durably write the checkpoint, and condition replacement
on the current pin. An unanswered dispatch may already have taken effect.
-/
namespace RetainActivity
open Activity

inductive Op where
  | covered | checkpoint | readback | replace
  deriving DecidableEq, Repr

def protect : Program Op :=
  .step .covered
    (.step .checkpoint
      (.step .readback
        (.step .replace .done .refuse)
        .refuse)
      .refuse)
    .refuse

abbrev Trace := List (Op × Bool)

/-- Includes a lost acknowledgment at the actual replacement dispatch. -/
def dispatched (t : Trace) (z : Stop Op) : Prop :=
  (∃ b, (.replace, b) ∈ t) ∨ z = .interrupted .replace

variable {S : Type} {host : S → Op → Option Bool → S → Prop}
  {s u : S} {t : Trace} {z : Stop Op}

private theorem passed {op : Op} {p : Program Op} (ne : op ≠ .replace)
    (run : Attempts host (.step op p .refuse) s t z u) (sent : dispatched t z) :
    ∃ v tail, host s op (some true) v ∧ t = (op,true) :: tail ∧
      Attempts host p v tail z u ∧ dispatched tail z := by
  cases run with
  | interrupt => simp [dispatched, ne] at sent
  | answer answer rest =>
    rename_i b v tail
    cases b
    · cases rest
      simp [dispatched, Ne.symm ne] at sent
    · exact ⟨v, tail, answer, rfl, rest, by
        simpa [dispatched, Ne.symm ne] using sent⟩

/-- Every compiled dispatch, including an interrupted or refused
replacement, has all three positive answers from this invocation. -/
theorem prerequisites
    (run : Executes host (compile protect).rows (compile protect).entry s t z u)
    (sent : dispatched t z) :
    ∃ a b c tail, host s .covered (some true) a ∧ host a .checkpoint (some true) b ∧
      host b .readback (some true) c ∧
      t = (.covered,true) :: (.checkpoint,true) :: (.readback,true) :: tail ∧
      Attempts host (.step .replace .done .refuse) c tail z u := by
  have attempt := (compile_attempts_iff host protect s t z u).mpr run
  obtain ⟨a, _, ha, rfl, ra, sa⟩ := passed (by decide) attempt sent
  obtain ⟨b, _, hb, rfl, rb, sb⟩ := passed (by decide) ra sa
  obtain ⟨c, tail, hc, rfl, rc, _⟩ := passed (by decide) rb sb
  exact ⟨a,b,c,tail,ha,hb,hc,rfl,rc⟩

abbrev ReaderTrace := List (ReceiptActivity.Op × Bool)

/-- A completed reader must retain a direct graft or a verified repair.
Suspension on missing evidence cannot produce either trace. -/
def retained (t : ReaderTrace) : Prop :=
  t = [(.accepted,true), (.graft,true), (.retain,true)] ∨
  t = [(.accepted,true), (.graft,false), (.awaitRepair,true), (.retain,true)]

theorem reader_success {reader : S → ReceiptActivity.Op → Option Bool → S → Prop}
    {tr : ReaderTrace}
    (run : Executes reader (compile ReceiptActivity.endpoint).rows
      (compile ReceiptActivity.endpoint).entry s tr (.completed true) u) :
    retained tr := by
  have attempt := (compile_attempts_iff reader ReceiptActivity.endpoint s tr _ u).mpr run
  change Attempts reader
    (.step .accepted (ReceiptActivity.attempt .graft) .refuse) s tr (.completed true) u at attempt
  unfold ReceiptActivity.attempt ReceiptActivity.retain at attempt
  cases attempt with
  | answer _ rest =>
    rename_i answer _ _ _
    cases answer
    · cases rest
    · cases rest with
      | answer _ rest =>
        rename_i graft _ _ _
        cases graft
        · cases rest with
          | answer _ rest =>
            rename_i repair _ _ _
            cases repair
            · cases rest
            · cases rest with
              | answer _ rest =>
                rename_i save _ _ _
                cases save <;> cases rest
                exact .inr rfl
        · cases rest with
          | answer _ rest =>
            rename_i save _ _ _
            cases save <;> cases rest
            exact .inl rfl

/-- The host supplies a real cold reader run for each outstanding
obligation on positive readback. The compiled outer activity requires
that evidence before dispatch, even when the replacement reply is lost.
The reader still relies on its host to check roots and verify openings. -/
theorem protected_dispatch {I : Type} (owed : List I)
    (reader : I → S → ReceiptActivity.Op → Option Bool → S → Prop)
    (cold : ∀ b c, host b .readback (some true) c → ∀ i ∈ owed, ∃ tr v,
      Executes (reader i) (compile ReceiptActivity.endpoint).rows
        (compile ReceiptActivity.endpoint).entry b tr (.completed true) v)
    (run : Executes host (compile protect).rows (compile protect).entry s t z u)
    (sent : dispatched t z) :
    ∃ a b, host s .covered (some true) a ∧ host a .checkpoint (some true) b ∧
      ∀ i ∈ owed, ∃ tr v, retained tr ∧
        Attempts (reader i) ReceiptActivity.endpoint b tr (.completed true) v := by
  obtain ⟨a,b,c,_,ha,hb,hc,_,_⟩ := prerequisites run sent
  refine ⟨a,b,ha,hb,?_⟩
  intro i hi
  obtain ⟨tr,v,h⟩ := cold b c hc i hi
  exact ⟨tr,v,reader_success h,(compile_attempts_iff _ _ _ _ _ _).mpr h⟩

def row : Instr Op → String
  | .done => "done"
  | .refuse => "refuse"
  | .step op y n => s!"{reprStr op} {y} {n}"

def table : String :=
  let code := compile protect
  String.intercalate "\n" (toString code.entry :: code.rows.map row)

end RetainActivity

#eval IO.println RetainActivity.table
