import ChargedLease
import Dsig.Tactics.StdAxioms
import Std.Data.String.ToNat

/-!
The process adapter passes decimal naturals and hex digests. This is
the serialization contract of decision.rs and host/personal.rs. The
theorems quantify over the entire call, including interrupted attempts
and absent evidence. The only string premises are disjointness from
the missing-value sentinels. SHA-256 correctness and correspondence
between authenticated bytes and the supplied fields remain host duties.
-/

namespace LeaseArguments
open Conditional

def mark : Option Choice → String
  | none => "-"
  | some .lapsed => "lapsed"
  | some (.fulfilled r) => r

def marked : Option Choice → Prop
  | some (.fulfilled r) => r ≠ "-" ∧ r ≠ "lapsed"
  | _ => True

def suffix : Option Answer → List String
  | none => []
  | some a => [a.grant, a.request, toString a.seq, toString a.observed, a.result]

def encode (m : Offer) (v : View) (wall : Nat) (c : Option Choice)
    (a : Option Answer) : List String :=
  [m.id, m.request, toString m.tick, toString m.cap,
   toString m.cutoff, toString m.expiry, toString v.chain, toString wall,
   toString v.credit, v.paid.elim "-" toString, mark c] ++ suffix a

private theorem not_dash (n : Nat) : Nat.repr n ≠ "-" := by
  intro h
  have digits := Nat.isNat_repr n
  rw [h, String.isNat_iff] at digits
  exact (by decide : ¬ ('-'.isDigit = true ∨ '-' = '_')) (digits.2.1 '-' (by decide))

theorem parse_encode (m : Offer) (v : View) (wall : Nat)
    (c : Option Choice) (a : Option Answer) (ok : marked c) :
    parseArgs (encode m v wall c a) =
      some (m, {v with now := max v.chain wall}, c, a) := by
  obtain ⟨id, req, tick, cap, cutoff, expiry⟩ := m
  obtain ⟨chain, now, credit, paid⟩ := v
  rcases c with _ | (_|_) <;> cases paid <;> cases a <;>
    simp [encode, parseArgs, mark, marked, suffix, Option.elim, not_dash,
      Nat.toString_eq_repr, Nat.toNat?_repr] at *
  all_goals simp [ok.1, ok.2]

open ChargedLease

def phase : Stage → String
  | .ack => "ack"
  | .suspended => "suspended"
  | .parked => "parked"
  | .charged => "charged"

def fields (q : Quote) (s : Stage) (row : Projection) : List String :=
  let (grant, req, form, debit, result, head) := row
  [phase s, q.form, toString q.debit, grant, req, form, toString debit,
    result.getD "-", head]

theorem command_exact (m : Offer) (v : View) (wall : Nat)
    (c : Option Choice) (a : Option Answer) (q : Quote) (s : Stage)
    (row : Projection) (ok : marked c)
    (tag : row.2.2.2.2.1 ≠ some "-") :
    ChargedLease.command (fields q s row ++ encode m v wall c a) =
      some (ChargedLease.name (ChargedLease.next m q s row
        {v with now := max v.chain wall} c a)) := by
  obtain ⟨form, debit⟩ := q
  obtain ⟨grant, req, bound, spend, result, head⟩ := row
  cases result <;> cases s <;>
    simp [ChargedLease.command, fields, phase, parse_encode m v wall c a ok,
      Nat.toString_eq_repr, Nat.toNat?_repr] at *
  all_goals simp [tag]

#assert_std_axioms parse_encode command_exact

end LeaseArguments
