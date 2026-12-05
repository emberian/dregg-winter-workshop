import Dsig.Emit.FarkasSound

/-! # User specs for `dsig-emit farkas`

The Farkas descriptor depends only on its dimensions; the system `A x ≤ b` is a public input and
the multipliers are the private witness. A spec names the dimensions:

```
farkas v1
log_rows <n>      (2^n inequalities, padded with 0 ≤ 0)
vars <n>          (variables per inequality)
log_range <n>     (entries in [-2^(n-1), 2^(n-1)), multipliers in [0, 2^n))
```

`parseFarkasSpec` accepts exactly the dimensions `compileFarkasDescriptor_sound` covers
(`FarkasSpec.sound`) and the validator admits. -/
namespace Dsig.Emit.Certs

open Dsig.Ir Dsig.CertCheckers Dsig.Emit.Certs.FarkasSound

set_option autoImplicit false

structure FarkasSpec where
  logRows : Nat
  vars : Nat
  logRange : Nat
  deriving Repr, DecidableEq

def FarkasSpec.ok (s : FarkasSpec) : Bool :=
  decide (1 ≤ s.logRows ∧ s.logRows ≤ 24 ∧ 1 ≤ s.vars ∧ s.vars ≤ 62 ∧ 1 ≤ s.logRange ∧ s.logRange ≤ 24 ∧
    s.logRows + 2 * s.logRange ≤ 60)

def FarkasSpec.descriptor (s : FarkasSpec) : CanonicalDescriptor :=
  compileFarkasDescriptor s.logRows s.vars s.logRange

/-- Every accepted spec is covered by the soundness theorem. -/
theorem FarkasSpec.sound (s : FarkasSpec) (hok : s.ok = true) (pub w : TableAssignment)
    (h : Sat s.descriptor pub w) :
    ¬ ∃ x : List Int, ∀ r ∈ farkasSystem s.logRows s.vars pub, dot r.coeff x ≤ r.bound := by
  simp only [FarkasSpec.ok, decide_eq_true_eq] at hok
  exact compileFarkasDescriptor_sound (by omega) (by omega) (by omega) pub w h

def parseFarkasSpec (text : String) : Except String FarkasSpec := do
  let words (l : String) : List String :=
    ((String.ofList (l.toList.map fun c => if c = '\t' ∨ c = '\r' then ' ' else c)).splitOn " ").filter (· ≠ "")
  let lines := (text.splitOn "\n").map words |>.filter fun ws => match ws with
    | [] => false
    | w :: _ => !w.startsWith "#"
  match lines with
  | ["farkas", "v1"] :: body =>
    let mut vals : List (String × Nat) := []
    for ws in body do
      match ws with
      | [k, v] =>
        unless k == "log_rows" || k == "vars" || k == "log_range" do throw s!"unknown key {k}"
        if vals.any (·.1 == k) then throw s!"{k} given twice"
        let some n := v.toNat? | throw s!"{k}: not a number: {v}"
        vals := vals ++ [(k, n)]
      | _ => throw s!"expected `key value`: {" ".intercalate ws}"
    let get (k : String) : Except String Nat :=
      match vals.find? (·.1 == k) with
      | some (_, n) => pure n
      | none => throw s!"missing {k}"
    let s : FarkasSpec := ⟨← get "log_rows", ← get "vars", ← get "log_range"⟩
    unless s.ok do
      throw "need 1 ≤ log_rows ≤ 24, 1 ≤ vars ≤ 62, 1 ≤ log_range ≤ 24 and log_rows + 2 · log_range ≤ 60"
    pure s
  | _ => throw "first line must be `farkas v1`"

def farkasR8V3SpecText : String := "farkas v1\nlog_rows 3\nvars 3\nlog_range 10\n"

#guard match parseFarkasSpec farkasR8V3SpecText with
  | .ok s => s.descriptor == farkasR8V3Descriptor
  | .error _ => false
#guard (parseFarkasSpec "farkas v1\nlog_rows 20\nvars 3\nlog_range 24\n").toOption.isNone

/-! ### Witness KAT

`crates/dsig-certs/tests/kat/farkas_r8_v3.kat.txt`: the system of `lpGuardSystem` and the
multipliers `1, 1, 1` (`system <a…> <b>` and `y <y…>` lines, integers), then every column of
`farkasAssign` (`pub|wit <table> <column> <canonical values>`), which the Rust witness must
reproduce. -/

def farkasKatSystem : List (List Int × Int) := lpGuardSystem
def farkasKatY : List Int := [1, 1, 1]

def farkasKatLines : List String :=
  let fa := farkasAssign 3 3 10 farkasKatSystem farkasKatY
  let isPub (t c : String) : Bool := t == "row" && (c == "b" || c.startsWith "a")
  farkasKatSystem.map (fun (a, b) => " ".intercalate ("system" :: (a.map toString ++ [toString b]))) ++
    [" ".intercalate ("y" :: farkasKatY.map toString)] ++
    fa.entries.map fun (t, c, vs) =>
      " ".intercalate ((if isPub t c then "pub" else "wit") :: t :: c :: vs.map fun v => toString v.val)

#guard let a := (farkasAssign 3 3 10 farkasKatSystem farkasKatY).toAssign
  checkSatBool farkasR8V3Descriptor a a

end Dsig.Emit.Certs
