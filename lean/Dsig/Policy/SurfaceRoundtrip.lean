import Dsig.Tooth

/-! A policy occupies one line. The three unary commands take an ASCII identifier.
The budget command takes a decimal bound followed by the relation identifier. -/
namespace Dsig.Policy

inductive Surface (α : Type) where
  | forbidAbsent (name : α)
  | requireMatch (name : α)
  | forbidRuleZero (name : α)
  | requireBudgetLe (name : α) (bound : Nat)
  deriving Repr, DecidableEq

abbrev Policy := Surface String

private def bytes (s : String) := s.toByteArray.data.toList.map UInt8.toNat

private theorem bytes_append (s t : String) : bytes (s ++ t) = bytes s ++ bytes t :=
  List.map_append ..

private def initial (b : Nat) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || b == 95
private def digit (b : Nat) : Bool := 48 ≤ b && b ≤ 57
private def ident : List Nat → Bool
  | [] => false
  | b :: bs => initial b && bs.all fun c => initial c || digit c

private def Surface.name : Surface α → α
  | .forbidAbsent x | .requireMatch x | .forbidRuleZero x | .requireBudgetLe x _ => x

def Policy.wf (p : Policy) := ident (bytes p.name)

def printPolicy : Policy → String
  | .forbidAbsent x => "forbidAbsent " ++ x
  | .requireMatch x => "requireMatch " ++ x
  | .forbidRuleZero x => "forbidRuleZero " ++ x
  | .requireBudgetLe x n => "requireBudgetLe " ++ (n.repr ++ (" " ++ x))

private def field : List Nat → List Nat × List Nat
  | [] => ([],[])
  | c :: cs => if c = 32 then ([],cs) else
    let (word,tail) := field cs
    (c :: word,tail)

private def decimal (acc : Option Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | c :: cs => if c = 32 then acc.map (·,cs)
    else if digit c then decimal (some (acc.getD 0*10+(c-48))) cs else none

private def fields (line : List Nat) : Option (Surface (List Nat)) :=
  let (cmd, arg) := field line
  if cmd = bytes "forbidAbsent" then some (.forbidAbsent arg)
  else if cmd = bytes "requireMatch" then some (.requireMatch arg)
  else if cmd = bytes "forbidRuleZero" then some (.forbidRuleZero arg)
  else if cmd = bytes "requireBudgetLe" then
    (decimal none arg).map fun (n,s) => .requireBudgetLe s n
  else none

private def nameText (ns : List Nat) := String.ofList (ns.map Char.ofNat)

private def Surface.mapName (f : α → β) : Surface α → Surface β
  | .forbidAbsent x => .forbidAbsent (f x)
  | .requireMatch x => .requireMatch (f x)
  | .forbidRuleZero x => .forbidRuleZero (f x)
  | .requireBudgetLe x n => .requireBudgetLe (f x) n

def parsePolicy (line : String) : Except String Policy :=
  match fields (bytes line) with
  | none => .error "expected a policy command and its arguments"
  | some p => if ident p.name then .ok (p.mapName nameText)
    else .error "expected an ASCII identifier"

private theorem ascii_byte : ∀ c : Fin 128,
    bytes (String.singleton (Char.ofNat c.val)) = [c.val] := by decide

private theorem bytes_nameText (cs : List Nat) (h : ∀ c ∈ cs, c < 128) :
    bytes (nameText cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change bytes (String.ofList ([Char.ofNat c] ++ cs.map Char.ofNat)) = c :: cs
    rw [String.ofList_append, bytes_append]
    rw [show bytes (String.ofList [Char.ofNat c]) = [c] from ascii_byte ⟨c,h c List.mem_cons_self⟩,
      show bytes (String.ofList (List.map Char.ofNat cs)) = cs from ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    rfl

private theorem bytes_inj {s t : String} (h : bytes s = bytes t) : s = t := by
  apply String.toByteArray_inj.mp
  cases s with | ofByteArray s _ =>
    cases t with | ofByteArray t _ =>
      cases s with | mk s =>
        cases t with | mk t =>
          cases s with | mk s =>
            cases t with | mk t =>
              congr
              have := congrArg (List.map Nat.toUInt8) h
              simpa [bytes, List.map_map, Function.comp_def] using this

private theorem nameText_ident {s : String} (h : ident (bytes s) = true) :
    nameText (bytes s) = s := by
  apply bytes_inj
  apply bytes_nameText
  cases hs : bytes s with
  | nil => simp
  | cons a as =>
    rw [hs] at h
    simp only [ident, Bool.and_eq_true, List.all_eq_true] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · have := h.1
      simp [initial] at this
      omega
    · have := h.2 c hc
      simp [initial, digit] at this
      omega

private theorem digit_byte : ∀ d : Fin 10,
    bytes (String.ofList [Nat.digitChar d.val]) = [48 + d.val] := by decide

private theorem decimal_core (fuel n : Nat) (h : n < fuel) (ds : List Char) (tail : List Nat) :
    decimal none (bytes (String.ofList (Nat.toDigitsCore 10 fuel n ds)) ++ tail) =
      decimal (some n) (bytes (String.ofList ds) ++ tail) := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ fuel ih =>
    simp only [Nat.toDigitsCore]
    have step (q : Option Nat) :
        decimal q (bytes (String.ofList (Nat.digitChar (n%10) :: ds)) ++ tail) =
          decimal (some (q.getD 0*10+n%10)) (bytes (String.ofList ds) ++ tail) := by
      change decimal q (bytes (String.ofList ([Nat.digitChar (n%10)] ++ ds)) ++ tail) = _
      rw [String.ofList_append, bytes_append, digit_byte ⟨_,Nat.mod_lt _ (by decide)⟩]
      have lt := Nat.mod_lt n (by decide : 0 < 10)
      simp [decimal, digit, show 48 + n%10 ≠ 32 by omega, show 48 + n%10 ≤ 57 by omega]
    split
    · rename_i hz
      rw [step]
      congr 2 <;> simp <;> omega
    · rw [ih _ (by omega), step]
      congr 2 <;> simp <;> omega

private theorem decimal_repr (n : Nat) (arg : List Nat) :
    decimal none (bytes n.repr ++ 32 :: arg) = some (n,arg) := by
  exact decimal_core (n+1) n (by omega) [] (32 :: arg) |>.trans (by rfl)

private theorem fields_print (p : Policy) : fields (bytes (printPolicy p)) = some (p.mapName bytes) := by
  cases p <;> simp only [printPolicy, bytes_append, Surface.mapName]
  all_goals unfold fields
  · rfl
  · rfl
  · rfl
  · rename_i x n
    change (decimal none (bytes n.repr ++ 32 :: bytes x)).map _ = _
    rw [decimal_repr]
    rfl

theorem parsePolicy_printPolicy_roundtrip (p : Policy) (hw : p.wf = true) :
    parsePolicy (printPolicy p) = .ok p := by
  simp only [parsePolicy, fields_print]
  cases p <;> simp_all only [Policy.wf, Surface.mapName, Surface.name, ite_true, nameText_ident]

theorem printPolicy_injective {p q : Policy} (h : printPolicy p = printPolicy q) : p = q := by
  have he := congrArg (fun s => fields (bytes s)) h
  simp only [fields_print, Option.some.injEq] at he
  cases p <;> cases q <;> simp_all [Surface.mapName] <;> first | exact bytes_inj he | exact bytes_inj he.1

#tooth tooth_illformed_token_not_wf :
    Policy.wf (.requireMatch "bad name") = false ∧
    parsePolicy "requireMatch bad name" = .error "expected an ASCII identifier" := ⟨rfl, rfl⟩

#guard (parsePolicy "requireBudgetLe 120 jobs_2").toOption == some (.requireBudgetLe "jobs_2" 120)

end Dsig.Policy
