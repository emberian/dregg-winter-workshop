namespace AuditProbe.Slop

/-! Statements `olean-audit` must report, one per shape (`OleanAudit.slopExpect`). From Aurora's `slop_probe`. -/

-- (1) tautological record projection under a grand name
structure SettleCert where
  amount : Nat
  solvent : amount ≤ 100
def Solvent (c : SettleCert) : Prop := c.amount ≤ 100
theorem solvent_wit : Solvent ⟨0, Nat.zero_le _⟩ := Nat.zero_le _
theorem settlement_solvent_forever (c : SettleCert) : Solvent c := c.solvent

-- (2) P → P through one layer of indirection
def Hidden (n : Nat) : Prop := n = n
theorem hidden_wit : Hidden 0 := rfl
theorem pool_hidden_preserved (n : Nat) (h : Hidden n) : Hidden n := by
  have h' := h
  exact id h'

-- (3) 0 = 0 adapter: both sides discard their input
def denoteQuoted (_e : List Nat) : Nat := 0
def evalRef (_e : List Nat) : Nat := 0
theorem evalHoM_rel (e : List Nat) : denoteQuoted e = evalRef e := rfl

-- (4) constant-zero implementation of a named quantity, with a bound
def onlineScaleLookups (_n _m : Nat) : Nat := 0
theorem onlineScaleLookups_bounded (n m : Nat) : onlineScaleLookups n m ≤ n := Nat.zero_le _

-- (5) one closed fixture under a universal-sounding name
def compile (p : List Nat) : Option (List Nat) := if p = [1, 2, 3] then some [3, 2, 1] else none
def run (p : List Nat) : Nat := p.foldl (· + ·) 0
theorem compile_preserves_semantics : (compile [1, 2, 3]).map run = some (run [1, 2, 3]) := by decide

-- (6) a premise only the empty instance satisfies, witnessed by the empty instance
def SoundRules (rules : List Nat) : Prop := ∀ r, r ∈ rules → r = r + 1
theorem soundRules_nil : SoundRules [] := by intro r h; cases h
theorem checker_sound (rules : List Nat) (h : SoundRules rules) (r : Nat) (hr : r ∈ rules) :
    run [r] = run [r + 1] := by rw [← h r hr]

-- A smaller instance from a larger one is not evidence either.
theorem soundRules_tail (r : Nat) (rules : List Nat) (h : SoundRules (r :: rules)) : SoundRules rules :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)
theorem soundRules_tails : 0 ≤ 1 ∧ ∀ r rules, SoundRules (r :: rules) → SoundRules rules :=
  ⟨Nat.zero_le 1, soundRules_tail⟩
-- Nor is a proof handed on under a new name.
theorem checker_sound_named (rules : List Nat) (h : SoundRules rules) (r : Nat) (hr : r ∈ rules) :
    run [r] = run [r + 1] := by
  have h' := h
  exact checker_sound rules h' r hr

-- (7) two premises, each witnessed somewhere, never jointly satisfiable
def IsZero (n : Nat) : Prop := n = 0
def IsOne (n : Nat) : Prop := n = 1
theorem isZero_wit : IsZero 0 := rfl
theorem isOne_wit : IsOne 1 := rfl
theorem bridge_sound (n : Nat) (h0 : IsZero n) (h1 : IsOne n) : run [n] = 42 := by
  unfold IsZero at h0; unfold IsOne at h1; omega

-- (8) impossible premise that is not literally `False` and not a project predicate
theorem refinement_sound (n : Nat) (h : n + 1 = 0) : run [n] = 7 := by omega

-- (9) a hypothesis the proof never uses
theorem run_nil (n : Nat) (h : IsZero n) : run [n, 0] = run [0, n] := by unfold run; simp

-- (10) an implementation equal to its specification by definition
def spec (n : Nat) : Nat := n + n
def impl (n : Nat) : Nat := spec n
theorem impl_refines (n : Nat) : impl n = spec n := rfl

-- (11) a function whose only theorem is about the length of what it returns
def encode (p : List Nat) : List Nat := p.reverse
theorem encode_length (p : List Nat) : (encode p).length = p.length := by unfold encode; simp

-- (12) the alternative "or some collision exists", which a hash of longer inputs always meets
def Collides (H : List Nat → Fin 7) : Prop := ∃ a b, a ≠ b ∧ H a = H b
theorem opening_unique (H : List Nat → Fin 7) (a b : List Nat) (h : H a = H b) :
    a = b ∨ Collides H :=
  if e : a = b then .inl e else .inr ⟨a, b, e, h⟩
theorem opening_unique_of_no_collision (H : List Nat → Fin 7) (hn : ¬ Collides H) (a b : List Nat)
    (h : H a = H b) : a = b := (opening_unique H a b h).resolve_right hn
structure Pair (H : List Nat → Fin 7) where
  a : List Nat
  b : List Nat
  ne : a ≠ b
  eq : H a = H b
theorem opening_unique_of_no_pair (H : List Nat → Fin 7) (a b : List Nat) (h : H a = H b) :
    a = b ∨ Nonempty (Pair H) := if e : a = b then .inl e else .inr ⟨⟨a, b, e, h⟩⟩
-- the same alternative inside a definition that the conclusion names, under quantifiers and a `let`
def Opens (H : List Nat → Fin 7) (d : Fin 7) (n : Nat) : Prop :=
  ∃ a : List Nat, H a = d ∧ a.length = n ∧ let s := a; ∀ b, H b = d → Collides H ∨ b = s
def Settles (H : List Nat → Fin 7) (a : List Nat) : Prop := Opens H (H a) a.length
theorem batch_settles (H : List Nat → Fin 7) (a : List Nat) : Settles H a :=
  ⟨a, rfl, rfl, fun b h => if e : b = a then .inr e else .inl ⟨b, a, e, h⟩⟩

-- (13) a hash of 128 bits to 64 assumed injective
structure Block where
  lo : BitVec 64
  hi : BitVec 64
def CollisionFree (H : Block → BitVec 64) : Prop := ∀ x y, H x = H y → x = y
theorem digest_unique (H : Block → BitVec 64) (h : CollisionFree H) (x y : Block)
    (e : H x = H y) : x.lo = y.lo := by rw [h x y e]

-- (14) a map of two arguments, 128 bits, to 8 bits assumed injective
theorem keys_apart (key : Nat → Nat → BitVec 8) (apart : ∀ i g j e, key i g = key j e → i = j ∧ g = e) (i j : Nat)
    (h : key i 0 = key j 0) : i = j := (apart i 0 j 0 h).1

-- (15) a collision among blocks that the conclusion chooses; and the same, chosen as what was given
def Clash (H : List Nat → Fin 7) (bs : List (List Nat)) : Prop := ∃ a ∈ bs, ∃ b ∈ bs, a ≠ b ∧ H a = H b
theorem settles_some (H : List Nat → Fin 7) (n : Nat) : ∃ told : List (List Nat), told.length = n ∨ Clash H told :=
  ⟨List.replicate n [], .inl (by simp)⟩
theorem settles_given (H : List Nat → Fin 7) (l : List (List Nat)) : ∃ told, told = l ∧ (told.length = l.length ∨ Clash H told) :=
  ⟨l, rfl, .inl rfl⟩

-- (16) "or some block has a second preimage" inside a recursion, and a disjunction written without `Or`
def Either (a b : Prop) : Prop := ∀ p : Prop, (a → p) → (b → p) → p
def Absurd : Prop := Nat.zero = Nat.succ Nat.zero
def Second (H : Nat → Nat → Nat) (l : List Nat) : Prop :=
  List.rec (motive := fun _ => Prop) Absurd (fun x _ p => Either p (∃ a b, H x 0 = H a b ∧ (x = a → 0 = b → Absurd))) l
theorem opens_or_second (H : Nat → Nat → Nat) (l : List Nat) (n : Nat) (h : l.length = n) : l.length = n ∨ Second H l := .inl h
theorem opens_either_second (H : Nat → Nat → Nat) (l : List Nat) (n : Nat) (h : l.length = n) : Either (l.length = n) (Second H l) :=
  fun _ f _ => f h

end AuditProbe.Slop
