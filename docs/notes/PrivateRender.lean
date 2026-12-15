/-!
From panzk/lean run `lean ../../docs/notes/PrivateRender.lean`.

The first result models the equations after a JSON template is parsed.
The second asks what survives when two such statements are certified
independently. The shared key is a semantic value. Authenticating its
binding, uniqueness of consumption and the parsing step are external.
-/
namespace PrivateRender

/- One slot index per *byte* of a distinct private input. The compiler
   chooses the first occurrence as its representative. -/
structure Layout (Pos Slot : Type) where
  source : Pos → UInt8 ⊕ Slot
  first : Slot → Pos
  occurs : ∀ s, source (first s) = .inr s

variable {Pos Slot : Type} (L : Layout Pos Slot)

def ordinary (b : UInt8) : Prop :=
  32 ≤ b ∧ b ≤ 126 ∧ b ≠ 34 ∧ b ≠ 92

def render (input : Slot → UInt8) (i : Pos) : UInt8 :=
  (L.source i).elim id input

def readSlots (record : Pos → UInt8) (s : Slot) := record (L.first s)

theorem read_render (input : Slot → UInt8) :
    readSlots L (render L input) = input := by
  funext s
  simp [readSlots, render, L.occurs]

def checks (record : Pos → UInt8) : Prop :=
  (∀ s, ordinary (readSlots L record s)) ∧
  ∀ i, match L.source i with
    | .inl literal => record i = literal
    | .inr slot => record i = readSlots L record slot

/-- A constrained record supplies its own rendering witness. -/
theorem exact_render (record : Pos → UInt8) :
    checks L record ↔
    ∃ input, (∀ s, ordinary (input s)) ∧ record = render L input := by
  constructor
  · rintro ⟨ok, agree⟩
    refine ⟨readSlots L record, ok, ?_⟩
    funext i
    specialize agree i
    cases h : L.source i <;> simpa [render, h] using agree
  · rintro ⟨input, ok, rfl⟩
    refine ⟨by rwa [read_render], ?_⟩
    intro i
    rw [read_render]
    cases h : L.source i <;> simp [render, h]

/- A proof of a request and a proof of an entitlement may use different
   histories. A join is valid exactly when every offered combination has
   a common admissible history. H contains only admissible histories. -/
variable {H K X Y : Type} (key : H → K) (request : H → X) (right : H → Y)

def separate (k : K) (x : X) (y : Y) : Prop :=
  (∃ h, key h = k ∧ request h = x) ∧ (∃ h, key h = k ∧ right h = y)

def joint (k : K) (x : X) (y : Y) : Prop :=
  ∃ h, key h = k ∧ request h = x ∧ right h = y

theorem lossless_join :
    (∀ k x y, separate key request right k x y ↔ joint key request right k x y) ↔
    (∀ a b, key a = key b →
      ∃ c, key c = key a ∧ request c = request a ∧ right c = right b) := by
  constructor
  · intro exactJoin a b same
    exact (exactJoin (key a) (request a) (right b)).mp
      ⟨⟨a, rfl, rfl⟩, ⟨b, same.symm, rfl⟩⟩
  · intro combine k x y
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
      obtain ⟨c, hc, hx, hy⟩ := combine a b (ha.trans hb.symm)
      exact ⟨c, hc.trans ha, hx, hy⟩
    · rintro ⟨c, hk, hx, hy⟩
      exact ⟨⟨c, hk, hx⟩, ⟨c, hk, hy⟩⟩

/-- A key that determines the right suffices. It need not determine the
    rest of the history, the private prompt or any auxiliary witness. -/
theorem right_suffices (h : ∀ a b, key a = key b → right a = right b) :
    ∀ k x y, separate key request right k x y ↔ joint key request right k x y :=
  (lossless_join key request right).mpr fun a b same => ⟨a, rfl, rfl, h a b same⟩

/-- If the certified request determines the right, this bound is tight. -/
theorem right_necessary (depends : ∀ a b, request a = request b → right a = right b)
    (valid : ∀ k x y, separate key request right k x y ↔ joint key request right k x y) :
    ∀ a b, key a = key b → right a = right b := by
  intro a b same
  obtain ⟨c, _, hx, hy⟩ := (lossless_join key request right).mp valid a b same
  exact (depends c a hx).symm.trans hy

-- One game, two moves. Only the second is authorized. The game ID alone
-- lets separate existential proofs combine the first move with approval.
example : separate (fun _ : Bool => ()) id id () false true ∧
    ¬joint (fun _ : Bool => ()) id id () false true := by
  refine ⟨⟨⟨false, rfl, rfl⟩, ⟨true, rfl, rfl⟩⟩, ?_⟩
  rintro ⟨s, _, h, h'⟩
  exact Bool.false_ne_true (h.symm.trans h')

-- Conversely, even a constant key suffices for genuinely independent
-- projections. Neither projection is required to be unique under the key.
example : ∀ k x y, separate (fun _ : X × Y => ()) Prod.fst Prod.snd k x y ↔
    joint (fun _ : X × Y => ()) Prod.fst Prod.snd k x y :=
  (lossless_join _ _ _).mpr fun a b _ => ⟨(a.1, b.2), rfl, rfl, rfl⟩

namespace FundedCall

-- A hypothetical policy forbids using a delegated budget to send a
-- sensitive prompt to an external provider. Each pair alone is possible.
structure Run where
  sensitive : Bool
  externalService : Bool
  delegated : Bool
  allowed : (sensitive && externalService && delegated) = false

theorem pairs (x y z : Bool) :
    (∃ r : Run, r.sensitive = x ∧ r.externalService = y) ∧
    (∃ r : Run, r.sensitive = x ∧ r.delegated = z) ∧
    (∃ r : Run, r.externalService = y ∧ r.delegated = z) := by
  exact ⟨⟨⟨x, y, false, by simp⟩, rfl, rfl⟩,
         ⟨⟨x, false, z, by simp⟩, rfl, rfl⟩,
         ⟨⟨false, y, z, by simp⟩, rfl, rfl⟩⟩

theorem refused :
    ¬∃ r : Run, r.sensitive = true ∧ r.externalService = true ∧ r.delegated = true := by
  rintro ⟨r, x, y, z⟩
  have h := r.allowed
  simp [x, y, z] at h

def call (r : Run) := (r.sensitive, r.externalService)
def needsOwnBudget (r : Run) := r.sensitive && r.externalService

-- Group the two correlated inputs first. A single authenticated bit
-- now suffices at the cut between the call and its funding condition.
theorem one_bit : ∀ k xy z,
    separate needsOwnBudget call Run.delegated k xy z ↔
    joint needsOwnBudget call Run.delegated k xy z := by
  apply (lossless_join _ _ _).mpr
  intro a b same
  have ok : (needsOwnBudget a && b.delegated) = false := by
    rw [same]
    exact b.allowed
  exact ⟨⟨a.sensitive, a.externalService, b.delegated, ok⟩, rfl, rfl, rfl⟩

-- Without the bit the same two claims could refer to incompatible runs.
theorem no_bit :
    ¬(∀ k xy z, separate (fun _ : Run => ()) call Run.delegated k xy z ↔
        joint (fun _ : Run => ()) call Run.delegated k xy z) := by
  intro lossless
  have h := (lossless () (true, true) true).mp
    ⟨⟨⟨true, true, false, rfl⟩, rfl, rfl⟩, ⟨⟨false, false, true, rfl⟩, rfl, rfl⟩⟩
  obtain ⟨r, _, xy, z⟩ := h
  exact refused ⟨r, congrArg Prod.fst xy, congrArg Prod.snd xy, z⟩

end FundedCall

namespace CapabilityChoice

/- One side authorizes a set of providers. The other side can use a set of
providers. Compare a reusable offline summary, chosen before the second set
is known, with a single certificate chosen when both sides are available. -/
variable {Provider Summary Label : Type}

def compatible (a b : Provider → Prop) := ∃ i, a i ∧ b i
def single (i : Provider) := fun j => j = i

theorem singleton_query (a : Provider → Prop) (i : Provider) :
    compatible a (single i) ↔ a i := by
  simp [compatible, single]

-- Every exact reusable summary distinguishes every subset.
theorem offline (keep : (Provider → Prop) → Summary)
    (answer : Summary → (Provider → Prop) → Prop)
    (correct : ∀ a b, answer (keep a) b ↔ compatible a b) :
    ∀ a b, keep a = keep b → a = b := by
  intro a b same
  funext i
  apply propext
  rw [← singleton_query a i, ← singleton_query b i, ← correct, ← correct, same]

-- A common label checked independently by both sides. The two local
-- predicates can consume private auxiliary witnesses of their own.
def certificate (left right : (Provider → Prop) → Label → Prop) :=
  ∀ a b, compatible a b ↔ ∃ z, left a z ∧ right b z

-- Selecting any one mutually allowed provider suffices.
theorem online : certificate (Provider := Provider) (fun a i => a i) (fun b i => b i) :=
  fun _ _ => Iff.rfl

-- Tight bound on the number of possible labels. If the singleton pairs
-- (i,i) and (j,j) used one label, the mixed pair (i,j) would also pass.
theorem labels_necessary (left right : (Provider → Prop) → Label → Prop)
    (correct : certificate left right) :
    ∃ label : Provider → Label, ∀ i j, label i = label j → i = j := by
  have existsLabel (i : Provider) :=
    (correct (single i) (single i)).mp ⟨i, rfl, rfl⟩
  refine ⟨fun i => Classical.choose (existsLabel i), ?_⟩
  intro i j same
  change Classical.choose (existsLabel i) = Classical.choose (existsLabel j) at same
  have hi := (Classical.choose_spec (existsLabel i)).1
  have hj := (Classical.choose_spec (existsLabel j)).2
  rw [same] at hi
  have mixed := (correct (single i) (single j)).mpr ⟨_, hi, hj⟩
  exact ((singleton_query (single i) j).mp mixed).symm

end CapabilityChoice
end PrivateRender
