import Init

/-!
# One-hot selection by prefix parity

Each bit must have zero product with the XOR of all earlier bits. The final XOR
must be one. The first product is identically zero, leaving n − 1 products of
linear forms for a nonempty list. This specifies Boolean constraints only.
The caller must also bind the public table and exclude any padded positions.
-/

namespace PanZk.Authmesh.PrefixParity

/-- Check the products and final parity, starting after a prefix of parity `p`. -/
def checks : Bool → List Bool → Prop
  | p, [] => p = true
  | p, e :: es => (e && p) = false ∧ checks (p ^^ e) es

theorem checks_iff (p : Bool) (es : List Bool) :
    checks p es ↔ es.count true + p.toNat = 1 := by
  induction es generalizing p with
  | nil => cases p <;> simp [checks]
  | cons e es ih =>
    cases p <;> cases e <;> simp [checks, ih] <;> omega

/-- Exact characterization, including the empty list and singleton. -/
theorem one_hot_iff (es : List Bool) :
    checks false es ↔ es.count true = 1 := by
  simp [checks_iff]

/-- Binary inner product with a public column. For fixed public coefficients
this is just the XOR of those selector bits with coefficient one. -/
def dot : List Bool → List Bool → Bool
  | e :: es, c :: cs => (e && c) ^^ dot es cs
  | _, _ => false

private theorem dot_zero {es : List Bool} (h : es.count true = 0) (cs : List Bool) :
    dot es cs = false := by
  induction es generalizing cs with
  | nil => simp [dot]
  | cons e es ih =>
    cases e with
    | true => simp at h
    | false =>
      simp at h
      cases cs <;> simp [dot, ih h]

/-- A single hidden position works simultaneously for every public column.
In particular, projecting each bit of a commitment this way selects a whole
row, even when several rows share some or all of their bits. -/
theorem selects_row {es : List Bool} (h : checks false es) :
    ∃ i : Nat, es[i]? = some true ∧
      ∀ cs : List Bool, cs.length = es.length → cs[i]? = some (dot es cs) := by
  rw [one_hot_iff] at h
  induction es with
  | nil => simp at h
  | cons e es ih =>
    cases e with
    | true =>
      simp at h
      refine ⟨0, rfl, ?_⟩
      intro cs len
      cases cs with
      | nil => simp at len
      | cons c cs => simp [dot, dot_zero h]
    | false =>
      simp at h
      obtain ⟨i, hi, hcols⟩ := ih h
      refine ⟨i + 1, hi, ?_⟩
      intro cs len
      cases cs with
      | nil => simp at len
      | cons c cs =>
        simp at len
        simpa [dot] using hcols cs len

end PanZk.Authmesh.PrefixParity
