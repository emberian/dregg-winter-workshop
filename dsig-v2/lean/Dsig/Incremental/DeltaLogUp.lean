import Dsig.Category.OpenPiop

/-! A tick consumes one authenticated read/write row for each signed input.
The same siblings reconstruct the old and new root. The semantic state is a
total integer multiplicity function. Only the soundness proof sees its tree. -/
namespace Dsig.Incremental
open Dsig.Piop
open Dsig.Category
set_option autoImplicit false

inductive Spine (α : Type) : Nat → Type where
  | tip : Spine α 0
  | push {d} (head : α) (tail : Spine α d) : Spine α (d+1)
  deriving DecidableEq, Repr

abbrev Key := Spine Bool
abbrev Siblings := Spine WideAnchor

inductive Tree : Nat → Type where
  | leaf (count : Fp61) : Tree 0
  | fork {d} (left right : Tree d) : Tree (d+1)

inductive Node where
  | leaf (count : Fp61)
  | fork (left right : WideAnchor)
  deriving DecidableEq, Repr

abbrev Hash := Node → WideAnchor

variable {d : Nat}

def root (hash : Hash) : {d : Nat} → Tree d → WideAnchor
  | _, .leaf n => hash (.leaf n)
  | _, .fork l r => hash (.fork (root hash l) (root hash r))

def read : {d : Nat} → Tree d → Key d → Fp61
  | _, .leaf n, .tip => n
  | _, .fork l r, .push b k => read (if b then r else l) k

def write (n : Fp61) : {d : Nat} → Tree d → Key d → Tree d
  | _, .leaf _, .tip => .leaf n
  | _, .fork l r, .push false k => .fork (write n l k) r
  | _, .fork l r, .push true k => .fork l (write n r k)

private theorem read_write (t : Tree d) (k j : Key d) (n : Fp61) :
    read (write n t k) j = if j = k then n else read t j := by
  induction k with
  | tip => cases t; cases j; rfl
  | push b k ih =>
    cases t with | fork l r =>
      cases j with | push c j =>
        cases b <;> cases c <;> simp [write, read, ih]

private def siblings (hash : Hash) : {d : Nat} → Tree d → Key d → Siblings d
  | _, .leaf _, .tip => .tip
  | _, .fork l r, .push false k => .push (root hash r) (siblings hash l k)
  | _, .fork l r, .push true k => .push (root hash l) (siblings hash r k)

private def branch (b : Bool) (active sibling : WideAnchor) : Node :=
  if b then .fork sibling active else .fork active sibling

def ascend (hash : Hash) (n : Fp61) : {d : Nat} → Key d → Siblings d → WideAnchor
  | _, .tip, .tip => hash (.leaf n)
  | _, .push b k, .push sibling path => hash (branch b (ascend hash n k path) sibling)

private theorem root_read (hash : Hash) (t : Tree d) (k : Key d) :
    root hash t = ascend hash (read t k) k (siblings hash t k) := by
  induction k with
  | tip => cases t; rfl
  | push b k ih =>
    cases t with | fork l r =>
      cases b <;> simp only [siblings, read, ascend, branch, root, Bool.false_eq_true, ↓reduceIte]
      · rw [← ih l]
      · rw [← ih r]

private theorem root_write (hash : Hash) (t : Tree d) (k : Key d) (n : Fp61) :
    root hash (write n t k) = ascend hash n k (siblings hash t k) := by
  induction k with
  | tip => cases t; rfl
  | push b k ih =>
    cases t with | fork l r =>
      cases b <;> simp [write, root, siblings, ascend, branch, ih]

/-- Computable `Type`-valued Merkle opening extractor: either proves `(a = b ∧ p = q)` or
    extracts a concrete colliding `Node` pair `ConcreteCollision hash` in `Type`. -/
def extractOpening (hash : Hash) :
    {d : Nat} → (k : Key d) → (a b : Fp61) → (p q : Siblings d) →
    ascend hash a k p = ascend hash b k q →
    Sum (PLift (a = b ∧ p = q)) (ConcreteCollision hash)
  | 0, .tip, a, b, .tip, .tip, h =>
    if heq : (Node.leaf a : Node) = Node.leaf b then
      .inl ⟨⟨Node.leaf.inj heq, rfl⟩⟩
    else
      .inr ⟨.leaf a, .leaf b, heq, h⟩
  | _ + 1, .push side k, a, b, .push s p, .push t q, h =>
    let u := branch side (ascend hash a k p) s
    let v := branch side (ascend hash b k q) t
    if heq : u = v then
      have both : ascend hash a k p = ascend hash b k q ∧ s = t := by
        dsimp [u, v, branch] at heq
        cases side
        · exact Node.fork.inj heq
        · exact (Node.fork.inj heq).symm
      match extractOpening hash k a b p q both.1 with
      | .inl ⟨⟨hab, hpq⟩⟩ => .inl ⟨⟨hab, by rw [both.2, hpq]⟩⟩
      | .inr col => .inr col
    else
      .inr ⟨u, v, heq, h⟩

structure Change (d : Nat) where
  key : Key d
  amount : Int
  deriving Repr

abbrev State (d : Nat) := Key d → Int

def deltaAt (k : Key d) : List (Change d) → Int
  | [] => 0
  | e :: es => (if k = e.key then e.amount else 0) + deltaAt k es

def applyDelta (s : State d) (changes : List (Change d)) : State d :=
  fun k => s k + deltaAt k changes

theorem deltaAt_append (k : Key d) (xs ys : List (Change d)) :
    deltaAt k (xs ++ ys) = deltaAt k xs + deltaAt k ys := by
  induction xs with
  | nil => simp [deltaAt]
  | cons x xs ih => simp only [List.cons_append, deltaAt, ih, Int.add_assoc]

theorem applyDelta_append (s : State d) (xs ys : List (Change d)) :
    applyDelta s (xs ++ ys) = applyDelta (applyDelta s xs) ys := by
  funext k
  simp only [applyDelta, deltaAt_append, Int.add_assoc]

def scaleChanges (n : Int) (xs : List (Change d)) :=
  xs.map fun e => { e with amount := n * e.amount }

theorem deltaAt_scale (n : Int) (k : Key d) (xs : List (Change d)) :
    deltaAt k (scaleChanges n xs) = n * deltaAt k xs := by
  induction xs with
  | nil => simp [deltaAt, scaleChanges]
  | cons x xs ih =>
    change (if k = x.key then n * x.amount else 0) + deltaAt k (scaleChanges n xs) = _
    rw [ih, deltaAt, Int.mul_add]
    by_cases eq : k = x.key <;> simp [eq]

theorem undo_delta (s : State d) (xs : List (Change d)) :
    applyDelta (applyDelta s xs) (scaleChanges (-1) xs) = s := by
  funext k
  simp [applyDelta, deltaAt_scale]
  omega

def counts (t : Tree d) : State d := fun k => ((read t k).val : Int)

def posDelta (z : Int) := z.toNat
def negDelta (z : Int) := (-z).toNat

/-- On a single authenticated key the common denominator is X-k. Clearing it
leaves two constant numerators: old+positive and new+negative. Range checks
lift their equality back to integers, including at the two field boundaries. -/
def checkRow (old new : Fp61) (z : Int) : Bool :=
  let l := old.val + posDelta z
  let r := new.val + negDelta z
  decide (l < p61) && decide (r < p61) && decide (Fp61.ofNat l = Fp61.ofNat r)

theorem row_exact {old new : Fp61} {z : Int} :
    checkRow old new z = true ↔ (new.val : Int) = old.val + z := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq]
  have split := Int.toNat_sub_toNat_neg z
  unfold posDelta negDelta
  constructor
  · rintro ⟨⟨hl,hr⟩,he⟩
    have h := congrArg Fp61.val he
    simp only [Fp61.ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at h
    omega
  · intro he
    have leq : old.val + z.toNat = new.val + (-z).toNat := by omega
    have hr : new.val + (-z).toNat < p61 := by
      have := old.isLt
      have := new.isLt
      omega
    exact ⟨⟨leq ▸ hr,hr⟩,congrArg Fp61.ofNat leq⟩

/-- Connect the local check to the same weighted formal-fraction numerator
used at an open port. The key is fixed by the authentication path on both sides. -/
theorem row_cleared_logUp {old new : Fp61} {z : Int} (h : checkRow old new z = true)
    (k : Fp61) :
    numerator [k] BusInteraction.supply [.table k (old.val + posDelta z)] =
    numerator [k] BusInteraction.supply [.table k (new.val + negDelta z)] := by
  have he := (Bool.and_eq_true_iff.mp h).2
  simp only [numerator, BusInteraction.key, BusInteraction.supply, of_decide_eq_true he]

structure Row (d : Nat) where
  old : Fp61
  new : Fp61
  path : Siblings d
  deriving Repr

/-- The verifier holds only the rolling root. Both streams must end together. -/
def checkTick (hash : Hash) (initRoot finalRoot : WideAnchor) :
    List (Change d) → List (Row d) → Bool
  | [], [] => decide (initRoot = finalRoot)
  | e :: es, r :: rs =>
    decide (ascend hash r.old e.key r.path = initRoot) &&
    checkRow r.old r.new e.amount &&
    checkTick hash (ascend hash r.new e.key r.path) finalRoot es rs
  | _, _ => false

theorem checkTick_row_count {hash : Hash} {initRoot finalRoot : WideAnchor}
    {es : List (Change d)} {rows : List (Row d)} (h : checkTick hash initRoot finalRoot es rows = true) :
    rows.length = es.length := by
  induction es generalizing initRoot rows with
  | nil => cases rows with | nil => rfl | cons _ _ => contradiction
  | cons e es ih =>
    cases rows with
    | nil => contradiction
    | cons _ _ => exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp h).2)

/-- Semantic executions keep intermediate counts in the canonical range.
Two changes to the same key observe the intermediate write. -/
inductive Updates : Tree d → List (Change d) → Tree d → Prop where
  | nil (t : Tree d) : Updates t [] t
  | cons {t next es final} (e : Change d)
      (exactCount : (next.val : Int) = (read t e.key).val + e.amount)
      (rest : Updates (write next t e.key) es final) : Updates t (e :: es) final

theorem deltaTick_complete (hash : Hash) {t final : Tree d} {es : List (Change d)}
    (legal : Updates t es final) :
    ∃ rows, rows.length = es.length ∧ checkTick hash (root hash t) (root hash final) es rows = true := by
  induction legal with
  | nil t => exact ⟨[],rfl,decide_eq_true rfl⟩
  | @cons t n es final e hz _ ih =>
    obtain ⟨rows,len,ok⟩ := ih
    let row : Row d := ⟨read t e.key,n,siblings hash t e.key⟩
    refine ⟨row :: rows,congrArg Nat.succ len,?_⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (root_read hash t e.key).symm, row_exact.mpr hz⟩,
      (root_write hash t e.key n) ▸ ok⟩

/-- `Type`-valued outcome of deterministic incremental tick extraction:
    either produces the updated `Tree d` with exact signed counts at every key,
    or produces a concrete colliding `Node` pair `ConcreteCollision hash` in `Type`. -/
inductive DeltaTickOutcome (hash : Hash) (finalRoot : WideAnchor)
    (t : Tree d) (changes : List (Change d)) : Type where
  | validTree (t' : Tree d)
      (hRoot : root hash t' = finalRoot)
      (hCounts : counts t' = applyDelta (counts t) changes)
  | hashCollision (col : ConcreteCollision hash)

/-- **Computable `Type`-Valued Incremental Tick Extractor (`extractDeltaTick`)**:
    Deterministically extracts either the unique updated `Tree d` satisfying exact signed
    multiplicity deltas at every key, or a `ConcreteCollision hash` witness in `Type`. -/
def extractDeltaTick {hash : Hash} {initRoot finalRoot : WideAnchor}
    {t : Tree d} :
    ∀ (changes : List (Change d)) (rows : List (Row d)),
      root hash t = initRoot →
      checkTick hash initRoot finalRoot changes rows = true →
      DeltaTickOutcome hash finalRoot t changes
  | [], [], initial, ok =>
    .validTree t (initial.trans (of_decide_eq_true ok)) (by funext j; simp [applyDelta, deltaAt])
  | [], _ :: _, _, ok => False.elim (by simp [checkTick] at ok)
  | _ :: _, [], _, ok => False.elim (by simp [checkTick] at ok)
  | e :: es, r :: rs, initial, ok =>
    have hOk : (ascend hash r.old e.key r.path = initRoot ∧ checkRow r.old r.new e.amount = true) ∧
        checkTick hash (ascend hash r.new e.key r.path) finalRoot es rs = true := by
      simpa only [checkTick, Bool.and_eq_true, decide_eq_true_eq] using ok
    have tied : ascend hash (read t e.key) e.key (siblings hash t e.key) =
        ascend hash r.old e.key r.path :=
      (root_read hash t e.key).symm.trans (initial.trans hOk.1.1.symm)
    match extractOpening hash e.key (read t e.key) r.old (siblings hash t e.key) r.path tied with
    | .inr col => .hashCollision col
    | .inl ⟨⟨hold, hpath⟩⟩ =>
      let next := write r.new t e.key
      have nextRoot : root hash next = ascend hash r.new e.key r.path :=
        (root_write hash t e.key r.new).trans (congrArg _ hpath)
      match extractDeltaTick es rs nextRoot hOk.2 with
      | .hashCollision col => .hashCollision col
      | .validTree final anchor sem =>
        .validTree final anchor (by
          funext j
          rw [sem]
          simp only [applyDelta, deltaAt, counts, next, read_write]
          have hz := row_exact.mp hOk.1.2
          by_cases he : j = e.key
          · subst j; simp [hold, hz, Int.add_assoc]
          · simp [he])

/-- **Layer-1 Ideal Tree Invariant Preservation (`deltaTick_ideal_sound`)**:
    Against an ideal / injective tree hash, any accepting `checkTick` transcript unconditionally
    yields the updated tree `t'` with `counts t' = applyDelta (counts t) changes` (zero disjunct). -/
theorem deltaTick_ideal_sound {hash : Hash}
    (hInj : ∀ u v : Node, hash u = hash v → u = v)
    {initRoot finalRoot : WideAnchor}
    {t : Tree d} {changes : List (Change d)} {rows : List (Row d)}
    (initial : root hash t = initRoot)
    (ok : checkTick hash initRoot finalRoot changes rows = true) :
    ∃ t' : Tree d, root hash t' = finalRoot ∧ counts t' = applyDelta (counts t) changes := by
  match extractDeltaTick changes rows initial ok with
  | .validTree t' hRoot hCounts => exact ⟨t', hRoot, hCounts⟩
  | .hashCollision col => exact False.elim (col.ne (hInj col.fst col.snd col.eq_digest))

/-- A valid opening for the left leaf cannot authorize a change on the right
or substitute a different claimed final root. -/
theorem falsifier_tick_wrong_key_or_root_rejected :
    let hash : Hash := fun n => match n with
      | .leaf v => ⟨[0,v.val.toUInt64]⟩
      | .fork l r => ⟨1 :: l.lanes ++ r.lanes⟩
    let t : Tree 1 := .fork (.leaf Fp61.zero) (.leaf (Fp61.ofNat 7))
    let k : Key 1 := .push false .tip
    let row : Row 1 := ⟨Fp61.zero,Fp61.one,.push (hash (.leaf (Fp61.ofNat 7))) .tip⟩
    let final := root hash (write Fp61.one t k)
    checkTick hash (root hash t) final [⟨k,1⟩] [row] = true ∧
    checkTick hash (root hash t) (root hash t) [⟨k,1⟩] [row] = false ∧
    checkTick hash (root hash t) final [⟨.push true .tip,1⟩] [row] = false := by decide

/-- A second removal cannot reuse zero as its output or wrap to p-1. -/
theorem falsifier_double_remove_underflow_rejected :
    let hash : Hash := fun n => match n with
      | .leaf v => ⟨[v.val.toUInt64]⟩
      | .fork l r => ⟨l.lanes ++ r.lanes⟩
    let one := Fp61.one
    let zero := Fp61.zero
    let remove : Change 0 := ⟨.tip,-1⟩
    let first : Row 0 := ⟨one,zero,.tip⟩
    let wrap := Fp61.ofNat (p61-1)
    checkTick hash (hash (.leaf one)) (hash (.leaf zero)) [remove] [first] = true ∧
    checkTick hash (hash (.leaf one)) (hash (.leaf zero)) [remove,remove]
      [first,⟨zero,zero,.tip⟩] = false ∧
    checkTick hash (hash (.leaf one)) (hash (.leaf wrap)) [remove,remove]
      [first,⟨zero,wrap,.tip⟩] = false := by decide

end Dsig.Incremental
