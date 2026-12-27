import PanZk.Zkvm.JournalInduction

/-!
Consuming an ordered suffix of the SemVM statement journal.
A receiver keeps the count, digest and application state independently.
The expected operation and proposed post-state are separate from the
statement. In particular the account pair is hashed in that statement.
-/
namespace PanZk.Zkvm.JournalCheckpoint

open JournalInduction
set_option autoImplicit false

variable {S D A O : Type}

/-- Natural zero encoded in the count denotes the absence of a prior
StatementHead. Only in that case is the digest ignored. -/
structure Cursor (D A : Type) where
  count : BitVec 32
  digest : D
  state : A

structure Entry (S A O : Type) where
  op : O
  statement : S
  post : A

structure Policy (S D A O : Type) where
  pins : O → S → Prop
  pre : S → A
  settled : S → D
  pair : A → A → D
  legal : O → A → A → Prop
  cone : Nat

variable (r : Registry S D) (p : Policy S D A O)

def advance (c : Cursor D A) (e : Entry S A O) : Cursor D A :=
  ⟨c.count + 1#32, if c.count.toNat = 0 then r.statement e.statement
       else r.join c.digest (r.statement e.statement), e.post⟩

/-- Receiver-side checks, performed before replacing the retained cursor.
The bound on cone size follows check_steps in fixed_point_recursion.rs. -/
structure Guards (c : Cursor D A) (e : Entry S A O) : Prop where
  requested : p.pins e.op e.statement
  current : p.pre e.statement = c.state
  pairEq : p.settled e.statement = p.pair c.state e.post
  room : c.count.toNat < 2^32 - 1
  budget : 2 * (c.count.toNat + 1) ≤ p.cone

/-- The suffix can be checked without retaining old statements. -/
inductive Prepared (base : Cursor D A) : List (Entry S A O) → Cursor D A → Prop where
  | nil : Prepared base [] base
  | snoc {xs c e} : Prepared base xs c → Guards p c e →
      Prepared base (xs ++ [e]) (advance r c e)

variable {r p} {base c d : Cursor D A} {e : Entry S A O} {xs ys : List (Entry S A O)}

theorem Guards.exact (h : Guards p c e) (r : Registry S D) :
    (advance r c e).count.toNat = c.count.toNat + 1 := by
  change (c.count + 1#32).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_one (by decide)]
  exact Nat.mod_eq_of_lt (by have := h.room; omega)

theorem Prepared.count (h : Prepared r p base xs c) :
    c.count.toNat = base.count.toNat + xs.length := by
  induction h with
  | nil => simp
  | snoc _ guards ih => rw [guards.exact, ih]; simp [Nat.add_assoc]

theorem Prepared.limit (h : Prepared r p base xs c) (ne : xs ≠ []) :
    2 * (base.count.toNat + xs.length) ≤ p.cone := by
  rw [← h.count]
  cases h with
  | nil => contradiction
  | snoc _ guards => rw [guards.exact]; exact guards.budget

theorem Prepared.compose (h : Prepared r p base xs c) (k : Prepared r p c ys d) :
    Prepared r p base (xs ++ ys) d := by
  induction k with
  | nil => simpa
  | snoc _ g ih => rw [← List.append_assoc]; exact .snoc ih g

/-- Even if the application comes back to exactly the same state and
digest, a staged sibling cannot match the retained cursor after commit. -/
theorem Prepared.stale (h : Prepared r p base xs c) (ne : xs ≠ []) :
    c.count ≠ base.count := by
  intro eq
  have k := h.count
  rw [eq] at k
  have pos := List.length_pos_iff.mpr ne
  omega

/-- Checking a sibling against the new state fails at the pre-root guard
whenever the first branch changed that state. -/
theorem fork_refused (sibling : Guards p base e) (changed : c.state ≠ base.state) :
    ¬ Guards p c e := by
  intro g
  exact changed (g.current.symm.trans sibling.current)

variable (r p)

/-- An application-specific semantic proof must recover the actual
endpoints of the settled hash. The caller's proposed post is absent. -/
def Realizes : Prop :=
  ∀ op x, p.pins op x → r.valid x →
    ∃ a b, p.settled x = p.pair a b ∧ p.legal op a b

/-- Statements that hold their endpoints: `ends x` are the states whose hash the statement settles, and
validity is that the pinned operation takes the one to the other. -/
theorem realizes_of_ends {r : Registry S D} {p : Policy S D A O} (ends : S → A × A)
    (settles : ∀ x, p.settled x = p.pair (ends x).1 (ends x).2)
    (steps : ∀ op x, p.pins op x → r.valid x → p.legal op (ends x).1 (ends x).2) : Realizes r p :=
  fun op x pin v => ⟨_, _, settles x, steps op x pin v⟩

section Machine
variable (step : A → O → Option A) (statement : O × A × A → D) (join pair : D → D → D) (accepted : Nat → D → Prop)
  (commit : A → D) (cone : Nat)

/-- The journal of a machine: each statement is an operation and the states before and after it, valid when the machine takes the one to the other. -/
def machineRegistry : Registry (O × A × A) D :=
  ⟨statement, join, fun x => step x.2.1 x.1 = some x.2.2, accepted⟩

/-- Its receiver asks for the operation, and settles the commitments of the two states. -/
def machinePolicy : Policy (O × A × A) D A O where
  pins op x := x.1 = op
  pre x := x.2.1
  settled x := pair (commit x.2.1) (commit x.2.2)
  pair a b := pair (commit a) (commit b)
  legal op a b := step a op = some b
  cone := cone

/-- **Every machine's journal says what the machine did.** -/
theorem machine_realizes : Realizes (machineRegistry step statement join accepted) (machinePolicy step pair commit cone) :=
  realizes_of_ends (fun x => x.2) (fun _ => rfl) fun _ _ pin v => pin ▸ v

end Machine

/-- A concrete alternative pair of authenticated endpoints with equal
settlement digest. The receiver's application hash can differ from the
journal's statement and link hashes. -/
def PairClash (c : Cursor D A) (e : Entry S A O) : Prop :=
  ∃ a b, p.legal e.op a b ∧ (a,b) ≠ (c.state, e.post) ∧
    p.pair a b = p.pair c.state e.post

inductive Fault (c : Cursor D A) (e : Entry S A O) : Prop where
  | localCheck :
      r.accepted (advance r c e).count.toNat (advance r c e).digest →
      ¬ Local r (advance r c e).count.toNat (advance r c e).digest → Fault c e
  | statement {x} : x ≠ e.statement →
      r.statement x = r.statement e.statement → Fault c e
  | link {a b} : c.count.toNat ≠ 0 →
      (a,b) ≠ (c.digest, r.statement e.statement) →
      r.join a b = r.join c.digest (r.statement e.statement) → Fault c e
  | endpoints : PairClash p c e → Fault c e

/-- Failures are located at an actual step of this suffix, never in the
history prior to the independently retained checkpoint. -/
def Located (base : Cursor D A) (xs : List (Entry S A O))
    (detect : Cursor D A → Entry S A O → Prop := Fault r p) : Prop :=
  ∃ front e rest c, xs = front ++ e :: rest ∧ Prepared r p base front c ∧
    Guards p c e ∧ detect c e

/-- Genesis has no previous receipt. -/
def Accepted (c : Cursor D A) : Prop :=
  c.count.toNat = 0 ∨ r.accepted c.count.toNat c.digest

def Native (xs : List (Entry S A O)) : Prop :=
  ∀ e ∈ xs, r.valid e.statement

variable {r p}

variable {detect : Cursor D A → Entry S A O → Prop}

theorem Located.last (h : Prepared r p base xs c) (g : Guards p c e)
    (bad : detect c e) : Located r p base (xs ++ [e]) detect :=
  ⟨xs,e,[],c,rfl,h,g,bad⟩

theorem Located.earlier (bad : Located r p base xs detect) :
    Located r p base (xs ++ [e]) detect := by
  obtain ⟨front,y,rest,a,rfl,h,g,f⟩ := bad
  exact ⟨front,y,rest ++ [e],a,by simp,h,g,f⟩

private theorem identify {x : S} (v : r.valid x)
    (eq : r.statement x = r.statement e.statement) :
    r.valid e.statement ∨ Fault r p c e := by
  by_cases same : x = e.statement
  · exact .inl (same ▸ v)
  · exact .inr (.statement same eq)

/-- Peel one layer at the digest the receiver computed. -/
theorem peel (g : Guards p c e) (h : Accepted r (advance r c e)) :
    Accepted r c ∧ r.valid e.statement ∨ Fault r p c e := by
  have acc : r.accepted (advance r c e).count.toNat (advance r c e).digest :=
    h.resolve_left (by rw [g.exact]; omega)
  by_cases layer : Local r (advance r c e).count.toNat (advance r c e).digest
  · rw [g.exact] at layer
    simp only [advance] at layer
    cases n : c.count.toNat with
    | zero =>
      rw [n, ite_eq_left rfl] at layer
      obtain ⟨x,v,eq⟩ := layer
      exact (identify v eq).imp_left (fun a => ⟨.inl n,a⟩)
    | succ m =>
      rw [n, ite_eq_right (Nat.succ_ne_zero m)] at layer
      obtain ⟨a,x,prev,v,eq⟩ := layer
      by_cases same : (a,r.statement x) = (c.digest,r.statement e.statement)
      · obtain ⟨aa,xx⟩ := Prod.mk.inj same
        rw [aa, ← n] at prev
        exact (identify v xx).imp_left (fun b => ⟨.inr prev,b⟩)
      · exact .inr (.link (by omega) same eq)
  · exact .inr (.localCheck acc layer)

/-- Only the final receipt is presumed accepted. A valid suffix also
recovers acceptance of the retained digest, if it was nonempty. -/
theorem recover (h : Prepared r p base xs c) (ok : Accepted r c) :
    Accepted r base ∧ Native r xs ∨ Located r p base xs := by
  induction h with
  | nil => exact .inl ⟨ok, by simp [Native]⟩
  | @snoc ys d y prev g ih =>
    rcases peel g ok with ⟨a,v⟩ | bad
    · rcases ih a with ⟨b,old⟩ | bad
      · left
        refine ⟨b,?_⟩
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact old z hz
        · have : z = y := List.mem_singleton.mp hz
          exact this.symm ▸ v
      · exact .inr bad.earlier
    · exact .inr (Located.last prev g bad)

/-- Outside the located failure branch, peeling the final receipt
recovers native validity at every position of this exact suffix. -/
theorem native_of_receipt (h : Prepared r p base xs c) (ok : Accepted r c)
    (clean : ¬ Located r p base xs) : Accepted r base ∧ Native r xs :=
  (recover h ok).resolve_right clean

/-- A path keeps the receiver's exact ordered operation labels and the
post-state at every step. It can continue an arbitrary earlier path. -/
inductive Path (p : Policy S D A O) (a : A) : List (Entry S A O) → A → Prop where
  | nil : Path p a [] a
  | snoc {xs b e} : Path p a xs b → p.legal e.op b e.post →
      Path p a (xs ++ [e]) e.post

theorem Path.compose {a b z : A} (left : Path p a xs b) (right : Path p b ys z) :
    Path p a (xs ++ ys) z := by
  induction right with
  | nil => simpa
  | snoc _ step ih => rw [← List.append_assoc]; exact .snoc ih step

/-- Append a suffix to the application invariant already established at
a retained checkpoint. No earlier receipt or statement is needed. -/
theorem Path.extendRun {a b z : A} {n : Nat} {legal : A → A → Prop}
    (erase : ∀ op x y, p.legal op x y → legal x y)
    (past : Run legal n a b) (path : Path p b xs z) :
    Run legal (n + xs.length) a z := by
  induction path with
  | nil => exact past
  | snoc _ step ih =>
    rw [List.length_append, ← Nat.add_assoc]
    exact .append ih (erase _ _ _ step)

/-- The direct route needs native validity for each suffix statement.
Only an endpoint collision remains as a failure alternative here.
`Realizes` is what the application shows of its statements, as `machine_realizes` does for a
machine's; `recursive_path`, `resume` and `commit_path` ask for it too. -/
theorem native_path (sem : Realizes r p) (h : Prepared r p base xs c)
    (valid : Native r xs) :
    Path p base.state xs c.state ∨ Located r p base xs (PairClash p) := by
  induction h with
  | nil => exact .inl .nil
  | @snoc ys d y prev g ih =>
    have old : Native r ys :=
      fun x hx => valid x (List.mem_append.mpr (.inl hx))
    rcases ih old with path | bad
    · obtain ⟨a,b,eq,step⟩ := sem y.op y.statement g.requested (valid y (by simp))
      by_cases same : (a,b) = (d.state, y.post)
      · obtain ⟨aa,bb⟩ := Prod.mk.inj same
        rw [aa,bb] at step
        exact .inl (.snoc path step)
      · exact .inr (Located.last prev g ⟨a,b,step,same,eq.symm.trans g.pairEq⟩)
    · exact .inr bad.earlier

/-- The recursive route needs only the final accepted receipt for the
ordered suffix. The soundness of every local layer remains explicit. -/
theorem recursive_path (sem : Realizes r p) (h : Prepared r p base xs c)
    (ok : r.accepted c.count.toNat c.digest) :
    Accepted r base ∧ Path p base.state xs c.state ∨ Located r p base xs := by
  rcases recover h (.inr ok) with ⟨prior,v⟩ | bad
  · rcases native_path sem h v with path | clash
    · exact .inl ⟨prior,path⟩
    · obtain ⟨front,y,rest,a,eq,w,g,f⟩ := clash
      exact .inr ⟨front,y,rest,a,eq,w,g,.endpoints f⟩
  · exact .inr bad

theorem resume {a : A} {legal : A → A → Prop}
    (sem : Realizes r p) (erase : ∀ op x y, p.legal op x y → legal x y)
    (past : Run legal base.count.toNat a base.state)
    (h : Prepared r p base xs c) (ok : r.accepted c.count.toNat c.digest) :
    Run legal c.count.toNat a c.state ∨ Located r p base xs := by
  rcases recursive_path sem h ok with ⟨_,path⟩ | bad
  · rw [h.count]
    exact .inl (path.extendRun erase past)
  · exact .inr bad

/-- With a cone allowance of 2^20 nodes at two nodes per statement, a
nonempty prepared suffix ends at count at most 2^19. -/
theorem cone_count_limit (h : Prepared r p base xs c) (ne : xs ≠ [])
    (profile : p.cone = 2^20) : c.count.toNat ≤ 524288 := by
  have lim := h.limit ne
  rw [profile] at lim
  rw [h.count]
  omega

/-- The host checks the total count once before entering its loop. Every
prefix of the suffix then has room for the next guarded increment. -/
theorem preflight {n : Nat} (room : n + xs.length < 2^32)
    (budget : 2 * (n + xs.length) ≤ p.cone) (i : Nat) (step : i < xs.length) :
    n + i < 2^32 - 1 ∧ 2 * (n + i + 1) ≤ p.cone := by omega

/-- A prior authenticated history is a mathematical witness. Extending
its checkpoint computes exactly the head of the concatenated history. -/
theorem Prepared.anchor (h : Prepared r p base xs c)
    (old : History S) (n : base.count.toNat = old.count)
    (d : base.digest = head r old) :
    let all := xs.foldl (fun t e => History.append t e.statement) old
    c.count.toNat = all.count ∧ c.digest = head r all := by
  induction h with
  | nil => exact ⟨n,d⟩
  | @snoc ys prior y prev g ih =>
    obtain ⟨length,eq⟩ := ih
    have positive : prior.count.toNat ≠ 0 := by
      rw [length]; exact Nat.ne_of_gt (History.positive _)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
      History.count, head]
    refine ⟨by rw [g.exact, length], ?_⟩
    simp only [advance, ite_eq_right positive, eq]

/- The receiver compares the pin of the current registration and
position to the staged pin. A wrong registration also changes the
preimage. No global binding property of the hash is assumed. -/
variable {K P : Type}

def PinClash (pin : K → Cursor D A → P) (k k' : K) (c d : Cursor D A) : Prop :=
  (k,c) ≠ (k',d) ∧ pin k c = pin k' d

theorem pinned {pin : K → Cursor D A → P} {k k' : K}
    (matchesPin : pin k c = pin k' base) :
    (k = k' ∧ c = base) ∨ PinClash pin k k' c base := by
  by_cases same : (k,c) = (k',base)
  · exact .inl (Prod.mk.inj same)
  · exact .inr ⟨same,matchesPin⟩

/-- After a successful nonempty commit, using the original staged pin
for a sibling either fails comparison or exhibits a concrete collision.
This also covers retrying the winner and returning to the same state. -/
theorem Prepared.stale_pin (h : Prepared r p base xs c) (ne : xs ≠ [])
    (pin : K → Cursor D A → P) (k : K) :
    pin k c ≠ pin k base ∨ PinClash pin k k c base := by
  by_cases eq : pin k c = pin k base
  · rcases pinned eq with ⟨_,same⟩ | bad
    · exact False.elim (h.stale ne (congrArg Cursor.count same))
    · exact .inr bad
  · exact .inl eq

/-- A staged suffix has valid proofs at the staged position. The final
pin comparison is what allows its application path to start at the
receiver's actual current position. -/
theorem commit_path {pin : K → Cursor D A → P} {k k' : K}
    (sem : Realizes r p) (h : Prepared r p base xs c)
    (valid : Native r xs) (matchesPin : pin k d = pin k' base) :
    (k = k' ∧ d = base ∧ Path p d.state xs c.state) ∨
      PinClash pin k k' d base ∨ Located r p base xs (PairClash p) := by
  rcases pinned matchesPin with ⟨same,start⟩ | bad
  · rcases native_path sem h valid with path | bad
    · subst d
      exact .inl ⟨same,rfl,path⟩
    · exact .inr (.inr bad)
  · exact .inr (.inl bad)

/-- A recursively proved suffix can be staged and then committed with
the same pin check as the native route. A bad layer anywhere in the
suffix, including a disagreement about endpoints, remains located. -/
theorem commit_receipt {pin : K → Cursor D A → P} {k k' : K}
    (sem : Realizes r p) (h : Prepared r p base xs c)
    (ok : r.accepted c.count.toNat c.digest) (matchesPin : pin k d = pin k' base) :
    (k = k' ∧ d = base ∧ Accepted r base ∧ Path p d.state xs c.state) ∨
      PinClash pin k k' d base ∨ Located r p base xs := by
  by_cases bad : Located r p base xs
  · exact .inr (.inr bad)
  obtain ⟨prior, valid⟩ := native_of_receipt h (.inr ok) bad
  rcases commit_path sem h valid matchesPin with ⟨key, start, path⟩ | clash | pair
  · exact .inl ⟨key, start, prior, path⟩
  · exact .inr (.inl clash)
  · obtain ⟨front, y, rest, a, eq, w, g, f⟩ := pair
    exact .inr (.inr ⟨front, y, rest, a, eq, w, g, .endpoints f⟩)

/-- Native validation for a machine journal replays each operation on
the statement's own pre-state and compares its proposed successor. -/
theorem machine_native [DecidableEq A] (step : A → O → Option A)
    (statement : O × A × A → D) (join : D → D → D) (accepted : Nat → D → Prop)
    {entries : List (Entry (O × A × A) A O)}
    (ok : entries.all (fun e => decide (step e.statement.2.1 e.statement.1 = some e.statement.2.2)) = true) :
    Native (machineRegistry step statement join accepted) entries := by
  simp only [List.all_eq_true, decide_eq_true_eq] at ok
  exact ok

theorem commit_machine [DecidableEq A] {step : A → O → Option A}
    {statement : O × A × A → D} {join pair : D → D → D} {accepted : Nat → D → Prop}
    {commit : A → D} {cone : Nat} {entries : List (Entry (O × A × A) A O)}
    {pin : K → Cursor D A → P} {k k' : K}
    (h : Prepared (machineRegistry step statement join accepted) (machinePolicy step pair commit cone) base entries c)
    (ok : entries.all (fun e => decide (step e.statement.2.1 e.statement.1 = some e.statement.2.2)) = true)
    (matchesPin : pin k d = pin k' base) :
    (k = k' ∧ d = base ∧ Path (machinePolicy step pair commit cone) d.state entries c.state) ∨
      PinClash pin k k' d base ∨ Located (machineRegistry step statement join accepted)
        (machinePolicy step pair commit cone) base entries (PairClash (machinePolicy step pair commit cone)) :=
  commit_path (machine_realizes step statement join pair accepted commit cone) h
    (machine_native step statement join accepted ok) matchesPin

#assert_std_axioms Prepared.count Prepared.limit Prepared.compose Prepared.stale
  fork_refused recover native_path recursive_path Path.compose resume cone_count_limit
  preflight Prepared.anchor pinned Prepared.stale_pin commit_path

#assert_std_axioms commit_receipt commit_machine

end PanZk.Zkvm.JournalCheckpoint
