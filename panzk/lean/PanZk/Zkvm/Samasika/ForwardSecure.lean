-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.Samasika.KeySchedule

/-!
# A producer whose memory is learned later cannot lead an earlier slot

**The model.** A producer keeps `frontier n` once the slots of every place below `n` are over (`KeySchedule`): a place's seed is
taken out of what is kept before its block is made, whether or not the slot was won. Somebody who learns the producer's whole
memory at that time holds `View`: the seeds kept, every digest of the key's tree, and what the producer's own blocks showed, which
for a place it led is the place's secret and, for each chain of its one-time key, the chain's value from the digit that was
signed on. They may also have known all of that, except the seeds, from the start.

The hash is whatever function it is; nothing is assumed of it. A run after the memory is learned is the list `calls` of every
call of the hash made from then on, in order: by whoever makes a block, and by a reader checking it. A value a call is handed is
*had* when it is a value of the view or what an earlier call returned. Three things can be written down about a run, each the
finding of a particular coincidence:

* `Coincide`: two different terms of the key's own schedule have one value.
* `Lands`: a call returns a value of the schedule that is not the hash of that call's blocks in the schedule (the key's seed, or
  another call's digest).
* `Guess`: a call is handed a value nobody had, and it is the value of a term of the schedule that hashing cannot build from
  the view.

Over a hash drawn at random each is as unlikely as a collision: for a schedule of `S` terms and `q` calls, about `S² / 2²⁵⁶`,
`q S / 2²⁵⁶` and `2 q S / 2²⁵⁶`. A schedule of `2²⁶` places has `S < 2³⁶`.

**The theorems.**
* `seen_is_derivable`: in a run with none of the three, every term of the schedule whose value a call is handed can be built
  from the view by hashing.
* `not_derivable_of_gone`: the secret of an erased place the producer did not lead cannot be built so, nor the value of a
  chain below the digit the producer signed on.
* `erased_slot_closed`: so a reader's check of an opening of an erased place the producer did not lead, to the key's root,
  is in no such run. `erased_secret_unseen`: nor is any call handed that place's secret, so nobody computes the producer's
  output for a slot it did not lead.
* `signed_slot_closed`: nor is a check of a signature of another message under the one-time key of an erased place the producer
  did lead.

`free_no_coincide` and `free_no_lands`: where a value is how it was made, no run has the first two, so such a check is handed a
value nobody had (`free_erased_slot_needs_guess`).

`calls` may as well hold every call anybody but the producer made before its memory was learned: the view is counted as had
from the start.
-/

namespace PanZk.Zkvm.Samasika.Keys

set_option autoImplicit false

/-- A value written by how it is made: the key's seed, the block of a label, or the hash of two values. -/
inductive Term where
  | key
  | pub (l : Label)
  | hash (a b : Term)

/-- Values that are how they were made. -/
abbrev T : Alg Term := ⟨.hash, .pub⟩

/-! ## The terms of a key's schedule -/

/-- The terms of the schedule of a key of `2 ^ d` places: the seeds, each place's secret, the values of its chains, the digests
that gather their ends, and the digests of the key's tree. -/
inductive Sched (d : Nat) : Term → Prop
  | node {x : Node Term} : Reach T ⟨d, 0, .key⟩ x → Sched d x.seed
  | rho {σ : Term} {p : Nat} : Reach T ⟨d, 0, .key⟩ ⟨0, p, σ⟩ → Sched d (rho T σ p)
  | chain {σ : Term} {p j : Nat} (e : Nat) : Reach T ⟨d, 0, .key⟩ ⟨0, p, σ⟩ → j ≤ chains → e ≤ top →
      Sched d (chainAt T j (chainSecret T σ p j) e)
  | gathered {σ : Term} {p : Nat} (i : Nat) : Reach T ⟨d, 0, .key⟩ ⟨0, p, σ⟩ → i < chains → Sched d (gathered T σ p (i + 1))
  | tree {x : Node Term} : Reach T ⟨d, 0, .key⟩ x → Sched d (sub T x.ht x.seed x.lo)

/-- A term of the schedule that is a hash is of terms of the schedule and blocks of labels. -/
theorem Sched.children {d : Nat} {s : Term} (h : Sched d s) : ∀ a b, s = .hash a b →
    (Sched d a ∨ ∃ l, a = .pub l) ∧ (Sched d b ∨ ∃ l, b = .pub l) := by
  intro a b e
  cases h with
  | node hr =>
    cases hr with
    | root => cases e
    | left hr' => injection e with ea eb; subst ea eb; exact ⟨.inl (.node hr'), .inr ⟨_, rfl⟩⟩
    | right hr' => injection e with ea eb; subst ea eb; exact ⟨.inl (.node hr'), .inr ⟨_, rfl⟩⟩
  | rho hr => injection e with ea eb; subst ea eb; exact ⟨.inl (.node hr), .inr ⟨_, rfl⟩⟩
  | chain c hr hj he =>
    cases c with
    | zero => injection e with ea eb; subst ea eb; exact ⟨.inl (.node hr), .inr ⟨_, rfl⟩⟩
    | succ c => injection e with ea eb; subst ea eb; exact ⟨.inl (.chain c hr hj (by omega)), .inr ⟨_, rfl⟩⟩
  | gathered i hr hi =>
    injection e with ea eb
    subst ea eb
    refine ⟨?_, .inl (.chain top hr (Nat.sub_le _ _) (Nat.le_refl _))⟩
    cases i with
    | zero => exact .inr ⟨_, rfl⟩
    | succ i => exact .inl (.gathered i hr (by omega))
  | @tree x hr =>
    obtain ⟨ht, lo, s'⟩ := x
    cases ht with
    | zero =>
      injection e with ea eb
      subst ea eb
      exact ⟨.inl (.rho hr), .inl (.gathered 127 hr (by decide))⟩
    | succ ht =>
      injection e with ea eb
      subst ea eb
      exact ⟨.inl (.tree (x := ⟨ht, lo, child T s' ht lo⟩) hr.left),
        .inl (.tree (x := ⟨ht, lo + 2 ^ ht, child T s' ht (lo + 2 ^ ht)⟩) hr.right)⟩

/-! ## What is learned, and what hashing builds from it -/

/-- **What somebody holds who learns a producer's whole memory once every place below `n` is erased.** `led p`: the producer made
the block of place `p`'s slot; `shown p j`: the digit it signed on with chain `j` there. -/
inductive View (d n : Nat) (led : Nat → Prop) (shown : Nat → Nat → Nat) : Term → Prop
  /-- The seeds the producer kept. -/
  | kept {x : Node Term} : x ∈ frontier T d .key 0 n → View d n led shown x.seed
  /-- Every digest of the key's tree. -/
  | tree {x : Node Term} : Reach T ⟨d, 0, .key⟩ x → View d n led shown (sub T x.ht x.seed x.lo)
  /-- The secret of a place the producer led. -/
  | rho {σ : Term} {p : Nat} : Reach T ⟨d, 0, .key⟩ ⟨0, p, σ⟩ → led p → View d n led shown (rho T σ p)
  /-- A chain's value from the signed digit on, at a place the producer led. -/
  | chain {σ : Term} {p j : Nat} (e : Nat) : Reach T ⟨d, 0, .key⟩ ⟨0, p, σ⟩ → led p → j ≤ chains → shown p j ≤ e → e ≤ top →
      View d n led shown (chainAt T j (chainSecret T σ p j) e)

/-- What hashing builds from the terms `V` and the blocks of labels. -/
inductive Derivable (V : Term → Prop) : Term → Prop
  | view {s : Term} : V s → Derivable V s
  | pub (l : Label) : Derivable V (.pub l)
  | hash {a b : Term} : Derivable V a → Derivable V b → Derivable V (.hash a b)

/-- **What is gone**: the seeds above an erased place, the secret of an erased place the producer did not lead, and a chain's
values below the signed digit (all of them where the producer did not lead). -/
inductive Gone (d n : Nat) (led : Nat → Prop) (shown : Nat → Nat → Nat) : Term → Prop
  | node {x : Node Term} : Reach T ⟨d, 0, .key⟩ x → x.lo < n → Gone d n led shown x.seed
  | rho {σ : Term} {p : Nat} : Reach T ⟨d, 0, .key⟩ ⟨0, p, σ⟩ → p < n → ¬ led p → Gone d n led shown (rho T σ p)
  | chain {σ : Term} {p j : Nat} (e : Nat) : Reach T ⟨d, 0, .key⟩ ⟨0, p, σ⟩ → p < n → (led p → e < shown p j) →
      Gone d n led shown (chainAt T j (chainSecret T σ p j) e)

theorem view_sched {d n : Nat} {led : Nat → Prop} {shown : Nat → Nat → Nat} {s : Term} (h : View d n led shown s) : Sched d s := by
  cases h with
  | kept hx => exact .node (frontier_reach (A := T) d Term.key 0 n _ Reach.root hx).1
  | tree hr => exact .tree hr
  | rho hr _ => exact .rho hr
  | chain e hr _ hj _ he => exact .chain e hr hj he

/-! ### Terms of different kinds are different terms -/

/-- What a term is, by its last call's label. -/
def kind : Term → Nat
  | .key => 0
  | .pub _ => 1
  | .hash _ (.pub (.ggm _ _)) => 2
  | .hash _ (.pub (.rho _)) => 3
  | .hash _ (.pub (.sec _ _)) => 4
  | .hash _ (.pub (.step _ _)) => 4
  | .hash _ _ => 5

theorem seed_label {d : Nat} {x : Node Term} (h : Reach T ⟨d, 0, .key⟩ x) :
    (x.seed = .key ∧ x.lo = 0) ∨ ∃ s, x.seed = .hash s (.pub (.ggm x.ht x.lo)) := by
  cases h with
  | root => exact .inl ⟨rfl, rfl⟩
  | left _ => exact .inr ⟨_, rfl⟩
  | right _ => exact .inr ⟨_, rfl⟩

theorem kind_seed {d : Nat} {x : Node Term} (h : Reach T ⟨d, 0, .key⟩ x) : kind x.seed = 0 ∨ kind x.seed = 2 := by
  rcases seed_label h with ⟨a, _⟩ | ⟨s, a⟩
  · rw [a]; exact .inl rfl
  · rw [a]; exact .inr rfl

/-- A node's seed says where the node is. -/
theorem seed_lo {d : Nat} {x y : Node Term} (hx : Reach T ⟨d, 0, .key⟩ x) (hy : Reach T ⟨d, 0, .key⟩ y) (e : x.seed = y.seed) :
    x.lo = y.lo := by
  rcases seed_label hx with ⟨a, a'⟩ | ⟨s, a⟩ <;> rcases seed_label hy with ⟨b, b'⟩ | ⟨s', b⟩
  · rw [a', b']
  · rw [a, b] at e; cases e
  · rw [a, b] at e; cases e
  · rw [a, b] at e
    injection e with _ e₂
    injection e₂ with e₃
    injection e₃

theorem kind_rho (σ : Term) (p : Nat) : kind (rho T σ p) = 3 := rfl

theorem kind_chain (σ : Term) (p j : Nat) : ∀ e, kind (chainAt T j (chainSecret T σ p j) e) = 4
  | 0 => rfl
  | _ + 1 => rfl

theorem sub_shape : ∀ (ht : Nat) (s : Term) (lo : Nat), ∃ a b c, sub T ht s lo = .hash a (.hash b c)
  | 0, s, lo => ⟨rho T s lo, gathered T s lo 127, chainEnd T s lo (chains - 127), rfl⟩
  | ht + 1, s, lo => by
    obtain ⟨a, b, c, e⟩ := sub_shape ht (child T s ht (lo + 2 ^ ht)) (lo + 2 ^ ht)
    exact ⟨sub T ht (child T s ht lo) lo, a, .hash b c, by show Term.hash _ (sub T ht _ _) = _; rw [e]⟩

theorem kind_sub (ht : Nat) (s : Term) (lo : Nat) : kind (sub T ht s lo) = 5 := by
  obtain ⟨a, b, c, e⟩ := sub_shape ht s lo
  rw [e]
  rfl

/-- A chain's value says whose it is and how many steps it took. -/
theorem chainAt_inj {σ σ' : Term} {p p' j j' : Nat} : ∀ (e e' : Nat),
    chainAt T j (chainSecret T σ p j) e = chainAt T j' (chainSecret T σ' p' j') e' → p = p' ∧ j = j' ∧ e = e'
  | 0, 0, h => by
    injection h with _ h₂
    injection h₂ with h₃
    injection h₃ with a b
    exact ⟨a, b, rfl⟩
  | 0, e' + 1, h => by
    injection h with _ h₂
    injection h₂ with h₃
    cases h₃
  | e + 1, 0, h => by
    injection h with _ h₂
    injection h₂ with h₃
    cases h₃
  | e + 1, e' + 1, h => by
    injection h with h₁ h₂
    injection h₂ with h₃
    injection h₃ with a b
    exact ⟨(chainAt_inj e e' h₁).1, a, by omega⟩

section
variable {d n : Nat} {led : Nat → Prop} {shown : Nat → Nat → Nat}

/-- Nothing learned is gone. -/
theorem view_not_gone {s s' : Term} (hv : View d n led shown s) (hg : Gone d n led shown s') (e : s = s') : False := by
  have k := congrArg kind e
  cases hv with
  | kept hx =>
    obtain ⟨rx, lx⟩ := frontier_reach (A := T) d Term.key 0 n _ Reach.root hx
    cases hg with
    | node ry ly => have := seed_lo rx ry e; omega
    | rho ry _ _ => rw [kind_rho] at k; rcases kind_seed rx with q | q <;> omega
    | chain c ry _ _ => rw [kind_chain] at k; rcases kind_seed rx with q | q <;> omega
  | tree rx =>
    rw [kind_sub] at k
    cases hg with
    | node ry _ => rcases kind_seed ry with q | q <;> omega
    | rho ry _ _ => rw [kind_rho] at k; omega
    | chain c ry _ _ => rw [kind_chain] at k; omega
  | rho rx lp =>
    rw [kind_rho] at k
    cases hg with
    | node ry _ => rcases kind_seed ry with q | q <;> omega
    | rho ry _ nl =>
      injection e with _ e₂
      injection e₂ with e₃
      injection e₃ with e₄
      subst e₄
      exact nl lp
    | chain c ry _ _ => rw [kind_chain] at k; omega
  | chain c rx lp _ hs _ =>
    rw [kind_chain] at k
    cases hg with
    | node ry _ => rcases kind_seed ry with q | q <;> omega
    | rho ry _ _ => rw [kind_rho] at k; omega
    | chain c' ry _ hlt =>
      obtain ⟨e₁, e₂, e₃⟩ := chainAt_inj c c' e
      subst e₁ e₂ e₃
      have := hlt lp
      omega

theorem gone_not_pub {s : Term} (hg : Gone d n led shown s) (l : Label) : s ≠ .pub l := by
  intro e
  have k := congrArg kind e
  cases hg with
  | node rx _ => rcases kind_seed rx with q | q <;> rw [q] at k <;> cases k
  | rho _ _ _ => cases k
  | chain c _ _ _ => rw [kind_chain] at k; cases k

/-- What is gone was hashed from something that is gone. -/
theorem gone_child {s : Term} (hg : Gone d n led shown s) : ∀ a b, s = .hash a b → Gone d n led shown a := by
  intro a b e
  cases hg with
  | node rx lx =>
    cases rx with
    | root => cases e
    | left rx' => injection e with ea _; subst ea; exact .node rx' lx
    | right rx' =>
      injection e with ea _
      subst ea
      exact .node rx' (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) lx)
  | rho rx hp _ => injection e with ea _; subst ea; exact .node rx hp
  | chain c rx hp hlt =>
    cases c with
    | zero => injection e with ea _; subst ea; exact .node rx hp
    | succ c => injection e with ea _; subst ea; exact .chain c rx hp (fun l => by have := hlt l; omega)

/-- **What is gone cannot be built from what is learned.** -/
theorem not_derivable_of_gone {s : Term} (hd : Derivable (View d n led shown) s) : ¬ Gone d n led shown s := by
  induction hd with
  | view v => exact fun g => view_not_gone v g rfl
  | pub l => exact fun g => gone_not_pub g l rfl
  | hash _ _ iha _ => exact fun g => iha (gone_child g _ _ rfl)

end

/-! ## A run -/

section
variable {D : Type} (A : Alg D) (k : D)

/-- The value of a term, for a key whose seed is `k`. -/
def eval : Term → D
  | .key => k
  | .pub l => A.pub l
  | .hash a b => A.h (eval a) (eval b)

theorem eval_leafSeed : ∀ (ht : Nat) (s : Term) (lo p : Nat), eval A k (leafSeed T ht s lo p) = leafSeed A ht (eval A k s) lo p
  | 0, _, _, _ => rfl
  | ht + 1, s, lo, p => by
    by_cases q : p < lo + 2 ^ ht
    · simp only [leafSeed, ite_eq_left q]; exact eval_leafSeed ht _ lo p
    · simp only [leafSeed, ite_eq_right q]; exact eval_leafSeed ht _ _ p

theorem eval_chainAt (j : Nat) (x : Term) : ∀ e, eval A k (chainAt T j x e) = chainAt A j (eval A k x) e
  | 0 => rfl
  | e + 1 => congrArg (fun z => A.h z (A.pub (.step j (e + 1)))) (eval_chainAt j x e)

theorem eval_chainEnd (σ : Term) (p j : Nat) : eval A k (chainEnd T σ p j) = chainEnd A (eval A k σ) p j :=
  eval_chainAt A k j _ top

theorem eval_gathered (σ : Term) (p : Nat) : ∀ i, eval A k (gathered T σ p i) = gathered A (eval A k σ) p i
  | 0 => rfl
  | i + 1 => by
    show A.h (eval A k (gathered T σ p i)) (eval A k (chainEnd T σ p (chains - i))) = _
    rw [eval_gathered σ p i, eval_chainEnd]
    rfl

theorem eval_leaf (σ : Term) (p : Nat) : eval A k (leaf T σ p) = leaf A (eval A k σ) p := by
  show A.h (eval A k (rho T σ p)) (eval A k (gathered T σ p chains)) = _
  rw [eval_gathered]
  rfl

theorem eval_sub : ∀ (ht : Nat) (s : Term) (lo : Nat), eval A k (sub T ht s lo) = sub A ht (eval A k s) lo
  | 0, s, lo => eval_leaf A k s lo
  | ht + 1, s, lo => by
    show A.h (eval A k (sub T ht (child T s ht lo) lo)) (eval A k (sub T ht (child T s ht (lo + 2 ^ ht)) (lo + 2 ^ ht))) = _
    rw [eval_sub ht, eval_sub ht]
    rfl

/-- Two different terms of the schedule have one value. -/
def Coincide (d : Nat) : Prop := ∃ s₁ s₂, Sched d s₁ ∧ Sched d s₂ ∧ s₁ ≠ s₂ ∧ eval A k s₁ = eval A k s₂

/-- A call returns a value of the schedule that is not the hash of the call's blocks there. -/
def Lands (d : Nat) (calls : List (D × D)) : Prop :=
  ∃ c ∈ calls, ∃ s, Sched d s ∧ A.h c.1 c.2 = eval A k s ∧ ∀ a b, s = .hash a b → ¬ (eval A k a = c.1 ∧ eval A k b = c.2)

/-- `u` was had after the calls `pre`: it is a value of the view, or what one of them returned. -/
def Had (V : Term → Prop) (pre : List (D × D)) (u : D) : Prop :=
  (∃ v, V v ∧ eval A k v = u) ∨ ∃ c ∈ pre, A.h c.1 c.2 = u

/-- A call is handed a value nobody had, which is the value of a term of the schedule that hashing does not build from the view. -/
def Guess (d : Nat) (V : Term → Prop) (calls : List (D × D)) : Prop :=
  ∃ pre c post, calls = pre ++ c :: post ∧ ∃ u, (u = c.1 ∨ u = c.2) ∧ ¬ Had A k V pre u ∧
    ∃ s, Sched d s ∧ ¬ Derivable V s ∧ eval A k s = u

variable {A k}
variable {d : Nat} {V : Term → Prop} {calls : List (D × D)}

/-- Where no call lands, a call that returns a value of the schedule is the schedule's own. -/
theorem lands_inv (nl : ¬ Lands A k d calls) {c : D × D} (hc : c ∈ calls) {s : Term} (hs : Sched d s)
    (e : A.h c.1 c.2 = eval A k s) : ∃ a b, s = .hash a b ∧ eval A k a = c.1 ∧ eval A k b = c.2 :=
  Classical.byContradiction fun no => nl ⟨c, hc, s, hs, e, fun a b es h => no ⟨a, b, es, h⟩⟩

theorem seen_aux (hV : ∀ s, V s → Sched d s) (nc : ¬ Coincide A k d) (nl : ¬ Lands A k d calls) (ng : ¬ Guess A k d V calls) :
    ∀ (N : Nat) (pre : List (D × D)) (c : D × D) (post : List (D × D)), pre.length < N → calls = pre ++ c :: post →
      ∀ u, (u = c.1 ∨ u = c.2) → ∀ s, Sched d s → eval A k s = u → Derivable V s
  | 0, _, _, _, h, _, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, pre, c, post, h, hc, u, hu, s, hs, e => by
    by_cases had : Had A k V pre u
    · rcases had with ⟨v, hv, ev⟩ | ⟨c', hc', ec'⟩
      · by_cases q : v = s
        · exact q ▸ .view hv
        · exact absurd ⟨v, s, hV v hv, hs, q, ev.trans e.symm⟩ nc
      · have mem : c' ∈ calls := by rw [hc]; exact List.mem_append_left _ hc'
        obtain ⟨a, b, rfl, ea, eb⟩ := lands_inv nl mem hs (ec'.trans e.symm)
        obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hc'
        have split : calls = p₁ ++ c' :: (p₂ ++ c :: post) := by rw [hc, List.append_assoc, List.cons_append]
        have len : p₁.length < N := by rw [List.length_append, List.length_cons] at h; omega
        obtain ⟨ka, kb⟩ := hs.children a b rfl
        have da : Derivable V a := by
          rcases ka with sa | ⟨l, rfl⟩
          · exact seen_aux hV nc nl ng N p₁ c' _ len split c'.1 (.inl rfl) a sa ea
          · exact .pub l
        have db : Derivable V b := by
          rcases kb with sb | ⟨l, rfl⟩
          · exact seen_aux hV nc nl ng N p₁ c' _ len split c'.2 (.inr rfl) b sb eb
          · exact .pub l
        exact .hash da db
    · exact Classical.byContradiction fun nd => ng ⟨pre, c, post, hc, u, hu, had, s, hs, nd, e⟩

/-- **Whatever a run touches of the schedule could be built from the view.** With none of `Coincide`, `Lands` and `Guess`, a term
of the schedule whose value some call is handed is built by hashing from the view. -/
theorem seen_is_derivable (hV : ∀ s, V s → Sched d s) (nc : ¬ Coincide A k d) (nl : ¬ Lands A k d calls) (ng : ¬ Guess A k d V calls)
    {c : D × D} (hc : c ∈ calls) {u : D} (hu : u = c.1 ∨ u = c.2) {s : Term} (hs : Sched d s) (e : eval A k s = u) :
    Derivable V s := by
  obtain ⟨pre, post, split⟩ := List.append_of_mem hc
  exact seen_aux hV nc nl ng (pre.length + 1) pre c post (Nat.lt_succ_self _) split u hu s hs e

/-! ## A reader's check of an opening -/

theorem snoc_of_length {α : Type} : ∀ (l : List α) (m : Nat), l.length = m + 1 → ∃ l' t, l = l' ++ [t] ∧ l'.length = m
  | [], _, h => by cases h
  | [t], m, h => ⟨[], t, rfl, by simp only [List.length_cons, List.length_nil] at h ⊢; omega⟩
  | a :: b :: l, m, h => by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp only [List.length_cons] at h; omega⟩
    obtain ⟨l', t, e, hl⟩ := snoc_of_length (b :: l) m' (by simp only [List.length_cons] at h ⊢; omega)
    exact ⟨a :: l', t, by rw [e, List.cons_append], by rw [List.length_cons, hl]⟩

/-- **Siblings that reach a node's digest start from the place's own leaf.** -/
theorem climb_opens (nl : ¬ Lands A k d calls) : ∀ (ht : Nat) (s : Term) (lo p : Nat) (sibs : List D) (v : D),
    Reach T ⟨d, 0, .key⟩ ⟨ht, lo, s⟩ → (∃ m, lo = m * 2 ^ ht) → lo ≤ p → p < lo + 2 ^ ht → sibs.length = ht →
    (∀ c ∈ climbCalls A sibs p v, c ∈ calls) → climb A sibs p v = eval A k (sub T ht s lo) →
    v = eval A k (leaf T (leafSeed T ht s lo p) p)
  | 0, s, lo, p, sibs, v, _, _, h₁, h₂, hl, _, e => by
    rw [Nat.pow_zero] at h₂
    have ep : p = lo := by omega
    subst ep
    have : sibs = [] := List.length_eq_zero_iff.mp hl
    subst this
    exact e
  | ht + 1, s, lo, p, sibs, v, hr, ⟨m, em⟩, h₁, h₂, hl, hcalls, e => by
    have bit := side_bit em h₁ h₂
    rw [Nat.pow_succ] at h₂
    obtain ⟨l, t, rfl, hl'⟩ := snoc_of_length sibs ht hl
    rw [climb_snoc, hl'] at e
    rw [climbCalls_snoc, hl'] at hcalls
    have sch : Sched d (sub T (ht + 1) s lo) := .tree (x := ⟨ht + 1, lo, s⟩) hr
    have low : ∀ c ∈ climbCalls A l p v, c ∈ calls := fun c hc => hcalls c (List.mem_append_left _ hc)
    by_cases q : p < lo + 2 ^ ht
    · have nb : ¬ p / 2 ^ ht % 2 = 1 := fun h => bit.1 h q
      rw [ite_eq_right nb] at e
      have top_call : (climb A l p v, t) ∈ calls :=
        hcalls _ (List.mem_append_right _ (by rw [ite_eq_right nb]; exact List.mem_singleton.mpr rfl))
      obtain ⟨a, b, es, ea, _⟩ := lands_inv nl top_call sch e
      injection es with ea' _
      subst ea'
      have ih := climb_opens nl ht (child T s ht lo) lo p l v hr.left ⟨2 * m, by rw [em, Nat.pow_succ, dbl]⟩ h₁ q hl' low ea.symm
      simp only [leafSeed, ite_eq_left q]
      exact ih
    · have b1 : p / 2 ^ ht % 2 = 1 := bit.2 q
      rw [ite_eq_left b1] at e
      have top_call : (t, climb A l p v) ∈ calls :=
        hcalls _ (List.mem_append_right _ (by rw [ite_eq_left b1]; exact List.mem_singleton.mpr rfl))
      obtain ⟨a, b, es, _, eb⟩ := lands_inv nl top_call sch e
      injection es with _ eb'
      subst eb'
      have ih := climb_opens nl ht (child T s ht (lo + 2 ^ ht)) (lo + 2 ^ ht) p l v hr.right
        ⟨2 * m + 1, by rw [em, Nat.pow_succ, dbl_add]⟩ (by omega) (by omega) hl' low eb.symm
      simp only [leafSeed, ite_eq_right q]
      exact ih

variable (A k) in
/-- What a reader's opening of place `p` shows, in a run with no landing call: the place's own secret and one-time key. -/
theorem opening_shows (nl : ¬ Lands A k d calls) {p : Nat} {sibs : List D} {ρ w : D} (hp : p < 2 ^ d) (hl : sibs.length = d)
    (leafCall : (ρ, w) ∈ calls) (pathCalls : ∀ c ∈ climbCalls A sibs p (A.h ρ w), c ∈ calls)
    (opens : climb A sibs p (A.h ρ w) = keyRoot A d k) :
    eval A k (rho T (leafSeed T d .key 0 p) p) = ρ ∧ eval A k (oneTimeKey T (leafSeed T d .key 0 p) p) = w := by
  have hr : Reach T ⟨d, 0, .key⟩ ⟨0, p, leafSeed T d .key 0 p⟩ := leaf_reach (A := T) d Term.key 0 p Reach.root (Nat.zero_le _) (by omega)
  have e : A.h ρ w = eval A k (leaf T (leafSeed T d .key 0 p) p) :=
    climb_opens nl d .key 0 p sibs _ .root ⟨0, by rw [Nat.zero_mul]⟩ (Nat.zero_le _) (by omega) hl pathCalls
      (by rw [opens]; exact (eval_sub A k d .key 0).symm)
  obtain ⟨a, b, es, ea, eb⟩ := lands_inv nl leafCall (.tree (x := ⟨0, p, leafSeed T d .key 0 p⟩) hr) e
  injection es with ea' eb'
  subst ea' eb'
  exact ⟨ea, eb⟩

/-- **A slot the producer did not lead stays closed.** A reader's check that `ρ` and `w` open place `p` under the key's root, for an
erased place the producer did not lead, is in no run after the producer's memory is learned, unless the run has one of the three
findings. -/
theorem erased_slot_closed {n : Nat} {led : Nat → Prop} {shown : Nat → Nat → Nat} {p : Nat} {sibs : List D} {ρ w : D}
    (hn : p < n) (hled : ¬ led p) (hp : p < 2 ^ d) (hl : sibs.length = d)
    (leafCall : (ρ, w) ∈ calls) (pathCalls : ∀ c ∈ climbCalls A sibs p (A.h ρ w), c ∈ calls)
    (opens : climb A sibs p (A.h ρ w) = keyRoot A d k) :
    Coincide A k d ∨ Lands A k d calls ∨ Guess A k d (View d n led shown) calls := by
  apply Classical.byContradiction
  intro no
  have nc : ¬ Coincide A k d := fun h => no (.inl h)
  have nl : ¬ Lands A k d calls := fun h => no (.inr (.inl h))
  have ng : ¬ Guess A k d (View d n led shown) calls := fun h => no (.inr (.inr h))
  have hr : Reach T ⟨d, 0, .key⟩ ⟨0, p, leafSeed T d .key 0 p⟩ := leaf_reach (A := T) d Term.key 0 p Reach.root (Nat.zero_le _) (by omega)
  obtain ⟨eρ, _⟩ := opening_shows A k nl hp hl leafCall pathCalls opens
  have der := seen_is_derivable (fun _ => view_sched) nc nl ng leafCall (.inl rfl) (.rho hr) eρ
  exact not_derivable_of_gone der (.rho hr hn hled)

/-- **Nobody computes with the secret of a slot the producer did not lead.** In a run with none of the three findings no call is
handed the secret of an erased place the producer did not lead. The producer's output for that slot under a seed is the hash of
that secret with the seed's block, so no call of the run returns it as such: the outputs of the slots a producer did not lead
stay as unknown as they were. -/
theorem erased_secret_unseen {n : Nat} {led : Nat → Prop} {shown : Nat → Nat → Nat} {p : Nat}
    (nc : ¬ Coincide A k d) (nl : ¬ Lands A k d calls) (ng : ¬ Guess A k d (View d n led shown) calls)
    (hn : p < n) (hled : ¬ led p) (hp : p < 2 ^ d) {c : D × D} (hc : c ∈ calls) :
    c.1 ≠ eval A k (rho T (leafSeed T d .key 0 p) p) ∧ c.2 ≠ eval A k (rho T (leafSeed T d .key 0 p) p) := by
  have hr : Reach T ⟨d, 0, .key⟩ ⟨0, p, leafSeed T d .key 0 p⟩ := leaf_reach (A := T) d Term.key 0 p Reach.root (Nat.zero_le _) (by omega)
  have no : ∀ u, (u = c.1 ∨ u = c.2) → u ≠ eval A k (rho T (leafSeed T d .key 0 p) p) := fun u hu e =>
    not_derivable_of_gone (seen_is_derivable (fun _ => view_sched) nc nl ng hc hu (.rho hr) e.symm) (.rho hr hn hled)
  exact ⟨no _ (.inl rfl), no _ (.inr rfl)⟩

/-! ## A reader's check of a signature -/

variable (A) in
/-- `m` steps of chain `j` from `v`, the first of them step `e + 1` (`SamasikaBook.Wots.walk`). -/
def walk (j : Nat) : Nat → Nat → D → D
  | 0, _, v => v
  | m + 1, e, v => walk j m (e + 1) (A.h v (A.pub (.step j (e + 1))))

variable (A) in
def walkCalls (j : Nat) : Nat → Nat → D → List (D × D)
  | 0, _, _ => []
  | m + 1, e, v => (v, A.pub (.step j (e + 1))) :: walkCalls j m (e + 1) (A.h v (A.pub (.step j (e + 1))))

variable (A) in
/-- The calls that gather `es` from `z`. -/
def foldCalls : D → List D → List (D × D)
  | _, [] => []
  | z, e :: l => (z, e) :: foldCalls (A.h z e) l

theorem foldCalls_snoc (t : D) : ∀ (l : List D) (z : D), foldCalls A z (l ++ [t]) = foldCalls A z l ++ [(l.foldl A.h z, t)]
  | [], _ => rfl
  | e :: l, z => by simp only [List.cons_append, foldCalls, foldCalls_snoc t l, List.foldl_cons]

theorem mem_foldCalls : ∀ (l : List D) (z t : D), t ∈ l → ∃ c ∈ foldCalls A z l, c.2 = t
  | e :: l, z, t, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨c, hc, ec⟩ := mem_foldCalls l (A.h z e) t h
      exact ⟨c, List.mem_cons_of_mem _ hc, ec⟩

/-- **A walk that ends at a chain's value started at the chain's value that many steps before.** -/
theorem walk_back (nl : ¬ Lands A k d calls) {σ : Term} {p j : Nat} (hr : Reach T ⟨d, 0, .key⟩ ⟨0, p, σ⟩) (hj : j ≤ chains) :
    ∀ (m e : Nat) (v : D), e + m ≤ top → (∀ c ∈ walkCalls A j m e v, c ∈ calls) →
      walk A j m e v = eval A k (chainAt T j (chainSecret T σ p j) (e + m)) → v = eval A k (chainAt T j (chainSecret T σ p j) e)
  | 0, _, _, _, _, h => h
  | m + 1, e, v, hm, hcalls, h => by
    have h' : walk A j m (e + 1) (A.h v (A.pub (.step j (e + 1)))) = eval A k (chainAt T j (chainSecret T σ p j) (e + 1 + m)) := by
      rw [show e + 1 + m = e + (m + 1) by omega]; exact h
    have step := walk_back nl hr hj m (e + 1) _ (by omega) (fun c hc => hcalls c (List.mem_cons_of_mem _ hc)) h'
    obtain ⟨a, b, es, ea, _⟩ := lands_inv nl (hcalls _ List.mem_cons_self) (.chain (e + 1) hr hj (by omega)) step
    injection es with ea' _
    subst ea'
    exact ea.symm

/-- **Ends gathered to a one-time key's digest are the key's chains' ends.** -/
theorem fold_gathered (nl : ¬ Lands A k d calls) {σ : Term} {p : Nat} (hr : Reach T ⟨d, 0, .key⟩ ⟨0, p, σ⟩) :
    ∀ (m : Nat) (es : List D), m ≤ chains → es.length = m → (∀ c ∈ foldCalls A (A.pub .zero) es, c ∈ calls) →
      es.foldl A.h (A.pub .zero) = eval A k (gathered T σ p m) →
      es = (List.range m).map fun i => eval A k (chainEnd T σ p (chains - i))
  | 0, es, _, hl, _, _ => by rw [List.length_eq_zero_iff.mp hl]; rfl
  | m + 1, es, hm, hl, hcalls, h => by
    obtain ⟨l, t, rfl, hl'⟩ := snoc_of_length es m hl
    rw [foldCalls_snoc] at hcalls
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    obtain ⟨a, b, es', ea, eb⟩ := lands_inv nl (hcalls _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))
      (.gathered m hr (by omega)) h
    injection es' with ea' eb'
    subst ea' eb'
    have ih := fold_gathered nl hr m l (by omega) hl' (fun c hc => hcalls c (List.mem_append_left _ hc)) ea.symm
    rw [List.range_succ, List.map_append, ← ih]
    simp only [List.map_cons, List.map_nil]
    rw [show eval A k (chainEnd T σ p (chains - m)) = t from eb]

/-- The digits of two messages that meet one target, summed over the chains `1` to `m`. -/
def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => total f m + f (m + 1)

theorem total_le {f g : Nat → Nat} : ∀ m, (∀ j, 1 ≤ j → j ≤ m → g j ≤ f j) →
    total g m ≤ total f m ∧ (total g m = total f m → ∀ j, 1 ≤ j → j ≤ m → f j = g j)
  | 0, _ => ⟨Nat.le_refl _, fun _ j h₁ h₂ => by omega⟩
  | m + 1, h => by
    obtain ⟨le, eq⟩ := total_le m fun j h₁ h₂ => h j h₁ (by omega)
    have last := h (m + 1) (by omega) (Nat.le_refl _)
    refine ⟨by simp only [total]; omega, fun e j h₁ h₂ => ?_⟩
    simp only [total] at e
    by_cases c : j = m + 1
    · subst c; omega
    · exact eq (by omega) j h₁ (by omega)

/-- **Another message has a lower digit somewhere**: of two different lists of digits with one sum, each is lower than the other
at some chain. -/
theorem lower_digit {f g : Nat → Nat} {m : Nat} (sum : total f m = total g m) (ne : ∃ j, 1 ≤ j ∧ j ≤ m ∧ f j ≠ g j) :
    ∃ j, 1 ≤ j ∧ j ≤ m ∧ f j < g j := by
  apply Classical.byContradiction
  intro no
  have all : ∀ j, 1 ≤ j → j ≤ m → g j ≤ f j := fun j h₁ h₂ => Nat.le_of_not_lt fun lt => no ⟨j, h₁, h₂, lt⟩
  obtain ⟨j, h₁, h₂, hne⟩ := ne
  exact hne ((total_le m all).2 sum.symm j h₁ h₂)

variable (A) in
/-- The ends a reader walks to, from the values `sig` shown for the digits `dg`, chain by chain from `chains` down. -/
def readEnds (sig : Nat → D) (dg : Nat → Nat) : List D :=
  (List.range chains).map fun i => walk A (chains - i) (top - dg (chains - i)) (dg (chains - i)) (sig (chains - i))

/-- **A slot the producer led stays its own.** A reader's check of an opening of an erased place, with a signature under the
one-time key it opens on digits other than `shown p`, the ones the producer signed there, is in no run after the producer's memory
is learned, unless the run has one of the three findings. `sig j` and `dg j` are the value shown and the digit for chain `j`. (At a
place the producer did not lead `shown p` says nothing, and `erased_slot_closed` already closes it.) -/
theorem signed_slot_closed {n : Nat} {led : Nat → Prop} {shown : Nat → Nat → Nat} {p : Nat} {sibs : List D} {ρ w : D}
    {sig : Nat → D} {dg : Nat → Nat}
    (hn : p < n) (hp : p < 2 ^ d) (hl : sibs.length = d)
    (leafCall : (ρ, w) ∈ calls) (pathCalls : ∀ c ∈ climbCalls A sibs p (A.h ρ w), c ∈ calls)
    (opens : climb A sibs p (A.h ρ w) = keyRoot A d k)
    (digits : ∀ j, dg j ≤ top)
    (walkCalls_in : ∀ j, 1 ≤ j → j ≤ chains → ∀ c ∈ walkCalls A j (top - dg j) (dg j) (sig j), c ∈ calls)
    (foldCalls_in : ∀ c ∈ foldCalls A (A.pub .zero) (readEnds A sig dg), c ∈ calls)
    (signs : (readEnds A sig dg).foldl A.h (A.pub .zero) = w)
    (sum : total dg chains = total (shown p) chains) (other : ∃ j, 1 ≤ j ∧ j ≤ chains ∧ dg j ≠ shown p j) :
    Coincide A k d ∨ Lands A k d calls ∨ Guess A k d (View d n led shown) calls := by
  apply Classical.byContradiction
  intro no
  have nc : ¬ Coincide A k d := fun h => no (.inl h)
  have nl : ¬ Lands A k d calls := fun h => no (.inr (.inl h))
  have ng : ¬ Guess A k d (View d n led shown) calls := fun h => no (.inr (.inr h))
  have hr : Reach T ⟨d, 0, .key⟩ ⟨0, p, leafSeed T d .key 0 p⟩ := leaf_reach (A := T) d Term.key 0 p Reach.root (Nat.zero_le _) (by omega)
  obtain ⟨_, ew⟩ := opening_shows A k nl hp hl leafCall pathCalls opens
  -- The ends the reader walks to are the key's.
  have ends := fold_gathered nl hr chains (readEnds A sig dg) (Nat.le_refl _) (by simp only [readEnds, List.length_map, List.length_range])
    foldCalls_in (signs.trans ew.symm)
  obtain ⟨j, h₁, h₂, lt⟩ := lower_digit sum other
  have hi : chains - j ∈ List.range chains := List.mem_range.mpr (by omega)
  have ej : chains - (chains - j) = j := by omega
  have endj := List.map_inj_left.mp ends (chains - j) hi
  simp only [ej] at endj
  -- The value shown for chain `j` is the chain's value at the reader's digit.
  have back := walk_back nl hr h₂ (top - dg j) (dg j) (sig j) (by have := digits j; omega) (walkCalls_in j h₁ h₂)
    (by rw [show dg j + (top - dg j) = top by have := digits j; omega]; exact endj)
  -- It is handed to a call: the first step of the walk, or the gathering when there is none.
  have seen : ∃ c ∈ calls, sig j = c.1 ∨ sig j = c.2 := by
    by_cases c : dg j = top
    · have e0 : walk A j (top - dg j) (dg j) (sig j) = sig j := by rw [c, Nat.sub_self]; rfl
      have mem : sig j ∈ readEnds A sig dg := by
        refine List.mem_map.mpr ⟨chains - j, hi, ?_⟩
        simp only [ej]
        exact e0
      obtain ⟨c', hc', e'⟩ := mem_foldCalls (readEnds A sig dg) (A.pub .zero) (sig j) mem
      exact ⟨c', foldCalls_in c' hc', .inr e'.symm⟩
    · obtain ⟨m, em⟩ : ∃ m, top - dg j = m + 1 := ⟨top - dg j - 1, by have := digits j; omega⟩
      have first := walkCalls_in j h₁ h₂
      rw [em] at first
      exact ⟨_, first _ List.mem_cons_self, .inl rfl⟩
  obtain ⟨c, hc, hu⟩ := seen
  have der := seen_is_derivable (fun _ => view_sched) nc nl ng hc hu (.chain (dg j) hr h₂ (digits j)) back.symm
  exact not_derivable_of_gone der (.chain (dg j) hr hn fun _ => lt)

end

/-! ## Where a value is how it was made -/

theorem eval_free : ∀ s : Term, eval T .key s = s
  | .key => rfl
  | .pub _ => rfl
  | .hash a b => by show Term.hash (eval T .key a) (eval T .key b) = _; rw [eval_free a, eval_free b]

/-- No two terms of a schedule coincide where a value is its term. -/
theorem free_no_coincide (d : Nat) : ¬ Coincide T .key d := by
  rintro ⟨s₁, s₂, _, _, ne, e⟩
  rw [eval_free, eval_free] at e
  exact ne e

/-- And no call lands. -/
theorem free_no_lands (d : Nat) (calls : List (Term × Term)) : ¬ Lands T .key d calls := by
  rintro ⟨c, _, s, _, e, no⟩
  rw [eval_free] at e
  exact no c.1 c.2 e.symm ⟨eval_free _, eval_free _⟩

/-- There, a check of an opening of an erased place the producer did not lead is handed a value that nobody had and that hashing does
not build from the view. -/
theorem free_erased_slot_needs_guess {d n : Nat} {led : Nat → Prop} {shown : Nat → Nat → Nat} {calls : List (Term × Term)}
    {p : Nat} {sibs : List Term} {ρ w : Term} (hn : p < n) (hled : ¬ led p) (hp : p < 2 ^ d) (hl : sibs.length = d)
    (leafCall : (ρ, w) ∈ calls) (pathCalls : ∀ c ∈ climbCalls T sibs p (.hash ρ w), c ∈ calls)
    (opens : climb T sibs p (.hash ρ w) = keyRoot T d .key) : Guess T .key d (View d n led shown) calls :=
  ((erased_slot_closed hn hled hp hl leafCall pathCalls opens).resolve_left (free_no_coincide d)).resolve_left (free_no_lands d calls)

#assert_std_axioms Sched.children view_sched not_derivable_of_gone seen_is_derivable climb_opens opening_shows erased_slot_closed
  erased_secret_unseen walk_back fold_gathered lower_digit signed_slot_closed free_no_coincide free_no_lands free_erased_slot_needs_guess

end PanZk.Zkvm.Samasika.Keys
