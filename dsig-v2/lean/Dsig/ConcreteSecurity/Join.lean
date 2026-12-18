import Dsig.ConcreteSecurity.Frac
import Dsig.Tactics.StdAxioms

/-!
# A receiver that checks several proofs: what the join keeps of one proof's soundness

A receipt that joins `k` proofs is accepted when every part is. Every soundness statement of ours
is a count over the challenges of one proof, for every prover strategy (`receive_sound` of
`Dsig.Verifier.ClaimBatchCRun`, the `_binExt` endings). This module counts over the joint challenge
tuples of `k` parts: `joint Ss` lists every tuple with part `i`'s challenge from `Ss[i]`, so a
probability over independent uniform challenges of the parts is a count of `joint Ss` divided by
`size Ss`, the product of the parts' list sizes. A part's acceptance is a function of the WHOLE
tuple: the prover of one part may see the challenges of the others (a joint, adaptive strategy).

## The three ways parts are joined

* **By fixed public inputs** (`join_public`): every part's statement is a function of the receipt
  alone, read before any challenge (`Solana.SlotReceipt.receive` computes the bank step's public
  words, the signature list and the certificate's payload from the receipt's shared fields).
  Whether a part is false is then fixed by the receipt, and every false part must be accepted.
  For a false part `j`, however the other parts' challenges fall, part `j` accepts on at most its
  own count `e j` of its challenges, so the tuples on which all parts accept number at most
  `e j * size (Ss.eraseIdx j)`: the fraction of one part, with no factor `k`, no seal and no
  terminal check (`join_public_frac`).
* **By a claim that crosses proofs, without a terminal check** (`join_union`): a part's statement
  holds a claim derived from another part's challenges (a request that a certificate opens; the
  sidecar's table pin, whose committing proof draws `zeta` after the table's root and whose every
  later proof absorbs `(root, zeta, T~(zeta))` and opens `zeta`). Whether that statement is true
  now depends on the challenges, and acceptance with the receipt false means that one of the
  parts in an index list `I` escapes: the false part reduced its statement to true claims, or a
  part that received one of its false claims accepted it (`hcover`). The count is at most the sum
  over `I` of each part's count: `|I|` times one part's fraction (`join_union_frac`). `I` is the
  false part and the parts its claims enter (3 for a certificate per seam: the slot and the two
  seams' certificates; 2 for an epoch's table and one certificate), not every part of the join.
* **By a crossing claim, with a terminal check and a seal** (`join_sealed`): Binary Jolt's
  continuations (Theorem 10.6 and its proof, "the verifier's completion"). Each part ends with a
  terminal grinding check: a check word, squeezed after its last challenge, that fresh challenges
  pass on at most half of the words (`hhalf`). An escape of part `i` leads to acceptance only if
  every other part passes its terminal check, and those words are read by nothing else (`hread`),
  so the count is at most `sum_i H i / 2^(k-1)`, `H i` part `i`'s count of escapes that pass its
  own check. With every `H i` at most an `ε` fraction and `|I| ≤ k`, that is at most
  `k / 2^(k-1) ε ≤ ε` (`join_sealed_frac`).

## What the seal provides, and what stays outside

The counts here range over tuples whose parts' challenge blocks are independent coordinates (the
product `joint Ss`), with each terminal word a coordinate of its own that no other part's escape
reads (`join_sealed`'s `hread`). Under Fiat–Shamir a part's challenges are hash outputs, and the
step from "the prover's hash queries" to "independent uniform blocks for the parts whose
challenges the prover did not compute" is the random-oracle step every receiver theorem of ours
leaves outside (`Dsig.Spine.OpeningFs.RbrFiatShamir`, the hypothesis of `opening_fs_sound`); it is
not restated here. Binary Jolt's seal (32 bytes of each part's final hash output, absorbed by the
certificate that joins it) is what that step needs to deliver the product: it makes the set of
parts whose challenges are fresh a function of what the prover submitted, so a certificate
prepared before a part is completed cannot be tried against many completions of it. Each hash
query is a move in one part only when the parts' transcripts begin with distinct session
identifiers and absorb their statements before their first challenge; then the per-query term of
the transform is that of one proof for the whole join, and only the verifier's completion term
(the counts here) depends on how the parts are joined.

Recursion is different: a tree of recursive proofs is extracted one node at a time, and its error
is the sum over nodes (`Dsig.ConcreteSecurity.DagPcdQromUnionBound.dag_pcd_qrom_union_bound`,
Binary Jolt's Theorem 10.9); a seal does not remove that factor. `Dsig.Cost.Join` evaluates the
three forms and the recursion's at our tiers.
-/

namespace Dsig.ConcreteSecurity.Join

set_option autoImplicit false

variable {β : Type}

/-! ## Joint challenge tuples -/

/-- Every tuple whose `i`-th entry is in `Ss[i]`. -/
def joint : List (List β) → List (List β)
  | [] => [[]]
  | S :: Ss => S.flatMap fun c => (joint Ss).map (c :: ·)

/-- The number of joint tuples: the product of the parts' list lengths. -/
def size (Ss : List (List β)) : Nat := Ss.foldr (fun S n => S.length * n) 1

/-- Part `i`'s challenges. -/
abbrev part (Ss : List (List β)) (i : Nat) : List β := Ss.getD i []

theorem sum_map_flatMap {α γ : Type} (l : List α) (g : α → List γ) (f : γ → Nat) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

theorem sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map fun a => f a * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem sum_map_le {α : Type} {l : List α} {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem sum_map_const {α : Type} (l : List α) (c : Nat) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem countP_eq_sum_ite {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = (l.map fun a => if p a then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : p a <;> simp [h, ih, Nat.add_comm]

/-- Counting pairs in either order. -/
theorem sum_countP_swap {α γ : Type} (A : List α) (B : List γ) (Q : α → γ → Bool) :
    (A.map fun a => B.countP (Q a)).sum = (B.map fun b => A.countP fun a => Q a b).sum := by
  induction A with
  | nil => simp [sum_map_const]
  | cons a A ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [sum_map_add B (fun b => A.countP fun a' => Q a' b) (fun b => if Q a b then 1 else 0), ← ih,
      ← countP_eq_sum_ite]
    omega

theorem mem_joint_length : ∀ {Ss : List (List β)} {t : List β}, t ∈ joint Ss → t.length = Ss.length
  | [], t, h => by simp [joint] at h; simp [h]
  | S :: Ss, t, h => by
    simp only [joint, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, u, hu, rfl⟩ := h
    simp [mem_joint_length hu]

theorem length_joint : ∀ (Ss : List (List β)), (joint Ss).length = size Ss
  | [] => rfl
  | S :: Ss => by
    have : (joint (S :: Ss)).length = (S.map fun _ => (joint Ss).length).sum := by
      simp only [joint, List.length_flatMap, List.length_map]
    rw [this, sum_map_const, length_joint Ss]
    rfl

theorem size_eraseIdx : ∀ (Ss : List (List β)) (m : Nat), m < Ss.length →
    size Ss = (part Ss m).length * size (Ss.eraseIdx m)
  | [], m, h => absurd h (Nat.not_lt_zero _)
  | S :: Ss, 0, _ => rfl
  | S :: Ss, m + 1, h => by
    simp only [List.length_cons] at h
    show S.length * size Ss = (part Ss m).length * (S.length * size (Ss.eraseIdx m))
    rw [size_eraseIdx Ss m (by omega)]
    rw [Nat.mul_left_comm]

/-- **Splitting a joint count at part `m`**: the joint tuples are the tuples `r` of the other
parts with a challenge `c` of part `m` inserted at `m`. -/
theorem countP_joint_split : ∀ (Ss : List (List β)) (m : Nat), m < Ss.length → ∀ (P : List β → Bool),
    (joint Ss).countP P
      = ((joint (Ss.eraseIdx m)).map fun r => (part Ss m).countP fun c => P (r.insertIdx m c)).sum
  | [], m, h, _ => absurd h (Nat.not_lt_zero _)
  | S :: Ss, 0, _, P => by
    simp only [joint, List.countP_flatMap, List.eraseIdx_cons_zero, part, List.getD_cons_zero,
      List.insertIdx_zero]
    have : (S.map (List.countP P ∘ fun c => (joint Ss).map (c :: ·)))
        = S.map fun c => (joint Ss).countP fun t => P (c :: t) := by
      apply List.map_congr_left
      intro c _
      simp [List.countP_map, Function.comp_def]
    rw [this]
    exact sum_countP_swap S (joint Ss) (fun c t => P (c :: t))
  | S :: Ss, m + 1, h, P => by
    simp only [List.length_cons] at h
    simp only [joint, List.countP_flatMap, List.eraseIdx_cons_succ, part, List.getD_cons_succ]
    rw [sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_def, List.countP_map, List.map_map]
    rw [countP_joint_split Ss m (by omega) (fun t => P (c :: t))]
    simp [List.insertIdx_succ_cons]

/-- **One part's count bounds the joint count.** If, however the other parts' challenges `r` fall,
at most `e` challenges `c` of part `m` make `P` hold, then `P` holds on at most
`e * size (Ss.eraseIdx m)` joint tuples. -/
theorem countP_le_fiber (Ss : List (List β)) (m : Nat) (hm : m < Ss.length) (P : List β → Bool)
    (e : Nat) (h : ∀ r ∈ joint (Ss.eraseIdx m), (part Ss m).countP (fun c => P (r.insertIdx m c)) ≤ e) :
    (joint Ss).countP P ≤ e * size (Ss.eraseIdx m) := by
  rw [countP_joint_split Ss m hm P, ← length_joint, Nat.mul_comm, ← sum_map_const]
  exact sum_map_le h

/-! ## Parts joined by fixed public inputs -/

/-- Every part accepts. -/
def allAccept (k : Nat) (acc : Nat → List β → Bool) (t : List β) : Bool :=
  (List.range k).all fun i => acc i t

/-- **A join by fixed public inputs keeps one part's count.** `Holds i` is part `i`'s statement; it
does not depend on the challenges (the receiver computed every statement from the receipt before
any challenge). `hsound`: for every part whose statement is false, however the other parts'
challenges `r` fall, the part accepts on at most `e i` of its own challenges. If part `j` is false,
the tuples on which every part accepts number at most `e j * size (Ss.eraseIdx j)`.

Who discharges `hsound`: each part's own receiver theorem, which holds for every prover strategy
and so for the strategy that has seen `r` (`ClaimBatchCRun.receive_sound`, the `_binExt` endings
of the slab receivers; a part with no Lean verifier takes it as that proof system's assumption).
Nothing else is assumed; the bound holds for the smallest count among the false parts. -/
theorem join_public (Ss : List (List β)) (acc : Nat → List β → Bool) (Holds : Nat → Prop)
    (e : Nat → Nat)
    (hsound : ∀ i, i < Ss.length → ¬ Holds i →
      ∀ r ∈ joint (Ss.eraseIdx i), (part Ss i).countP (fun c => acc i (r.insertIdx i c)) ≤ e i)
    (j : Nat) (hj : j < Ss.length) (hfalse : ¬ Holds j) :
    (joint Ss).countP (allAccept Ss.length acc) ≤ e j * size (Ss.eraseIdx j) := by
  refine Nat.le_trans (List.countP_mono_left fun t _ ht => ?_) (countP_le_fiber Ss j hj (acc j) (e j)
    (hsound j hj hfalse))
  unfold allAccept at ht
  exact List.all_eq_true.mp ht j (List.mem_range.mpr hj)

/-- `join_public` as a fraction: if every false part accepts on at most an `ε` fraction of its
challenges (`e i / |Ss[i]| ≤ ε`), the join accepts a false receipt on at most an `ε` fraction of
the joint tuples: one proof's bound, whatever `k` is. -/
theorem join_public_frac (Ss : List (List β)) (acc : Nat → List β → Bool) (Holds : Nat → Prop)
    (e : Nat → Nat) (ε : Frac)
    (hsound : ∀ i, i < Ss.length → ¬ Holds i →
      ∀ r ∈ joint (Ss.eraseIdx i), (part Ss i).countP (fun c => acc i (r.insertIdx i c)) ≤ e i)
    (hε : ∀ i, i < Ss.length → ¬ Holds i → e i * ε.den ≤ ε.num * (part Ss i).length)
    (hfalse : ∃ j, j < Ss.length ∧ ¬ Holds j) :
    (joint Ss).countP (allAccept Ss.length acc) * ε.den ≤ ε.num * size Ss := by
  obtain ⟨j, hj, hf⟩ := hfalse
  have h1 := Nat.mul_le_mul_right ε.den (join_public Ss acc Holds e hsound j hj hf)
  rw [size_eraseIdx Ss j hj]
  calc _ ≤ e j * size (Ss.eraseIdx j) * ε.den := h1
    _ = e j * ε.den * size (Ss.eraseIdx j) := by rw [Nat.mul_right_comm]
    _ ≤ ε.num * (part Ss j).length * size (Ss.eraseIdx j) := Nat.mul_le_mul_right _ (hε j hj hf)
    _ = _ := by rw [Nat.mul_assoc]

/-! ## A crossing claim: the union over the parts it touches -/

theorem countP_or_le {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun t => p t || q t) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

theorem countP_any_le {α : Type} (l : List α) (I : List Nat) (f : Nat → α → Bool) :
    l.countP (fun t => I.any fun i => f i t) ≤ (I.map fun i => l.countP (f i)).sum := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact Nat.le_trans (countP_or_le l (f i) fun t => I.any fun i => f i t) (Nat.add_le_add_left ih _)

/-- **The union over the parts a crossing claim touches.** `esc i t`: part `i` escapes on the tuple
`t` (it accepts with its statement false and the claims it passes on true; or it accepts a false
claim it received); part `i`'s statement may depend on other parts' challenges, so the bound
`hesc` is taken for every way those challenges fall. `hcover`: on every tuple counted by `bad`,
some part of `I` escapes. Then `bad` holds on at most `sum_{i ∈ I} e i * size (Ss.eraseIdx i)`
tuples.

Who discharges what: `hesc`, each part's receiver theorem, for every statement and every prover
strategy, as in `join_public`; `hcover`, the deterministic composition of the parts' statements
(as `Solana.SlotReceipt.receive_sound` composes them): if every part of `I` that accepts does not
escape, the joined statement holds. With `bad` the tuples on which all parts accept and the
receipt is false, this is the plain union bound over `I`. -/
theorem join_union (Ss : List (List β)) (esc : Nat → List β → Bool) (I : List Nat) (e : Nat → Nat)
    (hI : ∀ i ∈ I, i < Ss.length)
    (hesc : ∀ i ∈ I, ∀ r ∈ joint (Ss.eraseIdx i), (part Ss i).countP (fun c => esc i (r.insertIdx i c)) ≤ e i)
    (bad : List β → Bool) (hcover : ∀ t ∈ joint Ss, bad t = true → I.any (fun i => esc i t) = true) :
    (joint Ss).countP bad ≤ (I.map fun i => e i * size (Ss.eraseIdx i)).sum := by
  refine Nat.le_trans (List.countP_mono_left fun t ht hb => hcover t ht hb) ?_
  refine Nat.le_trans (countP_any_le _ I esc) (sum_map_le fun i hi => ?_)
  exact countP_le_fiber Ss i (hI i hi) (esc i) (e i) (hesc i hi)

/-- `join_union` as a fraction: with every escaping part at most an `ε` fraction of its challenges,
`bad` is at most `|I| ε` of the joint tuples. -/
theorem join_union_frac (Ss : List (List β)) (esc : Nat → List β → Bool) (I : List Nat) (e : Nat → Nat)
    (ε : Frac) (hI : ∀ i ∈ I, i < Ss.length)
    (hesc : ∀ i ∈ I, ∀ r ∈ joint (Ss.eraseIdx i), (part Ss i).countP (fun c => esc i (r.insertIdx i c)) ≤ e i)
    (hε : ∀ i ∈ I, e i * ε.den ≤ ε.num * (part Ss i).length)
    (bad : List β → Bool) (hcover : ∀ t ∈ joint Ss, bad t = true → I.any (fun i => esc i t) = true) :
    (joint Ss).countP bad * ε.den ≤ I.length * ε.num * size Ss := by
  have h := Nat.mul_le_mul_right ε.den (join_union Ss esc I e hI hesc bad hcover)
  refine Nat.le_trans h ?_
  rw [← sum_map_mul_right, Nat.mul_assoc, ← sum_map_const]
  refine sum_map_le fun i hi => ?_
  rw [size_eraseIdx Ss i (hI i hi), Nat.mul_right_comm, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (hε i hi)

/-! ## A terminal check per part: the paper's bound -/

/-- `P` does not read coordinate `m`: inserting any two challenges of part `m` into the same
tuple of the others gives the same value. -/
def Ignores (Ss : List (List β)) (P : List β → Bool) (m : Nat) : Prop :=
  ∀ r ∈ joint (Ss.eraseIdx m), ∀ c ∈ part Ss m, ∀ c' ∈ part Ss m,
    P (r.insertIdx m c) = P (r.insertIdx m c')

instance (Ss : List (List β)) (P : List β → Bool) (m : Nat) : Decidable (Ignores Ss P m) := by
  unfold Ignores; infer_instance

theorem joint_eq_nil_of_size {Ss : List (List β)} (h : size Ss = 0) : joint Ss = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_joint, h])

/-- **A coordinate no one else reads is independent**: if `P` ignores coordinate `m`, the tuples
where `P` holds and coordinate `m` satisfies `q` are those of `P` times the fraction of part `m`
satisfying `q`. -/
theorem countP_and_coord (Ss : List (List β)) (m : Nat) (hm : m < Ss.length) (P : List β → Bool)
    (q : β → Bool) (hP : Ignores Ss P m) :
    (joint Ss).countP (fun t => P t && (t[m]?).any q) * (part Ss m).length
      = (joint Ss).countP P * (part Ss m).countP q := by
  rw [countP_joint_split Ss m hm, countP_joint_split Ss m hm P, ← sum_map_mul_right, ← sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hlen : m ≤ r.length := by
    rw [mem_joint_length hr, List.length_eraseIdx_of_lt hm]; omega
  have hself : ∀ c : β, (r.insertIdx m c)[m]? = some c := fun c => by
    rw [List.getElem?_insertIdx_self, ite_eq_left_iff.mpr (fun h => absurd hlen h)]
  simp only [hself, Option.any_some]
  generalize hS : part Ss m = S at hP
  cases S with
  | nil => simp
  | cons c0 S' =>
    have hconst : ∀ c ∈ c0 :: S', P (r.insertIdx m c) = P (r.insertIdx m c0) :=
      fun c hc => hP r hr c (by rw [hS]; exact hc) c0 (by rw [hS]; exact List.mem_cons_self)
    rw [List.countP_congr (fun c hc => by rw [hconst c hc]), List.countP_congr (l := c0 :: S')
      (p := fun c => P (r.insertIdx m c)) (q := fun _ => P (r.insertIdx m c0)) (fun c hc => by rw [hconst c hc])]
    cases P (r.insertIdx m c0) <;> simp [Nat.mul_comm]

/-- Terminal check `l` passes on the tuple `t`: the word at coordinate `k + l` satisfies `pw l`. -/
def pass (k : Nat) (pw : Nat → β → Bool) (l : Nat) (t : List β) : Bool := (t[k + l]?).any (pw l)

theorem pass_ignores (Ss : List (List β)) (k : Nat) (pw : Nat → β → Bool) (l l' : Nat) (hne : l' ≠ l) :
    Ignores Ss (pass k pw l') (k + l) := by
  intro r _ c _ c' _
  unfold pass
  rw [List.getElem?_insertIdx, List.getElem?_insertIdx]
  simp [hne]

theorem ignores_and {Ss : List (List β)} {P Q : List β → Bool} {m : Nat} (hP : Ignores Ss P m)
    (hQ : Ignores Ss Q m) : Ignores Ss (fun t => P t && Q t) m := by
  intro r hr c hc c' hc'
  simp only [hP r hr c hc c' hc', hQ r hr c hc c' hc']

theorem ignores_all {Ss : List (List β)} {L : List Nat} {f : Nat → List β → Bool} {m : Nat}
    (h : ∀ l ∈ L, Ignores Ss (f l) m) : Ignores Ss (fun t => L.all fun l => f l t) m := by
  intro r hr c hc c' hc'
  induction L with
  | nil => rfl
  | cons l L ih =>
    have ih' := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    simp only at ih'
    simp only [List.all_cons, h l List.mem_cons_self r hr c hc c' hc', ih']

/-- **Peeling terminal checks.** For distinct parts `L` whose terminal words (coordinates `k + l`)
`P` does not read, and each terminal check passing on at most half of its words, requiring all of
them to pass divides the count of `P` by `2^|L|`. -/
theorem countP_peel (Ss : List (List β)) (k : Nat) (pw : Nat → β → Bool) (P : List β → Bool) :
    ∀ (L : List Nat), L.Nodup → (∀ l ∈ L, k + l < Ss.length) →
      (∀ l ∈ L, 2 * (part Ss (k + l)).countP (pw l) ≤ (part Ss (k + l)).length) →
      (∀ l ∈ L, Ignores Ss P (k + l)) →
      (joint Ss).countP (fun t => P t && L.all fun l => pass k pw l t) * 2 ^ L.length
        ≤ (joint Ss).countP P
  | [], _, _, _, _ => by simp
  | l :: L, hnd, hlt, hhalf, hP => by
    have hnd' := List.nodup_cons.mp hnd
    have ih := countP_peel Ss k pw P L hnd'.2 (fun l' h => hlt l' (List.mem_cons_of_mem _ h))
      (fun l' h => hhalf l' (List.mem_cons_of_mem _ h)) (fun l' h => hP l' (List.mem_cons_of_mem _ h))
    let P' := fun t => P t && L.all fun l' => pass k pw l' t
    have hP' : Ignores Ss P' (k + l) := ignores_and (hP l List.mem_cons_self)
      (ignores_all fun l' hl' => pass_ignores Ss k pw l l' (fun e => hnd'.1 (e ▸ hl')))
    have hm := hlt l List.mem_cons_self
    have hco := countP_and_coord Ss (k + l) hm P' (pw l) hP'
    have heq : (joint Ss).countP (fun t => P t && (l :: L).all fun l' => pass k pw l' t)
        = (joint Ss).countP (fun t => P' t && (t[k + l]?).any (pw l)) := by
      apply List.countP_congr
      intro t _
      simp only [P', List.all_cons, pass]
      cases P t <;> cases (t[k + l]?).any (pw l) <;> simp
    rw [heq, List.length_cons, Nat.pow_succ]
    have hh := hhalf l List.mem_cons_self
    generalize hA : (joint Ss).countP (fun t => P' t && (t[k + l]?).any (pw l)) = A at hco
    generalize hB : (joint Ss).countP P' = B at hco ih
    have h2 : 2 * A ≤ B := by
      by_cases hz : (part Ss (k + l)).length = 0
      · have hsz : size Ss = 0 := by rw [size_eraseIdx Ss (k + l) hm, hz, Nat.zero_mul]
        have : A = 0 := by rw [← hA, joint_eq_nil_of_size hsz]; rfl
        omega
      · have : 2 * A * (part Ss (k + l)).length ≤ B * (part Ss (k + l)).length := by
          calc 2 * A * (part Ss (k + l)).length = 2 * (B * (part Ss (k + l)).countP (pw l)) := by
                rw [Nat.mul_assoc, hco]
            _ = B * (2 * (part Ss (k + l)).countP (pw l)) := by rw [Nat.mul_left_comm]
            _ ≤ B * (part Ss (k + l)).length := Nat.mul_le_mul_left _ hh
        exact Nat.le_of_mul_le_mul_right this (Nat.pos_of_ne_zero hz)
    calc A * (2 ^ L.length * 2) = 2 * A * 2 ^ L.length := by
          rw [Nat.mul_comm (2 ^ L.length) 2, ← Nat.mul_assoc, Nat.mul_comm A 2]
      _ ≤ B * 2 ^ L.length := Nat.mul_le_mul_right _ h2
      _ ≤ _ := ih

theorem length_filter_ne_range (k i : Nat) (hi : i < k) :
    ((List.range k).filter fun l => l != i).length = k - 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : i < k
    · rw [ih h]
      have : k ≠ i := by omega
      simp [this]; omega
    · have hk : i = k := by omega
      subst hk
      have : (List.range i).filter (fun l => l != i) = List.range i :=
        List.filter_eq_self.mpr fun a ha => by simp at ha ⊢; omega
      simp [this]

/-- **The terminal-check bound** (Binary Jolt, Theorem 10.6, the verifier's completion), counted.
The joint tuple is `Bs ++ Ws`: the `k` parts' bodies (every challenge but the terminal word) and
their `k` terminal words, the word of part `l` at coordinate `k + l`. `pass k pw l`: part `l`'s
terminal check. Hypotheses:

* `hhalf`: each terminal check passes on at most half of its words (one bit of grinding or more);
  discharged by the check word's definition (its low bits must be zero).
* `hread`: part `i`'s escape reads no other part's terminal word; discharged by the transcript
  layout (the terminal word and the seal are squeezed from disjoint windows after the last
  challenge, and a certificate absorbs the seal, never the word: what each part's transcript must
  add, `Dsig.Cost.Join`'s module documentation).
* `hH`: part `i`'s escapes that pass its own terminal check number at most `H i` joint tuples;
  discharged by part `i`'s receiver theorem through `countP_le_fiber`.

Then the tuples on which some part of `I` escapes and every terminal check passes, times
`2^(k-1)`, number at most `sum_{i ∈ I} H i`. -/
theorem join_sealed (Bs Ws : List (List β)) (hk : Ws.length = Bs.length) (pw : Nat → β → Bool)
    (esc : Nat → List β → Bool) (I : List Nat) (H : Nat → Nat)
    (hI : ∀ i ∈ I, i < Bs.length)
    (hhalf : ∀ l, l < Bs.length →
      2 * (part (Bs ++ Ws) (Bs.length + l)).countP (pw l) ≤ (part (Bs ++ Ws) (Bs.length + l)).length)
    (hread : ∀ i ∈ I, ∀ l, l < Bs.length → l ≠ i → Ignores (Bs ++ Ws) (esc i) (Bs.length + l))
    (hH : ∀ i ∈ I, (joint (Bs ++ Ws)).countP (fun t => esc i t && pass Bs.length pw i t) ≤ H i) :
    (joint (Bs ++ Ws)).countP (fun t => I.any (fun i => esc i t) &&
        (List.range Bs.length).all fun l => pass Bs.length pw l t) * 2 ^ (Bs.length - 1)
      ≤ (I.map H).sum := by
  let k := Bs.length
  let Ss := Bs ++ Ws
  let allPass := fun t => (List.range k).all fun l => pass k pw l t
  have hsplit : (joint Ss).countP (fun t => I.any (fun i => esc i t) && allPass t)
      ≤ (I.map fun i => (joint Ss).countP fun t => esc i t && allPass t).sum := by
    refine Nat.le_trans (List.countP_mono_left fun t _ h => ?_) (countP_any_le _ I fun i t => esc i t && allPass t)
    simp only [Bool.and_eq_true, List.any_eq_true] at h ⊢
    obtain ⟨⟨i, hi, he⟩, hp⟩ := h
    exact ⟨i, hi, he, hp⟩
  have hper : ∀ i ∈ I, (joint Ss).countP (fun t => esc i t && allPass t) * 2 ^ (k - 1) ≤ H i := by
    intro i hi
    have hik := hI i hi
    let L := (List.range k).filter fun l => l != i
    have hL : L.length = k - 1 := length_filter_ne_range k i hik
    have hnd : L.Nodup := List.Pairwise.filter _ List.nodup_range
    have hmem : ∀ l ∈ L, l < k ∧ l ≠ i := fun l hl => by
      simp only [L, List.mem_filter, List.mem_range, bne_iff_ne, ne_eq] at hl; exact hl
    have hpeel := countP_peel Ss k pw (fun t => esc i t && pass k pw i t) L hnd
      (fun l hl => by simp only [Ss, List.length_append, hk]; have := (hmem l hl).1; omega)
      (fun l hl => hhalf l (hmem l hl).1)
      (fun l hl => ignores_and (hread i hi l (hmem l hl).1 (hmem l hl).2)
        (pass_ignores Ss k pw l i (fun e => (hmem l hl).2 e.symm)))
    have hle : (joint Ss).countP (fun t => esc i t && allPass t)
        ≤ (joint Ss).countP (fun t => (esc i t && pass k pw i t) && L.all fun l => pass k pw l t) := by
      refine List.countP_mono_left fun t _ h => ?_
      simp only [allPass, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h ⊢
      exact ⟨⟨h.1, h.2 i hik⟩, fun l hl => h.2 l (hmem l hl).1⟩
    rw [hL] at hpeel
    exact Nat.le_trans (Nat.mul_le_mul_right _ hle) (Nat.le_trans hpeel (hH i hi))
  refine Nat.le_trans (Nat.mul_le_mul_right _ hsplit) ?_
  rw [← sum_map_mul_right]
  exact sum_map_le hper

theorem le_two_pow_pred (k : Nat) (hk : 1 ≤ k) : k ≤ 2 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst h; simp
    · have := ih (by omega)
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, Nat.pow_succ]
      omega

/-- `join_sealed` as a fraction: with every part's escapes that pass its own check at most an `ε`
fraction of the joint tuples and `|I| ≤ k`, the tuples on which some part of `I` escapes and every
terminal check passes are at most an `ε` fraction: `|I| / 2^(k-1) ≤ k / 2^(k-1) ≤ 1`. -/
theorem join_sealed_frac (Bs Ws : List (List β)) (hk : Ws.length = Bs.length) (pw : Nat → β → Bool)
    (esc : Nat → List β → Bool) (I : List Nat) (H : Nat → Nat) (ε : Frac)
    (hI : ∀ i ∈ I, i < Bs.length) (hIk : I.length ≤ Bs.length)
    (hhalf : ∀ l, l < Bs.length →
      2 * (part (Bs ++ Ws) (Bs.length + l)).countP (pw l) ≤ (part (Bs ++ Ws) (Bs.length + l)).length)
    (hread : ∀ i ∈ I, ∀ l, l < Bs.length → l ≠ i → Ignores (Bs ++ Ws) (esc i) (Bs.length + l))
    (hH : ∀ i ∈ I, (joint (Bs ++ Ws)).countP (fun t => esc i t && pass Bs.length pw i t) ≤ H i)
    (hε : ∀ i ∈ I, H i * ε.den ≤ ε.num * size (Bs ++ Ws)) :
    (joint (Bs ++ Ws)).countP (fun t => I.any (fun i => esc i t) &&
        (List.range Bs.length).all fun l => pass Bs.length pw l t) * ε.den
      ≤ ε.num * size (Bs ++ Ws) := by
  have hmain := join_sealed Bs Ws hk pw esc I H hI hhalf hread hH
  generalize (joint (Bs ++ Ws)).countP (fun t => I.any (fun i => esc i t) &&
      (List.range Bs.length).all fun l => pass Bs.length pw l t) = C at hmain ⊢
  have hsum : (I.map H).sum * ε.den ≤ I.length * (ε.num * size (Bs ++ Ws)) := by
    rw [← sum_map_mul_right, ← sum_map_const]
    exact sum_map_le hε
  by_cases hI0 : I.length = 0
  · rw [hI0, Nat.zero_mul] at hsum
    have : C * 2 ^ (Bs.length - 1) * ε.den = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.mul_le_mul_right _ hmain) hsum)
    have hpos : 0 < 2 ^ (Bs.length - 1) * ε.den := Nat.mul_pos (Nat.two_pow_pos _) ε.pos
    have hC : C = 0 := by
      rw [Nat.mul_assoc] at this
      rcases Nat.mul_eq_zero.mp this with h | h
      · exact h
      · omega
    simp [hC]
  · have hk1 : 1 ≤ Bs.length := by omega
    have hpow : I.length ≤ 2 ^ (Bs.length - 1) := Nat.le_trans hIk (le_two_pow_pred _ hk1)
    have h1 : C * ε.den * 2 ^ (Bs.length - 1) ≤ ε.num * size (Bs ++ Ws) * 2 ^ (Bs.length - 1) := by
      calc C * ε.den * 2 ^ (Bs.length - 1) = C * 2 ^ (Bs.length - 1) * ε.den := Nat.mul_right_comm ..
        _ ≤ (I.map H).sum * ε.den := Nat.mul_le_mul_right _ hmain
        _ ≤ I.length * (ε.num * size (Bs ++ Ws)) := hsum
        _ ≤ 2 ^ (Bs.length - 1) * (ε.num * size (Bs ++ Ws)) := Nat.mul_le_mul_right _ hpow
        _ = _ := Nat.mul_comm ..
    exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos _)

/-- The receiver accepts only if every terminal check passes: `join_sealed` bounds the accepting
tuples of a false receipt. `hpass`: a part accepts only if its terminal check passes (the
verifier's last step); `hcover`: as in `join_union`. -/
theorem join_sealed_accept (Bs Ws : List (List β)) (hk : Ws.length = Bs.length) (pw : Nat → β → Bool)
    (acc esc : Nat → List β → Bool) (I : List Nat) (H : Nat → Nat)
    (hI : ∀ i ∈ I, i < Bs.length)
    (hhalf : ∀ l, l < Bs.length →
      2 * (part (Bs ++ Ws) (Bs.length + l)).countP (pw l) ≤ (part (Bs ++ Ws) (Bs.length + l)).length)
    (hread : ∀ i ∈ I, ∀ l, l < Bs.length → l ≠ i → Ignores (Bs ++ Ws) (esc i) (Bs.length + l))
    (hH : ∀ i ∈ I, (joint (Bs ++ Ws)).countP (fun t => esc i t && pass Bs.length pw i t) ≤ H i)
    (hpass : ∀ l t, acc l t = true → pass Bs.length pw l t = true)
    (hcover : ∀ t ∈ joint (Bs ++ Ws), allAccept Bs.length acc t = true → I.any (fun i => esc i t) = true) :
    (joint (Bs ++ Ws)).countP (allAccept Bs.length acc) * 2 ^ (Bs.length - 1) ≤ (I.map H).sum := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (List.countP_mono_left fun t ht h => ?_))
    (join_sealed Bs Ws hk pw esc I H hI hhalf hread hH)
  simp only [Bool.and_eq_true]
  refine ⟨hcover t ht h, ?_⟩
  unfold allAccept at h
  simp only [List.all_eq_true] at h ⊢
  exact fun l hl => hpass l t (h l hl)

/-! ## Instances at `k = 2` -/

/-- Two parts with four challenges each. Part `0`'s statement is false and its prover sees part
`1`'s challenge: part `0` accepts exactly when its challenge equals part `1`'s, one of its four
challenges whatever part `1` drew. Part `1` accepts everything. The join accepts on `1 * 4` of the
`16` tuples: part `0`'s fraction `1/4`. -/
example : (joint [[0, 1, 2, 3], [0, 1, 2, 3]]).countP
    (allAccept 2 fun i t => if i = 0 then t[0]? == t[1]? else true) ≤ 1 * size [[0, 1, 2, 3]] :=
  join_public [[0, 1, 2, 3], [0, 1, 2, 3]] (fun i t => if i = 0 then t[0]? == t[1]? else true)
    (fun i => i ≠ 0) (fun _ => 1) (by decide) 0 (by decide) (by decide)

example : (joint [[0, 1, 2, 3], [0, 1, 2, 3]]).countP
    (allAccept 2 fun i t => if i = 0 then t[0]? == t[1]? else true) * 4 ≤ 1 * size [[0, 1, 2, 3], [0, 1, 2, 3]] :=
  join_public_frac [[0, 1, 2, 3], [0, 1, 2, 3]] (fun i t => if i = 0 then t[0]? == t[1]? else true)
    (fun i => i ≠ 0) (fun _ => 1) ⟨1, 4, by decide⟩ (by decide) (by decide) ⟨0, by decide, by decide⟩

/-- A crossing claim at `k = 2`: part `1`'s statement is "part `0`'s challenge is `0`", derived from
part `0`'s challenge. Part `0` escapes when its challenge is `0` (its claim came out true); part `1`
escapes when it accepts a false claim, on its challenge `0`. Both parts accepting covers an escape,
and the count is at most `4 + 4`. -/
example : (joint [[0, 1, 2, 3], [0, 1, 2, 3]]).countP (fun t => t[1]? == some 0 || t[0]? == some 0)
    ≤ ([0, 1].map fun i => 1 * size ([[0, 1, 2, 3], [0, 1, 2, 3]].eraseIdx i)).sum :=
  join_union [[0, 1, 2, 3], [0, 1, 2, 3]]
    (fun i t => if i = 0 then t[0]? == some 0 else (t[0]? != some 0 && t[1]? == some 0)) [0, 1] (fun _ => 1)
    (by decide) (by decide) _ (by decide)

/-- The terminal-check bound at `k = 2`: bodies `[0, 1]` each, terminal words `[0, 1]` each passing on
`0`. Part `0` escapes when its body is `0`, part `1` when its body is `0`; each escape that passes
its own check is `4` of the `16` tuples, and with the other part's check: `(4 + 4) / 2`. -/
example : (joint [[0, 1], [0, 1], [0, 1], [0, 1]]).countP (fun t => [0, 1].any (fun i => t[i]? == some 0) &&
    (List.range 2).all fun l => pass 2 (fun _ c => c == 0) l t) * 2 ^ (2 - 1) ≤ ([0, 1].map fun _ => 4).sum :=
  join_sealed [[0, 1], [0, 1]] [[0, 1], [0, 1]] rfl (fun _ c => c == 0) (fun i t => t[i]? == some 0) [0, 1]
    (fun _ => 4) (by decide) (by decide) (by decide) (by decide)

example : (joint [[0, 1, 2, 3], [0, 1, 2, 3]]).countP (fun t => t[1]? == some 0 || t[0]? == some 0) * 4
    ≤ [0, 1].length * 1 * size [[0, 1, 2, 3], [0, 1, 2, 3]] :=
  join_union_frac [[0, 1, 2, 3], [0, 1, 2, 3]]
    (fun i t => if i = 0 then t[0]? == some 0 else (t[0]? != some 0 && t[1]? == some 0)) [0, 1] (fun _ => 1)
    ⟨1, 4, by decide⟩ (by decide) (by decide) (by decide) _ (by decide)

example : (joint [[0, 1], [0, 1], [0, 1], [0, 1]]).countP (fun t => [0, 1].any (fun i => t[i]? == some 0) &&
    (List.range 2).all fun l => pass 2 (fun _ c => c == 0) l t) * 4 ≤ 1 * size [[0, 1], [0, 1], [0, 1], [0, 1]] :=
  join_sealed_frac [[0, 1], [0, 1]] [[0, 1], [0, 1]] rfl (fun _ c => c == 0) (fun i t => t[i]? == some 0) [0, 1]
    (fun _ => 4) ⟨1, 4, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Each part accepts when its terminal check passes and its body is `0`. -/
example : (joint [[0, 1], [0, 1], [0, 1], [0, 1]]).countP
    (allAccept 2 fun l t => pass 2 (fun _ c => c == 0) l t && t[l]? == some 0) * 2 ^ (2 - 1)
      ≤ ([0, 1].map fun _ => 4).sum :=
  join_sealed_accept [[0, 1], [0, 1]] [[0, 1], [0, 1]] rfl (fun _ c => c == 0)
    (fun l t => pass 2 (fun _ c => c == 0) l t && t[l]? == some 0) (fun i t => t[i]? == some 0) [0, 1]
    (fun _ => 4) (by decide) (by decide) (by decide) (by decide)
    (fun l t h => by simp only [Bool.and_eq_true] at h; exact h.1) (by decide)

#assert_std_axioms countP_joint_split countP_le_fiber join_public join_public_frac join_union join_union_frac
  countP_and_coord countP_peel join_sealed join_sealed_frac join_sealed_accept

end Dsig.ConcreteSecurity.Join
