import MinimalRecovery
import PrivateRender

/-!
Alice leaves a single-use authorization. The wallet can retry after rejection.
A successful request returns the first authorized provider in an offered list
and consumes the authorization. We count distinguishable states, assuming
correct, readable shares of the same policy and known departures. This model
provides neither secrecy nor enforcement of exclusive use across copies.

Run from panzk/lean with the workshop's OrderLock built.

    set -e
    d=$(mktemp -d)
    export LEAN_PATH="$d:../../dsig-v2/lean/.lake/build/lib/lean"
    for m in OrderRecovery ActionCut MinimalRecovery PrivateRender DelegatedChoice; do
      lean -j1 -R ../../docs/notes -o "$d/$m.olean" "../../docs/notes/$m.lean"
    done
-/
namespace DelegatedChoice
open ActionCut PrivateRender.CapabilityChoice

variable {P T L I B : Type}
abbrev Policy (P : Type) := P → Bool

def spent : Policy P := fun _ => false

def choose : Machine (Policy P) Unit (List P) P where
  view _ := ()
  step a offers := (offers.find? a).map fun p => (spent, p)

theorem available (a : Policy P) (offers : List P) :
    (choose.step a offers).isSome = true ↔
      compatible (fun i => a i = true) (fun i => i ∈ offers) := by
  simp only [choose, Option.isSome_map, List.find?_isSome, compatible, and_comm]

/-- Singleton attempts separate the entire policy even with a constant view. -/
theorem minimal_distinct : Function.Injective (retain (choose (P := P))) := by
  intro a b same
  have eq : indistinguishable choose a b := Quotient.exact same
  funext p
  have test := eq (Option P) (.attempt [p] .done)
  cases ha : a p <;> cases hb : b p <;> simp [run, choose, ha, hb] at test ⊢

/-- Decode only what is available. The spent state has a public encoding. -/
def restart (keep : Policy P → T) (decode : T → Policy P) :
    Machine T Unit (List P) P where
  view _ := ()
  step t offers := (offers.find? (decode t)).map fun p => (keep spent, p)

theorem restart_exact (keep : Policy P → T) (decode : T → Policy P)
    (h : Function.LeftInverse decode keep) :
    Exact choose (restart keep decode) keep where
  observe _ := rfl
  act a offers := by
    simp only [restart, choose, h a]
    cases offers.find? a <;> rfl

/-- The reverse direction is an existence claim. A useful scheme must
    actually implement the decoder, as in the two-of-three example below. -/
theorem restart_iff (keep : Policy P → T) :
    (∃ n, Exact choose n keep) ↔ Function.Injective keep := by
  constructor
  · rintro ⟨n, h⟩ a b same
    exact minimal_distinct (minimal_necessary choose h same)
  · intro inj
    classical
    let decode (t : T) : Policy P :=
      if h : ∃ a, keep a = t then Classical.choose h else spent
    refine ⟨_, restart_exact keep decode ?_⟩
    intro a
    have h : ∃ b, keep b = keep a := ⟨a, rfl⟩
    simp only [decode, dite_eq_left h]
    exact inj (Classical.choose_spec h)

/-- Apply to each surviving cut. If the wallet uses w bits and each
    of r-d surviving resolvers contributes b bits, w + (r-d)b ≥ n. -/
theorem bits_required {n bits : Nat} {keep : Policy (Fin n) → T}
    (h : ∃ m, Exact choose m keep) (pack : T → BitVec bits)
    (fits : Function.Injective pack) : n ≤ bits := by
  let policy (v : Fin (2 ^ n)) : Policy (Fin n) := fun i => (BitVec.ofFin v)[i.val]
  have distinct : Function.Injective policy := by
    intro v w eq
    have same : BitVec.ofFin v = BitVec.ofFin w :=
      BitVec.eq_of_getElem_eq fun i hi => congrFun eq ⟨i, hi⟩
    exact congrArg BitVec.toFin same
  let code (v : Fin (2 ^ n)) := (pack (keep (policy v))).toFin
  have inj : Function.Injective code := by
    intro v w eq
    exact distinct ((restart_iff keep).mp h (fits (BitVec.toFin_inj.mp eq)))
  have unique : ((List.finRange (2 ^ n)).map code).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp fun ne same => ne (inj same)
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  simpa using unique.length_le_of_subset
    (show _ ⊆ List.finRange (2 ^ bits) from fun _ _ => List.mem_finRange _)

variable (wallet : Policy P → L) (share : Policy P → I → B)

/-- Only survivors may be queried. The wallet always remains available. -/
def cut (lost : I → Prop) (a : Policy P) : L × ({i // ¬lost i} → B) :=
  (wallet a, fun i => share a i.val)

/-- Exact recovery for every permitted departure pattern is equivalent to
    an erasure-code distance condition *within each wallet value*. For
    losses of at most d resolvers, policies colliding locally must differ
    at more than d resolvers. Downward closure allows fewer departures. -/
theorem survives_iff (mayLose : (I → Prop) → Prop)
    (down : ∀ s t, mayLose s → (∀ i, t i → s i) → mayLose t) :
    (∀ lost, mayLose lost → ∃ n, Exact choose n (cut wallet share lost)) ↔
    (∀ a b, wallet a = wallet b → a ≠ b → ¬mayLose (fun i => share a i ≠ share b i)) := by
  constructor
  · intro survives a b same diff allowed
    apply diff
    apply (restart_iff _).mp (survives _ allowed)
    apply Prod.ext same
    funext i
    exact Classical.byContradiction i.property
  · intro separated lost allowed
    apply (restart_iff _).mpr
    intro a b eq
    apply Classical.byContradiction
    intro diff
    apply separated a b (congrArg Prod.fst eq) diff
    apply down lost _ allowed
    intro i disagrees
    apply Classical.byContradiction
    exact fun live => disagrees (congrFun (congrArg Prod.snd eq) ⟨i, live⟩)

/-- With complete resolver loss, exact failover again requires the whole
    policy to be distinguishable locally. -/
theorem all_lost (h : ∃ n, Exact choose n (cut wallet share (fun _ => True))) :
    Function.Injective wallet := by
  intro a b eq
  apply (restart_iff _).mp h
  apply Prod.ext eq
  funext i
  exact (i.property trivial).elim

namespace Parity

/- K providers are local. The other providers form two equally sized
   groups indexed by J. Each resolver carries just one J-bit vector. -/
variable {K J : Type}
abbrev Provider (K J : Type) := K ⊕ Bool × J
inductive Node | left | right | parity

def home (a : Policy (Provider K J)) (k : K) := a (.inl k)

def stripe (a : Policy (Provider K J)) (n : Node) (j : J) :=
  match n with
  | .left => a (.inr (false, j))
  | .right => a (.inr (true, j))
  | .parity => a (.inr (false, j)) ^^ a (.inr (true, j))

abbrev Saved (K J : Type) (missing : Node) :=
  (K → Bool) × ({n // n ≠ missing} → J → Bool)

def load (missing : Node) (s : Saved K J missing) : Policy (Provider K J)
  | .inl k => s.1 k
  | .inr (b, j) =>
    match missing, s with
    | .left, t =>
      let r := t.2 ⟨.right, by simp⟩ j
      if b then r else t.2 ⟨.parity, by simp⟩ j ^^ r
    | .right, t =>
      let l := t.2 ⟨.left, by simp⟩ j
      if b then l ^^ t.2 ⟨.parity, by simp⟩ j else l
    | .parity, t =>
      if b then t.2 ⟨.right, by simp⟩ j else t.2 ⟨.left, by simp⟩ j

theorem any_two (missing : Node) :
    let save := cut (home (K := K) (J := J)) stripe (· = missing)
    Exact choose (restart save (load missing)) save := by
  apply restart_exact
  intro a
  funext p
  cases p with
  | inl k => rfl
  | inr pair =>
    obtain ⟨b, j⟩ := pair
    cases missing <;> cases b <;> simp [load, cut, stripe]

/-- A lone resolver cannot suffice if the delegated part is nonempty.
    Hide one group from a data holder, or toggle both to preserve parity. -/
theorem one_insufficient (j : J) (live : Node) :
    ¬∃ n, Exact choose n
      (cut (home (K := K) (J := J)) stripe (· ≠ live)) := by
  intro h
  let other : Policy (Provider K J)
    | .inl _ => false
    | .inr (b, _) => match live with
      | .left => b
      | .right => !b
      | .parity => true
  have same : other = spent := by
    apply (restart_iff _).mp h
    refine Prod.ext rfl ?_
    funext i k
    have hi : i.val = live := Classical.byContradiction i.property
    change stripe other i.val k = stripe spent i.val k
    rw [hi]
    cases live <;> rfl
  have test := congrFun same (.inr (true, j))
  have test' := congrFun same (.inr (false, j))
  cases live <;> simp [other, spent] at test test'

-- Lose the shard containing the sole authorization for y. Reject x,
-- recover y via parity when both are offered, then refuse a replay.
example :
    let a : Policy (Provider Unit Unit) := fun p => p.elim (fun _ => false) Prod.fst
    let save := cut home stripe (· = Node.right)
    let machine := restart save (load .right)
    let x : Provider Unit Unit := .inr (false, ())
    let y : Provider Unit Unit := .inr (true, ())
    let client : Client Unit _ _ (List (Option (Provider Unit Unit))) :=
      .attempt [x] fun r => .attempt [x, y] fun s => .attempt [y] fun t => .done [r, s, t]
    (run machine client (save a)).2 = [none, some y, none] := rfl

end Parity
end DelegatedChoice
