import Dsig.DarkCoord.DirectPayout

/-!
From dsig-v2/lean with DirectPayout built, run
LEAN_PATH=.lake/build/lib/lean lean ../../docs/notes/Provenance.lean

The provenance model describes conservative source sets for a fee-free pool.
Admission, authentication of those sets and exclusive consumption of funded
inputs are premises for applications. Nothing here proves wallet erasure.
-/
namespace Provenance
open Dsig.DarkCoord.DarkFbaSound DirectPayout

variable {Origin Slot : Type}

/-- A claim about all origins in a note. -/
def AllIn (sources allowed : Origin → Prop) := ∀ o, sources o → allowed o

theorem merge (left right allowed : Origin → Prop) :
    AllIn (fun o => left o ∨ right o) allowed ↔
    AllIn left allowed ∧ AllIn right allowed := by
  exact ⟨fun h => ⟨fun o ho => h o (.inl ho), fun o ho => h o (.inr ho)⟩,
    fun ⟨l,r⟩ o ho => ho.elim (l o) (r o)⟩

theorem split_rejoin (s allowed : Origin → Prop) :
    AllIn (fun o => s o ∨ s o) allowed ↔ AllIn s allowed := by
  simp only [or_self]

/-- Both edges spend their own share. Local grants are counted once. -/
theorem allowance_rejoin {start left right dl dr outL outR : Nat}
    (partition : left + right ≤ start)
    (l : outL ≤ left + dl) (r : outR ≤ right + dr) :
    outL + outR ≤ start + dl + dr := by omega

theorem copy_allowance_iff_zero (n : Nat) : n + n ≤ n ↔ n = 0 := by omega

/-- A positive payout may come from any filled opposite-side supplier.
A positive refund comes from this order alone. The instrument is selected
by goods, so the source side is sell (false) for goods, buy (true) for quote. -/
def outputSources (orders : Slot → FbaOrder) (fill : Slot → Nat)
    (funds : Slot → Origin → Prop) (i : Slot) (goods : Bool) (amount : Nat)
    (o : Origin) : Prop :=
  0 < amount ∧
    if (orders i).buy = goods then
      ∃ j, (orders j).buy = !goods ∧ 0 < fill j ∧ funds j o
    else funds i o

/-- Zero fill returns the entire reservation. The nominal payout has
no source, even if other orders in the pool filled. -/
theorem unfilled (t : Terms) (p : Nat) (orders : Slot → FbaOrder)
    (fill : Slot → Nat) (funds : Slot → Origin → Prop) (i : Slot) (h : fill i = 0) :
    let out := issue t p (orders i) (fill i)
    out = lock t (orders i) ∧
    ∀ o, ¬outputSources orders fill funds i (orders i).buy
      (if (orders i).buy then out.1 else out.2) o := by
  cases side : (orders i).buy <;> simp [issue, lock, side, h, outputSources]

/-- Side-specific eligibility is sufficient. Refunds retain their own,
possibly stricter guarantee. An unfilled supplier cannot taint the pool. -/
theorem issue_guarantees (t : Terms) (p : Nat) (orders : Slot → FbaOrder)
    (fill : Slot → Nat) (funds own : Slot → Origin → Prop)
    (eligible : Bool → Origin → Prop)
    (original : ∀ i, AllIn (funds i) (own i))
    (admission : ∀ j, 0 < fill j → AllIn (funds j) (eligible (orders j).buy))
    (i : Slot) (goods : Bool) :
    let out := issue t p (orders i) (fill i)
    AllIn (outputSources orders fill funds i goods (if goods then out.1 else out.2))
      (if (orders i).buy = goods then eligible (!goods) else own i) := by
  intro out o ho
  unfold outputSources at ho
  by_cases h : (orders i).buy = goods
  · rw [ite_eq_left h] at ho
    obtain ⟨_, j, side, active, src⟩ := ho
    rw [ite_eq_left h, ← side]
    exact admission j active o src
  · rw [ite_eq_right h] at ho ⊢
    exact original i o ho.2

/-- Without an admission check a single incompatible contributor refutes
a universal guarantee on every positive payout of that instrument. -/
theorem incompatible_supplier (orders : Slot → FbaOrder) (fill : Slot → Nat)
    (funds : Slot → Origin → Prop) (i j : Slot) (goods : Bool) (amount : Nat)
    (allowed : Origin → Prop) (o : Origin) (payout : (orders i).buy = goods)
    (positive : 0 < amount) (supplier : (orders j).buy = !goods)
    (active : 0 < fill j) (src : funds j o) (bad : ¬allowed o) :
    ¬AllIn (outputSources orders fill funds i goods amount) allowed := by
  intro h
  apply bad
  apply h o
  exact ⟨positive, by rw [ite_eq_left payout]; exact ⟨j, supplier, active, src⟩⟩

variable {State Summary Query : Type}

/-- Include all available public information in keep. Query ranges over
the agreed future questions. This is logical sufficiency, without a
claim about decoder cost or efficient witness generation. -/
theorem exact_iff (keep : State → Summary) (answer : State → Query → Prop) :
    (∃ decode : Summary → Query → Prop, ∀ s q, decode (keep s) q ↔ answer s q) ↔
    (∀ s t, keep s = keep t → ∀ q, answer s q ↔ answer t q) := by
  constructor
  · rintro ⟨decode, ok⟩ s t h q
    rw [← ok s, ← ok t, h]
  · intro same
    refine ⟨fun k q => ∃ s, keep s = k ∧ answer s q, ?_⟩
    intro s q
    exact ⟨fun ⟨t,h,a⟩ => (same t s h q).mp a, fun a => ⟨s,rfl,a⟩⟩

/-- Arbitrary future exclusion tests force retention of the exact origin
set, though histories with equal sets can still be coalesced. -/
theorem arbitrary_exclusions_iff (keep : State → Summary)
    (origins : State → Origin → Prop) :
    (∃ decode : Summary → (Origin → Prop) → Prop,
      ∀ s banned, decode (keep s) banned ↔ AllIn (origins s) (fun o => ¬banned o)) ↔
    ∀ s t, keep s = keep t → origins s = origins t := by
  rw [exact_iff (Query := Origin → Prop) keep (fun s banned => AllIn (origins s) (fun o => ¬banned o))]
  constructor
  · intro same s t h
    funext o
    apply propext
    have eq := same s t h (fun x => x = o)
    constructor
    · intro hs
      apply Classical.byContradiction
      intro ht
      exact eq.mpr (fun x hx e => ht (e ▸ hx)) o hs rfl
    · intro ht
      apply Classical.byContradiction
      intro hs
      exact eq.mp (fun x hx e => hs (e ▸ hx)) o ht rfl
  · intro same s t h banned
    rw [same s t h]

/-- Recovery is stronger than answering "is recovery possible?". For each
retained view and branch there must be a common acceptable witness for all
states requiring that branch, though the original witnesses may differ.
This is an existence criterion. A wallet still needs a practical algorithm. -/
theorem recovery_iff {Witness : Type}
    (keep : State → Summary) (required : State → Query → Prop)
    (valid : State → Query → Witness → Prop) :
    (∃ recover : Summary → Query → Option Witness, ∀ s q, required s q →
      ∃ w, recover (keep s) q = some w ∧ valid s q w) ↔
    ∀ k q, (∃ s, keep s = k ∧ required s q) →
      ∃ w, ∀ s, keep s = k → required s q → valid s q w := by
  constructor
  · rintro ⟨recover, ok⟩ k q ⟨t, rfl, ht⟩
    obtain ⟨w, hw, _⟩ := ok t q ht
    refine ⟨w, ?_⟩
    intro s he hs
    obtain ⟨v, hv, good⟩ := ok s q hs
    rw [he, hw] at hv
    exact (Option.some.inj hv).symm ▸ good
  · intro common
    classical
    refine ⟨fun k q => if h : ∃ s, keep s = k ∧ required s q then
      some (Classical.choose (common k q h)) else none, ?_⟩
    intro s q hs
    have h : ∃ t, keep t = keep s ∧ required t q := ⟨s, rfl, hs⟩
    exact ⟨_, dite_eq_left h, Classical.choose_spec (common _ q h) s rfl hs⟩

end Provenance
