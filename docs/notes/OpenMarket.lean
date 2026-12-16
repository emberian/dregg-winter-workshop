/-!
Run `lean +v4.37.0-rc2 -j2 docs/notes/OpenMarket.lean`.

A port names a junction AND an asset. Positive flow supplies that asset.
Assign the same name to all incident legs and zero elsewhere. An offer
can couple any number of legs. Cost is a signed, additive objective in one
unit. A cash transfer that must balance needs its own port.

A market denotes the attainable (net flow, cost) pairs. A private plan
might include a funded LP transition or a trader's entire indivisible
bundle. Independent composition assumes disjoint authority to use funds.
Put shared constraints into one offer or represent them by conserved ports.
Existential projection describes semantics only. It confers no secrecy and
does not implement escrow, clearing, authorization or selective disclosure.
-/
namespace OpenMarket

abbrev Flow (P : Type) := P → Int
abbrev Market (P : Type) := Flow P → Int → Prop

variable {P Q H : Type}

def zero : Flow P := fun _ => 0
def add (u v : Flow P) : Flow P := fun p => u p + v p
def opp (u : Flow P) : Flow P := fun p => -u p
def bundle (x : Flow P) (h : Flow H) : Flow (P ⊕ H) := Sum.elim x h

def offer {Plan : Type} (allowed : Plan → Prop) (net : Plan → Flow P)
    (cost : Plan → Int) : Market P :=
  fun x c => ∃ w, allowed w ∧ net w = x ∧ cost w = c

def pool (A B : Market P) : Market P :=
  fun x c => ∃ u v a b, A u a ∧ B v b ∧ add u v = x ∧ a + b = c

theorem pool_comm (A B : Market P) : pool A B = pool B A := by
  funext x c
  apply propext
  constructor <;> rintro ⟨u, v, a, b, hu, hv, rfl, rfl⟩ <;>
    exact ⟨v, u, b, a, hv, hu, funext (fun _ => Int.add_comm _ _), Int.add_comm _ _⟩

theorem pool_assoc (A B C : Market P) : pool (pool A B) C = pool A (pool B C) := by
  funext x c
  apply propext
  constructor
  · rintro ⟨_, w, _, d, ⟨u, v, a, b, hu, hv, rfl, rfl⟩, hw, rfl, rfl⟩
    exact ⟨u, add v w, a, b + d, hu, ⟨v, w, b, d, hv, hw, rfl, rfl⟩,
      funext (fun _ => (Int.add_assoc _ _ _).symm), (Int.add_assoc _ _ _).symm⟩
  · rintro ⟨u, _, a, _, hu, ⟨v, w, b, d, hv, hw, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨add u v, w, a + b, d, ⟨u, v, a, b, hu, hv, rfl, rfl⟩, hw,
      funext (fun _ => Int.add_assoc _ _ _), Int.add_assoc _ _ _⟩

-- Rewiring can identify several like-asset junctions by summing their
-- coordinates. Additivity suffices for commuting rewiring with pooling.
def rewire (f : Flow P → Flow Q) (A : Market P) : Market Q :=
  fun y c => ∃ x, A x c ∧ f x = y

theorem rewire_pool (f : Flow P → Flow Q) (hf : ∀ x y, f (add x y) = add (f x) (f y))
    (A B : Market P) : rewire f (pool A B) = pool (rewire f A) (rewire f B) := by
  funext x c
  apply propext
  constructor
  · rintro ⟨_, ⟨u, v, a, b, hu, hv, rfl, rfl⟩, rfl⟩
    exact ⟨f u, f v, a, b, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, (hf u v).symm, rfl⟩
  · rintro ⟨_, _, a, b, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, rfl, rfl⟩
    exact ⟨add u v, ⟨u, v, a, b, hu, hv, rfl, rfl⟩, hf u v⟩

-- Internal names can be removed only at zero net flow.
def hide (A : Market (P ⊕ H)) : Market P := fun x c => A (bundle x zero) c

theorem hide_pool (A B : Market (P ⊕ H)) (x : Flow P) (c : Int) :
    hide (pool A B) x c ↔
    ∃ u v h a b, A (bundle u h) a ∧ B (bundle v (opp h)) b ∧
      add u v = x ∧ a + b = c := by
  constructor
  · rintro ⟨s, t, a, b, hs, ht, eq, cost⟩
    refine ⟨s ∘ Sum.inl, t ∘ Sum.inl, s ∘ Sum.inr, a, b, ?_, ?_,
      funext (fun p => congrFun eq (.inl p)), cost⟩
    · have e : bundle (s ∘ Sum.inl) (s ∘ Sum.inr) = s := by funext p; cases p <;> rfl
      rw [e]; exact hs
    · have e : bundle (t ∘ Sum.inl) (opp (s ∘ Sum.inr)) = t := by
        funext p
        cases p with
        | inl => rfl
        | inr i =>
          have hi : s (.inr i) + t (.inr i) = 0 := congrFun eq (.inr i)
          change -s (.inr i) = t (.inr i)
          omega
      rw [e]; exact ht
  · rintro ⟨u, v, h, a, b, hu, hv, rfl, rfl⟩
    refine ⟨_, _, a, b, hu, hv, ?_, rfl⟩
    funext p
    cases p <;> simp [add, bundle, opp, zero] <;> omega

-- Eliminate a separator as soon as every incident component is inside.
-- The third market has no legs on H, as witnessed by zero extension.
theorem hide_early (A B : Market (P ⊕ H)) (C : Market P) :
    hide (pool A (pool B (rewire (fun x => bundle x zero) C))) =
      pool (hide (pool A B)) C := by
  rw [← pool_assoc]
  funext x c
  apply propext
  rw [hide_pool]
  constructor
  · rintro ⟨u, v, h, a, b, hu, ⟨w, hw, eq⟩, rfl, rfl⟩
    have ev : w = v := funext (fun p => congrFun eq (.inl p))
    have eh : h = zero := by
      funext i
      have ei : 0 = -h i := congrFun eq (.inr i)
      change h i = 0
      omega
    subst h; subst w
    exact ⟨u, v, a, b, hu, hw, rfl, rfl⟩
  · rintro ⟨u, v, a, b, hu, hv, rfl, rfl⟩
    exact ⟨u, v, zero, a, b, hu, ⟨v, hv, rfl⟩, rfl, rfl⟩

-- A serial interface specializes pool + hide. Each side has exclusive
-- external legs and may exchange an arbitrary signed vector across H.
def link (A : Market (P ⊕ H)) (B : Market (H ⊕ Q)) : Market (P ⊕ Q) :=
  fun x c => ∃ h a b, A (bundle (x ∘ Sum.inl) h) a ∧
    B (bundle (opp h) (x ∘ Sum.inr)) b ∧ a + b = c

def leftLeg (x : Flow (P ⊕ H)) : Flow ((P ⊕ Q) ⊕ H) :=
  bundle (bundle (x ∘ Sum.inl) zero) (x ∘ Sum.inr)

def rightLeg (x : Flow (H ⊕ Q)) : Flow ((P ⊕ Q) ⊕ H) :=
  bundle (bundle zero (x ∘ Sum.inr)) (x ∘ Sum.inl)

theorem link_eq (A : Market (P ⊕ H)) (B : Market (H ⊕ Q)) :
    link A B = hide (pool (rewire leftLeg A) (rewire rightLeg B)) := by
  funext x c
  apply propext
  rw [hide_pool]
  constructor
  · rintro ⟨h, a, b, ha, hb, rfl⟩
    refine ⟨bundle (x ∘ Sum.inl) zero, bundle zero (x ∘ Sum.inr), h, a, b,
      ⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩, ?_, rfl⟩
    funext i
    cases i <;> simp [add, bundle, zero]
  · rintro ⟨u, v, h, a, b, ⟨s, hs, es⟩, ⟨t, ht, et⟩, rfl, rfl⟩
    refine ⟨h, a, b, ?_, ?_, rfl⟩
    · have eq : bundle (add u v ∘ Sum.inl) h = s := by
        funext i
        cases i with
        | inl p =>
          have e : s (.inl p) = u (.inl p) := congrFun es (.inl (.inl p))
          have z : 0 = v (.inl p) := congrFun et (.inl (.inl p))
          change u (.inl p) + v (.inl p) = s (.inl p)
          omega
        | inr i => exact (congrFun es (.inr i)).symm
      rw [eq]; exact hs
    · have eq : bundle (opp h) (add u v ∘ Sum.inr) = t := by
        funext i
        cases i with
        | inl i => exact (congrFun et (.inr i)).symm
        | inr q =>
          have e : t (.inr q) = v (.inr q) := congrFun et (.inl (.inr q))
          have z : 0 = u (.inr q) := congrFun es (.inl (.inr q))
          change u (.inr q) + v (.inr q) = t (.inr q)
          omega
      rw [eq]; exact ht

theorem link_assoc {K : Type} (A : Market (P ⊕ H)) (B : Market (H ⊕ K))
    (C : Market (K ⊕ Q)) : link (link A B) C = link A (link B C) := by
  funext x c
  apply propext
  constructor
  · rintro ⟨k, _, d, ⟨h, a, b, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨h, a, b + d, ha, ⟨k, b, d, hb, hc, rfl⟩, (Int.add_assoc _ _ _).symm⟩
  · rintro ⟨h, a, _, ha, ⟨k, b, d, hb, hc, rfl⟩, rfl⟩
    exact ⟨k, a + b, d, ⟨h, a, b, ha, hb, rfl⟩, hc, Int.add_assoc _ _ _⟩

/-- A replacement can preserve every boundary commitment within budget.
No minimum or boundedness hypothesis on the set of plans is needed. -/
def Within (A : Market P) (x : Flow P) (cap : Int) := ∃ c, A x c ∧ c ≤ cap
def Refines (B A : Market P) := ∀ x c, A x c → Within B x c

theorem Refines.pool_left {A B : Market P} (h : Refines B A) (C : Market P) :
    Refines (pool B C) (pool A C) := by
  rintro _ _ ⟨u, v, a, b, hu, hv, rfl, rfl⟩
  obtain ⟨d, hd, le⟩ := h u a hu
  exact ⟨d + b, ⟨u, v, d, b, hd, hv, rfl, rfl⟩, by omega⟩

theorem Refines.hide_ports {A B : Market (P ⊕ H)} (h : Refines B A) :
    Refines (hide B) (hide A) := fun x c => h (bundle x zero) c

theorem Refines.rewire_ports {A B : Market P} (h : Refines B A) (f : Flow P → Flow Q) :
    Refines (rewire f B) (rewire f A) := by
  rintro _ c ⟨x, hx, rfl⟩
  obtain ⟨d, hd, le⟩ := h x c hx
  exact ⟨d, ⟨x, hd, rfl⟩, le⟩

theorem Refines.link_both {A A' : Market (P ⊕ H)} {B B' : Market (H ⊕ Q)}
    (left : Refines A' A) (right : Refines B' B) :
    Refines (link A' B') (link A B) := by
  rintro x _ ⟨h, a, b, ha, hb, rfl⟩
  obtain ⟨d, hd, da⟩ := left _ _ ha
  obtain ⟨e, he, eb⟩ := right _ _ hb
  exact ⟨d + e, ⟨h, d, e, hd, he, rfl⟩, by omega⟩

-- Even if the only observation is "can a closed market clear within
-- budget?", quantifying over all counterparties recovers the entire order.
-- The reverse direction needs access to exact, compulsory bundle probes.
theorem closed_tests (A B : Market P) :
    Refines B A ↔
    ∀ (C : Market P) cap, Within (pool A C) zero cap → Within (pool B C) zero cap := by
  constructor
  · rintro h C cap ⟨c, hc, hcap⟩
    obtain ⟨d, hd, hle⟩ := h.pool_left C zero c hc
    exact ⟨d, hd, by omega⟩
  · intro tests x c hx
    let probe : Market P := fun v b => v = opp x ∧ b = 0
    have clears : Within (pool A probe) zero c := by
      refine ⟨c, ⟨x, opp x, c, 0, hx, ⟨rfl, rfl⟩, ?_, by omega⟩, by omega⟩
      funext i
      change x i + -x i = 0
      omega
    obtain ⟨d, ⟨u, _, a, _, hu, ⟨rfl, rfl⟩, eq, cost⟩, le⟩ := tests probe c clears
    have ux : u = x := by
      funext i
      have hi : u i + -x i = 0 := congrFun eq i
      omega
    exact ⟨a, ux ▸ hu, by omega⟩

def Optimal (A : Market P) (x : Flow P) (c : Int) :=
  A x c ∧ ∀ d, A x d → c ≤ d

-- At common additive prices, the chosen plan locally minimizes cost
-- minus the value of its net supply, against *all* local alternatives.
def Supports (π : Flow P → Int) (A : Market P) (x : Flow P) (c : Int) :=
  A x c ∧ ∀ y d, A y d → c - π x ≤ d - π y

theorem Supports.pool_at {π : Flow P → Int}
    (linear : ∀ u v, π (add u v) = π u + π v)
    {A B : Market P} {u v : Flow P} {a b : Int}
    (ha : Supports π A u a) (hb : Supports π B v b) :
    Supports π (pool A B) (add u v) (a + b) := by
  refine ⟨⟨u, v, a, b, ha.1, hb.1, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨s, t, d, e, hs, ht, rfl, rfl⟩
  have := ha.2 s d hs
  have := hb.2 t e ht
  rw [linear, linear]
  omega

theorem certificate {π : Flow (P ⊕ H) → Int}
    (linear : ∀ u v, π (add u v) = π u + π v)
    {A B : Market (P ⊕ H)} {u v : Flow P} {h : Flow H} {a b : Int}
    (ha : Supports π A (bundle u h) a) (hb : Supports π B (bundle v (opp h)) b) :
    Optimal (hide (pool A B)) (add u v) (a + b) := by
  have cert := Supports.pool_at linear ha hb
  have eq : add (bundle u h) (bundle v (opp h)) = bundle (add u v) zero := by
    funext i
    cases i <;> simp [add, bundle, opp, zero] <;> omega
  rw [eq] at cert
  refine ⟨cert.1, ?_⟩
  intro d hd
  have := cert.2 _ d hd
  omega

namespace Lots

-- One unit of EACH of two distinct assets. A supplier can stay idle
-- or dispatch two kits for cost 2. The second supplier can also make a
-- special trip with one kit for the same cost.
def kit : Flow Bool := fun _ => 1

def bulk : Market Bool := offer (fun _ : Bool => True)
  (fun ship => if ship then add kit kit else zero)
  (fun ship => if ship then 2 else 0)

def flexible : Market Bool := fun x c => bulk x c ∨ (x = kit ∧ c = 2)

theorem idle : bulk zero 0 := ⟨false, trivial, rfl, rfl⟩
theorem full : bulk (add kit kit) 2 := ⟨true, trivial, rfl, rfl⟩

-- Even the full set of optimizers at every linear price misses the
-- one-kit trip. Either staying idle or shipping two is strictly better.
theorem same_price_responses (π : Flow Bool → Int)
    (linear : ∀ u v, π (add u v) = π u + π v) (x : Flow Bool) (c : Int) :
    Supports π bulk x c ↔ Supports π flexible x c := by
  have p0 : π zero = 0 := by
    have eq : add (zero : Flow Bool) zero = zero := rfl
    have := linear zero zero
    rw [eq] at this
    omega
  have p2 := linear kit kit
  constructor
  · rintro ⟨hx, best⟩
    refine ⟨.inl hx, ?_⟩
    rintro y d (h | ⟨rfl, rfl⟩)
    · exact best y d h
    · have hi := best _ _ idle
      have hf := best _ _ full
      omega
  · rintro ⟨(hx | ⟨rfl, rfl⟩), best⟩
    · exact ⟨hx, fun y d h => best y d (.inl h)⟩
    · have hi := best _ _ (.inl idle)
      have hf := best _ _ (.inl full)
      omega

-- A compulsory request for one kit closes only with the second supplier.
def request : Market Bool := fun x c => x = opp kit ∧ c = 0

theorem distinguishes :
    Within (pool flexible request) zero 2 ∧ ¬ Within (pool bulk request) zero 2 := by
  constructor
  · exact ⟨2, ⟨kit, opp kit, 2, 0, .inr ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, by decide⟩
  · rintro ⟨_, ⟨_, _, _, _, ⟨ship, _, rfl, rfl⟩, ⟨rfl, rfl⟩, eq, _⟩, _⟩
    have := congrFun eq true
    cases ship <;> contradiction

end Lots

namespace Persistent

/- A one-call cost curve forgets the post-state. Instead preserve every
boundary transition, including its authorized report and its continuation.
Reserve inputs, deadlines and exits can be represented in I; the chosen
report type O controls which observations this theorem covers. -/

variable {S S' T T' I O U : Type}

abbrev Machine (P S I O : Type) := S → I → Flow P → Int → O → S → Prop

def connect (a : Machine (P ⊕ H) S I O) (b : Machine (H ⊕ Q) T I U) :
    Machine (P ⊕ Q) (S × T) I (O × U) :=
  fun s i x c o t => ∃ h l r,
    a s.1 i (bundle (x ∘ Sum.inl) h) l o.1 t.1 ∧
    b s.2 i (bundle (opp h) (x ∘ Sum.inr)) r o.2 t.2 ∧ l + r = c

def Sim (a : Machine P S I O) (b : Machine P T I O) (rel : S → T → Prop) :=
  ∀ ⦃s t⦄, rel s t → ∀ ⦃i x c o s'⦄, a s i x c o s' →
    ∃ t', b t i x c o t' ∧ rel s' t'

-- Match the exact same private connector flow. It is hidden externally,
-- yet available to the other component in the composed execution.
theorem sim_connect
    {a : Machine (P ⊕ H) S I O} {a' : Machine (P ⊕ H) S' I O}
    {b : Machine (H ⊕ Q) T I U} {b' : Machine (H ⊕ Q) T' I U}
    {ra : S → S' → Prop} {rb : T → T' → Prop}
    (ha : Sim a a' ra) (hb : Sim b b' rb) :
    Sim (connect a b) (connect a' b') (fun s t => ra s.1 t.1 ∧ rb s.2 t.2) := by
  rintro s t ⟨hs,ht⟩ i x c o u ⟨h,l,r,hl,hr,hc⟩
  obtain ⟨s',hs',hn⟩ := ha hs hl
  obtain ⟨t',ht',hm⟩ := hb ht hr
  exact ⟨(s',t'), ⟨h,l,r,hs',ht',hc⟩, hn, hm⟩

structure Event (P I O : Type) where
  request : I
  flow : Flow P
  cost : Int
  report : O

inductive Trace (m : Machine P S I O) : S → List (Event P I O) → S → Prop
  | nil (s) : Trace m s [] s
  | step {s t u es} {e : Event P I O}
      (first : m s e.request e.flow e.cost e.report t)
      (rest : Trace m t es u) : Trace m s (e :: es) u

-- A request may depend on earlier reports. Matching the prefix allows
-- exactly those same subsequent requests. Mutual simulation gives equality
-- of possible histories, not their probabilities or real transcript privacy.
theorem sim_trace {a : Machine P S I O} {b : Machine P T I O}
    {rel : S → T → Prop} (sim : Sim a b rel)
    {s u t es} (start : rel s t) (run : Trace a s es u) :
    ∃ v, Trace b t es v ∧ rel u v := by
  induction run generalizing t with
  | nil => exact ⟨t, .nil t, start⟩
  | step first _ ih =>
    obtain ⟨t', head, next⟩ := sim start first
    obtain ⟨v, tail, finish⟩ := ih next
    exact ⟨v, .step head tail, finish⟩

end Persistent

namespace Permit

/- Integer interpretation of one lane in bundle_proof.rs, after the
five committed openings and common selection bits have been checked.
This does not prove extraction, the Rust circuit or its bit encoding. -/

inductive Path | idle | three | two deriving DecidableEq

def winner (a b : Int) : Path :=
  if a ≤ 32 ∧ b ≤ 32 then .idle else if b ≤ a then .three else .two

def score (a b : Int) : Path → Int
  | .idle => 32
  | .three => a
  | .two => b

-- Exactly the three nonnegative slack wires. The active increment gives
-- idle priority at zero. The last increment gives three priority in a tie.
def fits (n : Int) := 0 ≤ n ∧ n < 64
def checked (a b : Int) (p : Path) :=
  let z := score a b p
  fits z ∧ fits (z - 32 - (if p = .idle then 0 else 1)) ∧
    fits (z - a - (if p = .two then 1 else 0)) ∧ fits (z - b)

theorem exact (a b : Int) (ha : 2 ≤ a ∧ a ≤ 47) (hb : 17 ≤ b ∧ b ≤ 47)
    (p : Path) : checked a b p ↔ p = winner a b := by
  by_cases h : a ≤ 32 ∧ b ≤ 32 <;> by_cases g : b ≤ a <;>
    cases p <;> simp [checked, fits, score, winner, h, g] <;> omega

theorem optimal (a b : Int) (p q : Path) (h : checked a b p) :
    score a b q ≤ score a b p := by
  cases p <;> cases q <;> simp [checked, fits, score] at * <;> omega

end Permit
end OpenMarket
