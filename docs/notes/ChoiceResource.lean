/-!
Run lean +v4.37.0-rc2 -j2 docs/notes/ChoiceResource.lean.

Suppose advance pins a,b extend iff a XOR b = f(x,y), as in SwitchChoice.
Alice sees x, Bob sees y. Fix any input-independent classical tapes first.
We count a one-way public message and parallel *online* ideal 1-of-2 bit
transfers. Bob XORs all received bits and his local offset. Neither local
preprocessing nor the dependence of Bob's selectors on the message is
restricted. The XOR decoder matters, see epoch-mpc/choice_resource.py.

These are exact extension results. A public message can disclose inputs.
Correlated tapes (including offline triples) alone still give local maps
once fixed. Opening masked differences online is communication. A spare
physical slot can change the extension predicate altogether.
-/
namespace ChoiceResource

variable {X Y M : Type} {n m k : Nat}

/-- Complementing the entire row costs Alice one local flip. -/
def row (f : X → Y → Bool) (base : Y) (x : X) : Y → Bool :=
  fun y => f x y ^^ f x base

/-- Exact one-way messages are exactly the encodings of normalized rows
    with a decoder. An optimal alphabet is the image of 'row'. -/
theorem one_way (f : X → Y → Bool) (base : Y) (send : X → M) :
    (∃ (a : X → Bool) (b : M → Y → Bool), ∀ x y, (a x ^^ b (send x) y) = f x y) ↔
    ∃ read : M → Y → Bool, ∀ x, read (send x) = row f base x := by
  constructor
  · rintro ⟨a, b, ok⟩
    refine ⟨fun z y => b z y ^^ b z base, fun x => ?_⟩
    funext y
    unfold row
    dsimp only
    rw [← ok, ← ok]
    cases a x <;> cases b (send x) y <;> cases b (send x) base <;> rfl
  · rintro ⟨read, ok⟩
    refine ⟨fun x => f x base, read, fun x y => ?_⟩
    rw [ok]
    unfold row
    dsimp only
    cases f x y <;> cases f x base <;> rfl

def parity (x : BitVec n) := x.cpop.toNat.testBit 0
def dot (x y : BitVec n) := parity (x &&& y)

private theorem low (a b : Nat) :
    (a+b).testBit 0 = (a.testBit 0 ^^ b.testBit 0) := by
  simp only [Nat.testBit_zero]
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha, hb] <;> omega

private theorem at_head (x : BitVec n) (b : Bool) :
    parity (x.concat b) = (b ^^ parity x) := by
  unfold parity
  rw [BitVec.toNat_cpop_concat, low]
  cases b <;> rfl

private theorem additive (x y : BitVec n) :
    parity (x ^^^ y) = (parity x ^^ parity y) := by
  induction x using BitVec.concat_induction with
  | nil =>
    have : y = BitVec.nil := Subsingleton.elim _ _
    subst y
    rfl
  | @concat w x a ih =>
    obtain ⟨t, b, rfl⟩ : ∃ (t : BitVec w) (b : Bool), y = t.concat b :=
      ⟨_, _, BitVec.concat_extractLsb'_getLsb.symm⟩
    rw [BitVec.concat_xor_concat, at_head, ih, at_head, at_head]
    rw [Bool.xor_assoc, Bool.xor_assoc a, Bool.xor_left_comm b]

@[simp] private theorem parity_zero : parity (0#n) = false := by
  simpa using additive (0#n) (0#n)

private theorem separate (x z : BitVec n) (h : ∀ y, dot x y = dot z y) :
    x = z := by
  induction x using BitVec.concat_induction with
  | nil => exact Subsingleton.elim _ _
  | @concat w x a ih =>
    obtain ⟨t, b, rfl⟩ : ∃ (t : BitVec w) (b : Bool), z = t.concat b :=
      ⟨_, _, BitVec.concat_extractLsb'_getLsb.symm⟩
    have bit := h ((0#w).concat true)
    simp only [dot, BitVec.concat_and_concat, at_head, BitVec.and_zero, parity_zero, Bool.and_true, Bool.xor_false] at bit
    rw [bit]
    have tail : x = t := by
      apply ih
      intro v
      simpa [dot, at_head] using h (v.concat false)
    rw [tail]

/-- Vector of k separate binary selections. -/
def take (u v s : BitVec k) := u ^^^ ((u ^^^ v) &&& s)

theorem take_bit (u v s : BitVec k) (i : Nat) (hi : i < k) :
    (take u v s)[i] = if s[i] then v[i] else u[i] := by
  simp only [take, BitVec.getElem_xor, BitVec.getElem_and]
  cases u[i] <;> cases v[i] <;> cases s[i] <;> rfl

structure Plan (X Y M : Type) (k : Nat) where
  send : X → M
  alice : X → Bool
  left : X → BitVec k
  right : X → BitVec k
  select : M → Y → BitVec k
  offset : M → Y → Bool

def Plan.Exact (p : Plan X Y M k) (f : X → Y → Bool) : Prop :=
  ∀ x y, (p.alice x ^^ (p.offset (p.send x) y ^^
    parity (take (p.left x) (p.right x) (p.select (p.send x) y)))) = f x y

/-- In each message class the row has a local flip, a shared offset and
    a linear combination of k common functions of y. -/
structure Factors (X Y M : Type) (k : Nat) where
  send : X → M
  flip : X → Bool
  offset : M → Y → Bool
  coeff : X → BitVec k
  basis : M → Y → BitVec k

def Factors.eval (d : Factors X Y M k) (x : X) (y : Y) :=
  d.flip x ^^ (d.offset (d.send x) y ^^ dot (d.coeff x) (d.basis (d.send x) y))

def Plan.factors (p : Plan X Y M k) : Factors X Y M k where
  send := p.send
  flip x := p.alice x ^^ parity (p.left x)
  offset := p.offset
  coeff x := p.left x ^^^ p.right x
  basis := p.select

theorem Plan.exact_iff (p : Plan X Y M k) (f : X → Y → Bool) :
    p.Exact f ↔ p.factors.eval = f := by
  simp only [Exact, Factors.eval, factors, take, additive, dot, funext_iff]
  simp only [Bool.xor_assoc, Bool.xor_comm]

/-- A fresh uniform r makes the received vector uniform conditionally on
    each x,y. Functional correctness holds for every r. -/
def Factors.compile (d : Factors X Y M k) (r : BitVec k) : Plan X Y M k where
  send := d.send
  alice x := d.flip x ^^ parity r
  left _ := r
  right x := r ^^^ d.coeff x
  select := d.basis
  offset := d.offset

theorem Factors.correct (d : Factors X Y M k) (r : BitVec k) :
    (d.compile r).Exact d.eval := by
  rw [Plan.exact_iff]
  simp [Plan.factors, compile, ← BitVec.xor_assoc]

theorem exact_iff (f : X → Y → Bool) :
    (∃ p : Plan X Y M k, p.Exact f) ↔ ∃ d : Factors X Y M k, d.eval = f := by
  constructor
  · rintro ⟨p, ok⟩
    exact ⟨_, (p.exact_iff _).mp ok⟩
  · rintro ⟨d, rfl⟩
    exact ⟨_, d.correct 0⟩

/-- For a fixed message, equal coefficient vectors imply equal normalized rows. -/
theorem Factors.collision (d : Factors X Y M k) (base : Y) {x z : X}
    (h : d.send x = d.send z) (g : d.coeff x = d.coeff z) :
    row d.eval base x = row d.eval base z := by
  funext y
  have cancel (a b c : Bool) : ((a ^^ b) ^^ (a ^^ c)) = (b ^^ c) := by
    cases a <;> cases b <;> cases c <;> rfl
  simp only [row, eval, h, g, cancel]

private theorem width (enc : BitVec n → BitVec m) (inj : Function.Injective enc) :
    n ≤ m := by
  let code := fun i : Fin (2 ^ n) => (enc (BitVec.ofFin i)).toFin
  have unique : ((List.finRange (2 ^ n)).map code).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange _).imp fun ne same =>
      ne (congrArg BitVec.toFin (inj (BitVec.toFin_inj.mp same)))
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  simpa using unique.length_le_of_subset
    (show _ ⊆ List.finRange (2 ^ m) from fun _ _ => List.mem_finRange _)

/-- Any family of 2^n pairwise distinct normalized rows yields this bound. -/
theorem lower {f : X → Y → Bool} (base : Y) (code : BitVec n → X)
    (sep : Function.Injective (fun v => row f base (code v)))
    (p : Plan X Y (BitVec m) k) (ok : p.Exact f) : n ≤ m + k := by
  let d := p.factors
  have eq : d.eval = f := (p.exact_iff _).mp ok
  apply width (fun v => d.send (code v) ++ d.coeff (code v))
  intro a b same
  apply sep
  rw [← eq]
  apply d.collision
  · simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' k m) same
  · simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 k) same

/-- Inner product of n private bits on each side requires m+k ≥ n. -/
theorem dot_lower (p : Plan (BitVec n) (BitVec n) (BitVec m) k)
    (ok : p.Exact dot) : n ≤ m + k := by
  refine lower (0#n) id ?_ p ok
  intro x z same
  apply separate
  intro y
  simpa [row, dot] using congrFun same y

private theorem split (x : BitVec (m+k)) :
    x.extractLsb' k m ++ x.extractLsb' 0 k = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [BitVec.getElem_append]
  split
  · simp [BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem, hi]
  · have h : k + (i - k) = i := by omega
    simp [BitVec.getElem_extractLsb', h, BitVec.getLsbD_eq_getElem, hi]

/-- Reveal m high bits and use k private selectors for the low bits. -/
def splitDot (m k : Nat) : Factors (BitVec (m+k)) (BitVec (m+k)) (BitVec m) k where
  send x := x.extractLsb' k m
  flip _ := false
  offset u y := dot u (y.extractLsb' k m)
  coeff x := x.extractLsb' 0 k
  basis _ y := y.extractLsb' 0 k

theorem dot_upper (r : BitVec k) : ((splitDot m k).compile r).Exact dot := by
  have eq : (splitDot m k).eval = dot := by
    funext x y
    obtain ⟨u, v, rfl⟩ : ∃ (u : BitVec m) (v : BitVec k), x = u ++ v :=
      ⟨_, _, (split x).symm⟩
    obtain ⟨w, z, rfl⟩ : ∃ (w : BitVec m) (z : BitVec k), y = w ++ z :=
      ⟨_, _, (split y).symm⟩
    simp only [Factors.eval, splitDot, BitVec.extractLsb'_append_eq_left,
      BitVec.extractLsb'_append_eq_right, Bool.false_xor, dot, parity,
      BitVec.and_append, BitVec.toNat_cpop_append, low]
  exact eq ▸ (splitDot m k).correct r


namespace Wiring

/- The 16n+5 bipartite jobs of choice_resource.py. Each bank has four edges,
   indexed by destination, incident to the next bank. The start vector
   contains the color of AX at 0. Its other entries are free dummy colors,
   imposing no constraint at the three free ends. -/
abbrev W := Fin 4
abbrev Bank := W → Bool

def P (x : Bool) (i : W) : W :=
  if !x then i else if i = 1 then 2 else if i = 2 then 1 else i

def Q (y : Bool) (i : W) : W :=
  if !y then i else if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2

theorem permutations : ∀ b i, P b (P b i) = i ∧ Q b (Q b i) = i := by decide

def bank (p : W → W) (u v : Bank) := ∀ i, u i ≠ v (p i)
def block (x y : Bool) (u v : Bank) :=
  ∃ a b c, bank (P x) u a ∧ bank (Q y) a b ∧ bank (P x) b c ∧ bank (Q y) c v

def route (x y : Bool) (i : W) := Q y (P x (Q y (P x i)))
def wire (b : Bool) : W := if b then 3 else 0

private theorem step : ∀ x y b, route x y (wire b) = wire (b ^^ (x && y)) := by decide

private theorem block_iff (x y : Bool) (u v : Bank) :
    block x y u v ↔ u = fun i => v (route x y i) := by
  have transfer (p : W → W) (a b : Bank) :
      bank p a b ↔ a = (fun i => !(b (p i))) := by
    have flip : ∀ x y : Bool, x ≠ y ↔ x = !y := by decide
    simp only [bank, flip, funext_iff]
  simp [block, transfer, route]

def net : {n : Nat} → BitVec n → BitVec n → Bank → Bank → Prop
  | 0, _, _, u, v => u = v
  | n+1, x, y, u, v => ∃ w, block x[0] y[0] u w ∧
      net (x.extractLsb' 1 n) (y.extractLsb' 1 n) w v

private theorem net_lemma (x y : BitVec n) (v : Bank) :
    (∃ u, net x y u v) ∧ (∀ u, net x y u v → ∀ b,
       u (wire b) = v (wire (b ^^ dot x y))) := by
  induction n with
  | zero =>
    have h : x &&& y = 0#0 := Subsingleton.elim _ _
    simp [net, dot, h]
  | succ n ih =>
    let r := x.extractLsb' 1 n
    let s := y.extractLsb' 1 n
    obtain ⟨⟨w, hw⟩, path⟩ := ih r s
    constructor
    · exact ⟨_, w, (block_iff _ _ _ _).mpr rfl, hw⟩
    · rintro u ⟨t, ht, hn⟩ b
      rw [(block_iff _ _ _ _).mp ht]
      have eq : dot x y = ((x[0] && y[0]) ^^ dot r s) := by
        have h₁ : r.concat x[0] = x := BitVec.concat_extractLsb'_getLsb
        have h₂ : s.concat y[0] = y := BitVec.concat_extractLsb'_getLsb
        exact (show dot (r.concat x[0]) (s.concat y[0]) = dot x y by rw [h₁,h₂]).symm.trans
          (by rw [dot, BitVec.concat_and_concat, at_head]; rfl)
      dsimp only
      rw [step, path t hn, eq, Bool.xor_assoc]

/-- One job from 0 to B, two from 3 to Y. BY is pinned to b. -/
def Fits (x y : BitVec n) (a b : Bool) : Prop :=
  ∃ u v c d e, net x y u v ∧ u 0 = a ∧ v 0 ≠ c ∧ c ≠ b ∧
    v 3 ≠ d ∧ d ≠ e ∧ e ≠ b

theorem forced (x y : BitVec n) (a b : Bool) :
    Fits x y a b ↔ (a ^^ b) = dot x y := by
  constructor
  · rintro ⟨u,v,c,d,e,h,ha,hc,hb,hd,he,hf⟩
    have path := (net_lemma x y v).2 u h false
    simp only [Bool.false_xor, wire, Bool.false_eq_true, ite_false, ha, apply_ite v] at path
    have tail : ∀ a b c d e f g p : Bool, (if p then g else f) = a →
        f ≠ c → c ≠ b → g ≠ d → d ≠ e → e ≠ b → (a ^^ b) = p := by decide
    exact tail _ _ _ _ _ _ _ _ path.symm hc hb hd he hf
  · intro parity
    let v : Bank := fun i => if i = 0 then b else !b
    obtain ⟨⟨u,h⟩, path⟩ := net_lemma x y v
    refine ⟨u,v,!b,b,!b,h,?_,by simp [v],by simp,by simp [v],by simp,by simp⟩
    have eq := path u h false
    rw [← parity] at eq
    cases a <;> cases b <;> simpa [v, wire] using eq

end Wiring
end ChoiceResource
