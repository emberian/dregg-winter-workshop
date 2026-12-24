import Dsig.Category.OpenPiop
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Category.BlindedPortZk` — True Two-Prover Blinded Cospan Port Composition

Replaces the un-blinded cut rule of `Dsig.Category.OpenPiop` (`sealOutput` / `extractFrameInterpolant`)
with a hiding two-prover blinded-port composition protocol backed by salted 50-byte `TurboShake12`
port anchors (`C_port = TurboShake12("BLIND_PORT_V1" || y_port_words || r_port_256)`) bound into
each prover's Fiat–Shamir transcript **before** round-0 challenges.

## Main constructions and theorems

1. **Canonical salted byte preimage & injectivity (`encodePortPreimage_injective`)**:
   - Exact little-endian byte encoding of `"BLIND_PORT_V1" || y_port_words || r_port_256` matching
     `dsig-slab::blinded_port`.
   - Proves canonical preimage injectivity unconditionally (for arbitrary port widths) WITHOUT
     assuming hash injectivity (`Function.Injective TurboShake12` is NEVER assumed!).
2. **Constructive Composition-or-Collision Extractor (`blindedPort_compose_or_collision`)**:
   - Given ANY hash function `TurboShake12 : ByteSeq → Anchor50` and two accepting legs `(π_A, π_B)`
     bound to the same public `C_port`, deterministically returns in `Type` either:
     - a genuine composed witness `(x_A, y_port, z_B)` satisfying `Rel_A x_A y_port ∧ Rel_B y_port z_B`, OR
     - an explicit `ConcreteCollision TurboShake12` byte-sequence pair `(preA, preB)` with
       `preA ≠ preB` and `TurboShake12 preA = TurboShake12 preB`.
   - Also lifts directly to `Dsig.Category.OpenPiop` (`blindedOpenPiopCompose_or_collision`).
3. **HVZK Port-Hiding Bijection & ROM Salt-Hiding Theorems**:
   - `blindedPort_salt_uniform_indistinguishable`: if each leg is hiding (`LegHvzkSim`, a hypothesis:
     nothing in this tree gives one for a leg of `dsig-slab`), then so is the pair, for a port word
     masked by a uniform 256-bit pad: every distinguisher has the same acceptance counts for any two
     witnesses, and against the simulator.
   - `blindedPort_rom_salt_hiding`: of any list of distinct salts, at most `Q` make the anchor's
     preimage one of `Q` given strings. A count; that the anchor at the other salts looks uniform is
     the step to a random oracle, which is not taken here.
   - `falsifier_unsalted_port_leaks_witness`: proves why omitting the 256-bit salt breaks privacy.
4. **Why the anchor and the side are absorbed before the first challenge**, on a small example:
   - `encodePreChallengeTranscript_injective`: the bytes absorbed tell the anchor, the side, the key
     and the root apart.
   - `preChallenge_binding_blocks_adaptive_anchor_splice` and
     `falsifier_postChallenge_anchor_allows_splicing` are of `verifyPreChallengeLeg`, a one-equation
     check whose values the prover sends and whose challenge has 64 bits. It shows the order of the
     absorbs and what goes wrong with the other order. It is not `verify_blinded_port_leg` of
     `dsig-slab`, and no theorem says of two legs which that accepts that they share a port: that
     would join `blindedPort_compose_or_collision` to the slab's Fiat–Shamir statement.
-/

namespace Dsig.Category

open Dsig.Piop
set_option autoImplicit false

/-! ## 1. Canonical 50-Byte `TurboShake12` Salted Port Preimage & Encoding Injectivity -/

abbrev ByteSeq := List UInt8
abbrev Salt256 := BitVec 256

/-- Full-width 50-byte (400-bit) `TurboShake12` cryptographic digest anchor. -/
structure Anchor50 where
  bytes : ByteSeq
  len_eq : bytes.length = 50
  deriving DecidableEq, Repr

/-- Exact 13-byte ASCII domain tag `"BLIND_PORT_V1"` matching `dsig-slab::blinded_port`. -/
def blindPortDomainTag : ByteSeq :=
  [0x42, 0x4C, 0x49, 0x4E, 0x44, 0x5F, 0x50, 0x4F, 0x52, 0x54, 0x5F, 0x56, 0x31]

/-- Little-endian `k`-byte encoding of a natural number `x`. -/
def natToLeBytes : Nat → Nat → ByteSeq
  | 0, _ => []
  | k + 1, x => UInt8.ofNat (x % 256) :: natToLeBytes k (x / 256)

/-- Inverse little-endian decoder into `Nat`. -/
def leBytesToNat : ByteSeq → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leBytesToNat bs

theorem natToLeBytes_length (k x : Nat) : (natToLeBytes k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [natToLeBytes, ih]

private theorem uint8_ofNat_toNat_of_lt {n : Nat} (h : n < 256) :
    (UInt8.ofNat n).toNat = n := by
  simp [Nat.mod_eq_of_lt h]

theorem leBytesToNat_natToLeBytes (k x : Nat) :
    leBytesToNat (natToLeBytes k x) = x % (256 ^ k) := by
  induction k generalizing x with
  | zero =>
    simp [natToLeBytes, leBytesToNat, Nat.mod_one]
  | succ k ih =>
    simp only [natToLeBytes, leBytesToNat, ih]
    have hlt : x % 256 < 256 := Nat.mod_lt x (by decide)
    rw [uint8_ofNat_toNat_of_lt hlt]
    have hpowPos : 0 < 256 ^ k := Nat.pow_pos (by decide)
    have hdiv1 : 256 * (x / 256) + x % 256 = x := Nat.div_add_mod x 256
    have hdiv2 : 256 ^ k * (x / 256 / 256 ^ k) + x / 256 % 256 ^ k = x / 256 :=
      Nat.div_add_mod (x / 256) (256 ^ k)
    have hlt2 : x / 256 % 256 ^ k < 256 ^ k := Nat.mod_lt _ hpowPos
    have hpowSucc : 256 ^ (k + 1) = 256 ^ k * 256 := Nat.pow_succ 256 k
    have hDecomp :
        x = 256 ^ (k + 1) * (x / 256 / 256 ^ k) + (x % 256 + 256 * (x / 256 % 256 ^ k)) := by
      have h1 : 256 * (x / 256) = 256 ^ (k + 1) * (x / 256 / 256 ^ k) + 256 * (x / 256 % 256 ^ k) := by
        rw [hpowSucc]
        have := congrArg (256 * ·) hdiv2
        rw [Nat.mul_add] at this
        have hAssoc : 256 * (256 ^ k * (x / 256 / 256 ^ k)) = 256 ^ k * 256 * (x / 256 / 256 ^ k) := by
          rw [← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ k)]
        rw [hAssoc] at this
        exact this.symm
      omega
    have hRemLt : x % 256 + 256 * (x / 256 % 256 ^ k) < 256 ^ (k + 1) := by
      rw [hpowSucc]
      have hmul : 256 * (x / 256 % 256 ^ k + 1) ≤ 256 * 256 ^ k :=
        Nat.mul_le_mul_left 256 hlt2
      have hcomm : 256 * 256 ^ k = 256 ^ k * 256 := Nat.mul_comm _ _
      omega
    have hEq :
        x % 256 ^ (k + 1) =
        (256 ^ (k + 1) * (x / 256 / 256 ^ k) + (x % 256 + 256 * (x / 256 % 256 ^ k))) % 256 ^ (k + 1) :=
      congrArg (· % 256 ^ (k + 1)) hDecomp
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hRemLt] at hEq
    exact hEq.symm

/-- Little-endian 8-byte encoding of a 64-bit word. -/
def word64ToLeBytes (w : BitVec 64) : ByteSeq :=
  natToLeBytes 8 w.toNat

/-- Little-endian 32-byte encoding of a 256-bit salt (`4 × 64`-bit words). -/
def salt256ToLeBytes (r : Salt256) : ByteSeq :=
  natToLeBytes 32 r.toNat

theorem word64ToLeBytes_length (w : BitVec 64) : (word64ToLeBytes w).length = 8 :=
  natToLeBytes_length 8 w.toNat

theorem salt256ToLeBytes_length (r : Salt256) : (salt256ToLeBytes r).length = 32 :=
  natToLeBytes_length 32 r.toNat

theorem word64ToLeBytes_injective {a b : BitVec 64}
    (h : word64ToLeBytes a = word64ToLeBytes b) : a = b := by
  have ha : a.toNat < 256 ^ 8 := by
    have := a.isLt; exact lt_of_lt_of_eq this (by decide)
  have hb : b.toNat < 256 ^ 8 := by
    have := b.isLt; exact lt_of_lt_of_eq this (by decide)
  have hnat := congrArg leBytesToNat h
  unfold word64ToLeBytes at hnat
  rw [leBytesToNat_natToLeBytes, leBytesToNat_natToLeBytes,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
  exact BitVec.eq_of_toNat_eq hnat

theorem salt256ToLeBytes_injective {r₁ r₂ : Salt256}
    (h : salt256ToLeBytes r₁ = salt256ToLeBytes r₂) : r₁ = r₂ := by
  have h1 : r₁.toNat < 256 ^ 32 := by
    have := r₁.isLt; exact lt_of_lt_of_eq this (by decide)
  have h2 : r₂.toNat < 256 ^ 32 := by
    have := r₂.isLt; exact lt_of_lt_of_eq this (by decide)
  have hnat := congrArg leBytesToNat h
  unfold salt256ToLeBytes at hnat
  rw [leBytesToNat_natToLeBytes, leBytesToNat_natToLeBytes,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hnat
  exact BitVec.eq_of_toNat_eq hnat

private theorem append_inj_of_left_length_eq {α : Type} {a b c d : List α}
    (h : a ++ b = c ++ d) (hlen : a.length = c.length) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases c with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      obtain ⟨rfl, htail⟩ := h
      obtain ⟨hxs, hbd⟩ := ih htail hlen
      exact ⟨congrArg (List.cons x) hxs, hbd⟩

private theorem append_inj_of_right_length_eq {α : Type} {a b c d : List α}
    (h : a ++ b = c ++ d) (hlen : b.length = d.length) : a = c ∧ b = d := by
  have hTot := congrArg List.length h
  simp only [List.length_append] at hTot
  exact append_inj_of_left_length_eq h (by omega)

private theorem flatMap_word64ToLeBytes_injective {xs ys : List (BitVec 64)}
    (h : xs.flatMap word64ToLeBytes = ys.flatMap word64ToLeBytes) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ =>
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      have hlen := congrArg List.length h
      simp [word64ToLeBytes_length] at hlen
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      have hlen := congrArg List.length h
      simp [word64ToLeBytes_length] at hlen
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      have hlen : (word64ToLeBytes x).length = (word64ToLeBytes y).length := by
        rw [word64ToLeBytes_length, word64ToLeBytes_length]
      obtain ⟨hxy, htail⟩ := append_inj_of_left_length_eq h hlen
      rw [word64ToLeBytes_injective hxy, ih htail]

/-- Canonical salted port preimage bytes:
    `"BLIND_PORT_V1" || y_port_words (LE) || r_port_256 (LE)`. -/
def encodePortPreimage (yPort : List (BitVec 64)) (rPort : Salt256) : ByteSeq :=
  blindPortDomainTag ++ yPort.flatMap word64ToLeBytes ++ salt256ToLeBytes rPort

/-- **Canonical Preimage Injectivity (`encodePortPreimage_injective`)**:
    Distinct `(yPort, rPort)` pairs ALWAYS encode to distinct byte sequences (for arbitrary port
    widths, without assuming injectivity of the underlying hash!). -/
theorem encodePortPreimage_injective {y₁ y₂ : List (BitVec 64)} {r₁ r₂ : Salt256}
    (h : encodePortPreimage y₁ r₁ = encodePortPreimage y₂ r₂) :
    y₁ = y₂ ∧ r₁ = r₂ := by
  unfold encodePortPreimage at h
  rw [List.append_assoc, List.append_assoc] at h
  have hmid := List.append_cancel_left h
  have hSaltLen : (salt256ToLeBytes r₁).length = (salt256ToLeBytes r₂).length := by
    rw [salt256ToLeBytes_length, salt256ToLeBytes_length]
  obtain ⟨hWords, hSalt⟩ := append_inj_of_right_length_eq hmid hSaltLen
  exact ⟨flatMap_word64ToLeBytes_injective hWords, salt256ToLeBytes_injective hSalt⟩

/-- Public 50-byte salted port anchor `C_port = H("BLIND_PORT_V1" || y_port_words || r_port_256)`. -/
def blindPortCommit (TurboShake12 : ByteSeq → Anchor50)
    (yPort : List (BitVec 64)) (rPort : Salt256) : Anchor50 :=
  TurboShake12 (encodePortPreimage yPort rPort)

/-! ## 2. Two-Prover Blinded Port Composition-or-Collision Extractor -/

/-- Side role bound into the Fiat–Shamir transcript before round-0 challenges so Prover A's proof
    can never be replayed as Prover B's proof. -/
inductive PortSide where
  | left
  | right
  deriving DecidableEq, Repr

/-- Private witness extracted from one sound hiding `ZkSlab` leg proof. -/
structure BlindedPortLegWitness (Interior : Type) where
  interior : Interior
  yPort : List (BitVec 64)
  rPort : Salt256
  deriving DecidableEq, Repr

/-- An accepted hiding leg proof bound pre-challenge to public `(cPort, side)` whose sound
    knowledge extractor yields `(interior, yPort, rPort)` opening `cPort` and satisfying `Rel`. -/
structure AcceptedBlindedPortLeg {Interior : Type}
    (TurboShake12 : ByteSeq → Anchor50)
    (Rel : Interior → List (BitVec 64) → Prop)
    (side : PortSide)
    (cPort : Anchor50) where
  boundAnchor : Anchor50
  boundSide : PortSide
  anchor_bound : boundAnchor = cPort
  side_bound : boundSide = side
  witness : BlindedPortLegWitness Interior
  opens_port : blindPortCommit TurboShake12 witness.yPort witness.rPort = cPort
  rel_holds : Rel witness.interior witness.yPort

/-- Constructive `Type`-valued outcome of composing two accepting blinded-port proofs on `cPort`:
    EITHER a genuine composed witness `(x_A, y_port, z_B)` satisfying `Rel_A ∧ Rel_B` at `cPort`,
    OR an explicit `ConcreteCollision TurboShake12` byte-sequence pair! -/
inductive BlindedPortOutcome {X Z : Type}
    (TurboShake12 : ByteSeq → Anchor50)
    (RelA : X → List (BitVec 64) → Prop)
    (RelB : List (BitVec 64) → Z → Prop)
    (cPort : Anchor50) : Type where
  | composed
      (x_A : X) (y_port : List (BitVec 64)) (z_B : Z) (r_port : Salt256)
      (hA : RelA x_A y_port)
      (hB : RelB y_port z_B)
      (hOpen : blindPortCommit TurboShake12 y_port r_port = cPort)
  | collision (col : ConcreteCollision TurboShake12)

/-- **Constructive Composition-or-Collision Extractor (`blindedPort_compose_or_collision`)**:
    Given ANY hash function `TurboShake12 : ByteSeq → Anchor50` (with ZERO injectivity assumption),
    accepting proofs `(π_A, π_B)` on the shared public 50-byte anchor `cPort` deterministically
    yield either a genuine composed witness `(x_A, y_port, z_B)` satisfying
    `RelA x_A y_port ∧ RelB y_port z_B` OR an explicit `ConcreteCollision TurboShake12` byte pair! -/
def blindedPort_compose_or_collision {X Z : Type}
    (TurboShake12 : ByteSeq → Anchor50)
    (RelA : X → List (BitVec 64) → Prop)
    (RelB : List (BitVec 64) → Z → Prop)
    (cPort : Anchor50)
    (legA : AcceptedBlindedPortLeg TurboShake12 RelA .left cPort)
    (legB : AcceptedBlindedPortLeg TurboShake12 (fun z y => RelB y z) .right cPort) :
    BlindedPortOutcome TurboShake12 RelA RelB cPort :=
  if hy : legA.witness.yPort = legB.witness.yPort then
    .composed
      legA.witness.interior
      legA.witness.yPort
      legB.witness.interior
      legA.witness.rPort
      legA.rel_holds
      (hy ▸ legB.rel_holds)
      legA.opens_port
  else
    let preA := encodePortPreimage legA.witness.yPort legA.witness.rPort
    let preB := encodePortPreimage legB.witness.yPort legB.witness.rPort
    .collision ⟨preA, preB,
      fun hEq => hy (encodePortPreimage_injective hEq).1,
      legA.opens_port.trans legB.opens_port.symm⟩

/-- Bridge directly into `Dsig.Category.OpenPiop`: two accepting blinded-port `OpenPiop` legs on
    the same `cPort` either compose into `(a.compose b).accepts l r (u ++ v)` OR return an
    explicit `ConcreteCollision TurboShake12` byte pair! -/
def blindedOpenPiopCompose_or_collision {L R : Type}
    (TurboShake12 : ByteSeq → Anchor50)
    (a : OpenPiop L (List (BitVec 64)))
    (b : OpenPiop (List (BitVec 64)) R)
    (cPort : Anchor50)
    {l : L} {r : R} {u v : Boundary}
    (legA : AcceptedBlindedPortLeg TurboShake12 (fun (_ : Unit) y => a.accepts l y u) .left cPort)
    (legB : AcceptedBlindedPortLeg TurboShake12 (fun (_ : Unit) y => b.accepts y r v) .right cPort) :
    Sum (PLift ((a.compose b).accepts l r (u ++ v))) (ConcreteCollision TurboShake12) :=
  match blindedPort_compose_or_collision TurboShake12
      (fun (_ : Unit) y => a.accepts l y u)
      (fun y (_ : Unit) => b.accepts y r v)
      cPort legA legB with
  | .composed _ y _ _ hA hB _ => .inl ⟨⟨y, u, v, hA, hB, rfl⟩⟩
  | .collision col => .inr col

/-! ## 3. HVZK Port-Hiding Bijection & ROM Salt-Hiding Theorems -/

/-- Exact counting sum `Σ_{a ∈ Ω} f a` over a finite uniform coin space `Ω`. -/
def lsum {α : Type} (Ω : List α) (f : α → Nat) : Nat :=
  (Ω.map f).sum

private theorem perm_of_nodup_mem_iff {α : Type} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.Perm l₂
  | [], [], _, _, _ => .nil
  | [], b :: _, _, _, h => False.elim ((h b).mpr List.mem_cons_self |> List.not_mem_nil)
  | a :: l₁, l₂, hnd₁, hnd₂, hmem => by
    have ha₂ : a ∈ l₂ := (hmem a).mp List.mem_cons_self
    have hp := perm_extract ha₂
    have hnd₁' := List.nodup_cons.mp hnd₁
    have hnd₂' := List.nodup_cons.mp (hp.nodup_iff.mp hnd₂)
    have hmem' : ∀ x, x ∈ l₁ ↔ x ∈ l₂.erase a := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun hxa => hnd₁'.1 (hxa ▸ hx)
        have hx₂ : x ∈ l₂ := (hmem x).mp (List.mem_cons_of_mem a hx)
        exact (mem_erase_other hne).mpr hx₂
      · intro hx
        have hne : x ≠ a := fun hxa => hnd₂'.1 (hxa ▸ hx)
        have hx₂ : x ∈ l₂ := (mem_erase_other hne).mp hx
        rcases List.mem_cons.mp ((hmem x).mpr hx₂) with rfl | hrest
        · exact False.elim (hne rfl)
        · exact hrest
    exact (perm_of_nodup_mem_iff hnd₁'.2 hnd₂'.2 hmem').cons a |>.trans hp.symm

private theorem list_map_nodup_of_left_inv {α : Type} {Ω : List α} (hNd : Ω.Nodup)
    (f g : α → α) (hLeft : ∀ x ∈ Ω, g (f x) = x) : (Ω.map f).Nodup := by
  induction Ω with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    obtain ⟨haNotIn, hRestNd⟩ := List.nodup_cons.mp hNd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hRestNd fun x hx => hLeft x (List.mem_cons_of_mem a hx)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hEq : b = a := by
      calc b = g (f b) := (hLeft b (List.mem_cons_of_mem a hb)).symm
           _ = g (f a) := congrArg g hfb
           _ = a       := hLeft a List.mem_cons_self
    exact haNotIn (hEq ▸ hb)

private theorem perm_sum_eq {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Bijection invariance of exact finite uniform sums (`lsum_bij`): any bijection on a `Nodup`
    coin space `Ω` preserves the exact count of every observable predicate. -/
theorem lsum_bij {α : Type} [DecidableEq α] {Ω : List α} (hNd : Ω.Nodup)
    (f g : α → α)
    (hIn : ∀ x ∈ Ω, f x ∈ Ω)
    (hIn' : ∀ x ∈ Ω, g x ∈ Ω)
    (hLeft : ∀ x ∈ Ω, g (f x) = x)
    (hRight : ∀ x ∈ Ω, f (g x) = x)
    (h : α → Nat) :
    lsum Ω (fun x => h (f x)) = lsum Ω h := by
  have hMapNd : (Ω.map f).Nodup := list_map_nodup_of_left_inv hNd f g hLeft
  have hMem : ∀ y, y ∈ Ω.map f ↔ y ∈ Ω := by
    intro y
    constructor
    · intro hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hIn x hx
    · intro hy
      exact List.mem_map.mpr ⟨g y, hIn' y hy, hRight y hy⟩
  have hPerm : (Ω.map f).Perm Ω := perm_of_nodup_mem_iff hMapNd hNd hMem
  have hMapPerm : ((Ω.map f).map h).Perm (Ω.map h) := hPerm.map h
  rw [List.map_map] at hMapPerm
  exact perm_sum_eq hMapPerm

/-- 256-bit uniform XOR pad masking of a 256-bit port block (one-time-pad blinded port view). -/
def maskPort256 (y : BitVec 256) (r : Salt256) : BitVec 256 :=
  y ^^^ r

/-- Explicit involution shifting the 256-bit uniform salt to transport `y₁` onto `y₂`. -/
def shiftSalt256 (y₁ y₂ : BitVec 256) (r : Salt256) : Salt256 :=
  r ^^^ (y₁ ^^^ y₂)

private theorem bv256_xor_cancel_left (a b : BitVec 256) : a ^^^ (a ^^^ b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem maskPort256_shiftSalt (y₁ y₂ : BitVec 256) (r : Salt256) :
    maskPort256 y₁ (shiftSalt256 y₁ y₂ r) = maskPort256 y₂ r := by
  unfold maskPort256 shiftSalt256
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases y₁.getLsbD i <;> cases y₂.getLsbD i <;> cases r.getLsbD i <;> rfl

theorem shiftSalt256_inv (y₁ y₂ : BitVec 256) (r : Salt256) :
    shiftSalt256 y₂ y₁ (shiftSalt256 y₁ y₂ r) = r := by
  unfold shiftSalt256
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases y₁.getLsbD i <;> cases y₂.getLsbD i <;> cases r.getLsbD i <;> rfl

/-- What it is for one leg to be hiding, as an assumption: no leg of `dsig-slab` is shown to have
    one of these. Given public port view `c`, there is an explicit bijection `(map, inv)` on the leg's private
    coin space transporting the real proof view for witness `w` to the witness-independent
    simulated view `sim c`. -/
structure LegHvzkSim (Wit PortView Coin View : Type) where
  realView : Wit → PortView → Coin → View
  simView : PortView → Coin → View
  mapCoin : Wit → PortView → Coin → Coin
  invCoin : Wit → PortView → Coin → Coin
  inv_left : ∀ w c coin, invCoin w c (mapCoin w c coin) = coin
  inv_right : ∀ w c coin, mapCoin w c (invCoin w c coin) = coin
  view_eq : ∀ w c coin, realView w c (mapCoin w c coin) = simView c coin

/-- Composed two-prover blinded-port transcript view: `(portView, viewA, viewB)` where the
    verifier observes ONLY the masked/salted port view and the two independent hiding leg views
    (never `x_A`, `z_B`, `y_port`, or `r_port`). -/
def composedRealView {X Z CoinA CoinB ViewA ViewB : Type}
    (simA : LegHvzkSim (X × BitVec 256 × Salt256) (BitVec 256) CoinA ViewA)
    (simB : LegHvzkSim (Z × BitVec 256 × Salt256) (BitVec 256) CoinB ViewB)
    (xA : X) (yPort : BitVec 256) (zB : Z)
    (coins : Salt256 × CoinA × CoinB) : BitVec 256 × ViewA × ViewB :=
  let (r, cA, cB) := coins
  let pv := maskPort256 yPort r
  (pv, simA.realView (xA, yPort, r) pv cA, simB.realView (zB, yPort, r) pv cB)

/-- Witness-independent composed simulator view (reads ZERO information from `x_A, y_port, z_B`!). -/
def composedSimView {X Z CoinA CoinB ViewA ViewB : Type}
    (simA : LegHvzkSim (X × BitVec 256 × Salt256) (BitVec 256) CoinA ViewA)
    (simB : LegHvzkSim (Z × BitVec 256 × Salt256) (BitVec 256) CoinB ViewB)
    (coins : Salt256 × CoinA × CoinB) : BitVec 256 × ViewA × ViewB :=
  let (u, cA, cB) := coins
  (u, simA.simView u cA, simB.simView u cB)

/-- Explicit composed HVZK coin bijection transporting `(u, cA, cB)` to real prover coins
    `(r, cA', cB')` whose real view equals `composedSimView (u, cA, cB)` identically. -/
def composedCoinMap {X Z CoinA CoinB ViewA ViewB : Type}
    (simA : LegHvzkSim (X × BitVec 256 × Salt256) (BitVec 256) CoinA ViewA)
    (simB : LegHvzkSim (Z × BitVec 256 × Salt256) (BitVec 256) CoinB ViewB)
    (xA : X) (yPort : BitVec 256) (zB : Z)
    (coins : Salt256 × CoinA × CoinB) : Salt256 × CoinA × CoinB :=
  let (u, cA, cB) := coins
  let r := yPort ^^^ u
  (r, simA.mapCoin (xA, yPort, r) u cA, simB.mapCoin (zB, yPort, r) u cB)

/-- Explicit two-sided inverse of `composedCoinMap`. -/
def composedCoinInv {X Z CoinA CoinB ViewA ViewB : Type}
    (simA : LegHvzkSim (X × BitVec 256 × Salt256) (BitVec 256) CoinA ViewA)
    (simB : LegHvzkSim (Z × BitVec 256 × Salt256) (BitVec 256) CoinB ViewB)
    (xA : X) (yPort : BitVec 256) (zB : Z)
    (coins : Salt256 × CoinA × CoinB) : Salt256 × CoinA × CoinB :=
  let (r, cA, cB) := coins
  let u := maskPort256 yPort r
  (u, simA.invCoin (xA, yPort, r) u cA, simB.invCoin (zB, yPort, r) u cB)

/-- **HVZK Port-Hiding Bijection & Simulator Theorem (`blindedPort_salt_uniform_indistinguishable`)**:
    1. `composedCoinMap` and `composedCoinInv` form an exact two-sided bijection on
       `Salt256 × CoinA × CoinB` transporting the real two-prover view for ANY `(x_A, y_port, z_B)`
       pointwise onto the witness-independent simulator `composedSimView`.
    2. Over ANY `Nodup` coin space `Ω` closed under the bijection, for EVERY distinguisher `D`
       and ANY two composed witnesses `(x₁, y₁, z₁)` and `(x₂, y₂, z₂)`, the exact acceptance
       counts of `D` on the real views are IDENTICAL to each other and to the simulator! -/
theorem blindedPort_salt_uniform_indistinguishable
    {X Z CoinA CoinB ViewA ViewB : Type}
    [DecidableEq CoinA] [DecidableEq CoinB]
    (simA : LegHvzkSim (X × BitVec 256 × Salt256) (BitVec 256) CoinA ViewA)
    (simB : LegHvzkSim (Z × BitVec 256 × Salt256) (BitVec 256) CoinB ViewB)
    (x₁ x₂ : X) (y₁ y₂ : BitVec 256) (z₁ z₂ : Z) :
    (∀ ω, composedCoinInv simA simB x₁ y₁ z₁ (composedCoinMap simA simB x₁ y₁ z₁ ω) = ω) ∧
    (∀ ω, composedCoinMap simA simB x₁ y₁ z₁ (composedCoinInv simA simB x₁ y₁ z₁ ω) = ω) ∧
    (∀ ω, composedRealView simA simB x₁ y₁ z₁ (composedCoinMap simA simB x₁ y₁ z₁ ω) =
          composedSimView simA simB ω) ∧
    (∀ (Ω : List (Salt256 × CoinA × CoinB)), Ω.Nodup →
      (∀ ω ∈ Ω, composedCoinMap simA simB x₁ y₁ z₁ ω ∈ Ω) →
      (∀ ω ∈ Ω, composedCoinInv simA simB x₁ y₁ z₁ ω ∈ Ω) →
      (∀ ω ∈ Ω, composedCoinMap simA simB x₂ y₂ z₂ ω ∈ Ω) →
      (∀ ω ∈ Ω, composedCoinInv simA simB x₂ y₂ z₂ ω ∈ Ω) →
      ∀ (D : BitVec 256 × ViewA × ViewB → Bool),
        lsum Ω (fun ω => if D (composedRealView simA simB x₁ y₁ z₁ ω) then 1 else 0) =
        lsum Ω (fun ω => if D (composedRealView simA simB x₂ y₂ z₂ ω) then 1 else 0) ∧
        lsum Ω (fun ω => if D (composedRealView simA simB x₁ y₁ z₁ ω) then 1 else 0) =
        lsum Ω (fun ω => if D (composedSimView simA simB ω) then 1 else 0)) := by
  have hLeft : ∀ x y z ω,
      composedCoinInv simA simB x y z (composedCoinMap simA simB x y z ω) = ω := by
    intro x y z ⟨u, cA, cB⟩
    have hXor : maskPort256 y (y ^^^ u) = u := bv256_xor_cancel_left y u
    simp only [composedCoinInv, composedCoinMap, hXor, simA.inv_left, simB.inv_left]
  have hRight : ∀ x y z ω,
      composedCoinMap simA simB x y z (composedCoinInv simA simB x y z ω) = ω := by
    intro x y z ⟨r, cA, cB⟩
    have hXor : y ^^^ maskPort256 y r = r := bv256_xor_cancel_left y r
    simp only [composedCoinMap, composedCoinInv, hXor, simA.inv_right, simB.inv_right]
  have hView : ∀ x y z ω,
      composedRealView simA simB x y z (composedCoinMap simA simB x y z ω) =
      composedSimView simA simB ω := by
    intro x y z ⟨u, cA, cB⟩
    have hXor : maskPort256 y (y ^^^ u) = u := bv256_xor_cancel_left y u
    simp only [composedRealView, composedCoinMap, composedSimView, hXor, simA.view_eq, simB.view_eq]
  refine ⟨hLeft x₁ y₁ z₁, hRight x₁ y₁ z₁, hView x₁ y₁ z₁, ?_⟩
  intro Ω hNd hIn₁ hInv₁ hIn₂ hInv₂ D
  have hEq₁ :
      lsum Ω (fun ω => if D (composedRealView simA simB x₁ y₁ z₁ ω) then 1 else 0) =
      lsum Ω (fun ω => if D (composedSimView simA simB ω) then 1 else 0) := by
    have h1 := lsum_bij hNd
      (composedCoinMap simA simB x₁ y₁ z₁) (composedCoinInv simA simB x₁ y₁ z₁)
      hIn₁ hInv₁ (fun ω _ => hLeft x₁ y₁ z₁ ω) (fun ω _ => hRight x₁ y₁ z₁ ω)
      (fun ω => if D (composedRealView simA simB x₁ y₁ z₁ ω) then 1 else 0)
    rw [← h1]
    congr 1
    funext ω
    rw [hView x₁ y₁ z₁ ω]
  have hEq₂ :
      lsum Ω (fun ω => if D (composedRealView simA simB x₂ y₂ z₂ ω) then 1 else 0) =
      lsum Ω (fun ω => if D (composedSimView simA simB ω) then 1 else 0) := by
    have h2 := lsum_bij hNd
      (composedCoinMap simA simB x₂ y₂ z₂) (composedCoinInv simA simB x₂ y₂ z₂)
      hIn₂ hInv₂ (fun ω _ => hLeft x₂ y₂ z₂ ω) (fun ω _ => hRight x₂ y₂ z₂ ω)
      (fun ω => if D (composedRealView simA simB x₂ y₂ z₂ ω) then 1 else 0)
    rw [← h2]
    congr 1
    funext ω
    rw [hView x₂ y₂ z₂ ω]
  exact ⟨hEq₁.trans hEq₂.symm, hEq₁⟩

private theorem nodup_subset_length_le {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, ys, hNd, hSub => by
    obtain ⟨haNotIn, hXsNd⟩ := List.nodup_cons.mp hNd
    have haIn : a ∈ ys := hSub a List.mem_cons_self
    have hp := perm_extract haIn
    have hSub' : ∀ x ∈ xs, x ∈ ys.erase a := by
      intro x hx
      have hne : x ≠ a := fun hxa => haNotIn (hxa ▸ hx)
      exact (mem_erase_other hne).mpr (hSub x (List.mem_cons_of_mem a hx))
    have hRec := nodup_subset_length_le hXsNd hSub'
    have hLenEq := hp.length_eq
    simp only [List.length_cons] at hLenEq ⊢
    omega

private theorem map_nodup_of_injective {α β : Type} {f : α → β}
    (hInj : ∀ a b, f a = f b → a = b) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hNd => by
    obtain ⟨haNotIn, hXsNd⟩ := List.nodup_cons.mp hNd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, map_nodup_of_injective hInj hXsNd⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    exact haNotIn (hInj b a hfb ▸ hb)

/-- What a prover shows of the coordinates `m` when coordinate `i` is masked by the pad word
`pad (slot i)`. -/
def padView {ι : Type} {cap w : Nat} (slot : ι → Fin cap) (pad : Fin cap → BitVec w)
    (m : ι → BitVec w) : ι → BitVec w :=
  fun i => m i ^^^ pad (slot i)

/-- The pad under which `m'` shows what `m` shows under `pad`, when coordinate `i` uses word `i`. -/
private def padShift {d cap w : Nat} (m m' : Fin d → BitVec w) (pad : Fin cap → BitVec w) :
    Fin cap → BitVec w :=
  fun k => if h : k.val < d then pad k ^^^ (m ⟨k.val, h⟩ ^^^ m' ⟨k.val, h⟩) else pad k

private theorem padShift_padShift {d cap w : Nat} (m m' : Fin d → BitVec w)
    (pad : Fin cap → BitVec w) : padShift m m' (padShift m m' pad) = pad := by
  funext k
  by_cases h : k.val < d
  · simp [padShift, h, BitVec.xor_assoc]
  · simp [padShift, h]

private theorem padView_padShift {d cap w : Nat} (hd : d ≤ cap) (m m' : Fin d → BitVec w)
    (pad : Fin cap → BitVec w) :
    padView (Fin.castLE hd) (padShift m m' pad) m' = padView (Fin.castLE hd) pad m := by
  funext i
  simp only [padView, padShift, Fin.val_castLE, i.isLt, ↓reduceDIte]
  rw [BitVec.xor_comm (m i) (m' i), ← BitVec.xor_assoc, ← BitVec.xor_assoc,
    BitVec.xor_comm (m' i) (pad _), BitVec.xor_assoc (pad _), BitVec.xor_self, BitVec.xor_zero,
    BitVec.xor_comm]

/-- **Two provers with a pad each, against two provers on one pad.** Prover A masks `d₁`
coordinates and Prover B masks `d₂`, one `w`-bit pad word to a coordinate.

1. With a pad each, of `cap₁ ≥ d₁` and `cap₂ ≥ d₂` words, the pair of views does not depend on
   what is masked: for any two pairs of messages an involution of the pair of pads carries the
   views of the one onto the views of the other, so over uniform pads the views are equally
   distributed. Each budget is counted against its own pad only.
2. On one pad of `cap < d₁ + d₂` words, however the coordinates are assigned to pad words, two
   coordinates share a word, and the XOR of what is shown for them is the XOR of the two messages,
   whatever the pad is. This includes pads that hold each prover alone (`d₁, d₂ ≤ cap`). -/
theorem independent_pads_preserve_zk_budget :
    (∀ (w cap₁ cap₂ d₁ d₂ : Nat) (h₁ : d₁ ≤ cap₁) (h₂ : d₂ ≤ cap₂)
        (m₁ m₁' : Fin d₁ → BitVec w) (m₂ m₂' : Fin d₂ → BitVec w),
      ∃ g : (Fin cap₁ → BitVec w) × (Fin cap₂ → BitVec w) →
            (Fin cap₁ → BitVec w) × (Fin cap₂ → BitVec w),
        (∀ p, g (g p) = p) ∧
        ∀ p, (padView (Fin.castLE h₁) (g p).1 m₁', padView (Fin.castLE h₂) (g p).2 m₂') =
             (padView (Fin.castLE h₁) p.1 m₁, padView (Fin.castLE h₂) p.2 m₂)) ∧
    (∀ (w cap d₁ d₂ : Nat), cap < d₁ + d₂ → ∀ slot : Fin d₁ ⊕ Fin d₂ → Fin cap,
      ∃ i j, i ≠ j ∧ ∀ (pad : Fin cap → BitVec w) (m : Fin d₁ ⊕ Fin d₂ → BitVec w),
        padView slot pad m i ^^^ padView slot pad m j = m i ^^^ m j) := by
  refine ⟨?_, ?_⟩
  · intro w cap₁ cap₂ d₁ d₂ h₁ h₂ m₁ m₁' m₂ m₂'
    refine ⟨fun p => (padShift m₁ m₁' p.1, padShift m₂ m₂' p.2), fun p => ?_, fun p => ?_⟩
    · simp only [padShift_padShift]
    · simp only [padView_padShift]
  · intro w cap d₁ d₂ hCap slot
    have hShare : ∃ i j, i ≠ j ∧ slot i = slot j := by
      apply Classical.byContradiction
      intro hNone
      have hInj : ∀ a b, slot a = slot b → a = b := fun a b hab =>
        Classical.byContradiction fun hne => hNone ⟨a, b, hne, hab⟩
      have hNd : ((List.finRange d₁).map Sum.inl ++ (List.finRange d₂).map Sum.inr :
          List (Fin d₁ ⊕ Fin d₂)).Nodup := by
        refine List.nodup_append.mpr
          ⟨map_nodup_of_injective (fun _ _ h => Sum.inl.inj h) (List.nodup_finRange d₁),
           map_nodup_of_injective (fun _ _ h => Sum.inr.inj h) (List.nodup_finRange d₂), ?_⟩
        intro a ha b hb hab
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
        cases hab
      have hLe := nodup_subset_length_le (map_nodup_of_injective hInj hNd)
        (fun x _ => List.mem_finRange x)
      simp only [List.length_map, List.length_append, List.length_finRange] at hLe
      omega
    obtain ⟨i, j, hne, hij⟩ := hShare
    refine ⟨i, j, hne, fun pad m => ?_⟩
    simp only [padView, hij]
    rw [BitVec.xor_comm (m j), BitVec.xor_assoc, ← BitVec.xor_assoc (pad _), BitVec.xor_self,
      BitVec.zero_xor]

/-! ### 3.1 Random-Oracle Query-Collision Bound for `TurboShake12` Salted Anchors -/

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, hNd => by
    obtain ⟨haNotIn, hXsNd⟩ := List.nodup_cons.mp hNd
    rw [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact nodup_filter p hXsNd
    · simp only [↓reduceIte, List.nodup_cons]
      refine ⟨?_, nodup_filter p hXsNd⟩
      intro hmem
      exact haNotIn (List.mem_filter.mp hmem).1

/-- **ROM Salt-Hiding Query-Collision Bound (`blindedPort_rom_salt_hiding`)**:
    For ANY `Q`-query list `qs : List ByteSeq` (`qs.length ≤ Q`) submitted to the `TurboShake12`
    random oracle, ANY hidden port payload `yPort : List (BitVec 64)`, and ANY `Nodup` pool of
    `256`-bit salts `S : List Salt256`, at most `qs.length ≤ Q` salts in `S` can hit a queried
    preimage `encodePortPreimage yPort r ∈ qs`!
    The theorem is this count. It says nothing of the digest at the other salts. -/
theorem blindedPort_rom_salt_hiding (yPort : List (BitVec 64))
    (qs : List ByteSeq) (Q : Nat) (hQ : qs.length ≤ Q)
    (S : List Salt256) (hSNd : S.Nodup) :
    (S.filter (fun r => decide (encodePortPreimage yPort r ∈ qs))).length ≤ Q := by
  let bad := S.filter (fun r => decide (encodePortPreimage yPort r ∈ qs))
  have hBadNd : bad.Nodup := nodup_filter _ hSNd
  have hInj : ∀ r₁ r₂ : Salt256,
      encodePortPreimage yPort r₁ = encodePortPreimage yPort r₂ → r₁ = r₂ :=
    fun _ _ h => (encodePortPreimage_injective h).2
  have hMapNd : (bad.map (encodePortPreimage yPort)).Nodup :=
    map_nodup_of_injective hInj hBadNd
  have hSub : ∀ b ∈ bad.map (encodePortPreimage yPort), b ∈ qs := by
    intro b hb
    rcases List.mem_map.mp hb with ⟨r, hr, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hr).2
  have hLe := nodup_subset_length_le hMapNd hSub
  rw [List.length_map] at hLe
  exact Nat.le_trans hLe hQ

/-- **Falsifier (Unsalted Port Commitment Leaks Witness)**:
    In contrast to `blindedPort_salt_uniform_indistinguishable` and `blindedPort_rom_salt_hiding`,
    an unsalted commitment `H(y.flatMap word64ToLeBytes)` (as in `OpenPiop.lean:365`) lets a
    1-query distinguisher `D(c) := decide (c = H(enc y₁))` separate `y₁ ≠ y₂` with certainty,
    unless `(enc y₁, enc y₂)` is an explicit `ConcreteCollision H`. -/
def falsifier_unsalted_port_leaks_witness
    (H : ByteSeq → Anchor50) (y₁ y₂ : List (BitVec 64)) (hNe : y₁ ≠ y₂) :
    let enc := fun y : List (BitVec 64) => y.flatMap word64ToLeBytes
    let D := fun c : Anchor50 => decide (c = H (enc y₁))
    Sum (PLift (D (H (enc y₁)) = true ∧ D (H (enc y₂)) = false)) (ConcreteCollision H) :=
  let enc := fun y : List (BitVec 64) => y.flatMap word64ToLeBytes
  if hEq : H (enc y₁) = H (enc y₂) then
    .inr ⟨enc y₁, enc y₂, fun h => hNe (flatMap_word64ToLeBytes_injective h), hEq⟩
  else
    .inl ⟨⟨by simp, by
      change decide (H (enc y₂) = H (enc y₁)) = false
      exact decide_eq_false (fun h => hEq h.symm)⟩⟩

/-! ## 4. Pre-Challenge Transcript Binding vs. Post-Challenge Adaptive Splicing (`Fenzi 2026/1838`) -/

/-- Pre-challenge transcript input: absorbs `expectedAnchor`, `side`, `expectedVk`, and `slabRoot`
    BEFORE deriving round-0 Fiat–Shamir challenges. -/
def encodePreChallengeTranscript (anchor : Anchor50) (side : PortSide)
    (vkRoot slabRoot : Anchor50) : ByteSeq :=
  [match side with | .left => (0x01 : UInt8) | .right => (0x02 : UInt8)] ++
  anchor.bytes ++ vkRoot.bytes ++ slabRoot.bytes

theorem encodePreChallengeTranscript_injective {a₁ a₂ vk₁ vk₂ s₁ s₂ : Anchor50}
    {side₁ side₂ : PortSide}
    (h : encodePreChallengeTranscript a₁ side₁ vk₁ s₁ =
         encodePreChallengeTranscript a₂ side₂ vk₂ s₂) :
    side₁ = side₂ ∧ a₁ = a₂ ∧ vk₁ = vk₂ ∧ s₁ = s₂ := by
  unfold encodePreChallengeTranscript at h
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hSideByte, hRest⟩ := h
  have hSide : side₁ = side₂ := by
    cases side₁ <;> cases side₂ <;> first | rfl | contradiction
  obtain ⟨hA, hVkS⟩ := append_inj_of_left_length_eq hRest (a₁.len_eq.trans a₂.len_eq.symm)
  obtain ⟨hVk, hS⟩ := append_inj_of_left_length_eq hVkS (vk₁.len_eq.trans vk₂.len_eq.symm)
  cases a₁; cases a₂; cases vk₁; cases vk₂; cases s₁; cases s₂
  simp only at hA hVk hS
  subst hA; subst hVk; subst hS
  exact ⟨hSide, rfl, rfl, rfl⟩

/-- The example's transcript, carrying the committed `slabRoot`, prover-committed
    linear blinding response `resp`, and verifier-checked opening tag `portTag : BitVec 64`
    for `resp = portTag * ch + blind`. -/
structure FsLegEnvelope where
  slabRoot : Anchor50
  claimedChallenge : BitVec 64
  portTag : BitVec 64
  blind : BitVec 64
  resp : BitVec 64
  deriving DecidableEq, Repr

/-- **The example's check, with the anchor absorbed first**. Anybody can satisfy it for an anchor and a
    side of their choice, since the prover sends `portTag`, `blind` and `resp`; what it shows is that the
    challenge depends on both. It
    derives `ch = fsHash (encodePreChallengeTranscript expectedAnchor side expectedVk env.slabRoot)`
    AFTER binding `expectedAnchor` and `side`, verifies `env.claimedChallenge == ch`, and checks
    `env.resp == env.portTag * ch + env.blind`. -/
def verifyPreChallengeLeg (fsHash : ByteSeq → BitVec 64)
    (expectedAnchor expectedVk : Anchor50) (side : PortSide)
    (env : FsLegEnvelope) : Bool :=
  let ch := fsHash (encodePreChallengeTranscript expectedAnchor side expectedVk env.slabRoot)
  decide (env.claimedChallenge = ch) &&
  decide (env.resp = env.portTag * ch + env.blind)

/-- **Pre-Challenge Anti-Splicing Theorem (`preChallenge_binding_blocks_adaptive_anchor_splice`)**:
    An envelope accepted for `(anchor₁, side₁)` CANNOT be spliced onto ANY distinct
    `(anchor₂, side₂) ≠ (anchor₁, side₁)` (including cross-side replay `left → right` on the same
    anchor!): either `verifyPreChallengeLeg` deterministically returns `false`, OR we extract an
    explicit `ConcreteCollision fsHash` byte-sequence pair! -/
def preChallenge_binding_blocks_adaptive_anchor_splice
    (fsHash : ByteSeq → BitVec 64)
    (anchor₁ anchor₂ expectedVk : Anchor50)
    (side₁ side₂ : PortSide)
    (env : FsLegEnvelope)
    (hNe : anchor₁ ≠ anchor₂ ∨ side₁ ≠ side₂)
    (hAcc₁ : verifyPreChallengeLeg fsHash anchor₁ expectedVk side₁ env = true) :
    Sum (PLift (verifyPreChallengeLeg fsHash anchor₂ expectedVk side₂ env = false))
        (ConcreteCollision fsHash) :=
  if hAcc₂ : verifyPreChallengeLeg fsHash anchor₂ expectedVk side₂ env = false then
    .inl ⟨hAcc₂⟩
  else
    let pre₁ := encodePreChallengeTranscript anchor₁ side₁ expectedVk env.slabRoot
    let pre₂ := encodePreChallengeTranscript anchor₂ side₂ expectedVk env.slabRoot
    have hAcc₂True : verifyPreChallengeLeg fsHash anchor₂ expectedVk side₂ env = true := by
      cases hb : verifyPreChallengeLeg fsHash anchor₂ expectedVk side₂ env
      · exact False.elim (hAcc₂ hb)
      · rfl
    have hCh₁ : env.claimedChallenge = fsHash pre₁ := by
      simp only [verifyPreChallengeLeg, Bool.and_eq_true, decide_eq_true_eq] at hAcc₁
      exact hAcc₁.1
    have hCh₂ : env.claimedChallenge = fsHash pre₂ := by
      simp only [verifyPreChallengeLeg, Bool.and_eq_true, decide_eq_true_eq] at hAcc₂True
      exact hAcc₂True.1
    have hPreNe : pre₁ ≠ pre₂ := by
      intro hEq
      obtain ⟨hSide, hAnc, _, _⟩ := encodePreChallengeTranscript_injective hEq
      rcases hNe with hA | hS
      · exact hA hAnc
      · exact hS hSide
    .inr ⟨pre₁, pre₂, hPreNe, hCh₁.symm.trans hCh₂⟩

/-- **Broken Post-Challenge Anchor Verifier (`brokenPostChallengeLegVerify` — adaptive splicing bug)**:
    derives `ch = fsHash (expectedVk.bytes ++ env.slabRoot.bytes)` BEFORE absorbing the port anchor!
    Because `ch` does not depend on `expectedAnchor` or `side`, a malicious prover can wait for `ch`
    and then adaptively pick a spliced anchor / response pair after seeing `ch`. -/
def brokenPostChallengeLegVerify (fsHash : ByteSeq → BitVec 64)
    (_expectedAnchor expectedVk : Anchor50) (_side : PortSide)
    (env : FsLegEnvelope) : Bool :=
  let ch := fsHash (expectedVk.bytes ++ env.slabRoot.bytes)
  decide (env.claimedChallenge = ch) &&
  decide (env.resp = env.portTag * ch + env.blind)

/-- **Falsifier (`falsifier_postChallenge_anchor_allows_splicing`)**:
    Demonstrates constructively why pre-challenge absorption of `C_port` is mandatory:
    - Honest Prover A holds `x_A = 10, y_A = 42` (`RelA x y := y = x + 32`), producing an envelope
      accepted under `anchorA`.
    - Malicious Prover B holds `z_B = 99` (`RelB y z := y = z`), so the composed relation
      `∃ y, RelA 10 y ∧ RelB y 99` is **FALSE**.
    - Under `brokenPostChallengeLegVerify`, Prover B adapts its response AFTER seeing the
      pre-anchor challenge `ch` and gets ACCEPTED under BOTH `anchorA` and `anchorB` (and across
      `PortSide.right`), splicing an invalid composed proof!
    - Under `verifyPreChallengeLeg` (with any collision-free concrete `fsHash` instance), the exact
      same spliced envelope is deterministically REJECTED (`= false`)! -/
theorem falsifier_postChallenge_anchor_allows_splicing :
    let mkAnchor (b : UInt8) : Anchor50 := ⟨List.replicate 50 b, by simp⟩
    let anchorA := mkAnchor 0xAA
    let anchorB := mkAnchor 0xBB
    let vk := mkAnchor 0x11
    let slabRoot := mkAnchor 0x22
    let RelA : Nat → Nat → Prop := fun x y => y = x + 32
    let RelB : Nat → Nat → Prop := fun y z => y = z
    -- Concrete fast FS hash separating the pre-challenge and post-challenge transcripts:
    let fsHash : ByteSeq → BitVec 64 := fun bs =>
      BitVec.ofNat 64 (bs.length * 65537 + (bs.headD 0).toNat * 257 + (bs.getD 1 0).toNat)
    let chBroken := fsHash (vk.bytes ++ slabRoot.bytes)
    -- Malicious prover B waits for `chBroken` and adaptively constructs a valid-looking envelope
    -- claiming `portTag = 99` (for `z_B = 99`, incompatible with `y_A = 42`) under `anchorA`!
    let forgedEnvB : FsLegEnvelope :=
      { slabRoot := slabRoot
        claimedChallenge := chBroken
        portTag := BitVec.ofNat 64 99
        blind := BitVec.ofNat 64 7
        resp := BitVec.ofNat 64 99 * chBroken + BitVec.ofNat 64 7 }
    (¬ ∃ y, RelA 10 y ∧ RelB y 99) ∧
    anchorA ≠ anchorB ∧
    brokenPostChallengeLegVerify fsHash anchorA vk .right forgedEnvB = true ∧
    brokenPostChallengeLegVerify fsHash anchorB vk .right forgedEnvB = true ∧
    verifyPreChallengeLeg fsHash anchorA vk .right forgedEnvB = false ∧
    verifyPreChallengeLeg fsHash anchorB vk .right forgedEnvB = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨y, hA, hB⟩; omega
  · decide
  · decide
  · decide
  · decide
  · decide

#assert_std_axioms independent_pads_preserve_zk_budget

end Dsig.Category
