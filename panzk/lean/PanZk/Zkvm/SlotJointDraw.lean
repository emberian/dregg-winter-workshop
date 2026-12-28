-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SlotSampler

/-! Joint finite draws for one honest slot order.

The roster list retains every occurrence of each sum of ternaries. For the fixed tape
we require the same multiset of *pairs* of coins and extra rows at every roster.
The sender seed giving a particular pair may vary with the roster. The other tapes
are unrestricted, including when the checker reopens other orders.

In cipher.rs, block_domain absorbs the ordered public keys. Both srpw/1/coins and
the Rom48 and RomCompact polynomial expansions read this domain. A fixed XOF does
not by itself give the permutation law below or the ideal registration distribution.
This counts full honest rosters, without selection on successful registrations.
The specialization to SlotSampler inherits its Rust and binary64 correspondence
assumptions. Its numerical range follows from the model for all twelve rows. -/

namespace PanZk.Zkvm.SlotEncryption.Wraps.JointDraw
open Tail WrapTail
open Dsig.Crypto.SmallWood.Field16 (F)
open PanZk.WitnessedCall (Bytes)
set_option autoImplicit false

variable {n t k w d : Nat} {α : Type}

private theorem sum_swap {β : Type} (R : List α) (S : List β) (f : α → β → Nat) :
    sumOver R (fun r => sumOver S (f r)) = sumOver S (fun x => sumOver R (fun r => f r x)) := by
  induction R with
  | nil => simp [sumOver_const]
  | cons r rs ih => simp only [sumOver_cons, ih, sumOver_add]

/-- Reindex each row by the common input list, then sum the fixed-input bounds.
No injectivity of the input map or distinctness of either sample list is needed. -/
private theorem average {ρ β : Type} (R : List ρ) (seeds : List α) (S : List β)
    (draw : ρ → α → β) (bad : ρ → β → Bool) (N L : Nat)
    (law : ∀ r ∈ R, (seeds.map (draw r)).Perm S)
    (fixed : ∀ x ∈ S, R.countP (fun r => bad r x) * L ≤ N * R.length) :
    (pairSpace R seeds).countP (fun p => bad p.1 (draw p.1 p.2)) * L ≤
      N * (pairSpace R seeds).length := by
  have size : (pairSpace R seeds).length = R.length * S.length := by
    rw [length_pairSpace, ← sumOver_const, ← sumOver_const]
    apply sumOver_congr
    intro r hr
    simpa only [List.length_map] using (law r hr).length_eq
  let f (r : ρ) (x : β) := if bad r x then 1 else 0
  have count : (pairSpace R seeds).countP (fun p => bad p.1 (draw p.1 p.2)) =
      sumOver S (fun x => R.countP (fun r => bad r x)) := by
    simp only [countP_eq_sumOver, pairSpace, sumOver_flatMap, sumOver_map]
    change sumOver R (fun r => sumOver seeds (fun a => f r (draw r a))) =
      sumOver S (fun x => sumOver R (fun r => f r x))
    rw [← sum_swap R S f]
    apply sumOver_congr
    intro r hr
    rw [← sumOver_map (draw r) seeds (f r)]
    exact ((law r hr).map (f r)).sum_nat
  rw [count, ← sumOver_mul_right, size]
  exact Nat.le_trans (sumOver_le (g := fun _ => N * R.length) fixed)
    (Nat.le_of_eq (by rw [sumOver_const]; ac_rfl))

abbrev Roster := List (List Int × List Int)
def rosters (n k : Nat) : List Roster := seqs (regKeySpace k) n

/-- The two sender inputs at a single tape. Coins include the seeds and dithers.
Extra supplies the rows after the tape, as in Block.expandTape. -/
structure Sender (k w : Nat) where
  coins : Coins k w
  extra : Fin w → Nat → F

def block (B : Block n t k w d) (D : Roster) (x : Tape w d → Sender k w) : Block n t k w d :=
  blockOfRegDraws { B with coins := fun τ => (x τ).coins, extra := fun τ => (x τ).extra } D

def failure (B : Block n t k w d) (τ : Tape w d)
    (send : Roster → α → Tape w d → Sender k w) (p : Roster × α) : Bool :=
  let A := block B p.1 (send p.1 p.2)
  !((List.range n).all fun i =>
    margin A.setup (A.coins τ) i (keysOfRegDraws k p.1 i) (A.shares τ i))

theorem failure_eq_false_iff (B : Block n t k w d) (τ : Tape w d)
    (send : Roster → α → Tape w d → Sender k w) (p : Roster × α) :
    failure B τ send p = false ↔
      (block B p.1 (send p.1 p.2)).GoodForKeys (keysOfRegDraws k p.1) τ := by
  simp only [failure, Bool.not_eq_false']
  exact blockOfRegDraws_goodForKeys_iff
    { B with coins := fun u => (send p.1 p.2 u).coins, extra := fun u => (send p.1 p.2 u).extra }
    p.1 τ

/-- The same bound as for a fixed sender, now on roster and sender-seed pairs.
Both counts include multiplicity. For a probability use a nonempty seed list. -/
theorem joint_failure_le (hc : HonestRegCert) (hmem : hc ∈ honestRegCerts)
    (B : Block n t hc.k w d) (τ : Tape w d)
    (ship : Shipped B.setup) (hM : B.setup.M = hc.M) (hdu : B.setup.du = hc.du)
    (hmode : isCompact B.setup.mode = hc.compact)
    (seeds : List α) (send : Roster → α → Tape w d → Sender hc.k w)
    (inputs : List (Sender hc.k w))
    (law : ∀ D ∈ rosters n hc.k, (seeds.map fun a => send D a τ).Perm inputs)
    (range : ∀ x ∈ inputs, ∀ i < n, BoxMullerRange x.coins i hc.floodMax) :
    (pairSpace (rosters n hc.k) seeds).countP (failure B τ send) * 2 ^ hc.coordBits ≤
      n * (activeCoords B.setup).length * (pairSpace (rosters n hc.k) seeds).length := by
  let bad (D : Roster) (x : Sender hc.k w) :=
    failure B τ (fun _ _ _ => x) (D, ())
  apply average (rosters n hc.k) seeds inputs (fun D a => send D a τ) bad
    (n * (activeCoords B.setup).length) (2 ^ hc.coordBits) law
  intro x hx
  exact slot_honest_block_goodForKeys_failure_le hc hmem
    { B with coins := fun _ => x.coins, extra := fun _ => x.extra } τ
    ship hM hdu hmode (range x hx)

/-- Independent product with any finite sender source, including correlations
between coins and extra rows and several seeds producing the same pair. -/
theorem product_failure_le (hc : HonestRegCert) (hmem : hc ∈ honestRegCerts)
    (B : Block n t hc.k w d) (τ : Tape w d)
    (ship : Shipped B.setup) (hM : B.setup.M = hc.M) (hdu : B.setup.du = hc.du)
    (hmode : isCompact B.setup.mode = hc.compact)
    (seeds : List α) (send : α → Tape w d → Sender hc.k w)
    (range : ∀ a ∈ seeds, ∀ i < n, BoxMullerRange (send a τ).coins i hc.floodMax) :
    (pairSpace (rosters n hc.k) seeds).countP (failure B τ (fun _ => send)) * 2 ^ hc.coordBits ≤
      n * (activeCoords B.setup).length * (pairSpace (rosters n hc.k) seeds).length := by
  apply joint_failure_le hc hmem B τ ship hM hdu hmode seeds (fun _ => send)
    (seeds.map fun a => send a τ) (fun _ _ => List.Perm.refl _)
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact range a ha

/-- Every in-range seat of an enumerated roster passes the original validity
test with its own registered key. -/
theorem registered_authentic (s : Setup k w) {D : Roster} (hD : D ∈ rosters n k)
    {i : Nat} (hi : i < n) :
    authentic (setupOfRegDraws s D) i (keysOfRegDraws k D i) = true := by
  obtain ⟨len, mem⟩ := mem_seqs hD
  have hx : D.getD i ([], []) ∈ regKeySpace k := by
    have hlt : i < D.length := len.symm ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact mem _ (List.getElem_mem hlt)
  have h := setupWithRegKey_authentic s i _ hx
  simp only [authentic, List.all_eq_true] at h ⊢
  intro j hj l hl
  apply decide_eq_true
  have coefficient := of_decide_eq_true (h j hj l hl)
  simp only [setupWithRegKey, Setup.q, ↓reduceIte] at coefficient
  exact coefficient

def releases (k : Nat) (D : Roster) (seats : List Nat) : List (Release k) :=
  seats.map fun i => (i, keysOfRegDraws k D i)

/-- In particular the first t seats always supply a valid threshold set. -/
theorem releases_valid (B : Block n t k w d) {D : Roster} (hD : D ∈ rosters n k)
    (x : Tape w d → Sender k w) {seats : List Nat} (nd : seats.Nodup)
    (bounds : ∀ i ∈ seats, i < n) :
    (block B D x).cipher.valid (releases k D seats) = true := by
  apply decide_eq_true
  constructor
  · simpa [releases, Function.comp_def] using nd
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact ⟨bounds i hi, registered_authentic B.setup hD (bounds i hi)⟩

section Consumer
variable [DecidableEq (Header k w × Bytes)]

/-- The original cipher, against registered releases. A checked part is still
required to use those keys when it supplies releases. -/
def Correct (A : Block n t k w d) (D : Roster) (τ : Tape w d) : Prop :=
  (∀ rs : List (Release k), rs.length = t → A.cipher.valid rs = true →
    (∀ r ∈ rs, r.2 = keysOfRegDraws k D r.1) →
    ∀ m, A.cipher.openK rs (A.cipher.encrypt τ m) = some (τ, m)) ∧
  (∀ (cts : List (Nat × (Header k w × Bytes))) (part : KeyPart (Tape w d) (Release k)),
    checkKeyPart A.cipher cts part = true →
    (∀ rs, part.keys = some rs → ∀ r ∈ rs, r.2 = keysOfRegDraws k D r.1) →
    ∀ o e, (o, e) ∈ cts.zip part.entries →
    ∀ m, o.2 = A.cipher.encrypt τ m → e.isVoid = false)

theorem correct_of_success (B : Block n t k w d) (τ : Tape w d)
    (send : Roster → α → Tape w d → Sender k w) (p : Roster × α)
    (ok : failure B τ send p = false) :
    Correct (block B p.1 (send p.1 p.2)) p.1 τ := by
  have good := (failure_eq_false_iff B τ send p).mp ok
  exact ⟨fun _ len valid agree => Block.openK_of_goodForKeys _ len valid agree good,
    fun _ _ check agree _ _ hp _ ho =>
      Block.honest_goodForKeys_never_voided _ check agree hp good ho⟩

/-- A successful draw actually opens with any t distinct seats of the roster.
The validity and key agreement premises are discharged here. -/
theorem registered_opens (B : Block n t k w d) (τ : Tape w d)
    (send : Roster → α → Tape w d → Sender k w) (p : Roster × α)
    (hD : p.1 ∈ rosters n k) (ok : failure B τ send p = false)
    {seats : List Nat} (len : seats.length = t) (nd : seats.Nodup)
    (bounds : ∀ i ∈ seats, i < n) (m : Bytes) :
    let A := block B p.1 (send p.1 p.2)
    A.cipher.openK (releases k p.1 seats) (A.cipher.encrypt τ m) = some (τ, m) := by
  refine (correct_of_success B τ send p ok).1 (releases k p.1 seats) (by simp [releases, len])
    (releases_valid B hD _ nd bounds) ?_ m
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  rfl

end Consumer

/-- The other domain-dependent functions in cipher.rs. They affect the header,
body and checker, but none enters the decoding margin. -/
structure Bindings (k w d : Nat) where
  mask48 : Nat → BitRow 8 → Row w
  maskCompact : Nat → Chunks → Row w
  key : Tape w d → Bytes
  aad : Header k w → Bytes

def bindDomain (B : Block n t k w d) (ctx : Bindings k w d) : Block n t k w d :=
  { B with
    setup := { B.setup with mask48 := ctx.mask48, maskCompact := ctx.maskCompact }
    key := ctx.key
    aad := ctx.aad }

open scoped Classical in
/-- Count the draws where either original-cipher conclusion can fail under
its stated prerequisites. The masks, key derivation and AAD can depend on the
whole draw, and the checker may see a different part on each draw. -/
theorem joint_incorrect_le (hc : HonestRegCert) (hmem : hc ∈ honestRegCerts)
    [DecidableEq (Header hc.k w × Bytes)]
    (B : Block n t hc.k w d) (τ : Tape w d) (ctx : Roster × α → Bindings hc.k w d)
    (ship : Shipped B.setup) (hM : B.setup.M = hc.M) (hdu : B.setup.du = hc.du)
    (hmode : isCompact B.setup.mode = hc.compact)
    (seeds : List α) (send : Roster → α → Tape w d → Sender hc.k w)
    (inputs : List (Sender hc.k w))
    (law : ∀ D ∈ rosters n hc.k, (seeds.map fun a => send D a τ).Perm inputs)
    (range : ∀ x ∈ inputs, ∀ i < n, BoxMullerRange x.coins i hc.floodMax) :
    (pairSpace (rosters n hc.k) seeds).countP
        (fun p => decide (¬ Correct (block (bindDomain B (ctx p)) p.1 (send p.1 p.2)) p.1 τ)) *
        2 ^ hc.coordBits ≤
      n * (activeCoords B.setup).length * (pairSpace (rosters n hc.k) seeds).length := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (countP_mono ?_))
    (joint_failure_le hc hmem B τ ship hM hdu hmode seeds send inputs law range)
  intro p _ h
  cases he : failure B τ send p with
  | true => rfl
  | false =>
    have ok : failure (bindDomain B (ctx p)) τ send p = false := he
    exact absurd (correct_of_success _ τ send p ok) (of_decide_eq_true h)

abbrev Input (w : Nat) := (Nat → UInt64) × (Fin w → Nat → F)

def toSender (n k w : Nat) (mode : Encoding) (x : Input w) : Sender k w :=
  ⟨SlotSampler.coins n k w mode x.1, x.2⟩

open scoped Classical in
/-- The word-level sender model discharges the range test. The remaining
permutation law is on the raw coins words and extra polynomial rows together.
A finite prefix can be represented by padding unused indices consistently. -/
theorem sampled_joint_incorrect_le (hc : HonestRegCert) (hmem : hc ∈ honestRegCerts)
    [DecidableEq (Header hc.k w × Bytes)]
    (B : Block n t hc.k w d) (τ : Tape w d) (ctx : Roster × α → Bindings hc.k w d)
    (ship : Shipped B.setup) (hM : B.setup.M = hc.M) (hdu : B.setup.du = hc.du)
    (hmode : isCompact B.setup.mode = hc.compact) (hn : n ≤ hc.nMax)
    (seeds : List α) (src : Roster → α → Tape w d → Input w) (inputs : List (Input w))
    (law : ∀ D ∈ rosters n hc.k, (seeds.map fun a => src D a τ).Perm inputs) :
    (pairSpace (rosters n hc.k) seeds).countP
        (fun p => decide (¬ Correct (block (bindDomain B (ctx p)) p.1
          (toSender n hc.k w B.setup.mode ∘ src p.1 p.2)) p.1 τ)) * 2 ^ hc.coordBits ≤
      n * (activeCoords B.setup).length * (pairSpace (rosters n hc.k) seeds).length := by
  let mk := toSender n hc.k w B.setup.mode
  apply joint_incorrect_le hc hmem B τ ctx ship hM hdu hmode seeds
    (fun D a => mk ∘ src D a) (inputs.map mk)
  · intro D hD
    simpa only [List.map_map, Function.comp_def] using (law D hD).map mk
  · intro x hx i _
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact SlotSampler.coins_range hc hmem hn _ hmode a.1 i

theorem rosters_pos (n k : Nat) : 0 < (rosters n k).length := by
  unfold rosters regKeySpace tern4
  rw [length_seqs, length_pairSpace, length_seqs, List.length_map, length_seqs]
  have pos : 0 < tern1.length := by decide
  exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos pos)) (Nat.pow_pos (Nat.pow_pos pos)))

/-- Independent 3-of-4 Rom48 example. Two tape rows and one extra row
per column, with the sender word streams at opposite ends of the sampler grid.
The first pair has weight two in the product below. -/
def exampleInput (b : Bool) : Input 8 :=
  (fun _ => if b then 0xffffffffffffffff else 0,
   fun _ _ => Dsig.Crypto.SmallWood.Field16.word b.toNat)

def exampleSender (b : Bool) : Sender 5 8 := toSender 4 5 8 .rom48 (exampleInput b)

def exampleBlock (matrix : Mat 5) (ctx : Bindings 5 8 2) : Block 4 3 5 8 2 where
  positive := by decide
  enough := by decide
  fits := by decide
  rows := by decide
  setup := ⟨8387584, by decide, 13, matrix, fun _ _ _ => 0, .rom48, ctx.mask48, ctx.maskCompact⟩
  coins _ := (exampleSender false).coins
  extra _ := (exampleSender false).extra
  key := ctx.key
  aad := ctx.aad

theorem example_product (matrix : Mat 5) (ctx : Bindings 5 8 2) (τ : Tape 8 2) :
    let draws := pairSpace (rosters 4 5) [false, true, false]
    let bad := failure (exampleBlock matrix ctx) τ (fun _ b _ => exampleSender b)
    0 < draws.length ∧ draws.countP bad * 2 ^ 232 ≤ 4 * 128 * draws.length := by
  let hc : HonestRegCert := ⟨8387584, 5, 13, 128, false, 1991949, 6861, 232⟩
  have mem : hc ∈ honestRegCerts := List.mem_cons_self
  have ship : Shipped (exampleBlock matrix ctx).setup := ⟨.inl rfl, .inl ⟨rfl, rfl⟩, by decide⟩
  have range : ∀ b ∈ [false, true, false], ∀ i < 4,
      BoxMullerRange (exampleSender b).coins i hc.floodMax := by
    intro b _ i _
    exact SlotSampler.coins_range hc mem (n := 4) (w := 8) (by decide : 4 ≤ 128)
      .rom48 rfl (exampleInput b).1 i
  have bound := product_failure_le hc mem (exampleBlock matrix ctx) τ ship rfl rfl rfl
    [false, true, false] (fun b _ => exampleSender b) range
  have coords : (activeCoords (exampleBlock matrix ctx).setup).length = 128 := by
    simp only [activeCoords, exampleBlock, List.length_map, List.length_finRange]
  rw [coords] at bound
  dsimp only [hc] at bound
  refine ⟨?_, bound⟩
  rw [length_pairSpace]
  exact Nat.mul_pos (rosters_pos _ _) (by decide)

/-- A nonempty product with a strict bound supplies an actual opening.
At that draw the original checker rejects a void backed by the first three keys. -/
theorem example_opens [DecidableEq (Header 5 8 × Bytes)]
    (matrix : Mat 5) (ctx : Bindings 5 8 2) (τ : Tape 8 2) (m : Bytes) :
    ∃ p ∈ pairSpace (rosters 4 5) [false, true, false],
      let A := block (exampleBlock matrix ctx) p.1 (fun _ => exampleSender p.2)
      let rs := releases 5 p.1 [0, 1, 2]
      let ct := A.cipher.encrypt τ m
      A.cipher.openK rs ct = some (τ, m) ∧
        checkKeyPart A.cipher [(0, ct)] ⟨[.void 0], some rs⟩ = false := by
  let draws := pairSpace (rosters 4 5) [false, true, false]
  let send := fun (_ : Roster) (b : Bool) (_ : Tape 8 2) => exampleSender b
  let bad := failure (exampleBlock matrix ctx) τ send
  have good : ∃ p ∈ draws, bad p = false := by
    apply Classical.byContradiction
    intro h
    have all : draws.countP bad = draws.length := by
      apply List.countP_eq_length.mpr
      intro p hp
      cases e : bad p with
      | false => exact False.elim (h ⟨p, hp, e⟩)
      | true => rfl
    have bound : 0 < draws.length ∧ draws.countP bad * 2 ^ 232 ≤ 4 * 128 * draws.length :=
      example_product matrix ctx τ
    rw [all, Nat.mul_comm draws.length] at bound
    exact Nat.not_lt_of_ge bound.2 (Nat.mul_lt_mul_of_pos_right (by decide) bound.1)
  obtain ⟨p, hp, ok⟩ := good
  have opened := registered_opens (exampleBlock matrix ctx) τ send p (mem_pairSpace.mp hp).1 ok
    (seats := [0, 1, 2]) rfl (by decide) (by decide) m
  refine ⟨p, hp, opened, ?_⟩
  simp only [send] at opened
  simp [checkKeyPart, entryOk, opened]

/-- A counting control. With two fair bits, the second can be equal to the
first in one row and opposite in the other. Each marginal is unchanged, yet
a test failing on half the rows for each fixed pair now fails everywhere. -/
#tooth marginals_do_not_suffice :
    let bits := [false, true]
    let draw := fun (r a : Bool) => (a, if r then !a else a)
    let bad := fun (r : Bool) (x : Bool × Bool) => r == (x.1 != x.2)
    (∀ r, (bits.map fun a => (draw r a).1).Perm bits ∧
      (bits.map fun a => (draw r a).2).Perm bits) ∧
    (∀ x : Bool × Bool, bits.countP (fun r => bad r x) * 2 ≤ bits.length) ∧
    (pairSpace bits bits).length <
      (pairSpace bits bits).countP (fun p => bad p.1 (draw p.1 p.2)) * 2 := by
  dsimp only
  refine ⟨?_, ?_, by decide⟩
  · intro r
    refine ⟨List.Perm.refl _, ?_⟩
    cases r
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ []
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> decide

#assert_std_axioms failure_eq_false_iff joint_failure_le product_failure_le
  registered_authentic releases_valid correct_of_success registered_opens
  joint_incorrect_le sampled_joint_incorrect_le rosters_pos example_product example_opens
  marginals_do_not_suffice

end PanZk.Zkvm.SlotEncryption.Wraps.JointDraw
