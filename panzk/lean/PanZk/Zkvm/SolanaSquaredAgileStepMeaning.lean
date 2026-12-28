-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileStep
import PanZk.Zkvm.SolanaSquaredAgileEvalAux

/-!
# Step inputs as seen by the interpreter

The signature, seed and transcript use the book's own queries. A packed
absorption consumes exactly the low 62 bits of the message length. Agreement
with the machine's full-message challenges is conditional on both lengths
fitting in that count. These facts do not authenticate tape zero or the code.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SolanaSquared.Book
open PanZk.ZkLean.AgileVerifier (absorb fsChal fsState pushC zerosC dig walletPorts)
open PanZk.Zkvm.SolanaSquared.Contract (comp asked)
open PanZk.ZkLean.SemVmBook (Block64 Sponge64)

set_option autoImplicit false

variable {mem : Heap} {sponge : SpongeRel} {H : Comp} {Q : Asked}
  {tb : Word} {curRoot newRoot ctx flows seed : Dg}

private theorem two_cells {t : Nat} (lt : t < 8) {a b : Dg}
    (len : (mem (tb + BitVec.ofNat 64 t)).2 = 2#64)
    (x : recAt mem (mem (tb + BitVec.ofNat 64 t)).1 = a)
    (y : recAt mem ((mem (tb + BitVec.ofNat 64 t)).1 + 2#64) = b) :
    evalTape mem tb t = pushC a.nat (pushC b.nat zerosC) := by
  funext i
  rw [evalTape, ite_eq_left lt, len]
  match i with
  | 0 =>
    rw [ite_eq_left (by decide)]
    change (recAt mem (_ + 0#64)).nat = a.nat
    rw [BitVec.add_zero, x]
  | 1 =>
    rw [ite_eq_left (by decide)]
    exact congrArg Dg.nat y
  | j + 2 =>
    rw [ite_eq_right (show ¬ j + 2 < (2#64).toNat by change ¬ j + 2 < 2; omega)]
    rfl

theorem StepTapes.inputs (h : StepTapes mem tb curRoot newRoot ctx flows) :
    evalTape mem tb 1 = pushC curRoot.nat (pushC newRoot.nat (pushC ctx.nat zerosC)) ∧
    evalTape mem tb 2 = pushC flows.a.toNat (pushC flows.b.toNat zerosC) ∧
    evalTape mem tb 3 = pushC flows.c.toNat (pushC flows.d.toNat zerosC) := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    rw [evalTape, ite_eq_left (by decide)]
    change (if i < (mem (tb + 1#64)).2.toNat then _ else _) = _
    rw [h.hdLen]
    match i with
    | 0 =>
      rw [ite_eq_left (by decide)]
      change (recAt mem ((mem (tb + 1#64)).1 + 0#64)).nat = curRoot.nat
      rw [BitVec.add_zero, h.old]
    | 1 => rw [ite_eq_left (by decide)]; exact congrArg Dg.nat h.new
    | 2 => rw [ite_eq_left (by decide)]; exact congrArg Dg.nat h.context
    | j + 3 => rw [ite_eq_right (show ¬ j + 3 < (3#64).toNat by change ¬ j + 3 < 3; omega)]; rfl
  · have e := two_cells (mem := mem) (tb := tb) (t := 2) (by decide) h.inLen h.in0 h.in1
    simpa only [stepWord, nat_word] using e
  · have e := two_cells (mem := mem) (tb := tb) (t := 3) (by decide) h.outLen h.out0 h.out1
    simpa only [stepWord, nat_word] using e

private theorem seed_nat {xs : List Dg} (q : SeedIn H Q xs) :
    (xs.foldr H Dg.zero).nat = (xs.map Dg.nat).foldr (bookH H Q) 0 := by
  induction xs with
  | nil => exact nat_zero
  | cons x l ih =>
    rw [List.foldr_cons, List.map_cons, List.foldr_cons, ← ih q.2]
    exact (bookH_cell q.1).symm

theorem seed_dig (q : SeedIn H Q (seedWords ctx curRoot newRoot flows)) :
    ((seedWords ctx curRoot newRoot flows).foldr H Dg.zero).nat =
      dig (bookH H Q) walletPorts ctx.nat curRoot.nat newRoot.nat
        (pushC flows.a.toNat (pushC flows.b.toNat zerosC))
        (pushC flows.c.toNat (pushC flows.d.toNat zerosC)) := by
  rw [seed_nat q]
  simp only [seedWords, List.map_cons, List.map_nil, stepWord, nat_word, nat_zero]
  rfl

private theorem count_pack (x : Word) :
    ((x <<< 2) ||| 2#64) &&& 3#64 = 2#64 ∧
    (((x <<< 2) ||| 2#64) >>> 2).toNat = x.toNat % 2 ^ 62 := by
  let y := BitVec.ofNat 64 (x.toNat % 2 ^ 62)
  have low : y.toNat = x.toNat % 2 ^ 62 := by
    unfold y; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have eq : x <<< 2 = y <<< 2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, low]
    omega
  obtain ⟨a, b⟩ := eval_pack y 2#64 (by rw [low]; omega) (by decide)
  rw [eq, b, low]
  exact ⟨a, rfl⟩

/-- Exact even for lengths whose top two bits are set. -/
theorem AbsorbCall.packed {msg : Word × Word} {result : Dg} (hs : IsComp H Q sponge)
    (h : AbsorbCall H Q mem sponge seed msg result) :
    let init := H seed (stepWord msg.2)
    let xs := msgWords mem msg.1 (msg.2.toNat % 2 ^ 62)
    result = chainFrom H init xs ∧ ChainIn H Q init xs := by
  obtain ⟨_, r, run, ok, hid, arg, base, carry, ret⟩ := h
  obtain ⟨lo, hi⟩ := count_pack msg.2
  have a := auxLoop_absorb hs run ok hid (by rw [arg, lo])
  rw [ret, arg, hi, base, carry] at a
  exact a

private theorem msg_len (p : Word) (n : Nat) : (msgWords mem p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih => rw [msgWords, List.length_cons, ih]

private theorem chain_nat {start : Dg} {xs : List Dg} (q : ChainIn H Q start xs) :
    (chainFrom H start xs).nat = (xs.map Dg.nat).foldl (bookH H Q) start.nat := by
  induction xs generalizing start with
  | nil => rfl
  | cons d l ih =>
    rw [List.map_cons, List.foldl_cons, bookH_cell q.1]
    exact ih q.2

def stepMessage (mem : Heap) (msg : Word × Word) : List Nat :=
  (msgWords mem msg.1 msg.2.toNat).map Dg.nat

theorem AbsorbCall.full {msg : Word × Word} {result : Dg} (hs : IsComp H Q sponge)
    (h : AbsorbCall H Q mem sponge seed msg result) (fits : msg.2.toNat < 2 ^ 62) :
    result.nat = absorb (bookInterp H Q) seed.nat (stepMessage mem msg) := by
  have a := h.packed hs
  dsimp only at a
  rw [Nat.mod_eq_of_lt fits] at a
  have e := bookH_cell (H := H) h.1
  rw [show (stepWord msg.2).nat = msg.2.toNat from nat_word _] at e
  rw [a.1, chain_nat a.2, ← e]
  unfold absorb stepMessage
  rw [List.length_map, msg_len]
  rfl

private theorem challenge_nat (d : Dg) : (lowChallenge d).nat = d.nat % 2 ^ 128 := by
  have := d.a.isLt
  have := d.b.isLt
  simp only [lowChallenge, Dg.nat, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-- The first two proof messages appear at 7 then 6. The final message at 5
is not absorbed to form either challenge. -/
def stepProof (mem : Heap) (tb : Word) : List (List Nat) :=
  [stepMessage mem (mem (tb + 7#64)), stepMessage mem (mem (tb + 6#64)), stepMessage mem (mem (tb + 5#64))]

/-- A two-word challenge tape forces both enabled calls, including the
second call's dependency on the full first digest. -/
theorem Challenges.two_calls (h : Challenges H Q mem sponge seed 2#64 tb) :
    TwoRounds H Q mem sponge seed tb (mem (tb + 4#64)).1 := by
  rcases h.2 with no | ⟨_, calls⟩
  · exact absurd no (by decide)
  · exact calls

theorem Challenges.inputs {rounds : Word} (hs : IsComp H Q sponge)
    (h : Challenges H Q mem sponge seed rounds tb) :
    (rounds = 0#64 ∧ evalTape mem tb 4 = zerosC) ∨
    (rounds = 2#64 ∧ ((mem (tb + 7#64)).2.toNat < 2 ^ 62 → (mem (tb + 6#64)).2.toNat < 2 ^ 62 →
      let chal := fsChal (bookInterp H Q) seed.nat (stepProof mem tb)
      evalTape mem tb 4 = pushC (chal 1) (pushC (chal 0) zerosC))) := by
  have len := h.1
  rcases h.2 with empty | ⟨two, _⟩
  · refine .inl ⟨empty, ?_⟩
    funext i
    rw [evalTape, ite_eq_left (by decide)]
    change (if i < (mem (tb + 4#64)).2.toNat then _ else _) = _
    rw [len, empty, ite_eq_right (show ¬ i < (0#64).toNat from Nat.not_lt_zero _)]
    rfl
  · refine .inr ⟨two, fun l0 l1 => ?_⟩
    rw [two] at h len
    obtain ⟨s0, s1, r0, r1, c0, c1⟩ := h.two_calls
    have e := two_cells (mem := mem) (tb := tb) (t := 4) (by decide) len c1 c0
    rw [challenge_nat, challenge_nat, r1.full hs l1, r0.full hs l0] at e
    exact e

theorem StewardSig.signed {steward record : Dg} (h : StewardSig H Q mem ctx steward record) :
    PanZk.ZkLean.AgileVerifier.Signed (bookInterp H Q).sg steward.nat ctx.nat :=
  signed_of_sigOk (nonce := record.a) h

#assert_std_axioms StepTapes.inputs seed_dig AbsorbCall.packed AbsorbCall.full Challenges.two_calls Challenges.inputs StewardSig.signed

end PanZk.Zkvm.SolanaSquared.Agile
