-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Core.Port

/-!
# The entries a settlement takes

`takes_ok`: the loop over the queue leaves, in the heap's first four words, the ledger's own digest of the entries it passed (`inBlocks` under `turbo`), and nothing
else changed.
-/

namespace SolanaLift.Vault.Core
open Trjitt.Sbpf SolanaLift.Asm PanZk.Zkvm.SolanaSquared.Book PanZk.Zkvm.HiddenSponge

set_option autoImplicit false

/-- The digest in the heap's first four words. -/
def Dig (p : Pic) (y : Dg) : Prop := ∀ j, j < 4 → p.heap j = some (dgWord y j)

/-- What the vault has of entry `i`, as the ledger's crossing. -/
def crossIn (g : Nat → UInt64) (i : Nat) : Crossing :=
  ⟨dgF g (v (ent i)), (g (v (ent i + 12))).toBitVec, kValue, dgF g (v (ent i + 8))⟩

/-- The picture is `p`'s but for `r7`, `r8` and the first 60 words of the heap. -/
structure Alike (p q : Pic) : Prop where
  inp : q.inp = p.inp
  size : q.size = p.size
  r6 : q.r6 = p.r6
  r9 : q.r9 = p.r9
  heap : ∀ j, 60 ≤ j → q.heap j = p.heap j

theorem dgWord_cases {y : Dg} : dgWord y 0 = .ofBitVec y.a ∧ dgWord y 1 = .ofBitVec y.b ∧ dgWord y 2 = .ofBitVec y.c ∧ dgWord y 3 = .ofBitVec y.d := ⟨rfl, rfl, rfl, rfl⟩

theorem ia_next (m : Nat) : ia m + sext32To64 128 = ia (m + 16) := by
  rw [show sext32To64 128 = .ofNat 128 by decide]; unfold ia; rw [← UInt64.ofNat_add]; congr 1

/-- One entry. -/
theorem take_one {p q : Pic} {i : Nat} {y : Dg} (h7 : p.r7 = ia (76 + 16 * (i % 128))) (h9 : p.r9 = ha 0) (hy : Dig p y) (h : takeOne.on callsOn p = .ok q) :
    q.r7 = ia (76 + 16 * ((i + 1) % 128)) ∧ Alike p q ∧ q.r8 = p.r8 ∧ Dig q (chainFrom turbo y ((crossIn p.inp i).blocks 1#64)) := by
  obtain ⟨inp, size, heap, r6, r7, r8, r9⟩ := p
  obtain ⟨y0, y1, y2, y3⟩ := (⟨hy 0 (by omega), hy 1 (by omega), hy 2 (by omega), hy 3 (by omega)⟩ : _ ∧ _ ∧ _ ∧ _)
  simp only at h7 h9 y0 y1 y2 y3
  subst h7
  unfold takeOne at h
  places at h
  parts [y0, y1, y2, y3, reduceIte, Nat.reduceEqDiff, show (1 = 0) = False by simp, show (2 = 0) = False by simp, show (3 = 0) = False by simp] at h
  try simp only [and_assoc] at h
  split_ands h
  rw [on_unless] at h
  parts [ex_and_eq] at h
  have e1 : Imm.val .add (ia (76 + 16 * (i % 128))) 128 = ia (76 + 16 * (i % 128) + 16) := ia_next _
  have e2 : UInt64.ofNat (inputBase + 16992) = ia 2124 := rfl
  have e3 : UInt64.ofNat (inputBase + 608) = ia 76 := rfl
  rw [e1, e2, e3] at h
  have done : ∀ {r7' : UInt64} {hp : Nat → Option UInt64} {z : Dg}, r7' = ia (76 + 16 * ((i + 1) % 128)) →
      { inp, size, heap := hashed hp z, r6, r7 := r7', r8, r9 } = q → (∀ j, 60 ≤ j → hp j = heap j) →
      z = chainFrom turbo y ((crossIn inp i).blocks 1#64) → q.r7 = ia (76 + 16 * ((i + 1) % 128)) ∧ Alike ⟨inp, size, heap, r6, ia (76 + 16 * (i % 128)), r8, r9⟩ q ∧ q.r8 = r8 ∧
        Dig q (chainFrom turbo y ((crossIn inp i).blocks 1#64)) := fun e eq far_ hz => by
    subst eq; subst hz
    exact ⟨e, ⟨rfl, rfl, rfl, rfl, fun j hj => (hashed_high hj).trans (far_ j hj)⟩, rfl, fun j hj => hashed_low hj⟩
  have dig : ∀ m, m = v (ent i) → chainFrom turbo y ((crossIn inp i).blocks 1#64) =
      turbo (turbo (turbo y (dgOf (inp m) (inp (m + 1)) (inp (m + 2)) (inp (m + 3)))) (dgOf (inp (m + 8)) (inp (m + 9)) (inp (m + 10)) (inp (m + 11))))
        (dgOf (UInt64.ofNat 1) (inp (m + 12)) (UInt64.ofNat 0) (UInt64.ofNat 0)) := fun m hm => by subst hm; rfl
  have hm : 76 + 16 * (i % 128) = v (ent i) := by unfold ent; places; omega
  have at_end : ia (76 + 16 * (i % 128) + 16) = ia 2124 ↔ 76 + 16 * (i % 128) + 16 = 2124 :=
    ⟨fun h => by have := congrArg UInt64.toNat h; rw [ia_nat (by omega), ia_nat (by decide)] at this; omega, fun h => by rw [h]⟩
  have far_ : ∀ j, 60 ≤ j → ∀ (a b c d e f g h' k l m' n' : Option UInt64) (z z' : Dg),
      put1 (put1 (put1 (put1 (hashed (put1 (put1 (put1 (put1 (hashed (put1 (put1 (put1 (put1 heap 4 a) 5 b) 6 c) 7 d) z) 4 e) 5 f) 6 g) 7 h') z') 4 k) 5 l) 6 m') 7 n' j = heap j :=
    fun j hj a b c d e f g h' k l m' n' z z' => by simp (disch := omega) only [put1_ne, hashed_high]
  rcases h with ⟨hc, h⟩ | ⟨hc, h⟩
  · rw [ne_eq, at_end] at hc
    exact done (by congr 1; omega) h (fun j hj => far_ j hj ..) (dig _ hm).symm
  · have hc : 76 + 16 * (i % 128) + 16 = 2124 := at_end.1 (by simpa [evalJcc64] using hc)
    exact done (by congr 1; omega) h (fun j hj => far_ j hj ..) (dig _ hm).symm

theorem Alike.trans {p q r : Pic} (h : Alike p q) (k : Alike q r) : Alike p r :=
  ⟨k.inp.trans h.inp, k.size.trans h.size, k.r6.trans h.r6, k.r9.trans h.r9, fun j hj => (k.heap j hj).trans (h.heap j hj)⟩

theorem set8 (p : Pic) (v : UInt64) : p.set 8 v = { p with r8 := v } := rfl

/-- **The entries a batch takes, as the statement has them.** -/
theorem takes_ok : ∀ (m : Nat) {p q : Pic} {i : Nat} {y : Dg}, p.r7 = ia (76 + 16 * (i % 128)) → p.r9 = ha 0 → Dig p y → timesOn (takeOne.on callsOn) 8 m p = .ok q →
    Alike p q ∧ Dig q (chainFrom turbo y (inBlocks ((List.range' i m).map (crossIn p.inp))))
  | 0, p, q, i, y, _, _, hy, h => by cases h; exact ⟨⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, hy⟩
  | m + 1, p, q, i, y, h7, h9, hy, h => by
    simp only [timesOn, bind_ok_iff] at h
    obtain ⟨r, h1, u, -, h⟩ := h
    obtain ⟨a7, al, -, dg⟩ := take_one h7 h9 hy h1
    rw [set8] at h
    obtain ⟨al', dg'⟩ := takes_ok m (p := { r with r8 := u - 1 }) (i := i + 1) a7 (al.r9.trans h9) dg h
    refine ⟨al.trans ⟨al'.inp, al'.size, al'.r6, al'.r9, al'.heap⟩, ?_⟩
    simp only [al.inp] at dg'
    rw [List.range'_succ, List.map_cons, inBlocks, List.flatMap_cons, chainFrom_append]
    exact dg'

#assert_std_axioms takes_ok

end SolanaLift.Vault.Core
